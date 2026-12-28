import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f821) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f636c6985b)) (.fork (leaf 0x1aa2744a815) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1d439835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d61bc35863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ca31452865)) (.fork (leaf 0x17a2744a81d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635469893)) (.fork (leaf 0x18628c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x102139) (leaf 0x1be35c6789f)) (.fork (leaf 0x1762744d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0x120810))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1c23746689d)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ba3646a855)) (.fork (leaf 0x19a2744688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x18620c21803)) (.fork (leaf 0x1762d4598a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433849) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x17a2744d895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x1021f43685d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1cc29833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x16625449883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc4c839)) (.fork (leaf 0xe61ac32863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d432835) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ac2582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e635c69893)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1622bc5382f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ca1d434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de33c6588f)) (.fork (leaf 0x10c177) (leaf 0x12781e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b42682d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762dc59833) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xf21a432829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x17a2844e895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233448851)) (.fork (leaf 0x2022043e879) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215429815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1aa2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x1822e45b839)) (.fork (leaf 0xd619c32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc2a835) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19631c61883)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45689d)) (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b627c4d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227448821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c69897)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xea1941a825)) (.fork (leaf 0x17a2e45a835) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xea1b434865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1151c5)) (.fork (leaf 0xe21b43282d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x10a13f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14227c4e899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x19a2b44888d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x19222424809)) (.fork (leaf 0x1e62d459893) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433829) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da334658c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x15a29451825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c23646b899)) (.fork (leaf 0x1a626c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f62f45d89b)) (.fork (leaf 0xe619431823) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ea1d432835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e634c49853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x10d19b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d63346588b)) (.fork (leaf 0x1021c437869) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ea2d452835) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19e27c4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc59833) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae35469893)) (.fork (leaf 0x14622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1171a5) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16a2744c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f636c6585b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15229c52889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a631461883)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2744681d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635469893)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc34867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x128820))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3646b897)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda19416825)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3446784f)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d62ec568ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235462895)) (.fork (leaf 0x15a2744888d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc758db)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431823) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be344678c7)) (.fork (leaf 0xea1942a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1e636c698c3)) (.fork (leaf 0x13623c45883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d6394718c3)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2fc588af) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2d44a835) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca19422825) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b839) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae33c63847)) (.fork (leaf 0x10216d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2cc51833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x17a2844e88d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae354698c3)) (.fork (leaf 0x2022043c841) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba15429815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a23346288d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10115f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1722dc54839)) (.fork (leaf 0xce19431843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d432835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61ec3584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c69853)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x79072)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622bc5388f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23bc678af)) (.fork (leaf 0x10e1a1) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xda1a432825) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de37c678cb)) (.fork (leaf 0x104177) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e324638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1822844f89d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x19a2744680d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe21a432849) (leaf 0x11a804))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c234466891)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x101153) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2644a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21dc39837) (leaf 0x12689c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12620c09803)) (.fork (leaf 0x16e2d459893) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11519b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1a233c66851)) (.fork (leaf 0x102a03) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x122814))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023c4688b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x12e25449883) (leaf 0x131832))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be36c6789f)) (.fork (leaf 0x1762744d893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6384f)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c48821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b235c698c7)) (.fork (leaf 0x15e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d61b43584b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea39462865)) (.fork (leaf 0x13a2544681d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x14624c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba15422815) (leaf 0x5)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0xf21d439835) (leaf 0x124898))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e821) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3344684d)) (.fork (leaf 0xea1cc32855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc53827) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ba2744a81d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e6354698c3)) (.fork (leaf 0x10ea1b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x87)) (.fork (leaf 0x1622bc56831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b62744d88b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0x120890))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0xee1cc33837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19a2b44688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12222408809)) (.fork (leaf 0x1762d459893) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a433829) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ba2744d895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234467891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a899)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2dc59897) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619431843) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a324628c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1e635c69853)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2c45788f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda19422825) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021e43b859) (leaf 0x12789e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1822844f899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a432849) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043c861) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da344668c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x101147) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be3746d85b)) (.fork (leaf 0x16a2744a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe619c32863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d432855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a452889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61ac3182b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635c69893)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x6b056)) (.fork (leaf 0x1822c457891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d88b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023e4748b9)) (.fork (leaf 0x1622bc558a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23bc758af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ae34c63897)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xde19c17827)) (.fork (leaf 0x1722d452895) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f62ec5983b)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b22644a889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1181c5)) (.fork (leaf 0xfa1b43284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3746a855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762dc598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21e434867) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x17a2744d81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x107607262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x1ee2dc53837) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1b435865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1aa34c62855)) (.fork (leaf 0x13a2444688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x102159) (leaf 0x11620c05803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e6394718a3)) (.fork (leaf 0x11219b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1a233c66891)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129822))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1de2c45782f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4768b1)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6388f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844f891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2023045c8b1)) (.fork (leaf 0xda1ac2582b) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x18622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc60881)) (.fork (leaf 0x1622bc568a9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d439865) (leaf 0x124818))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1aa2744c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10c15f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x1822e45b899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b632c4d85b)) (.fork (leaf 0x111195) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ea1d439865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c631461883)) (.fork (leaf 0x1d61bc3582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635c698c3)) (.fork (leaf 0x15224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433847) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17627c4d893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c698c7)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1dc33837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xe21b43284d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x19a2744888d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x15222414809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d88d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61cc31853) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16626c49883) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe619431843) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de344678c7)) (.fork (leaf 0x1ea1d432855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1e636c69893)) (.fork (leaf 0x15626c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d6394718a3)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1de2c45788f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0x108a0f) (leaf 0xce595242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5786f)) (.fork (leaf 0x16629c51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc35867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xba1540e815)) (.fork (leaf 0x1e62dc59893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x118a2f)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x12622c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1161a5) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63746d85b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x10415f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xce19431823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d432855) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc48831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61cc3585b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2c4578a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x121812))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722d452835) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f62ec5583b)) (.fork (leaf 0xea1a432845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c6588f)) (.fork (leaf 0x108177) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1942682d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea35462855)) (.fork (leaf 0x19a2b44680d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xf21a432849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422744a88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f879) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103153) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646b899)) (.fork (leaf 0x16a2644a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ba3646a895)) (.fork (leaf 0x15a2744688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e63ac718a3)) (.fork (leaf 0x17a2844e89b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1c2344678c9)) (.fork (leaf 0x104a07) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc558a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61d439853) (leaf 0x122894))) (.fork (.fork (leaf 0x102145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c15d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1b62744d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c69897)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2d459895) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x202304588a1)) (.fork (leaf 0x1d61b43582b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x85)) (.fork (leaf 0x1622bc56891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e12298c41b0a5f148c276452d945e28e45cc451193be1442295ca13141a2e62294c36506ce0bca28bc4c9136e14464f182f88a1b1a4c5c2450b950a1dc2273c5230a4a1fca271c10b021a0bda26ccb33164613d226ac97512f20bd2267c3ef1716277c4ec44c9971226cc15e89b6898f0d8425dc35b06ae0bca1eec08b01bd0d8618583dc86bf0d841af82f2896b3ff48064391872239da259c3911ce9123e1c88e72891b0e447384335866a364a244c3351b2111f619a8d8e88f30cd46c64475866a362a1a5c34b1b0911ce1a58d8288e30d2c6c0446f869635fa236c34b1af90d361a68d6688d70d346b24465869a358a216c34d1ac110ae1a68d5e8853002c6ab437186e2341220fc3711a0510761b88d00880b0dc467f4347868e33921a7c34f19a9100e1a78cd286d70dac663433b86d6331219bccb7066e0cec6544401866e32921ffcb7f114d0ff65bf86f4815f2e0405740ad970202b204ecb7d01390fde59185ff0fb50f7e4bb8b8a87bb0f141d943af8eee30643ba43a58ef61bb43a2439f8d721aec5cc406780ce0184435869a872b040c5c343919cd60004736438f8ff61ff43ff880105f225b44b78b9880632e1c080803102090dfe045808086f7297452f82f4834b06943a343798e8a303c3a1437799ba337c04dc60101362e221b6c61b17150d366ad82ff1ab90d2e6bc87031af50d066b48bc71ad50ce66ca871d1b2d0cd66c383091b110cce6a38d451a362f0468e400b9a12002c1b783711a820ccc67a8d051a2a002c1b883471a820ccc6a18d291a56346c68e8d111a060ddc67943339a6634c46758bbf19d9002e1bc837b06e2341c1b78cf906da33a41a78cdb069a0cd419c834106960ccc005900b201231aa005c00b18f10cce1998c8686970d2c64843418682327a19cc339195d0cd619a8cbe869b0d34666437b9a1234621bcc37106de0d1c6968d2f1a3634746848d151a0a33dc1bbcce519ba2ee466f4337866e324c17d8c94866f0cdc64b437199f60c0467e436f868e0db4673434786de0dc41a3833b066e32e465d8cb3194e32a46518c9702be32521b8c36b19910dbe1a78cd686db0db41b5834d19950db61a78cd886d733040018cc2869f333c17e8cd0869b0cd41a38cbc866b0ce419a8cac86730d0419c8c9c86830d2c1a08c8e86970d2c1a69009200e31a21a6c00b18ed0d2e1998c84868f0cd419d8caa866b0ce419a8c9a86730d0419c8c8c86830d041a39007200a319a1a3c00b18e90d061998c8286770cd419b8c98866b0ce419a8c8a86730ce419d90052006319219dc00b18e50ce61998c80866f0cd46448337067240047ff8c608673002c6374337866631f219ac335066e400c8008c62866f002c638433598fe0cce5c08c7a80172df4636400980123034005432d8012302c005432b8012302400543278012301c005430f80122ffc005400780122fa40054005800a2ea40034309800a2e9c0034301800a2e940034003800a2e8c003400180022e8400142ff80022e7c00142fd80022e7400142fb80022e6c00142f997062dfc5ca42f797022df45c942f596fe2e0c5c842f396fa2e045c742f180162dec00442e396e2002a170cb4700150b3656e800a85932b6c00542c595b2002a161ca4f00150b06526800a857f230c00342bd9182001a15dc8bf000d0ae645e8006856b22ec00342b39172001a158c8b7000d0abe4478002855b223400142a79116000a14fc88900050a2e4438002850f2214001427f9106000a13cc87f0015097643e800a84a721ec00542518e1e001a126c70d000d0916385800684871c24003423d8e0e001a11cc705000d08d636d800284671b6400142318da6000a117c6d1000508b63678002845718c400342278c5e001a112c62d000d088e3158006844318a4003421d8c4e001a10cc625000d085e311800684231884003420f8c3e001a105c5e9000508262f3800283d7178c00141e58bc2000a0f1c5dd000506b62ec80068357175c00341a98baa001a0cfc5d3000d06562e880068327173c003416b8b9a001a0b4c5cb000d059e2e4800682cb171c00341638b2e000a0b0c5930005057e2c8800282bb001c2c7800482b7001c2c6800482a7001c2c580048287001c2c480048267001c2c380048263001c2c28004825f000c2c08000825b000c2bf80008257000c2be800081e3000c2bd800081db000c2bc800081bb000c2bb800081b715ac00440d98ad2002206bc567001103562b2800881a714e400440d18a6e0022067c4d900110336200800881970ffc00440c987fa0022063c2ff0009031617d800481870af400040c1856a002205fc2af001102f61568008817705ac00240b382ca0012054c1630009024e096800080ff04ac000407d819a001203dc0cb000901e6064800480ef031c0024075818a0012039c0c3000901c6060800480df02fc002406d817a0012035c0bb0009017603d800080a301d4002404f80e60012026c0710009012e0378004808301b4002403180d60012017c031000100b60178000805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2e24282858d06b2217c2f346818baa0afc482467f8c8a23243468909043a14da0f5cb8b0bda07ac17c86279162275a2e8c8cb015e2424552853704620a2c2f682f48b93142427945ad83ce2e1c07a8587006e00e401d8035005200ac17d85c9007600e40158035170a00dc2a785d700522ae400182fb083617445c58a43170a210438b85ad0d161a242f787410c7a09142f1857f116222cc30482f5045e163442f87f68ba3073c12a45c99572232c38d8ad3154a164455c8b850bae02bc1458627039e09522c6c5230b9115fe5c589d713a20da45a184ed17ba13da0f3c037005200d401d8b870b0e03d401c802b05f615fc3408557170a000c55c81e70cfe09545ed82588aff15fc2ab8ab916d216322bfcb870b0e03d4014868f171600d45c282fb001a15fc38b8ab90ba11a3e12a8bdb04b10e2e1c48bed071519fe5c58a43157202bc5c2800310821c5c2f78741048a17542e988b105f217b42e845d5844617520f3cb8b148619fc1f681e704aa2f6c12c41e794321c5c0f387408d0b2b4c55146819572232c38d8ad30cf32a9462f8aa28ce71df43c08b988cd30c9c334466b9f0a117c7c34669892a115c25b84da8cbb1d4c3b0874086eb254460c894e83cf1e043be8b8b144228945168a2b17120ecc2f0835d0cba27544f78b9916be219c058cad516f102be4838c49120902b64f78b98813f3f6c1958fdc813b23444ca88931121006601a8b85013602b45c3836d03ce19a401d801b005200ac00686070b2a03dc4298257038602bc43880b10032027c04e8375170e28f42e186568cd3009c0158029006a00ec02585910af715ec5c246578cae2e1a316cb8b0c3e2cfc3164667847208f439e41e78b22079a332c7010c3d19565c385c30ca9198e3de87bb05e9187e4c8861e8cbf2d6c5bc465d97161e043bd85e1056a0be20f3c0ad170e29241b68035170a00a42e1865503ce21d432b465b92b22afc4844659971626242b48b3f056a1fcc12182f88caf1a6c612869c8cab2e1c43286390d350b8630e87ed05c22cf45cc463184560be2317c7b70f660bd207bc0f7170918b63f689cf0f6e1ecc314c8b305e916565c288410c721a2a1b1c63f0d1502b62c88629015a00e446580371572161c01a8b850136012c01d801b005200ac01382fb001a181c1b18907177a1c6c5698aa50516189c30d868b0bde08c417a863f0b2918ae117822d0fed18a62c880f5015a00e44658037157200d45c2809b007600a401582fb0e362b4c55285d7120e0a2c0f38627970a21042be868b046218f417a40ad8aae02b2312c45f0bb1165e38082f4815b02b42c38035170a026c01c804b0076000c00d80290056009c17d800d1572175c2cb802b006a2e142eb809b006e00ec01482fb01ea2e2c2d681e68b2f0d8c5de85970aea232430d89070d161a2431f87010dfe0bd42f1828704fe188e5c58a3713ad0d8e1b18b848b5b290c5c288410d160fa42d645df83b609522d6c5ad045a1c5c31e85df0e81175e50c85d68c431c6c555437587620dd41da457b8c0e0d8e1b188410af5187e4c782f48bbf1d3c3a685df05e9173e48485cf0bdd18763fb8c3d0fdd186e429860b839e095a304c225049a0be2302c76d185e1dba2c1cb850d1217bc112824d0a6e160a2f2c95712b22e622c1c2f9113a24121b1cb8504b20e54160c85301ef1a2c6128688815b18142f28587006a2e1404d803b003600a4015800d171602b40588019013e02745dd83630c0a17942ab8b8b167e00d45c2809b0b0e012c01d8003005200ac17d81e701ee03d443785690fde1edc3d981d105ea095c4c788530c0e1a2c344822504ba182416086cb0d9a160c32c8a370ca90d8e2a881cf03ce095c07a886f052a214c30385970d161a2431f8a371716000c17d841b09ea13bc5a183630fde0ad4304822505f20bd43bd8715075d18265c588b3139d181e5168a190769079e12a81e704b118162ab8bbd0bca00a40e182548ac3214c2b04603844e0be2300c5ef0dca1bb417a82f911a2224c48345ef8e7e30bc39e45e58bca00d45c2809b0b0e006c0068b8b015a02c400c809f013a2eec1ac854f10be10442f345e98e760eba2f3c58109ee13bc5a187b10fd917962c3854f1572179438b8035170a2e2c04d82fb001a15fc2e845e58836148c2e445e3844e14dc17c82bd1209178659a8b3b1731177e46385dd9166251a2ecc43d17da10fa2e4c1c90b91175e5128a2d17120d641d945d5857a0be22e9cb8b13ae315c4e845d195a6232c5b3837b155515d65c288410ae9173e12685368b9b145c5c445cb8dce0bd44638899120d172628284f48b8f265c3db863f0bd516b639f874b0e79165e5c2809b0a9e16561d88359013a02b404f855d0161164e4ca82f48b23155c2ad858f9572163638d858b95a616264658aa28b0f18745c54585852a097a2c0c7af0ad115fe4c8863d0f7a17aa2bec8410e4a15ca2bdc575170a0e541da8639145a1a2a2bcc8c70aef225c4834575970a2864322868a8ae716ac55c873e8ae30be429b88b1129d026604c8603171115be21c84410166116c17b456b8b521dfc3a342b5939e0ad44ea4569967e1fb22b3c7910f2a14422b2c26b039e096a2b0c1c304bd157e12f8be304b114ee5a98b1d158a2dd229ccb85012a09ac071453792b6255417c45358b52256c48545338d1e) (ReplayFast.packedGroup 6 0x3420f5cab90a6e232c48441e383c607aa0fec0bd017e07f228bc681171602bc52188930ac2083c17c40d1972e03440e784f4850f2e2c057824d1486145a13fcb8b0d020a1c4698907112609fc17c820f13ad16564dd8b8883cb079411782f48a2f224c28b85608b03102c32a42ad970a232431d89090d1a1aa429b4287850e0ab4483457593b2308c4eb4561971622cc14389d6849b2e1434085e30d1102c62ba80b1006a2e1401b803b00522e2c2b0886b0c3209322b0c5750dfe012c0138019170e0424437877b0ac21c6c1d7424d967e1bfc3f687ef0b021ee4126825710a62ae42f745758162165417d80030ae9178638087ec8aeb1b644358b8b0c3215d22cac0b11716012c013801905f6000c5c3810910de290c2ba861105f214dc45883e911960dd22bdcb85044a08843444575971615d4332862c8aeb2e2c59f82b513aa273c17c88b3045618bc3f94561970e0a5408445258dce1b72145c96705150a4e7da83271f6d02c60148035170a00dc30480190072012c01d802b004e02c45c280030a4a0a4c5c28ab90e2e09143a0877d0f02170c36c88650c72165417c8b8b1162179c56a86cb144228ac34785e11732264c2f642939572170c2b0877b0cce1b44569828d05261dba2b0c60115a61b645c585c30ae902c601a8b85005202c42bd88530b0615822bdc027009600642928037006a2e1401d80031716186c147828d05261a643078ad315721b642e1857b0ae9186e01480b10da1182642088530b061582300c20f0d8203fc36845ed93d627622f3c5c30db2219431c85750b2b083c10e86a68b072f7c12b457b8ef6199c3b7457585f214dc45888cb12a514965c3828f021102c601b8035170a00ec001802b10821c5c29286d90b2a179c432863914422894515850d17122e2c35686a906ba2ae4122874105f21e0445885e113b227ac5cc800916be02c2292c04b004e00645c3828f0211145e10882f885c3104427b428b8d5e29420f3c109170d0786420861a81f30be444e89ba8033078401b8029006a00ec00c80f90072000c01582fb03ce03e40158029007200dc17d8003006a00ec0f08ab90ae9079e55c8587170a181c05781e70da221bc2bc8b89042623242928b850c0e15e45c48213119224244ab865b03ce1b44437858705162124429885104ae074417086ff0a6e08842c187f28517161c5c281e70da221bc30380af0bde0a2c28b8b8904262324484857b0c3a1b4c37f86810a6e17b417a899504fe188a292c61b0af6073c28485250e021bfc34087070bda0bd4143827f0c4514963f78525081613d22e7c86b10de0e522c1cb37167a17922bcc0af0bf617d42bc889d0a2e0be417a877b0e2a1d0a2bdc2210b9d145e05785fb0a2d040e5c38bbd020515d60f38587170a1b445de8b870b8615d414986568aeb29045c545178bea15e444e82f50dbe0be2145c6070bfe17e45c486010425079e5c2860710821c5c0f38245171219fc109c3b517f20ec20f0cab9005200d45c285750c36009c0158029006a00ec0258039006e03e42bd8587170a181c0578575042621bc00182fb0d1617bc0f08027005600a401a803b009600e401b80f90af617bc5c286070d12161c0578575042621bc00182fb001a1c3446485c712122554304861d0e021bfc17a85e3050e09fc31141e18a2e232431f81e10e362b4c55282310515145e5c286070d160ec437a836917122e2c385858304121fdc3f986ff1686145c2058507039e13d239dc71b15491ce67788f0085831c6c56988cb0cf10a2e14582f483c32e14345863f10de1a2405781e10e021bfc17a85e3050e09fc31141e18bde2e14345863f08221c2c5c485030d12232448489550c121fdc3f78b8b03c22d0c27a4213970a2ef41098b870582095a388cf4f061e3d42387cad315551b6e7eb86da8e1b2e14303868b0b0e0ed41d88bf917121c2c2c182090fe62cfc5c54575804e00ac01480350076012c01c803701f215ec5c2860700060bec2ca8b870b0e2ef42ba83b1076a2fe45c48b850c0e2104345863d10d22ae4385c5ef0b0615e417a8701045e1fda384cb87052a040a383c0af05f214dc44e89091712232437a470597f613d237cc41109dd1bd61ac83b083cf21040578579113a17ec2fa82f505f21c7c12240f983ce1b6407c8552813f027c7f046db813e3f7a1c5c38b17111b665238b8a8daf235448346d58816163207cc03503ce00a407c46558a0613da1b6c4f717ba13b207ccb8506da03e432a869910ea1b42330c6570cc21d343ae87408c0317cc30046d3829608b430e81c3041a145410046d184b22f6c12a46cf970a210431c868c8d9b0ac415989048d8321ac34c467190821b02330c6610ce21a82365c53711962422360c725048b1d04122873e8d03088c34046b98e4a2d9c55346818d020be2316cb8b0c5a1ecc2b446999492170c32b45ad8b5a2e12349c6350bd51a3e5168a190765179e5c285750b2a28b41d945ad8bae165430d80f683cf00dc01c8035170a00ec014802b00060bec5c3858701ea079c2d6857f0aa6175638d8ab90bae175430d85730e8209142e845d58e362ae4420857d0e8209142e8cad30ba115fe2a78b850bae15fc0e782548aff2ae45c288410e2e17bc3a08245170a2e2c52180af0baa07ac20880af0baa2e2c2bf88b111660be417a85fb045a))) (q (q (ReplayFast.packedGroup 6 0x22e64ec8b8a916f26d45c440ab8b0e2e0405542c780020b1a456c9b71711176e00185da91570c3c52848a785fe04d21c3c38717110e261c48b88871b0e345c44407861e101a389c3090e25224e17e808081cf039c5c240df81be2e12070c0e1170903960728b8480670bec019416d861205b226dc32709b51b7617f86dc856f001c15b488f865a2dd2446c9d51715222e4e78b8a8d4b00245bc410182022e1a350c6a1170d17ae17e85ea8d471a945c3469b8d362e1a34fc6a3170d1a7634e8b868adb1a7c5c34467801215b2230c46108ce2e5a232c71b15721d0a20ec781157e1d0a1b5c465083a353c6a88d471a8a0ccc445841d1a9e0ccc6a28d471aa21ac46998d371a4234241b5488b970a044c6988d371a4234241b5441d883a222c446841d1a120dac6918d0b080a1da41bb840306761e442008ca1175e328a446c41d1a3a3484684836a9117346c6908d0906d522260e18887851e0982442cf15006e3c5a441c31306320bca440cb85107a17fc299487f87a228441da46cf970a16ac367487d9b8e1e0c6e4487b882a0bca2a5c0090a9615b2082c105170d21e65c2811101c121de5538c4b153d1e463c88cb48a0f141c7e848758a0e3f3a20ec41d1a790dde1bb8ce08ed31da467748739712228c51389b28ecf07343b3487184062f24103486f899a12f45cb486997120f4445189ba90b3051c05d820486933b541a48ed68ecf0bf41ad876690ab38544018e1690873c544f28f16907f38544048e16906f21942db8776906b001417b482f9ca20a6c72748279c4638545f28e1690433b544ae8ed6903f056422948198a5213e240acab30e95203e4a78451116a2e2a3f0c5fd144e1d6e29b875b05f11f662a982608faf2c7458b8b988fa70edc5f883b08f9f2b4c3038a9e8f970b5c28a84388f9327844ee8b988f7b25dc4bd852e8f770b4c22d843c8f732e140738bad01c51c9e30c85688e431c8439382f485370a6c4388b868f6309bc12b479784de095c3cac1df03ba0bca1f5c3e907d62e1c2ccc6190d3510a60be82568727052c225436f872627945c4434d8e6a1cdc17a434b85f616621a3c7310e560bd21a0c8cb1562243a19ac98112fa0bd2005c3410f2a0cd41a5834f1aee0d340058d09068e344421483331a49002e214833306de34a469f800b1ab11e5619c8da0868336cc6d887950682368a3cac34f1ae611cc244846b8672367a1a7c46b0f2a107469f834f06de34aa3cacd55083a34ec6988d331aa6351c5e18d44883b0d3c6938d0906d70cdc686434f866e0d1c6894337883a1e543cb834f06d61e4419b479786ee338a3cac76919e11e4665885c519651e3e72e80071cbd1e2e74b80051d311e2675288cf1d4d1b6636c8b871e860fbc7a246d99e861b647a247799f462aec7d245079f9a141c7e5441f9fda0cb47f743719fea00247fb436f868e345c1b8876906de33d21a3c41f0ef20ddc1a347798ed233ca1bbccdd06ee2e1404b8cde8edf2e2c74488b51d151da6675858719d91b0e6a28d470d921b0c17c4767811a02023b0c5ab143202ba3afc2f906020bda3aec5a50e8d1d6e44e890e8eb3288c50e8b988ea31ffc3fe85368e972a9c6268aa08e1b294c385cab315491c1e31b859f0b311bd631a863705e91ba646586d395622a92366cb870c1a1a7411287f28d971dc434886c1835a0be235fcb870432089c34e469993622e22348c76d047a1dc2340c35506a60bda33fc86b0e021db2334c07d00ee0802333caa118662aa2332c8650d35198652a8a5705e919565c3869f0b5a18b635582f88c570fa41da462389c60114070461d8aae0ed230dc49709422e5a304c6911709071e0e380808c0f237447182f48c03127c20984388bdb10ec2f3c45b08ba0bda2f1c6d9170d17564b5897105f117465c488a3142225fc58f85908b972e244db8c45137116b65c3869f04221a6a2c9c25704c22f9c419459193662e222bfc503082213e22bcc09501bd15863c58b988a2f2ac44698aa0889708045da8204870705142ec42ad88ba051421e428788ba051421f427f85f2001427142298bea1a2a105c7970f2a2e620f5c9970b25078e46882f48033164400c404d8c76282a01dc53705f2224c48640398eea30543b9403793e227b417c403591a6297455040298a2a0e12013c80f1731006601b8039006a2e14025803b000600a40158027003201340278ab903c216b40f1871b048907964e98b8a83c72e1430382ad0e0e084c2fd8b88820f234c48340db8a6e2422068cdcd1bc5033e70a82291c2d032630687f28163276461089d2809f041c5c3404d803200dc01c8035170a012c027804d0076000c014802b004e0bec0588ab903c2032438d824481931b540648ab9170a175c2d6868110d61b640f085ef1716186413f81e5019e16b45c280ff0afe1752067c6610fee1fb42bd8b4305f21b344eb850508160da427b40c98daa2e140f085d7170e042455c85ef019e145c55c8681171617bc5c28a430af2078c5c480af0136036c17a85cb0e2a1b9437485d1081619a428182db087610e422c849b03fa2e5c06480cb0705033e55c8b850d120a1c3458b8b10de036c1268a4303d615ec10886bf0c560bd4104820b0fee1fcc27389d70e062ce45a083e3116a0a244658ab91212245c2f2832d0e36033c20d84251549033e227844b019e) (ReplayFast.packedGroup 6 0x180c3504a778ffe1fca53ac53705f2227c1a04a738b460bd2538c7ff0c221fca533cb871482299a535cb8b0a220be445888b894cf2e1c30c85c30d3529862f985ea94b70f241db4a5984aa2f3c12d4a518b522424527c1ad0e8129360a183f90b520e3c4844a4b8b3a0d2a524c5b7032606a40d5877112122b2c5688a47956a0e7a522c6ff0ffa1fd22b6c6a3184215b2521cab11146067e483819f121d28c65c485cd0a2217f407c4a1b8a220be444e88bc942f2e1c354860f0d41283e0e78a0d8a1213ba504cb8911462cc42c84a078b562b0c48344b98972124a502cb85144a16ac5c285ff10961a2a4ffc267050a096a4fec841101521ce5c48b3110e50b6645282d9171127ee17a89d9069527ce56786a493e329741bd834d069527b65648aad155127ae41d880b8e2e20ca402c537101620124f2c1d503a626b24edc5a106952766396872905e9275e0bc82f293ab2b343c0877093a70a3413049d1928e252c15986ca939f1c8c38f82f49397168c1a549c9881e103417949c7807a15e24e2c72f15a62a7a4e0cb850bf61aa429949bf913222424dec83b0e4a20ca4ddc09b170921ee3928ab31555104e209887a8af32e1413d8578937300f40b98032936f0b4416349b58846108417941b3836606d417b49b3812a0e124d8c50309f120563928814935f191c2f543d987b2289c5c449ad86360c7417949ab812a2e224d4ca5914b60bd2402c5e5100a14da4d1ca59134322cc448453b971228442c8432d942e0cb4426853a933b2e140738bb701c1266e04880e28e233e2438848a99ed23de2246cf5f1e761232417cf191e511e4677b8f068f1f3b64775478b9d6a3b1a237ceb51d95100e201846e8f13386c71747799c3638d23afc46d1c091a4e6f88e048c4737c470543f387e6378a2aecda71b7d0c3e1878db88a0f369c6dc44d7896a20bc71844b588ea1e4470e447588da1e3c703446d88da1e2c6f9446d87e61e246f243f386fe11d46e7437f861e11b46dd433985fa004c1af837e861f10ac19c8da8803b007c00e862317090a2e510830f05150d5646883f281030bf404581d901010d4e1aa896112ca0d4c3af4473932217cc17e87a90c2a1a4a1fcc84d065a288c5628b2f16e90aae52588a881730aac05c40b787f202da0cbc4d7032d0e6e2ae839a85bf157416f42418aba090219bc33708e50dde19b8d3706ee1de46a6442b866e10ac25a8d3885270a4c28348f991f2141a47ec29311f9266647c88fc932f3e047c949959f063e424becf811f2125c67b28f7492df3d947b9496d9e6612ca4b5cf131e45258e7888f2292bf3bc4781495d9da23b8a4a7ced31dc525267688ee4927b3b4c772493988fa3b021c8ce3b072124de71e83909263384c71349299c22389a492ce131c51247e6f58dfc8017002c6ed448980163762239cd3708550cde23983371a1d11ce6858d2286e33f8c1b8446b9fc63fa21a7c34f1b8510061a78dc080170d3c0058dc486d710046d5434f923e11ac244847306d60d3c6ba491f880236ba48cc4011b590dc67f38370813f3f6404f45079f92141a47ecfc70a0d21d67e2887491f73f0c43a42939f420a4a47ccf9f05251dbe7ce876e8ed33e6c3b747119f321da2259cf410965123e79f848e8db33cf438886d91e911c463888f5488fb3a1c23e44799d0a11e2238ce8308e111be73f846e872339341c8442d9c9610b2202ce490809100e7228402905f38643c8ce030f1f37bc3c5cde10f13372c23acdb708db0ce46d2442b9a960dda19cc779067211d42368d6d1a9210aa19cc3391b311de669a84b59a16347a19dcca30675107e650833a86e312d41b8841f1fe50dc61b88ffa896b12d43bc841f1fe11de61b88ff885270a4c7d987791f550a4e1498fbc8edf1dbc7d887791f511dbe1498fba8ed31da47d787791f4d1da61498fb8896712cc36c8f4c89671c447ac448f891e1b647a5448f8e223d5a246c48d0db23d1a246c7111ea511f623e848d0ede3a52246c78b1d4511f63c48eb088f311e423e876f1d2511f63c58ea088f31e24757447188e211e43b78e9088f31e2c74f44718f123ab2237c46f08e21dbc74744718f163a72237c7891d550e461c8846f105e396a237c78f1cd110b6259842d105e3962216c78f1ccd10162478405105e395a202c78f1cc9100e2468403105e3952201c78f1cc51006200847d06d635c42384401867236721bbc37708f211bc2168d6e86ef0ce46cd433b880a1da41bb8403067610043c848d194862e2a383c7210c0e0bd42df87068ac327844ee85610a21071e17e80a7038d21a6134814904091d761e488688bc70bf404480808b132ae42c443ef8eba0fbc2f1475d93e60eda09ac2ff081e04fc09a46f38efe1d7232fcab30de61d12170c50305c1171e17d87068a4b0bfc292438388ba0e0a031c05f00c62b4c3b642a585fe06040aa81348013002432f4229970a18f4114409d80020272084c2fd0b8d014614d82a480832e1c028804102111a365c2868d183a14322b1c25717a2096a250c3cb065a12842a0856289e313d45fe84f0918b13dc5f184f08207040c02742b5856a2e2a1c2c385171122460008890864f0c9c56f432b86562d3a461c00511892306196856281c7038c5c2468b8d162e12344c689170922fe3468b848c670c0431948bd93722e2245dc9d11715)) (q (ReplayFast.packedGroup 6 0x183453b46ad8d5a1abc5cc4bff971222942ff859097f730742ca42bb857e0aec45b4bf9970e0be42dc865497e72b4c2e1834713a12fc65c386a90c1a1a8202ac01900aa00ca5f7c4c509252fb655c862097d3061c5f3c2950da12f8656186f10bdd2f7e1688bca97b32b4c2e1894697a3242415d8906979f1c6c1d242ef85ea0d1c37d82ee97970bac1634bc7857e0acc0f240c7818e0e5c17b4bbd970e186432b4ba589f613e2359c6b50d662e62586c537161a0be25cac77b0dfe0eba5b4c53716d12e0629b82f9113e243a5afcb5f121d2b1e4ad8ac696fb148c27c43a58ef61bb41d28c130e8d2de60518b4c96eb12545cb4b3b87c62dca112c217044a1a72004cb3b00112cde3bd82f88433222c59e88b904320be259ac77d0ee12c265c58b3f0c32222a041c26b010529263358f8c85872254448408381062b641db83b3166e073c2b1825704b6124438d8ad30cf2292414782c295ef02545dd494b843a083c34e42c395a62e1c2e188d113a21afc4a58b8b0c1e223434e8b3516760b0c3598b0894932b4c4688b8b15ee2cfc4558a48960f3dec7c543779c2a203470b43378a1e2302064c5370ea20322199c33706660dda57bc6910b862e1c1478b3f1759293e2d785ab01bd2936071804b01bd06de6e381b71b9129264e88b3d0b760be2521cae3088122ae5bc8b8a8dc3256c54945618ac21dc2269c56111562e62041c083039e148c5dc42ef86f61b8213ac703044102c60588b8a8443113c5f7845283fb16a45278a948357170c5c58a4113a202664f1860f1119020e1e683d907922e2459b8b8101062c8c58f826b0a32073c38d8b7d07922e245ca83b1062a2ae45ec40839702088400183cd07b20f245c48a43039e2cdc5ba871b04ea095c5e38a4907622f2c5658ad109a62f7c26e81ab088e0ba41778bbd01262e4c0fe83cd07922e241ec8a431716020c2c387f303ca1fec3e48b51156a2932041c003160e0f641e48b8902ee2e4c449808301320bdc2c88145174907f62f1814701122f4417b41ab96ea1c6c26e827504b6035c5c5800303fa2dd428d83cd0e3609d412d80d707922e241ec8bc717160f3c1e18af7173a2b8c5c380070c321fcc0d58801146a2f3c5cc41fd83fa161c2b4870308a2179c0478bd083fb000c1e783c30bc62bdc5c985e715c6050404781fc97bf073c5dc4bdd90220be25bec00316fa07fc5de808f0bcd2df60a581490b521dfc23242dd971222945be82dc97b32bb45748aa0972b23441f48b95170d2bfe57f874297a301bc4384af7879a0f245c484510e062d3c54a427584ea09bc57b4bcf96a22ad45264bcb879a0f245c4871b16962a52524cb8b11a20fa45c38619111a27845244bc7967e2e2a5bac26b0ac508865c083d907922cdc0e7826b04422dd45228b3f17152dd65ba8b8a8443088437f8bc7167e2e2a5e3c2430fea14142c3880d040a178c5c5814116de2e4c5e3422184422cfc5c5422184422e2a5e3cae7170d08865c485110b2a227417c861104421fca5e1cded1be92f0637f877504a21fda5dfcaf315e22a7a5dec43f08762aec5cd4bad8dfe1fd4128877497032e044ad8a9317152e065d68b81166e2cfc5c54b81879a0f245c48ab917012eee0a481fe9773141427c4bb78b820dea5d7c95b15292eb659b81cf15a609ac2b182570e661bfc3ba82510fea2cfc5c54b9f94ba2e7a5d4ce151022385a110c22b044222b25d3c149087d090e3f982430fd900265678008974b229421d4ba395722a825d0c595044616425cfc89711212e76144829915c52e6e452819e972b2e2c5b78b3f0c322c9a5c9c31706220bca5c8c1d703b20bca0e6c1cb039a0bca5c7c94b188e25325c6c5b912952b1e2d48ac715190b0655c82c0970739e416d8e7a97032e2c2888b3311a2311c1db81e507b218443ad4b3396662e2a5bfcf3707b23ce25bdce79114a39ea5bcc611111a08ac3f94ae388b22b8a5bbc8b90432222a5bac3c907b228c25b9c27304ce2e5a5b8c5af01c11b7e36f86dc96df2cfc30c872704861fca5aac7fb16a92da617c875b113a2d7e609890c8683228c1a04129813217fc06f41239a8e3514091812905ed2d7636e82f48dc30bd437086dc8dd319843744b5590022e625a9cf0d1e3d2d3e0d6816b0eed2d3604188929697050c098816b0d952d261f48b8693730a540c3825480cb01944dc4b478326059434e4b45879a0ecc18683070f292cde0e78b36967b2e2c45888b9057e254259bc50509dd2cce58b8b278a2222322efc28f0bbd2c9629b82f91162254258bcb8b184618445354b0f87920eca586c89f12152c2e39f81950e892c265578ab7173114d65618534960f16a455c877f160b119457fcc290e8106ae5c5888b111a27840d5871b14922bfc06b828f05121fb45cb870305de21bc22b845095ff096c52c827515ef16a455c877f0e8129265c385b714921a720d5c56304ea09bc2d48ab9152a06b40d58741052a1c7412a4aeb9efa3e32573c3e907612b964cc8769013e23ec23586db06e12b8e22b8b96835705ac0d5869c95c322cc44c8a5511212b7e3ff82f895bb0a3c5c34adb862e0c443ca4ad9876e2fcc1d94acd8e2a1c6417a4a999bea3822549ca7b188e2a4a54ac5a915212a4e2dd8ad312992a4655c8a8d921231044854a7b8b762b4c4a5460397162e1c30c888d056a) (ReplayFast.packedGroup 6 0x4262fa86170211266e4cd8b849a5b2e1c052810488c31e7423048e591ce239417a4d2b95722f42694c8d1146e0eda253c4ab094e2e5a693c55109dd34962d3890c9a471914690c85f0f5e27f22bac5751715347e17d82f49a333cbc2474d178b861db268ac26d04c62e5a689c2f5068e1c043cd86ea9a232ae42d589069a1f17044e84d0d8e021baa685cb8b12ee2cfc44646fb92ee1bea683cbd105f11bae37586dc98fb16f463e4bf397b222cc5f94d058efe1dca447cb2f111d290e4608a429a0706a40b387769a030a6c52c46fb86f633f236fc6fb0dbd33fe0ed8b7c99fb2c8c6594cfb84d6080a659c79f1965105e20b841905e523165a18b3f118a102a2cdc59b069511862fb846099f30fa41de4cf79146281a5d8cb87020a2ec40274cf58cc2199a48cc91912dd05ce0b98c0899e728545c44bb3970e04145d981e680d701ac037820299e32e1404787b899df3c6c676cc8d1e561b6203ec07700fa080a675c07300f2080a59bc77f166d33a6430883299cf1eb43d582f48247008c0108d471a8a048c08a8b850d622e1a671c07319c5339630c8b8a97ef198444d8890905f3b545fb8ed6891b20bc246498d931a2e2a0f1c8d703c5338e03c820099c328545054cdf8c22204466ec7f3185a1fc20a8c45d02a20882530c79d0c2e298266dc17702f60bca072c0e5170904865718121024e179a66cc5ab10a61cfa66bc5e700eb07fc03a820499ab380442a8e091c3d319e2d58c6699272e1468e8c92836b06d40d34cd3946e2e2a668c3590a1213e2667c77b0dfe1dd24c5cacb15a21f2241fc523039213c2409cc070486180a2b4c6170f6e15a2230c98b0c2e17aa088ce151c2e20fc4098b98821f043c088846109c52dd624d8b74904f38944138e011c1133364848bd1169e0be2665c03305e533262e08719198f167c1a54cc586ee2ea417c463184861fcc31881e4837f06fc0e08b969987322c7b74cc182ae088265fc5fb05f132f626284529977194c32882f4917322e41ba4cb9812a025c29d4cb78b0e222a65ac7af19672cfc5884cb190c21fb2657c05b020526ee41e85ff0d15025e04b89ba995b1e945918b1085b322f416c8141087132ae0a081fe99532c845884ca784f607fa652c8d517d9328e55c8aaa856f043c15b406d872a01b40804ca18a9e0d8264fc8211db532761e4835d15b1326e487819f057e0be24d5c3d904d62ed40748a2513552cd606f807301c1217642e8b348973125425c462d8d5218b2054c1ff0152080a227c703089d32660878111172d04e609c8c97829a229a64ac6f115661cfa4f5c86513d51be628186f883e307cc0f8843899270ccc2158c331a6132462828b7c98bb12ec5874bff8c961c8c2df89ca97f714241c24b8386120be24dfc9a9137d28ae5108a2b17312dfe5c48b2317fd2b9616d8c61112125b65c48bfb116d107e20f8ae491f3107c47c491996fe25b2246cc5d16fe1232388c41f0e211b665bf86d8896b2e0c48c440396f6100a238cb7b08e10cee5c1833b096a38d223ccb7b08f124e65bd893888032e0c200436b97060daa1a7cb83069d1d7e5c1833b0ebd11d65c1833b08e90c3e19d8b83061d135e5c1833b09ad323e19d8b83096a38ba1f9cb8306760fca215cb83067610aa199cb8306760cca236cb83067611b4705491f8016247a4ccc41f13310a4e20f829291fb107c47e476f883e1dba3b4c41f0ed125c662e897092df31744b7448f96fe123a259cb7f1e6a12ca646cc5d1ec1322e62e8f62991318f432082f4914b28ac44742db914a0b6c5c442a18a4e13041f682a10a92119a643c63d0c820dea642c157114d2eae41e8baa99070bdc2f382d5087532060c0818505e531fe17b85e705a610ea63ccb8905ea31e444b859098fb18dc39889da98f706340c782f28cab2e1c0a185b70ca930ae37985a50efe30aa5d5c8650e5e20ca072c0e51756038a620c8b7188222b263cc983130a0bd263bc0c505ed31d63a38c2b98561d021a9ced506a63b5a639cb85079a00fc06f4c71860e0c341794c6f8c220792636c1770f6127165b389c498d72e241e4838a8d63351c3588d4498d321943bb4c6790961cfa1bfc28f04b50d1619d8b8306fe21f4068434386860d145cb4381946e282a04dc8a50702026c2c84c65812a025c2c84bb5970a03845da80e4813302645c54af78a2a2bda1a4c3491d923acc75c4c638a0a073c2254c378fde30dc3f64c61918e233417a47b58f561ed462fc26b0aa6158a62ac8cb1549019e03380328913234451b821280172e0c2448c5f1b6a06dc62a800a98bf100400541b7836e368a62ecf5b084a3d725c1cd69029635aa20fcad31f590cee19d85af083d2dee5bd8b8317112dfe79c8f3716fe31665168b8498ab0dac1a74a1b94362e22629c6490c2617aa626c06d00d6038a624c17b181931160be8c438986124a61fc64d0b7a272a61ecb8504de00f406f405780ae006401949c7970a271c0e64c3985ea0d1c32685bd069530ce6a381131a8930be1e483bc983b192432682f498370afc15988ba982b1dfc582c71b16092e6e5088b9a981b01846044c0b96ca294c58844f7967e2d0c27b48b9857e0acc45c42ed858e2f2c1768ad3128d2c2e17a87210dca2c2a604c03d006505a60b481a90d3905860b0815f0d35301e35081670d3529de60d88be8d5f)))) (q (q (ReplayFast.packedGroup 6 0x36fc19d495f9b96257a39ccdcb0e711d7e6848dbf0ebd11d66848dbf08e90c3e684830e89af34246df84d6991f34246df8c8e87e734246df83f28667342419940d19b7e0342236cdbf1a1211b248fcdbf123d002e6df800b1bd637fa04fcdcd013d1b6e6e686da9c23372c7764de99b7e37a26f3cdbf1bcd382e6e58eee9c0f21046f88b670f5e381a387c72f15622d9c52988cb0e1d381e397885f106538165128a089bbf237c6ef4e038a6e2e3a6fec2ff0a5137ce42f872f17162a6c419863d19121c041a385bb125624bc28885749be3120423b81490a0a110c2408483088a073c27a405380a600ca6f7cb8707d20ec26f2c3e907612b7e3fe8ade9bc704fc4534de18292141421c4bd994822f626efca1516da19141c04bf996da19144194a17970e18e45208a1717f1377629484ee9bb7033c7004dd99c4237b43494dd78b8616b44e84dd58b862b4c3b847798ef210126bdc1411af5373e5588a531541361e2d482f8829b16b46c34137829a04dc453482f905e3b126e6cfd310a63f526e5cee71b963b9c5c5897b1dd1372e5c4835d1dd1209e70788269b8b2e1c2f3806d07c60fb45714dc38e06214c1104b498a663044286423b8c722d241094237847608dc17b4dc1971222746d34dbf9bba07446ef4dbb8a060d642774db9879a0eca6dbc54f06b21be25e4c0ed0b8236aa358c6b109d910f62208bc9087936b61e68dac93af330c7be452b8a56165239dcab90e7505fe0bf89d6954f1c6c55347898f12100a470c64311c233226d9c28f14b136c6282820497eb10442828ba687730ee45fa83b69b5f0fa41da4dad87d20ee2587c553161d36ae3038b8e99270da41d843bb943228b41dd442b9a1210ac64949538b8629044a94da9991a3b326d3cb89144a17fc34c4ba7893e2e9a6d2c3c9076d368646988d905e9300e04b81fe8d63300c279442b88560ccc3588d329b3f2e2450885948e33235c38c4d9d8a2a127c0a48d7f082610fa627c097012a22da553caa7189e2a926cdc281102e095a69bc5531a6d0a964da82a49b331cd436e43e187c20f0c1da417982fe05e42944d9784d2073c2144d39878234e26cac5c11b1d364e17b82d50add36465c2810d1339363e32189da9b1b101470f8e3299db073c2a98256980333b47b54b7b827e10e203bc38500ee0e32589cb890bfe2c4a0abc157026910165bd840488072dec201442d96f610b249bcb7b126d0e465bd8390886f14540a48437180210e26c5c50308161102589cb8916461642356cb130d5918ee31d8a191415362602f80329b0f28f44e84d85839e09ac12b499d970a010c4ce4d8390a62e2c4c48b109b0309a44e94d7f829209a40e6808d03fd1bae52b86ea9afb051c22e843e9787388c41388551785269652b8814933f14dc3ad85a91519088e11189a5133e326a6bdc51503fd34162dd8d049af32f046118bac9a1f23846874d7790be339c17a87010fed35d65c588b113be15d24b2ced512ca3b5a533ca6710d62e1a6b9c501118135c659b837898270a6c38083ae8e8b1d1c60987449adf050c0ad8a1a9adb02645354d6b8b761dfc3b84d3f9a7e2e22296c77d0f0214b2678c00505f127ae5b587a513d533ae6758cf08d37185434d4d3f997e17325d9cb8913be34fa5aec0ed02561c54373870116b902960528bb28f532ab45658aaa8f4f1e9c3d482f48bab3b542ea8ed6981f1bb43fe877b0e252f9614d885f0ac92a4e5a58a9293832e145f28c0f13811b1e5c286c70b4e1a226b4c8010fe12dee72082811c7d0d3e5bd834f17ae36f21a7c34f1ba92f5e6e38dc917ae36d26b3c64113b52d764d48b5c9acb153c35bc359161d08d635b86bd05f103060ff80c104010826104823505e9358e45985bf05e9358630c8c0687bb2e141ee82f285cf0b9c1634d5f91ae292a6aec35f141930360bf8c0c9ab7191c32582f49ab317d42f548bb9716222c62888ba9aaf23441d84d558aae061c1304d538f2a105c4534d5184de160e2c182589a9f09a40e68256868f0d1c3b649d38386274a6a6c8610c721a826a5c639106527a65698620815b27a40564d498ef61bbc3a24d4391a20ed245ac8b51715350604a81fe9327264c5c54d3f914225b269ecc2b1665171e07885c69a77181c6644d3987962e5a69bc26b04ad2f965f28b849a0f08746834be58bf61aa43044bbd970e29045de45c78e42171a498ce15046e385a492c931124a385470b8e0d17ca380210ec8bf043a1a2a69ac26b1917073c130437f83b60dfa4b8c6470c960dea4b7c14105490b662e582d8896712cc4b84471896625ba202c40508e110062008dd496f70d3c6eb4971991625c236ccc8b1ee111f636c8f191e5911e623c8b7b08fa3b0a698c4791d7d323623c8ebc8db31b64646448f9e62123a0d2c5af0349214e5a18b8a85030a044298b849a2719846894bf7825a2fda61fc12f14ba2b924dfc12d137d2eae31c8baa97bf155c135818713a50d5e188835717bd2f8e4bb8cfc93672e2428a89b28e331c6461f4655826619525cfc8d3173d2d165f18b4495c3234c5704c7d893a2aec392874a9347263c4d147a38f4617dc4d7481f8a46207a29ccb85079214e219cc00d06712e0e46c8c7c82e7017c0b9468192c21a044b28b82988331045c44009947e0022697c7a10dca1c7c36e43ff85b60ffa2aec4b50ab9) (q (ReplayFast.packedGroup 6 0x235451d804c94df154c73f4a6d94da29ba73fc1db1b65384676e8e109cfb2e14024826f01c139ee5718e7a910f336c4434e3b8e5e38ea452c8551c3d213e5a88ab5109e229273dcdcb178939e66a381191a892f162208bc5087539d625684ff1ce939de14a82609ceb0f3c14188c0823b161c27181048237351408d811c9ab3356417a4e738b0e013a738ccdb04ad39be46f8c5a9cdb1b647be426584ca09820c9c1930d15327e64f8e109cd73b2472e4e698512399e0e682609bb337640678e1e9ccb04940904c49862e312271bce37085935ce29e83cb1ae536c60a48db09ba337446f34c5b9546316c54f4e6382ee055a730c40b1bc1397e09e8c848f3b17dc3ce4e5d9db6384261ace1f186938ce0e981d505e5314e2d78049120d1e763ce8c529b2b28946ca4c359d9238cc2028eb895532a9461a8aa89cb703446fb4e5990ca345a43ac0d10d251a8e55d8aa28c1b183435146db90ea1b6a72bcebb1d91395676d8e111df1305e58f8c168cab19540028cc49bb337dc7008cd51c123762729ce330809393e0688df71c1102160428892823b04745cb4d7384fa35ca725c417177138d62828149095e105c21c44d789ae100a575c4af1bc1107e4be8cc315d6107a537ca6f0b2938b613481cf1c59365629b8d949c63169c4844e1d84d233b26f9c511164a0be429b8c47113a230a6f5c85f1729357e3bd86ef0e8534266ad82f50b7e0d2a516c725194500ce01f8032911309ac44448738b66357a3d1ca1111aa282a3c7cb2f16562e62111c3cd15622cc4439875d0bee3684111465f85ea16b630a87a2890f2e1c2d685c314821a6a242c4fd09e9120e3c5878e89031e6c3ce82f488ef278c62043df8426310205ec255017a095a06ccc2d0ee103061ef80c1090211dc24180d90c8218f45c5848506d213541b68445087a1c0470e86610dce3662242c4830182036431e8d090e4a190424381e115ae20a44188485156619847218aab098a23746f94485890211dc2828439029615f206cc48709060f7c0e782570da203642408485171628b432f836912e6324c27783e309fa12dc68a465f890e120c368829b1a1228b45f4871b15ae0f7c6678b8b039e095c06c81e1090211dc24284c3096e197c6158deb0a3213d45a1851b1666345451b8e4a9bd72e2c6158511141a228c4b64a2d9c622e2a1efc0c115ae1c6c1ef8c8716ce328a1efc1cf090e120c368829b1a121314261848108ee121456b8257050209b46f583df0e360a6c5ca8b8b167e38d45c58b3f18562ccc4688489134228b271ac43d173a392c46f8a371c6a2cca725cb8b07820f8c4d088cb0b562ae43708b6912122ccc48a8c6e9bd72e1c2e18bbd171528b658f8c2b17e103067278deb142a28b40608485090e120c56b84c50e3618745c583df0da2234414d8b3f1aea2e547258131166539465c38a410c321a82727c0c116ce3482725c29b166e0be42dd87709c9305044534e47851e0952720c5a50d561a32651c8cb194537ae0e78487090637ac140884104ad37ae68480c10e3639046f58b8b1c8e11dc2408e491c9615ca726c7b30dbb1c0436e4e4b829610e426f4e498182342438d897718562c7c5f883589c8f1c6c243848315ae333c14d885f0da139162d58ab90489390e38d8ab31a9139062408477090a121c2418bee9adb2e2c5208d6c9bd737ac241848703c137ae68480c1090211dc24284831bd62e2c38d8977156635246158b1f17e233445a18d57166537ae2828deb177138fe4688a3b0761030624380c10906078269dc0dd1a7538be3bd86ed0e8d03060e780c0997f228c34c4c6f9716278c63740c18906120406083690a0a13ba060cd09090611dc240865f098212dc65f8a0d090a28940604d398f5a38ba32fc5051bd613d2060c71b17162acc6a48c2b0a22172c04b85ff0bf60be453a8d75176623445198a3f0a322ca459684f50a36197c0608d388cbf19cc32f4d399a720ed271eccc905e932fe0e78cbe9c772db442f8832997f32fc243848303c132fe2408477090632fc28284f5088a110265fcd090e362acc6a48ddf142a12042418b8b12e6144451b8a0d1aea32fc2e54ddf8efe16943a045339b6a377a0c9c1930a650f061f183c1076938d65a58a7a9c632e1c43585c317791cae5168a1507651bae39587010dd538be30b8d589c5b0a543ec4ddf861e377a714c5110bf6172a6f7c6390c8a37ba70ec6410f56135470e4e278b820d2a712c973166538763d587ad0c0e339c330889a934328b450a83b4850b0a14130489b91362682702c5ff1c09386e55888cb155538660e98e189bbf21f40684c2192e6377a60bc8a30b212fc65d98d3e8d47056c0a9862d0d46305c5f846559c2a08dc70b45b58c5a19542db8c210d45166e2da834d0b360bd22d6c6070b59386609e88a682cf059c0d48770941b0d645064d95951a169c3ad45ad8b8629042d68bf28a3b14745d240538032014a684cd090906365a398c8d50e623652709c1670d11381e32185a10d1537fe3ff87fd143537c62e0876c9aaf28dc6ab49db8b7e276a6f5c445088123ee47d86da9b9b13ec28e84f49b9713ec27f8b969b7f0bd445983749a1311dc2408df10292342470383df190e2d9c6df8b11167e2e2a6dfc8291c0d342628c8b1f08710d166df8d090689107e6e6841e8f1f372c3c7433b9a12) (ReplayFast.packedGroup 6 0xbd279bc5a918e93cd65c58243164d25a65aa8969071d3cce5618eee9e63179c17484549e5f2e1451285ab0d113cb60a3845d087528b61bd8a2c9d4323247504ca78292329a157c5ab0e8108c651285ab0462225c15742318c7a21044e78c8904621cfa157c2af120d3cae4598ce6810b0bcc719808496872d0c5c54ed58a523b52794ca3b1e45128628984a09a9721843d78d4a9e4b1ce44b14d5d9c663572151c2a308cd3c8e60386029e430ba422641b382ea06cc0d84f1f981a0bca78ecb370e813c6611c87429e2f2c8c518420b93c2082a78ace331d2933de5128cf6984f339c6584c019e363004583469f8d3e309c34e40c381860bca789ca250b5602ba6a5c8411a9532f60ac8cbc9e23061c2ab84928417277428885a90415387e46883e9102511863288460960f3ddc3358b0686570cac5cc48bd9462144445e442f885e115232fc4d50cbd062e0c58e1e9e1f052c21f47938f261f2261dc41b0909082e10587408fe31fbc61d87f08bc707542f14ae7862a2b9a786c3e707693c2e5a381690e852596430859883a715444b241838306074c0aa8e489daf22d444540a5970e042c052414f829e11741104ed587d20ec270fc18305e525960c382951a6925865c3810b1a592526762895d12923b5476b89651d9a25846468cc519e3387c2164237901a33c411b4f07884a2a7a720cc8d1c812aa655888cb15513c0e4168831153d26ee5c28641137534265c388611a113c0602483cd01c13bfe30c87f29dfb2d9c37d4edf96022bec54f4da798a2369a4afcedf12bd100e3c4885508053bee201875f10aa1e2277bc1110f113bc64518de09ddf228c4834eed83be2962241cec51042120a775c3cd07653ba61e18ae29dcf28942d080ae9dcb0a6c52c4ee38a0a073c2774edd9196365276dc8b317b13b6630c888c9d8f3b1c69f4ed3948235d2768c72f16ce271441e8c871d251b4e6d086d29c1712ec705478d8a221e343e44bf990be1cbc5fc4ecb94722d0443686a497970c445e54ec7913a25b2629cc530251110e24f81490a2a110a589ca25162529ee46a8b6d154506b653d85bb03593b0e3cf8dba966b18e459a4ec1911a311c0f24bf9907a2fe275fcb6d0c9e3a2a75ec7951ce9253629b894c9d6f0bfc4d6469b90be1e6466a467f970e170c520869b14ce19fc6ad490d82ca243275ac1c919a1046e08d8d469d632cc423b49d990aa1de234dc8650e5227646ad869a9acf17046b344778bfa11da64dc8ab1d592e865d08c9b0b2917c64f185f1188128f64688eac880b04cc202448f9e36123a1bbc3770d8505365c38865147a0532757cd311d9925362dd894c99ab1bfc3fe8cd49d5b14dc59285bb171d308e61187f69d571bfc3fa4e858bf63a120d6c1ad0ee53aa63ca826f04c10dc63cc8adf0fb5027e04f83709d4f17d42c84cd58fee308c522478799aa394a3c2c7850f0e2e62684cb870c3229040b08d0893772e1451285a113753a966238c6e9d4717f430886328b93283460285c887f7301427740b986aa02e41fd489b94aa226a73ac26f02e239da72fc3330a0d39067668e399dbe366a716c3591c170f141d9493586ca0d9c73846fd8a5214ba2e4c3590b910d1e46e8607126a0d1a101c509012a080a11acb87046a2b7c2dc869c890b146c24246e394ae1eac37186fd1b312ef65c385c310d62ef2703c1711c59379e7598de69bb337b46fa86231bb1381645983fc9bd33c3c78f4de788de208472e4dd38816141441f44039bda11d43c48ddb080527ce5a089f29b3f28446cf88bd983e22f227ec51b09fa13c26c7c153026234fa69cc63d1a7135fe0bb8d8e8abf336c2af43478e020d1a605cb3f18152f2e1b28bca9aa70be428886328b37190406e859a9a6f005c0098d528c1b18345c342a583ba004c15249db802a00346bf4637919a18dc4ed4b5d839e34da4b7c12f0f662d7249bc40f039625ba23cc93708f10e461c88478927324dc49c446b872224e204fc09f08d5257e705895e9b37382c77e4401880237a21a7c34f1bd110b671c842c9873374c6f348e591ca30e2177c7a705dd363e0e28e5e982f305c5c44d739c822e1244dc975113535be7038b849a7703b469d423b8c8a08ea5e4c0dd179135360ae8d6e93d7193c4f54c3f9a9a2e1a2e3c0dd0b8d2fde0788bf697ff04b461f4ae5825a04bc57249bf81e226fa5efc40902ea127c5f7498183862f7a18fc8cf063d1e764c0879c973f14f473a44b1896235ca375c79b0dd52d267028b8891af07446cd471596922e1236fc8d71b1d103638a86de834b052c0d24357881a0d5a4c1c8cd17fd0ff64c18b9e8413052c1fe416382c608226d2c3591b49221e0ed88869d4328441c04e9f970e32640824caf970e04346574e9d83aa02240ff4e9b8b66292a74cc35907922b6274bc05b02320e52658c61919613a5628284ee85cb0b9416341c7811a071a6c0c861180d02160508084991f05c46c04403991e100a13bc27700e936b618183cd1b5a2ff46d74e9390be1e6441945b59c3e1de2202cb87028616d2129c25317310cee19d84049d23076c14787d8937726ec5c24c4b921a312c4824e8f8a0a105c2774e8d8c7e190c17a4e8b94761e8a744c60f0c652eee2828bba9d0f154c0ee8adb0a520ec2742c9e311793a0e06886229d030c0c3154e7f851e076c52c404d96ca))) (q (q (ReplayFast.packedGroup 6 0x3e0c4d640fd87060b5205cc0b91f022e242ab8bdf02fa0c6c18e835d191e155c5ef831d0636008400d8b8b1f022e240be8c4d1052208c12482950df22e1c39386390a061c0c475841280f72e245c2826f079202444cd807b18d502e65c58f811712155c5ef88cf02fa3134414882318ae193c31c8619170a0c5418d831d06ba09bc1e48a5b05c2271c4038ef101fa092414b8295082602e207ec619048603243f98ef1081213140d987510b8a03f4458880f0242267262bcb87052a155c5ef817d06360c7464744438202161c0d942e190a6315c17041b3898a3bc40d9801f004a110a7c0cb8b1f0205f42ab8bdf106224dc6458505052a2e1c32586470df60c6c18e85291ef53e0e0aa84129f03155c5ef817d04d224dc0a48c8b0a0a0a545c38639170a3a744d64173863a05ca788c30b1e213df61858db89ef71e541fd4f6d883633423a8c75106e92c3e1ac82fb0c9619045c38b85161e0c6c75e4f6985fa191c31e8b87170a39d40ee8d649ccf193c3228b8703a62e12647c2691ccd31362ab8c8e819b0f8c1df83b881730d9c0ef8b8507920ce40458a5b189a038c05580cd0171104e17984131bc5271e5c289c704f52e364ad8b8c9eb722dc4b6809701bd3d4e5c2826b01c53d165c5862f167e204a7a0c5230816054278fccdb0f61058630c81609e3b153c18a8e689d4b1c8c4e5489b971618444f18b3f12ee3a9468544f391ba226a1fdc3fb09e53c0620582d585ee179c16a4ef18e0605643f64911913a244276cc9cf0e7d322e1348c8a9d8f0b6c7784eb596ce0dec34649c993923922734c3591e810a7614e8069036138ee24f838298232e142718f1f05ed2bde608890e84f709ec57b405580aa0bca0bac17517dd37266be8beb1e59371e3d78e3a8d2b18e42fd8a250d5216ac420869490d314140e7886893f70bd42de89fa95bb17142e18add02012f562a7857e880310046e3834f06d6368c5ea8dc883231c740c8452b8a562e22111c223171123ae7ad8b8491d323a444e88eb1e3927a646589e893b327640684a2d96ce28b2732cb89144a3b1a45ec8bd171132461318e688393072464848a5883639921f9c3f311492ff60c58ed8929b0fcc7a9493582662532499cbfd12690d1e49983469d1725cc7454c0b9312302a2cdc0f10b353ac63d28f6c9d4304bc7b44807946e3ad2178c2f1100d37660ea8dd8954f2b4c5534e85862a3d126c7c9731d41359e7808b8492cb25945c341838846060a396c72d1acd34de7428b888be317c45c4447788ee2e22589cb131711308e7588b8897f31e645fc4c0d82b6363a4b4c00f1a6d1c1638284ec85070a0c4b44bcb98461fd234fc69f170d019618b8064846f204411b4b1d86323032427cb1d109d10862108bca9a7325e469c45ad92f216b2152c00f05490fbe1e883ee9ef3153c1858e2c9a13342417a470b8e361c2a7bac5af01bd367e6cf8b8896870c4418b8b9106222e4c66d815696332ae438d8678855b0ab445444a184da128245fc841117d2bd60e88b4315ea13b2356cb190d593dce5948b2d17313dc60a5813d0bdd3dbe140884104b5328e5698ca28517279c51a828a9edb2d9c5d546018a2a0b443004bcd88aa2f342284d65935a3592433c867001119c655c85ab0ce10d361a682f51b42356c4e54f698e422ae47b04f65878e0efc5714eb591a20ee216ac2d51789110e20482f70bce0b542214e658a9e148c75a4665970e16f43258664846b2e2416b89b282431ff411a411f8242399408f85e6933b26744cd85e69ec72e145c483c90a7209ac04a8515149a31ac6be807b1b250ace5c2853904d60734079826085630ac4159890a9ec31b946334f5f9572263c4c8872111962b4c57d8b01155537962ab8de49ebb102457185d88a8315044604f5b97120f240458f5b01ca0e2403d8c769e7310242ab83151e71379618a8de49c072b4c7014f5b97120f24045838494eb14dc4658e3114e93046608890a9eb30b4421d4ebf92e63afa615c61111752e8e4208717185522fe38b8d488d1b1c945d1450d8d1a143445f809707a20e127abcab10ccd079e0f383951716161c4688b3f1312222a6a0c26b0a12073c6a04f55839e14240544cc18a463302717c84b1c5d3cc65a18b3f09d90dde77d83770f1122a679882f68adf0bdc169856e8e2322a43884f53914a394a4f4c37b157227a27a8cb8b146e15d27a7ccb703cd3d3651b85dc99531e946544f1f81220392195cb550655220e4418f1e969b02845a64f4b8116039242bc85710ce1f22295c7c90a5518060a486008daf2ac436b496987ae0cda4b3c8c9133d0e3e4b48967071d1e6e3cd86dc9c1f37d47078bc28abf09bc2af4f49919e23541094f4791a228ec1db4f45919e373a452c42b096a36f46e88df708da22940684f438e2e0e927a0c3c919f13cfe282840b09dd3cf64308b6e9a4b256c69249d988ea2762653c089194d3b6617989ad1b11376e5c38d3318660c3a5d3c4090bce2e9a403c8071009120e759848298b32e142fd8f2e86a30d4426d43d187a231626ecc00d06be023444944ad971628ec76c404d943226240264337895a0cda3bcc28f172229620f6c1f503da095a195c7d7065508ee18a823a8677154450740d1885612d46de8dd10a0e03446ec8ded08ea0cec6ed87789e7712946224f39893e31125fbcda117ee) (ReplayFast.packedGroup 6 0x36ba2c2c1710b09386e529874a9c1b155c5f4458382fa160a6f1cdb510fa34326dfce0f1c6d2f0e5e18e0d1b4b22247004107956222640834d9984d239c24a7c3d115b109961448264898312dc2608b96908b104476346938f563662299c5330d2520e641c8845173124f6381885f0ed90ba6174845b17992016282840b09e91a9e49e894f105e3b32283c42b0a0d177630c8a410d4d0bc62d686070bb9009e4ac895705e2009c4024d9d971622c446589469b0f232c7564d7b91962c926b2c3e91d0d087e429821e970314dc7188b809a570d642c04d1796da315a670c97319c134366de8dd09a0f109420d8aa099d3154476a480b90be202a012cb890b2a289c7ad401f8046009400f85031e0133962058cfe879f0f3c77445dd9482177432f4cb18b5634aa618c8d5157230c24dfca371166222a472c305137d05860788b8710d6239451d816099532b4c7374c9d8efe176a64bc86b0c3230da647ce0d1c453216224843e855f2ae41574c679cf2195262fc6111119315e46a8f56981f1bfc6074c4d9d8a20847354c3f946e2cca382c1db0e0916665c3886b0b3130c65c28a190b5639145288d06984b2b4c68b4c118bea078a10fc703043e32c24a8c16b12a12f865c388610c323ca25d6c61914760ad25bdc2f915be18443fc466f8cee19bc2e54b1d90c218641214b0f8a321e4a382c5230e091aa62fd86a895ff2acc2cf8ed895eb1bc43a4456d8ada2e1a0a6c5c3029915de512857695c32b0c3788c66947b294417c49c7812a35ea4dfc49d188504ee09d8c968c6f1cdc31b49b18f5e32c238fc71f1ec1030624e80c109250b9616582e48d531aa44f18e888f27214c59f84f48acf25dc4bd8e94836b159c3c94047808e06d2473cb8711a2339461f434b91ce0d2a234c1411909043e087846308d232624d4c2f518c21cb24cec8d51b9d1b7656686dc8e7b30c439e49658282005c719850500e923ae5c38a4112c91fd62a88d96842f1fd410b87ec91831fdc57a87ee9107052c0a485ee90f7102c571843e8faf0d644d8479b970a281442585ff184a3cba3a8c5a31e651be62d58be08d9b361c141457992ee32745c4444395be144475182f887bb073c62f43d38f5e33a21b9c79509f10d7e1818f0c84e709cc46043138cc221ea170c70110be2b7c5e542d582f63542159cb8b116222ea14bcec117150a0e38d8b3715fd096614d885f04b108ee5c58511116225cc7a8420583ba378a003c551000e076c2918f6c8013187c65a40078aa205f4003855102fa0bec32586530c822e1c5c286b71b4a0c6c1594007800e191c328863d170e2e1435b8da506360c741594007852e106c5c582e100f620a4411882d000e08ec1ac80090e021b746868bcb029609a40e78509040a08dc2dd8ad30ed90026004833a8477001c14b841b171620a44168b8504760bd4459889918c222444d18369067508ee36e8d0d02963502036c853167e1c12003c41b0aa20b840be8e3b093e140c07e80230506106c28182e1093e03f418082970aa22e2c03d8829104620b431c823b170e0d6456988cb1af23ab429b88d10912311c6948b8f06360c7449a83c7077e171416a879500da0a641448b9d1eba36740a5813f0f3626b430f800685072e14137828306be3a64621864f06260c645c38795182209841e9829905122e747ae8d8b027e0dcc5a6888286bf106c28182e1093e03f41808551171601ec4148823105a2b4c4658d791d5a0f744688da4852f073c14b8b850c8218f41ac855106f61be214bc551052e076c29183590afd0a5e20d8551171620a441185790aa20b8414b8e9904762c7432886530cc2106c2a8817d1c76127c2818c4301fa0dec18980231ef630441af837316f50a5e137841b0aa22e2c03d8829104620b42218ad3052d110e5698d7907ba1adc18e84428af32e1c327864b0c8e186474c86b707920c6c1ac831d119e1e547988d290b8632c412186cd0e0214dc6df43dd8836140c170849f01fa0c045698b8b146e237c75642978aa20f74411807b10522e2c416826f083615444678579001a0bec0078d650ca228dc4d481cf052d15e6411807b10522e2c4168d7904de106c22186510ca619821eec6b70ca2194c33042979af23ab4098870510a60a5c1ee4443919e15446d2831b06b223443ca8ead1e6229c41eeccdf04050e0e04a8f5485c30b845c28043079215e2170c17d0c722e1c170837d863a014a170c2e10c0218f4320883113d20b562ab835905a90b86569863d0c8220b441881b2801318f43208c611912187c00442d58f2a1be214bcbad017329c45924009916626fa003c557047601ec569841b06b63cc44148823105a20c428186f913622df44ed80090e1e321c2908bad14e2213c58887a9164a28cc69487d716aa0f1c1df800709ce2b8c2c380b9178906ce3308e1a81730df4449407b9052208c0be8c4d0aae2f7c4678f8117122e2c281831506360c7403d801b06b21e5446281b30026276c53882970c722e1c14a805908862b4c34d8a3c80f710247c08b89093e01ec2ab8bdf063a0c6c4188f8117122e2c05c850315c20d644628f7b1cce294c5878f6919520bd44ed8eb680f7140c07e855717be0c7418d8f81171205f41ac879500f618e45c380a103650a5e5c2826f0792010c1ee424987923042050c0870142224a0d9c31d0636)) (q (ReplayFast.packedGroup 6 0x52c21d8449192225a47b28029135900ee01d854f00020c7420d85030f2a2e14459898f018e2ffc46388990872052c5c284370b5601ca01dc5ab0cb6079c0f0884910a231ec0508d7d0e2202346c985870e7a000c0f28a3f015a00ea0f3cb850b562e2c59f88c71166263c55c820e822f38145c440cb8c223372063c1e10e3a061c03bcf6f05362e52039cab90bdd00c65c28b8b177a2cfc46388b3131e153c00085d700ee1224584857511160dd45bb85870a6e00c455d849f03b223d4039829b052a1c6c5ca4073839e1d9c7b78c7b048a1c943684031970a2cfc5de854f0bae01dc7028309118e22cc24483750a060d6444c898f08362b4c4a385c514ba224457288f311ea10e4220814b006201cc14c82891eca0e341de80cb173a290c14082710bdd01ce04b844102021b6c1f683e300e6364c08b81191eca079c5214031870a0e1c1df83c7018e2e7401886db07da045c57141e785021a2203bce051711012e02582d71712182c5c588b317fd012e0e7830b1dd62e241ac854f078a106c24e8e21077a234465088db025e03c40f5871b15a6140c1c680770fae214c5c588b31e9a3d441ba8b0904322ddc2e2836f0d020c2466782f706620a6c02581e686e7140c20d800118f6063c77883730672214c5c585870c113bc60ef8c7a9dd738145c54e21830e2fba06dc21d01b5378650c838088df3aec2374d619c422e2a602c49f1bc111462818372889b1134602845097a72e1c51d864f134721846b0425f84be2f4c12d48999132268a60bca25182d3b861858eea9d9f21f472f8874905f38e4646882f1d913a9e5c383e9195d26165c489851d4d3a86140883b04ad078e0f18e538aee0bd26e8c18f00ad1fc643e8e5a8ec71fcc3b187f098730dec4e2443d881210f219acb89066a172a5ebc8cf0d1910ae2158dd118722f5c2834d31971618646984e31852a09520fbc1f703f6037a4e9cc8104d6274a143c2870add388651b82189bf73a0c6c689fb1bf3033c65f49b3879226ca63bc389149a31da0dbcdd1036e0cca6fbc96716d22a1468248b797122cc445b4da780d21db23c6c9e10f0a1e3224bc4971a29366e412882b0fd90afe15e82bf121534c65c58a4111751be642586f89a47141c43a442f946e10ba65fce0110e92fae21f8beb087529e653c8a81015d05365c3864f02990cce1998dd118722f5c72f4b499c26378a48fcb8911462cc46d38b488723247c1c84c8d9dc2366a353cd310d4d2f866988ece975b32343534aff991a3b3a216ce21085927ee7108e52880310046fc49d9880237ea005c40100150d3e1a78df893930d3c6fd4623869e002a1a2c3450c4515761a28df6885710ac2ae44b5885612d2199c3330ab9088e1e482228e93054c3a448358f4e20d24dfc0dd15fd261e5f08b8a82af336c0ab44c38aa6130a3d0c01313910b863d082e0927b356c4fd43f387e6276249acb6b1a45076624e81d891cf32fc5c44415862a38c21eac30307a905560aa893c827710540c6813a8c13261c4df4469975a2e2a0e2c1c508d110661f488e6840b1064102423b82ba08ea2bcc9890af1072620581c88b3704c449a416f81da166a09ac16f02690b9e30882e6859f18245c2401180220b3a309c6130f5a26ba4b2c00f12c9240e0958ea08e5b2334396414d829a2e1a480c90312021cfa75ecb8b13be22bc2ba48ff8b52240c47f88bc88db2e1c6998c3308d90e0646483809d473a8c2a98e751d7a0d945a24ee989b228c23a4cb370dda1d221e9cb6712e20f4a76cc99114c10e4649283909dab232c4e2458384de160a6dfc5a30bdd0e466df83909d9b1c6c760cab916ca23545504eb7861618722e3c8e30b8d3a8e01f8185061a3622709c3330969384633088149bb32d9c52988148b8f16fc2e34c8f883605d25d5ce0110aa323a354c7ff0d5120d61bd8e1087d71e64432863907d615545d543eb876a0fac5c5460b92ee2e2a2f0c85f0bc111d6134860a826b055409a440388ea100a313c62717150d6e5c2821d0ce232c417c41c786b6071a1eccb8507b2038a107c90912b614dc12681e50422083c3444711802637620b2c1651c2518ce1e6830b0769086631982188db70e544688f4e8d87154c74c453d802a00347198ca68a4f14f41e383b68827048c73c88350d8502ee05d844a83b32aec2d580ae82ff05fc20940a38e221b6a043c08701460d6c0ec889288cf149c2334e89970e0a3c0524d81970e356c6c04cbf966232fa2a4c3150a923c32738c74102962aec21c4e5d8b5e012439f4cf3839e13c24a8cf4b170918ce4a88946885f232475642e78bfa1ffc4f186328597102418d82cb05cd0b1e21782c6843b2e142d5821c931b237c4c6835919e6282a708c2f50dca1b72692c5090a9e106c27c478b9cba3844417878a87ab0f3467c423597120f5411a4cb7971225dc5bf4a7790d61c0439342cf802a0b3c71a4743944a349239eccb7112515065618b0c80532e2404680288a271cf43a1427d8a2609f41e3854089270c2c2a7849282af2e440ab82f28c1329dc3044d059ad630b46824e6f81e2037456185a31db1152e140883b04b5130e1f4835907790fc614784c307e2149c2a54e6b95660de2277c36912ee13ba733ca25196138ee4838845893e2112718c8cf1ead0b4e16982f68ef30b543bc4e23967e3bfa6d7c3cd0606) (ReplayFast.packedGroup 6 0xa4c33587228f1b3b14410895c8e9322cc584447d9e3611f236cc6d91efd1c8e66189948dbb330c7bf400b801624a2311c62312491a7600589248c8b3f044cc45f79f8223f22f5cfc111f516fe2c785548b27025c2f5455d91ce2e22211c4231709156e32288908a8f27743c645438026317228bc15d0e91134607889be894717dc5c4447b8f3e243a151c5470545114e38d8ca2881f11ec5c443d7982e2e220b0c0dd01da0582095c12b025e1b721e9c40911c90d2600787a0868b150c1eb43198c821c8a159c3191ba10aa60ee834484fb128c13e41c5881e0712102c177040908ee0a1823a82df238c0b741fd8692279a0eec42b0ab904d661184528243131465040c9957207f205ccab910762d6428b40658aa602e41b2836713a6019205cc1c900cb154c26880b900ca077426880b900ca032427081350a5103262ad8b8b0f32214c58e80b91d32164c4a781210191077615481dd0a510aa674c855b0b262e2c4a782a908160db2154c7991e7a04862d68b671dfa2f8c228864b0b62167446c89f08193073c79f40b99716156c2c982a90242232c5c5855b1482134430c88610f32164c42984e7163a22ec15980b910022b7c5678ac91276352406442a99442232c520861910c21e642d68efd05521cdc32585bf149503264658a410c320324523869c824313445c5855b0b26048475184d082430f4c2a983cd1442290430c88610f32214c2738b1d0566285c0908e7c89a3156c2c98983171629043cc88610c3220ec55c83d30aa616b42688a209617073c40246c391961b0c17c4a21839e20122eec8610c7217721e9c72510762d9c1e98be289a3214c27388bb05662c2c56f4017861a005a0a7c4d1029d156e5c381d30ab6163a361c5371529156e2ad8b870d860d9c1b28295190234d2361c55b16ce1a320bac49f135a05d2346c1cf1e7d164e2c986c3171101c65c38b89021602445d8807118d5164e2a9859281732e3405c459388162e245108de11b4e20ec39286b70d1a0c7418d849104de01ec2c9468d9bc2369c465868d0e4a20ec6f583d31b0a2e1a6f5cb890a060d640e783fa9bc3154c5c4898d08162e2451083c906b20edc2818b8b09ee23446dec83b11963d0c42f86e115a629c46bd4da796ce156c6d34b0b91662c2a6d3cb8908160d6450743c583f60f126c2c1cf1ce91a7e5c386190d3d1d461e883cd0ea11d0e75987429afb2e345924c2390a63b5c5e648e793c617f461188e712f6253a357c8cf11920eca064cb870c32290435780c90ae22d1c5464d698b0e3a7a4e3c799138d35260e78e749a8f2ce46b44d458c2e222a2eec5b90d5617720eec1dd0269334e5698b8e998f12a41a8450f99e231321ebc49b0a1e0f5c1394c31970a19143928c308e471c8c6634ca1893a3c42626ceb31d8a208472049679422259a3a1ceb91899118e2318b968a2f288c44742499a3a3bea011c8530d61008652a85168037008c010801b04922e12364cd470d923512211ca250e86064a09bc423026d302e3978ad318b51a1639786848adf34cc26b41eb8a0a302c2b74017802e07aa4f3cec51d5e279a4c6c5531319327e3978e9299233aec7648c9e991b14146e44c0b8a0a35f25fdce17101a38525ebcb890a2217da081cb8702060a8408749e7904238e2154c60b167e3cd205bc0b7055124364f38b5482d705ac486492396ce386a05ccb1d0171107e68c8fc1083d244e489892318b5268e4d18b868ec71e6430887ff0ec51b6e64c86da8bef17dc4bc8c4096ef2db465d8d8e95ff136430884e695ef144414b4ae5898a127424947438e862a7e44b8c88948714a40e4498d8816263251eca19129d1e2e3c58ef8836f36f40db4a2183a21e946dd49c796aa2f2a4d9cabf0e81164e3ca8592931b0d642818cfe802f005c00a8c711c1525a616d82d715ed255e51089571211251e322894688a32e244bb8450928f2dac46d414f829e22a2487cb2118150a8e29083ed05450d26757834891eb3ae441748f39cb63a0a478c31517ad20be5f0882e918f2b245578aa29133231c44c48db93123782448ccd313192146212873309162a7a3f8c5e708791ee66da8b49061e1fc239ec77f106d0d2671c83491919033e0678d8c8e6b16a460a468392e628c2340c5210a362e5a304cac31a922cdc79b82f888f702545fd44519e2e2e221e2c7b901ce0f642d78eee871b1cd45504387975637b470743859cce28f21b9c51907f50dbe75c8afe86632ae46ef42198b8a369a0f5ce330b91079e59b82f90b52144a0ecc0970d060f6208bc5531c61031e1f78374815b0b6c48740738d12084466e403b93662e22018c7171bd500a65c580290a0638145c44029971601cc0148b8b131e22cc59f800106b20f24403888b16ee161c018831d0f2a0ce44d68c7b015a153c46388b308360d6467f83c9100e1e7c01d8d34815b09ac4e340319716263c459802906b2153c0188b87185e1adc1b980ad1716263c2a78d850c8a2dac6f040ad8a7203cc69a40739c0a2e22025c83b1e8500ee14d837519aa14da018cb8b14822c22014cb8b022e2e2c46388b3131e153c1ac802907de0dd44788a5d112100a62a78359000200c418e841b0a061e545c28b8b177a2cfc02588c7113222cc4c7803b06b2000418e841b08a214842818b851576127c23d81d903c20b6c44b85ab0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c6af8b5116b62b4c4ab8d050a820a845778af905510a865c58b3f05410aa638d8ad30b562e2c44c86110c5e0a5c5e489ef0ce617944248c7485433d7c308829704563372105cad314a62fb2013c0270aa6082a14ec85317162e142d58ad30e362ae41988e451b0e093462f42938b820c62013c02715fa2c0c229428784d210a212fc77b1e321dca013c553004e082e0e78b890a2a0d641fd41c788220d6419d412b8e362b4c42f8d210c7a321c3e786b902561c042f44027804e16fc2ab802681470d640e440278582009c4528b88804f009c24e8b89170a028c49a88410e2e00c442f83610616264c5c58ad3091216ac59f8d0511560be459e84090f9623bc44140a3804e2e2c5c28bbd1712127416b8409087a1f2c0a080a3015f26244708a1916ca27a431f83808147128418584c70782063c5ce86d0804f082c013841117120d6419d4027970a009c42f808d8e5a2b4c5b38a2d0c7a27f2013c20b0aae009c1058b8517122e2c0e18409177a0a3c3688f6f0b56145455c847f110610e416881c718f5009e0138b67004e2e143968d210c7a27a2013c20b17122e140578b8b1dea37b468d81fd1bea38ac43e8db51b46141c6fd87431df2380443a820b011a12d41a78e0f1c6e31344108ec51d66188c49c895d0e722e1459f85ab0ab22e2428a88cb16b62d445458a9d0812028c0c7849108fe063425d868f19622424483802705b6337421c8611029635c2051c66b119616ac4ab8b651e4e1b845a88b5b1c563d9c77a86d105362e54442896b1bd2246468c87231e0a3c246778f6b0db229247bb8f671e1233bc7b58b070ede0a4c04f80a303c2123415787910f023bdc24142099bda1e2463384028403009c5e5408d8416155c5c28b89041602bc4658ad317da297c52e842515721c6c2d5825f0502098c5ed8cd9048a1d0444182090dee0aac14e8b8b177a02340c7849108fe063425d8213076617641f68f64811b2cfc4658ad317122fb428a825505360a1c150874d011a380c66f820085430a6c4658ad317da2e2459f82870e061d341a48e03135a2c0424488aa84bf232c5698bed14be29745c48515170a0a840c7849108fe063412f88cb15a62fb42128ab90e360b4421c8b8b029612241bc84bb05da17043a687530ad227a212fcc7b039a0bf412f837b0e0e1cc45c3821301ea1d9a150c257039d0a7655c88cb14321d8465883fe850f2b4c2b48bb70c0902be1348601093e05f44658ad3086e0b6c2d5871b157225a43b080af0aae09646a78ccf063a14dc109868f11a22e2c4c98b3f1155082e160820a84e7154c346420b97120d642a9868c83fb12d46f141ef88e62e0c1bd41e9948235f20efc3e70a9a119a0dec84b055d06ee3218ce083732e1c6998c33055106d61808c8283632e2c59f8d44830f307474541739f2a082a0acc4ff04e502965ab80a4829f0e7c17c41359f2a1da2073c76f01cd043e17582c68207232c5d740e78bee1b72064cb8b12e62e643e48b39095901967bb8f0503fa2d4c68c84b31df23c2403240b9837a136a052ca13109a223a04ec82112bd01966778e6d0cd60192034cab9050501964be820a802b00541ee40359ece0e2a00ac065006a00543278b8b16da363a01acb8700d200d40b9849f00ca00545c5840b16da11846c7854f191e194c18d83ad0df63c52034cb8700ca00d400a88df171628dc392883b12e6102c5b684610a9e363c32986fb00d200d4205818715c901a606480b9157201c40da809d1716005405c8ab90e4a20ec0328b6d006a28dc03881b50a9e25cc610840b00d234ac6cf889716ee1b9439f81e906da07bc1d18a4e813b36dc6cf889716ee0bfc372873f1d2a16bc1b3836517f901c643189f280d301945c58035002a28dc41d897310a613845998309048a060c0f481d503de16bc0738bfd0596138a020c4af050d00d6032872516da2b4c2c44015872e01944f58b87002a00d4265806517160e5c2048989171201c41468159030e0d141f8829d00d232bc0dd804111a20f942c38ae3026901a605282e9170e01a40a785e705ee214c28f8bcd037222d436d4071806a2ae4032839717162cfc3b1883b0d36371c329865100f620d41bd86cd115e027202cc6e50e8900560328015051a016403883a912c101c61cb8065171600d44c48a37081200541468b89068a01645c38557075a0ea4710849500e2040c2f34071970e0a840ac84c5197a04d428f8d6880b3005401a8b89072e01941468b8b128e0f24204815917120d145c382a103be117422b845b08b2043c0388557098a061c5c380590e1206c41d581bb0ed501c617b80711676266a0efc4c5103d040e02c8102802b202c01a83970f42153c0328b8b167e28dc5c387a5081200a465d82ff03be00540ba8dbc83bf01941cb802919761b9417f8b8910762e2c51b88c915720d6432889cf0f4a102457289f9167e01ec4118a510e7e29c42d78bfd0116077c44985870cb1202e0c380348f430e5c0328b6b10761e94405476b97de0ef41f18b74806b0e5c3d2806516d61c9455c8ec114f600d452f8cbb0ed626f236ec5eb013d0e5e2a98b890816073c6dd438b9ed61b72048cb8901220e5c1c5441f92c62d4c48c841e841719147c687a1013d06d610586ed036a1d12448c5a3171e2a1454647a18ed217aa36ecf670dba29243b485eb013e) (q (ReplayFast.packedGroup 6 0x5c77980651922374c70088750f122fec2058c911bda21d43c48cc51142159c1a4403580c6048c0e7826912661a32008cb8b0246009c4218d1b096a37b41a781fd1c1e38ac71b8ec500223acc6d483910f1a20844af8b85144a018c2828f67039e37d46da88cb0dc23c144b1868d12f60d641b283671de636646268da316a621f42d58e670e362ae4205850708e237ec66284f50f261d0c77c8f091ba6123c70088750f12120c3c8847d006a3e5463d81e1053a3914623820e80232e145c5802700c6141409181cf0022071c2088d270616159c1b2836715a61c6c6828c7b0182095416d829b199e0d22008cb8b02462e1401380630a0a073c008838b0e3606cc51b897308161e4c5998b9505363dbc72241b39d8a346c25a8ded069e07f470781231c5638dc6fa8db500c62e2c0088da30a0e21f46fd8eaf07221e3404e8f95004e210c7b381cf1e4e3c142e4866b1de6279c7bb841e8023073c0088d9906ce1a32091cb85004e048c16480631716374c0d942019196302a0d9cd3910be28943968ad30e5e13cc1a081b319ce26a45ac8b630e020802164c123004e2e145c58d39059215542a78c0b134a181a164c2e90062048c5c28ba317162ef4013806318420d6c0918b8b170a009c69c82c886b70c2c20d80170a222e140e783c11876141424e868d100a159c3c9836506ce14845998c7b11a2124c06089a1096e10d42e58d1518050ba60318b851716009c61084b105d20c2c252841b0a9e2ef40e78c3b02fa0f0413283458982124a174cb851716048c0138d3905910b366f68d1b03fa37d470484b5069e383c5c28cf1085a0e0429942c98e5e2b4c39686e88247009c5c580630592048c5c28a250e5a232c37082cd10be34e4420820b05d216ac44b86110af635da166c54f082216320bccd051665048e5c2802700c62e2c164854f1e0a2ef420888430a0a3d9c7628ded1a3607f46fa84b5069e383c3118db518423c9c7bc866b0b1a37247798e01024638247bb82cd00c60b242a78411093a14145fa81cf02f10b366d1887d00620e2c283825310ea11e43c6873912c624644be82cd13ce2d4c68c89d71f1a039c5838f6b19de3c2477c8c91144a232c55c85ab068a2ea434a856e859b37b42da83f3198a34cc0e788b10f2634c20bcc4f507f611140bc849285932e2c03180271a362e147ca8ad318423c9c16685531bda346c0fe8df500c62e145c580271842374c7008e09081619ac7828bbd1e4e3e544218f67096a0d3c70786231b6a005c7798f770592368c43e80310716141c43a825308f21e3439c841f13ce16d466281cf113a159c1a442cd944a232c370835b0aa60b321adcb85144a210455c873b04620d6a166c40b1e0a3ddc6f681fd1bea374c7008e090cd612d41a78e0f0c463acc49c8ec5104225744218f67039e09a42e4856717763bcc04b87391a9a107c662850e8593004420585050d1a33cc1b3840b0a0a05242588beb0892336c1028c8b18e20f045ce42c3919e355a129ccf11bf210b20e2cbb305f1070e6d1887d1a4506ee6488ef8825710240018ba70bce377c3798abb1e1d018e1c58b850376018c5b38c871a41018e5c2812b170a06ec5b3872f1a962e140dd87af10be2d9c3978ad3004e018c5c5889b12ee34e459f88671af20be45358b110a2222c42678b1516360a5c2c381c311ba0b0a0e1ca3310be1cbc56981c30b8a1704497810105ea2aac3808c130592094c5e541c390be1cbc569876d0ee21c046d58c89059a20e4419412b977a2e2a031c7af10be2d9c39781c3051e2e2c44d8977167e102c28285530a4600c4095851105f2071414b88b1099e20642c387e900c604021cbc40b0aa609a46bf8a43001a221a16bcb6714ba2a5c6438cc905ad0e2e569871b1a090de65c382f90c1e340432b42878dde1bfc5ca837910da216c5608abd0f920a5c53687dd0e2507160c681c48213237c08441bb850e0b02084ca37021206ec1bd43818d92319a091c49d024639e416987f086ef1c6c5698d0511be2d94470897f171608ec44d8b3f1d96042417c837b172a2aac42d8ab7155e1f247a8829711661f8c20682f486c31c6c2e18ad3170a28942d58ab91196270412f8537068a1aac64e428786c2155c14381ce86c3009c569871b1a0a155c5c28a250b562ae4465889b068a39145ca82810536096c0e74349944a16ac55c88cb1a6e0d1629b891105f10cee2888e6484132b74302414386ee050c10442ed91462b0c78942e991961c6c5ca8b6884172ae4789407780ee3912013c02705da082c5c482e90675005e00b8e2c86772b4c39783591196102c62d8555141d0bb65c482e90aa2073c284835907f50ba6013870f04150b5e33189fc85970fcc63385b4858f326c5c5413192de2e2c59f87af10be1c5c4208ba30e5a22642d581310c3e0bd430485410c2e233c24482b485431bbc735420b84162e240e785530b91082e10582a1004d0aae3408d2485432b4c52988df16ca2acc310420b8582082a115cdd7170d082e1058b891ef1082e10582c08263056c0988b8b167e187c30888ab188e18c2105c5571b2e2e240138b85114a25bc1058c61119e233438d87b712de155c0e784110fae214c1ac85ab15862e2c30f86171aae175c14b8cdd056a29e41158d7084172e244528027170a0a8410542a987c61872150c5ab1586) (ReplayFast.packedGroup 6 0x32046388054839705040e588a683172e2c520898f0e910486160808d002e1024090418395c62faa046c017170a02340c1818b04162e2c31b8dd30816073c0ea420b83062e241ac827283ab18642ee8a4110c214142a981b58ace1e4c4458f2b1e69062e0e785530b922e2411785628307060c5b3858f170a060c0468b6710ca0b5c229418397162e145de80171c1a0b02046c017170e381c046414790be1cb4150408d811a0b245c286711082036e55c8b850b56102c28288cb19e609cc429835906d22e245128103053a2ccc48a820e811b0b0400b818b02ea2e142d582c9011a289442082290316374c465867104161c9455c814701b6225c62c857b042219046bb4175830610242a78bdf02ea0c6c18e83671e29062e00b818b170e381a0c5cb85011a289416485ab1082232c5b3867102060a743928ab9070a036c126823118b20844555891d122e174a046c017171202341698017170a0b245c4808d08120d640c18515170e16ac4208db70a9e07544f285810e4a2ae4122873f02960b346ae818b06fa1a3c4658d111962294416d82f91e5a06d2169cdb70a9e27945ef42cd936e111c7ac408d970a0b243d7885f01190b2600b8b8705920b0400b8e0d170d08be4658b85050209a4117889704150b2e31c88610c1903061f180c0859314142a981cf17ce06140c0840b1bb90a8617a8ce70e022f2a14ec5ab15210a1e4c48b3f095909de47883b084bf234c2bb422f970a28942d580f70bea17ec3908146843b0b6c5d04147957239141c2404782e209a40a484af008e051a10bc2690b09084e2a88be8828f09a40a48505039e105c71a807505a6051c42c8bea83c317143bb41678a8e1dc2013c51506ae276c66d4017802e16fc2ab80179716059c5c28011002e009c0e18bbc838f073c2e44167804e2e140b381c7009a2e2a0e3c3590d19059e0088017004e2e1c0b381c3862a030a0b3c02702ce0d643464167971602bc5c2411b9ce21d12061c3e9042503061df83bc80ef01dc74b82f6804f005c06084110daa14140e78b8b0f26009c30c8b890d1a00445c283151e720d9c1b28c7b07a6310c55d83610b561c6c435863503c2059c2b98701045e1fb2013c01701822e240e1811b01861fd438d84110a0a073c5c587930d1a0da40138b84823703040e788050a423bcc68d84b51bda0d3c0fe8e0f0c461b546998b871c020b3423c81c31d662eb439c8b89002e2e2c4218f0512c61044242868d170a16ac335801110fa3d9c6da8f27062a3ce41b3836512322ae46d18c7b0e36310c25c81e1048a126c08d80d11d7223d45a98d190e46071c5d48edc838f135c6f38ef91e1233bc7b586d914922c1c07341c38182005c00883d30d1a06340c7852881872e142d58a15108230c446a8ab91c7503065c480c1018506ce31c87af1c3e0ec20b3cb831b42394a060c71b0181030e5c280c306ee2e22061cb890022005c5c38b851e72059c55c80c283471d3c10b4167862a0f4c08ac18d031e33a2061c71b0b56289444d88cb15a63b74484892704bd03065c58b3f12ee21ac5698a41113634145ca8a6a80ef2e1c08a8d2c80bb2e144208b891a6e2a7c10e405b8ce626cc5cc40178582073c2e48b8b170a2ef4160805b039e2e2c2058b890ace14143c98b851e7e1c6c02e8017004f2b4c51b8d0500ee2cca00bc05b1c560b045c581cf0a0a102c3c986d51c022e2477985670e36346c7ca8f0510863cfc02e8da31bda009c00b84b5069e07f47078e37072237d470489fb0d4e1ce43358f671e4e030200bcded1a3607f46fa8e0913f621f425a834f1c1e38dc6da882f1d762b4c682801680bb073c1348257177605dc0bd81a300ba030c73040c19eee107a02dc2c100b60d64346405b970a2e2c5de8b8517122e2c6108ad3170a073c5c58b890a0a210420585670f26289442f872f199e016c69986190c721a543678d7305f21a5c15a405b8e5e217c79381cf00222e2c1608b8517122014282805b1d66333c42085ab157221f468d84b51bda0d3c0fe8e0f0c4624e420585670f2637d46e98e011c123c143358f7710863bcc7ca8f671b6a0b345d68739083e23d40608b851712289442f826910d22eec04b868b0d1220a40b38cdf143503066d180271bbe0b2a02dc40b170a0fa4282830300b615f40a580630769016e181852108160fa4282814915d612c45f58063064a111c222833f00b6010413b80c082871ecc53b40c19b922fac63f845915c6338c3348343080d005e00b87891a662fec6b640658e3621243be82ae80c70ca41978438804f36d40e140179bda346c283887502862e12008c553170a2e2c5de801700c600445c581230fea009c5c281b3142a25cc11d838b08360bb40e785c9061601941b3836518f6078406041b38246018c00b87f5039e00445c58c3b08362e1401382ed1ef20c2c1e081b3039e106c2b341b380ca0d9c1b28c7b19da095405e826d0532186c1a240c19c86027671482f880cb0e2c38d8f311aae1cac599877b050d00d62988e4706ce0d9463d40179716004468d84b51bda0d3c0fe8e0f024638ac71b839100c6073c0138df51b6a2e1401a8da310fa0e2c559871b0a0e37ec00b8a15195223845538b5716c2198452b85f50b920cd44ee89e10a221e14150401790863c147628eaf0f1a02744b182ed10fa3e540e78ded1e4e))) (q (q (ReplayFast.packedGroup 6 0x2e1400480350042232c56986e10e5e3c1c6dd8f3f06d2163402ecb890bfe28946a6869b05c234e445e8897135100d62a9858f00c600246db8b890f362e1c4dc802117162e1448f88431d8a20847158eb31a3612d46d1842b1392188c235895d1de61ce46da850710fa396c4138e37189a19ac7828b53006a1e1c3a18ef91e1225ac7b38471091e1c8c7bb89d71f1a01740738f27180101765c2884b0b56286402f85ff1ade01a2010c009170a00845128077107a26ec060807700120234010805d170a2e2c512898d196e10847588397170d03062d58229014716ac4818ab904be0bd2046cdd300b901de046802100121e6c5c2884b00ba17fc7978b8b170e0fa42a9828f0b5628947a0898d0a46102c03b87bd09b200146068ab905050236010800900ba29bc3cd8b8680bb0174010808d171601ce59f80090f3e2c8c004879b170e0fa42a98b850b56212c512890315721c6c5e78073182a0e146d08f4917ad023602e8f390581017602e8b8500122fe40108009140a01740108009170a190c31f806300d3240c2d58ab903c501765c28021144a00242ff858f0a9e0c546db8069107a1cbc7498def06d22e2c6a68f390b562ae43a0871f00ba2cda034c0091b6e153c2088b85144a17fc5c58f39109616ac3cd8b871bca04541b482551572353414d85ef0dda3054141833b0a321f0c3c98a7080c709cc1348932804f16ac6588068804300845c483590a9e009c291857e804f00845c48063170e0024013808d170901ce5c285f90ffe01ca046c31506b2153c1f483bb1e922e2c3cf8b3f1e7216ac55c8cb1182a0a0c56f80ca80c700240138021170a2e2c435879f0286388c5c181ef0c3e32cc3e687c71e721c6c2b94027804e2e22010c0211715017e5c285f306c500865c4898d00c6154c5c4835900122e143cf8b3f0182232c061800900c6017c2a98ee50e3602345c38a5905122e145c48359147a232c1f4879f0042140c20584f90a3614841ab8b3f14e233544278b010246336c17e80a106f61684051864310e60d2c1678a0b05f217145178a3917a22aec55680fd16aa04647398cdc8247017c70e40c39572199a060c84b0b561c6c55c8517055e0cc44658a3d163232c43a7875516f5028e1f4840b0aa60d642818ad90a4e0efc7b2886f172e12a407e81c106a102363cf8b85109e11cc0f78b8314ee388c6d088770c3e20043fd87a915a232cc5158b550f8e1f4414586c715bd018e2a98b8906b2140c1fd40218012018c5c48553011a00844ce8dcf1d0a236406187a7171226340048b85170e11cc53b8da0811b018c0048b2114a632cc4c789910e41018e2a985c91711017e5c48b850012017c3978eb1170e0fa441e835917f23a4c2a98c8704ed017e5c480278aa61722004c5530012148c5c2801700be009c4028121012e09a45dd40278146002600b8027170a00245c58b891562228c77388cb144a34e427982f50dc62e0469b806306d225dc1b94009802e2ac40138b850b92294c5b380c11196248c55489ed071a1cdc5678009011a009c02f8e07024500265c58b8710c218e400486ad1ca102362e48b85002e009c06087af16ce294c1ac8ab11a2e1cbc7ab885f082a030c6f78a3d1e922e1c4198b8b11a2106430c8f3d0cea2cfc046862c8183009c2e487af06b2005c5588b851a4a214c5c588cb0346017c0138b850182381c09141a3970e0b2c31c8619148217744308b1d161a1a8433b8a7481830c5420d8b8b06b2349442985c910be311424c81a302fa09f41ac826501820aaa0d1cb870c322e0c02681430c3e06ca031cb8913c6018a098c80d17b904865c4860b07ad009e02f8269004e24cc3464027802e017c1348b850262017c0908171004e0042098cb890c160f5c04b8bba824311d402f4107850e2e2a02fc553002e2e1402f82ed1711017e02f85c8811b227c60d890480c717ec34c405f85822e14031854f00be005c5618b850b56383442085ef0dce02342a780a3034502365c28ac3117e0bb40988b8880c72ef45c5405f8022005c5c2896f00be1c742a9812100c62e140d280170022017c2a985ab12de0c545c181a306ae31ec2eb82fd020d018e0d18b8b167e028c0468062820f041c17a4121970a005c02f871d0241069602f871d002e25bc0088b85170e154c090811517162cfc0d180a30119068e5c48cf71146289458f89851b4102362a98a5307d22b0c2d5835901863d24046894f1d0a2a945e88a8115fa119459b87550345045618a81148243294c4b785ab1432048436b8b651d9a041c1ac8a8114fa32945ea84651b061d5c36f862e82432e242e88c1119ed018e5de8b8480bf004400b8b8500c6154c5618b850b5617bc3778a8114fe017c38d8331011a264c1ac8b8b01730cec5c4408d9196253c503406385022104676405f970a24d450c8ac30b56095c14085ef15021b5a00bc1cf002d01560a58062802f2e2c02a81210416154c52081210a0a102c30c8b850b8e374c00b88610bba06d200bc01702423cfc5c28117177901565c58553011a048410580170a0a102c278852109fa2e145c38f3f022e21046108b87022e1c941b283670816141449b829500aa320463885290782362473b805f04c609b468a8dc5094e21ec25f8441034a0c8c05c411786ca0d9c640811684172e241ac827283ab2db42ad4055926e) (ReplayFast.packedGroup 6 0x172073c553039e14142058295126e320463887d9078209b413181f5030503065c28b891716308469c8009039e154c073830b18760f0407b80c115a60a4c18940e7970a2e245c58553039e34e43928841102a26940738e11084a181c70382fb02de134418c8c5b02961bbc5348a65122624ec4a082a50a22230c29482f91e6230aa07bc30b0836154c0e78295098a38846aa82a3092d023620d808c81cf030460540db8c16294c58f8b67196903665c4851116622ecc3378442819b20f46438c9e80ab102c3358f671712210c7798f7700122e1479380cd1e0a146420f89e71d0201542b940cd9712210c7798f7700122e147938f05083e279c7408a27066228c2038cb6300e1032e26a8c891ab1031e3398af4818703643b940c191ba238c42f8d13068e0042058cad30e3625bc303870c811b0c1479d4071947e01c203bc59b16d100260e7800880e7232c4ac8ac9171d01a674688da80cb1e141d7402194a60082013c7010a49008e03282f880432d9462b4009804e0024011802108162e2c34d855516ce1632011c023004e00845b38dd280b32e242ff8a251a9a016456f84430b9a084427384d88047009c0108b670aaa008c2058dba80470084013882510622e140048b89144a20f42ff81931376008c1b48b8b14c237fc45e88970541008e0108027104a20c45c280090aaa2d9c5c48a25110220f42ff8193004614641fd40599712144451285ff14360be404684ee80472e2451285ff0f32016456f82f9044e084445687f306d2008a02ccb89144a17fc2648dc118a22e2a013c06900122e140398027131a01a45c280090042155402c80271b662e1c57d8b891626225c5c182ef08e62e2a039c84b179d01a65c2800900b22e2c0348ab90b56009c60a898d014501a6004805900422bec5c580270aaa36cc5c3806915d22d6c4c681710e662e144278b89014617fc51285a70b6e310407b8a59108e0a6c4c5816680d300842aa8474804f008402c8af115fa15540048b8500ee009c3fe80691dca2912034c84b0b561bb41fb8b8900d2104437685ab109607b437c85ef181e2aec31240698e3a38ba013c07700422a6c039800901622e2c5c2884b00d201dc010805915e22bf457d85550df20454060871d031a063c2948027144a175c1f78b89135a3ab428180a1183204ac2b84027804e2e12060c11504aa0a6c0138a2517120d64066407380b200845b28b8b016201dc0348059004215540e18073171102c63fa807680d30024010805915f62e145c3807715e22a2c54e8a9b00d2008403b855502fa11d2034c903037a212c2d5879b00ca2e2431683590a0601a4286871512d217e4360407785820162034c18b0de9019615f82b10161018e5568a8c80bf045417c4059970a0024031884b179e036a025cb890816148c3de8ee8806b0f1c138833680432e14004805f006a2e2c010863d1db10086032805f0e2e00d400487a5170a20f4010858f0df22e2c01484110a9e012c2d589a900b21c7c37283590fae2b1455f856b10a6148c38082e1022a051c69789551162217c5808069119e2b4c6ab85750d4a2432034c3590a9e031c0734059970a20f45c480a30bfe28944dd8b231e5e31e40d4805880cb00d4004805f170a01945c5869b0e1e148c20580c10a9e1f5c5c48a250c162dfc6024065971600d4004805f170a008420580770a9e01a429187d700c901a603b87a510be2cfc538853715a6232c5c785bb00d2028a060c72d0f4a20f476a884f11961cbc576837b190e1a14419898d09462ab442b8b8880ef232c768406591962e1441e8b89014617fc512895b02ca334a02fc05f0aa600d40108009170a030402f8035004200245c28a6f170e019403b8b8a8183212c2d5898d171217fc512860b16461e6c79783f9188213242c88b870bbe089c38e83a511d20be429b85bb0d8a030c5c5407788e6232c5c18bd911660bba032c02100be29bc5c28b8b1196154c5c38a410b86380c370815b06f1017e2c7803500121e7c2a980210052017c3fe8b8b167e335466e829b1dca185c12d8acd0231017e2c78021001201dc01a8553170a017c5c580c101960d64032411985020e9208ac6110ffe3372073c503167e106c5af865b12120b6c55d8ac51b16046c22f877d166e22c415e8375147e28cc19540658b56212c59f879f109e232c0328ab908a61c6c4ab8b01019a30b4436865d00b6380c3088d46819b2b4c4658a71058e0fbc01340cb970a002401a838b0145030e32d8b8f15aa1f22060cbbd167e00a420d879f0aa62b4c0be8ee5093e296405e825714e2232c14c82710a6e3ab42178b8f0b76170405183590a0612240668ae310f62f140a5813f12d226b45448a8f05fa393417a40a397122894228405f8f3e154c37c805f1dca0d642bf8853171629c429b8b2115a61bac5298bc90c3e32ca03bcb850b1e154c4dc8bbd1715017e5c485ff024100d62a988cb006a00245c5805f0daa1a6a02fc05f1716008406180350012017c6db8b8913762e1451285ff08222e2c41e885f0146017c01a80771715028e05185a708461a2439480c081872e146db8b89144a00242ff84110a461ef426c8d4d1a7e256c2dd8ad3171d03063808d0281472e24288805d09aa13bc170808d8a32370203bcb851b6e2e2469c8009137605d40514069907a001c64f405f9716)) (q (ReplayFast.packedGroup 6 0x97e7b3866b02b609cc1b48247170e34cc61986d51c0206d467884790f1a3c9448c897d01ce027c2f5810913ae34645a989e71b1a073c2da8e2b0ebe1e6442f80591a39091e00a871b15a634146b68853161507f62e181fd1ad9062612a827282e73bcc71b84790f1a3c944f38b5310ea1e240c4866b02e503260ed852e805b0054569840b17161c6c68280c9037608ec5c388530886044c12f8365075220141238795005a0e5212fcb8b0376214c1b6425784aa071c5c44255831a0b02105cb8b15a60d644658d291dbe082a104cb8b167e1c6c5698d05131a2e24305851116660a5c46885870fce1fa4104418f88ee07a20c6c18f031a0954294848b1dc509560c6818f0a5212445698b8b1aae09346c386b716ca32945818af3131a0452114c79f0451093646586e115a62e242288b2312ee21fc23b88d11af5054e59f879f0c32054a124cb8908ee14dc5c785bb0a2228c40ec8c40848b2e243058b2308ee14dc7568b8f0b7617042288bd705ea37f41f74231971217f44f18698845f14dc0be826f0aae0ee41d98d290d5e0c6c18e8ead1d522a140798b71151908a659f8115085d089e5c487ff15fe11da0efc3a503be2e5210cc63315a623440bc42179b4a06d2109ca11119237da0dec1bd129e1142108c9891ac1053e359814e841f025c33e8f74841722c445c41fd90d61fac302409d9a1e02720facda31d9d05661ed84ab0a7e05620d3c177034d06b65698a93185a06b2075c08b067203ac07441bb946e3892064c86b017a029438d8ad30b863754682823b037621744ea8b3708861ad406441ef8c221fba0f6cab90e6a06f60de8b8883c73abc09141e19dda157a0efc29b0a9507765c38d3318661d7a0d3c205027e1c0c0d387830ee9005e4a28016819f397c067415182a222a20e2c1fd1b6a0c3c0e241d79a662d246da8ddb038b21f472740cd970e30dc4e38587009e086416280cc83873c9409a415d9c0236d46d186f90491054e0ae8153026621ac0b341c1967e11a20deca110d0506ee4358b9482473d9c2ea866b024506de0e7825680b71e7c5c5811510d6186451d8e2308d219643fd8801071e2cdc2db85a90bb61aec1cf805b185210720dacb491b6a368c43e8e5f1c9d06ce1e182a8835f100434e41a993b21a7208bc11713b1033e47980ce834b216c29540cf819e32fc4fd412b9a3239b409541739a323c242598cef12fa39b40b941a3861a0eca0c9c46f0f15062676281ba8307102c26c41758536219452c412b896604aa0b7ccdb026d05865b281610df5059e56f82f90dfe1fe206cc5a50b3e212c5c486eb1c86135406c40278cc2009a0b2cb871476140c2058705039e2e1c435861907f601b41ae8c970dfe3c8a0adcdd3070d009e6738026828f2b2c19341359b5238e45a9847112fa039c04f85eb0212275c68c848f1e4e3c245b68e551c5630d2091ce39024504ae4cb817281ef03dc71c8b531a3212cc72b8e551e1233bc736899701ce027c2f5866b021100260048b85177a2e2a091c97d16a6039c68c809f13ae04242f541218f3236f208dc4cd0522077a08cc00d0a85045e5a48e13036d04267c6813481ef3aec5f040e79f2a191206dcf9511f1033614d81af03c102362a8808c818f217c77240c388da2e1c6998c3303b902f65b080bc806b151401a40c183ae398a052cab7014902be23c878c80bb0e443c640118e2231ea004c05d002200240578f79058102be02e8b85015e2e2a05ecad11d9502765c58a37167a358417c88b30902045202ec5530022073c2e4405594ae1c04349401792861db2008cef31712346c25a8009170a017471581cf0022005c20585050bfe212c6e485531716159c3c9805500ba154c00885050816005c0e78009052a24dc2b1825504da098c0fa818517d6115c04e80110816005c02e81cf0aa62e145c48b8b0ace02f45b2810919f902f60e781171e7d027608b88190fa60f8c34040559b6a07f41c58ad30e3621f44e48623013a14442098d6d16660a5c69988d1146e184430b87b90fa60be4413836506ce38dc6cc84791b462534353873900aa2c8c4b683df057622541818bc91069015600487d306ca073c1b38d991712102c2b38505002e201402a85211f2a0c2c63d8eb7093a0f0405e81ed079621ea04ecccf181e0a6c22f825b03ea2faa008c05d039e2e245c280c107162b4c2a98b8b019a0044305889b163e0712008cb8501820e2c02e81cf15a6154c5c580cd0e362acc008836904e50046061836506ce366404e80111096036464a40c3970a036c5c58b8900121f4c1fd88d107d21464599801117e22d0459c884b01b228a450f80c6813b2e145c58b8900120fa418189a117e202745948b2d1aea28fc51989450ce6030a06dcb8b1712285411d89730139033638d86ef199e1dec14d8a591cd5027604e8b88818301740e78b8517122e2c10b82950aa63dbc36881890182002408b87d311a209cc3058b3f1c8634f2060c0c100ba2d940e7811704e5030602e82950aa61b440c481cf04262acc3a5811714a609ca02ecb8900ba030400b88311409030602e8b8517122e2c69c872509e620c44158d3b0cc2009e01382f480bb2e145c48b8b00ba182c06d8b3f002e0334656405d970a2e245c58c210012030400b840b0a0a374c0e7855304e633cc2b3836506ce14840738b850716) (ReplayFast.packedGroup 6 0x378c4ec80a502b606a402f802d02262e1c6d78eb3127230cc699866b009e2e245c58ab90e6a144479388431de600e47bb88551e0a1c6c43e8ae10aba2cc468e86cd17ae030c06c8cf11c022eb40ee8f250b6a23d45a9812b19de3c240c9815d1c5620ec090404b9ece039c5c383e908162e240ed80c91d4e3a2402583670bce21fc6608b9281cf38040da8cf1175a3c9448c897d01ce027c2f5810913ae34645a988f51b1a16d40e78e2b03ba1e6442f8d1d0ace0162089c0a502260da4139411382263d9c00a886b1b6a368c1b58de313b202940ad8b8b009e2e24205866b1572017c79380391eee3c1443e813b014a1b5209dc159171618640278b8915721cd4288805f005a0f3418188ff076a23444468b41167204ec3c0877d0eb228c445e8b2f183e1e3c47b84d30d6a286a0acceb302b206a449c8e011712210c77988550d5234742838e4f19e22eb4792891912fa039c04f85eb0212275c68c8b5311ea36340e781891c55056676986cc82772ae4582411395721cd402f8b8b009e2e2401686eb16622f5c6d0811306d213543a88ad88227029438d8ae1005a2e2c0278b891572017c2ae86cd0e6a2cc45eb80d90dd6368445186f10c3221ac2888c41117a1d7404b8f530226102c38d835f02b2240408f87c50f7e139c13a87f6822729042ba8ebd14e60ac206cc6eb0816076c29187bd09ea10c466086fd05f62fdc4578d12814b00e4160405f802a013c0e7818c809f00b474c8039005a013c5c38e6915b6102c1608dba809f235455c8b8b005a1c6c02789891402016c6838e6915b636ea027c35915722e2c4c6840b0a0613dc23486cd022a07447614039971600b418a8ab90e6a013c02f8b8900720f84052804f01b20da413940d98226013c02f80390836073c06c411380be2e2c30c8ab90e6a2e242888296814b2e1c1f48de5192621fc1b28a31117a146460f8897113a286c6ff8443014a0c04089813b022a1f0c24087c11b7d03665c58b391682214c016831507c22ae439a8b890a221c6c276879309b20d9c1b284fb1462310463d83d11446287425c8ea10a9219cc5b9820f0e81029620d83150236076c29180c91b9a13d41b3836509fe036201cc01515721cd45c58b890a2200b438d80bd03da28444b980a51b3e14645958c1f05b6225c44e8a1b1bfe108422183010c2200e45c383e9022604d409d888d022a14b43e187c10e8904ee20d879303a21e5415980610bce173c6e18bca826b076c0254039814a1c6c38c879d0d6a1acc17a867315961c0401c405f809e071a02dca0302c9013e55c8735005a0c545c5804f171600b42bc8b3f062a1c6c1e48e99098602f402f832d00b62e1a027cb89009e114428883d110fe18ac4688b870c32342a06ccc7b00da12e45cb406d84ce0a1202fc98d009f2e2459181ec805b073c00a806d15a604ec467871b1a0a2e2c02f8b890a223bcc4428f0510aa00b47bb8ec51b6a368c1b58de3035227647508135002a2b4c09d88cf08161c6c6828b8b00be2e24288802d079a0c3406c81f704d62d742b3850504b21e643c98dc9035604545998297170e0be44688d290b0e001429484e30396013c2e28154826b3acc58c858f104204847b382730cd6056c1b48939048e25745c38d331e4a04d2104cd1d09ad07de00a82090da903661e6802d1d420054569840b0e3634145c5805f1712144455986f11662325472e80d904d62d740fb820f09de22dc45083708277073c09d41fd84760f346dc83b506d207f209dc06d00be3bcc5c480150e362b4c6828b8b110a3c1442a802d1eee3b146da8da306d6378c0d489d902763d9c335818d042e005429182091009085e5d582191d66232c58c858f104224e4139895d06d23c941238b871a6604d610b8cf10269086600a871b15a634145c58511079a36e41da836911a22c5c4468d0b10a620120fec8d11ae904ee0168ea1002a1c6c5698d051716017c5c48511024101b600a871b15a634145c5805f171200b403688cf06160c6c18e8795157204ec20d8b89171609ac5ae856704b2062209dc2f91dba1d6c6c381e90a6e00141e883ef170e2a3429485af0276138c5da41898f32089a090cb890e361bac59884f303123252036c1cf005a017c036841b002a1c6c5698d0517162e24288818d03fa048400a871b1b720da410c8853100904864658ab9024223446238c93076a21fc3f08c410eb614643c98c6e82432e2c0168b5d100a214c09041fd849a2e2a0c6cb8917161c6c5698d050376214c59f88048313128c539406d88362e245c580150e362b4c68281db0f7a07f44448b8680bf2e2c00a871b15a634141e483591a520624036898d0816140c462818d17161e7c105805e831b36ec0e881151af501b65c58ad308360c6c18e88a50f2a361c03681150f3e36da0c4c1cf15a6102c4c68b8b0d6e08a46dd41239232048a016c8cb031a095412b81c71de6005438d8ad31a0a2e2c4428f0510aa3ddc6da8da306d6378c0d489d910fa102c0168f2704be095412b81c7002a2b4c205871b1a0a2e2c2888ab30de22cc40c483690eba098c38d8ad31a0a2e2c288886b0b8618645208d6d184a27544e8862716822ce43ef87e505ce17f40a7884d0fb5098e5c3826b039e098c5c5861105ce17f414b81130b961e4c33d83c484c70be44508bb3189e22dc7ba87d51929)))) (q (q (ReplayFast.packedGroup 6 0x6f40018a1111aa005456d83110e36031c78f82fd169a1bec2f3859d0b66022c381822109ba2f1416d80531735024667c83c3013a1e5421082db1736367c5438aad156a27840d28090813b00b413780a5000e021c591857901022d945f1842514ba297c0c38b8700e606f400188d5002a02f45cf871b04b6031c14c8289173a02442108bc51cf63c7c26e84bd09522d34156409194220b6c5cd8d9f02d62ab455a8a830ac1022e3b68a83199901ce624826f014a0f24281835700e5021e00383cd07aa2b645c3879d02c10206003857908f6013c56c401f9716001c5c48e9908f6140c1e4802d04de02941ab840b01022e2c0038b891d3211ec205802d003e1e7c2bc8b3f0a060f2408a826f014a21ac64b86190382041c711870302ce024440180030bce0bdc07e8221028a05b4272819b0f6102065c38c4900e707843cb879519b603ac0508043034203f202fc3c3173e076c291840b079e2e94437815108aa2de4175815680b3076c38d857916ca28ec3d1864d0c920dec2918ce5081621dc56b815116f22d0c0878156801715e474c8b6511aa002a029ca831696312a027c6eb044500d652e872f12e23a6c32f400b86ae030479c811b006a2e2c1e4826f1aa20b543bc873319b612ec5c88b87010e0204045825b1e8e18ec10d820d01ca293410a80df023e06740cc822102da3c1c17b8ad71e41001e02f8b8b013a1a6c46580151b6a027442a8e010016017c42f8799000e0d645c48b8b108600b41b2836719b63bcc782872f15a63b140738a9301463c9c0808821018601cc7bb8f671a6619ac5a481171786013c00a8ad300be1cbc04e885f000e2e2c2058a930f3200b407380a306ca0d9c66d83cd022603241da851900a5013e759893912ba3c9448c897d009e00546da80731a66045c016800706ca0d9c66d805f013a2e2c0738b4917862b4c397885f06b2102c549879910aa38041b48cf1039e075c02c8d1c809f31345a98d1913ae042406d809f0bd62714591804f1c0a297c5eb8d1e822712bc024826f034e31c2080c01515a6017c42f872f000e2e2c549802d06b22e241b4810107a2211445e4101805a005402f872f000e0d64569809d10be2e2c54987990186127c20d80e701460d941b38cdb1712032428c8053076a0c744d6879502fe04fc642818280a72e2c1ac8b890a220d941b48ad311a20e9c6ba8b330aea361c56f88530f2622d41808bcb0f2a113c02985e681932e2c1ac8b890a220d941b38cdb06d22b4c13780b908ee092462082f90216043404b8005187a0bdc2948795026d01ce0038b8b00be01c400a885f06b22e241b4872f15a6170c0d5818f148207a46ce807316722cbc0a782e681472e2c1ac8b890a220da45b68f51047622cc1708cbb1b1d0276016800706ca0d9c66d835917122e2c00a805f0e5e2b4c137888701922e1c47185c31cb21c04178404b9b22006c28180fc800f017c5c5800703921a6a003cb8b1196005402f872f15a6001c42f8a930202005402f872f17160274003802d1196217c5698a930096039c1398b891716226c22880a307a208ba080c27317122e2c22883ef01b1030e5c484f316622f5c061404b802a2b4c465805f0e5e2e2c016826f013a001c5c4804b10be2a4c07383cd00922d140d18f7d1b721f4c1838d290fb2036407980e903f63dea064c72f15a6076c7488261170e0a6c2e18e5914822f642d68bf30456252c45982251052206c6ad8523045a060c3ed404b9716001c5c488cb002a017c3978ad3005a05f40bd824b049e1e6442f8a930192013c358885307f6045428c8537009607a46c38bc90b8a23441f781011462161c2f084d481cf2b4c5c38edb0cfd03665c58b3f1dbe2cca064c8cb00be001c02785230d61013e56989c514ba0912003c8cb002a017c569802d04de0f2469480c9000e3a443cc8d87022a2cfc0e340078e5e2b4c5c3804f1cb22f64003864b1e06191c119862881930f24694805f15a6093c4c687991b0e04544298b3f0d6102765c588cb002a017c3978ad3005a09bc0a68a3716da02745c4897301922e2c04e8b8912e6017c5b68a37119600543978ad3049e21440d68f311665032674881ad047614441708f51116632ec6c7409d80be2e2c51b80150e5e232c569814d005a09bc1e4809d16da2e2c51b872f15a605f412788510fae36ec28188530f4a082c67f8115035a0be204ece910f32217c0d68503118a02744c481cf07f5017e016805f06ce0d940e78f1e80bf102c02f8ee281872e2456988a31662344c5e485c112aa14dc3b8844314e208c413c8b411672288c2f2409d9716335451b81150139017e02f802d04de1ccc0db405f802a2b4c016826f014a232c0618bbf00be1e7c0648a451dbe2e2c5498a7105f222c4108840b0105032614d8564818700b40be826f036d0296275893280bf00b40ed82d518da029401681db1196005473f8b8702ea1c6c2c18ad31dbe2efc02f40a58a52148c358405f970e170c5c58a4113a2183c35f8296809f2e1c432822a8097232c56986911c0500b600a802d0e36077c0e740398f3e1ff41848cd502a62cfc14d8b8719ba0fa408e402d90aa3c145c5802d002a36d46d1836b1bc606a44ec887d1eee00e40278b891de6210c02f8f2715721cd4335840b014a056c0898b871a6636bc7598939009600546da8da306d6) (q (ReplayFast.packedGroup 6 0x16bc623890b18de14da019c31f0d0a1c6c5698a93064220ac16f8bcb05ba0014098402d801e001c0e7826b0a0a050402b844b012e353450d813103dd00ae46585290aa634d414a88891c020a6c1b3836906b2073c0198b93135a31c40158b8b0dc21c6c5698f05171221f45ca8ab90b1e0b0439d8511005a184414b8853100900b65c486e10a2220845698eb31d8a001c6f68db5035e210c779826b186607a417c875b1b2a37cc6998005113a26ac68e8e13009e009408684e3038a376c7bb89390a32298c32a802d04a625247b38f85038500ce2a98d350a5200cc55c8295039e1c6c465829b17160d645c4836706d20d945698d05172a102c288805b0e362e545698d0517160d645c4836900c20164282879280b7332c2d78a8d0a6e226c308829710a6201201fcb8b1712226c308829710a62012019cb5d079a00fc01980ef01f62ed40ea83b480b32e2c2888b33052e2344623861110fe01da02bc1cd19560bca029c3331b6a21f4067404f869e383c43e8d0c80972e24168803a809337b443e825280832cfc5c5403998fa07aa01ac5050a7900b605980ba80432e241e4840e803736d40fa40158c2e2bda005c289056d001e2a9801500161cbc02f801b06b22e24016800700422e1c6248529040a1c0c020803511962d3c54a40358036001c0168021170e3124294813f06ca1e541b38cdb026e26d45c5800b006a1a6c1ac8b8904de36b4257803917f21eec2718d66808300b400d800700422e1c6248529040a1c0c09f8f3906ca1e541b38cdb026e0da41ac8b8b00be002c01a8799136a089c75483e90d362e24397826f0a220be4002889d09c622f40ec8a23143a00f445b88cb0a32060c3c98449019a10fc5b18ad10d4500f65c4851105f2310400284e303b1008600580350f3200b400d835917122e2c02f80071d7e00846248d650a520814381821f0e4e2012010c0210016005439780410e7a006c5c58015001600b4003805f06ce0d645c48049007a0f442d687030e0208146d0852905f6197c44b8ab9033d012639788cf172608143818837169e065455c8a8c807b00542db801b06b22e240058b8b1d7e186402f872f000e00b413783b507d623440b4869f106e1af438180e1040a00f429440418816006c1ac8b8900162e2c75f80350c3216b43cc869b06d2017c003804107a20e7451888bd183e225c50d8dff044e35dc17d8e868083008402f800b006a1e6400d8b8b0816001c016835917123afc30c836706d2010428c80491716234479a81cf0f2501261da8adb1726060c10f82048083006c5c5800b006a1a6c1ac8b890a2218642d6879906d2017c016826f017231045188097041e288c61e852905fe08146d087031796325c6a387fb16821d641c780628043102c00d83591712002c5c58ebf006a1a6c016836506ce336c1b4805f000e09bc1e68049060636b409483b50082006c5c5800b006a1a6c1b4804f06b22e245988007005a0234010404191a201042db83eb00a61a7a020cb8b0c321e645c485111e6a3104429851903061e5402b8067166a010201ac02d04de006c1b2836719b6076c1308291110e2e1c036835917122e2c02f801500161cbc00385231d7e2e7c2058b4302ae0f846048ae30b8a0884381876d18d22b5c5e6833d10fe1cf43bd81348043006c1ac8b8911462ac40058b8b170e16b41b4805f005a09bc0248129004a282428888ed004220c43258cf480432e1c2db840500a615b200dcb8b00362e24010860b04e50086139800700422b641e681c900161a6c027801b171200b44a78b6716462f8c2288a5d14be000c02583b1119e2b6c18b8311006a2e1c2058bb90a0a01642f38449040a021202ccbc515720872025c8d107d22e1c30c8d8080432e2c00d800b00421a6c1398b8908c2284446a872f1dfa11443298e9a8043006c5c4800b000e00b40108ebf171500860ed8b87051e016200dcb8b0036001c1ab85031d3200b44c48f7b1892016a00dc00706ae102c0168f390a062e7c4c6800b1d322fe41e4826f00e62b6c1fd84f900422e2c42985210a361a6c040801b1b22012c78084a9193225440b78b9281032e1c327898680e7140c4c680071d320f2402f800b185e33e45c588d1170e2f4c34d88c50c9e180a02fc85f001501665cf8b87189209bc74881770a520fa47538e891e82148c08d840b11520bdc28e84bd1d3e029c4438b4305c9002e0e7800b005a09bc499827280a71af46b340399562228c598826f12e6284446a853b009e314a00fc14f0ad9002e5c58007005a09bc0528053001601cc3cf8039036e33540bd80c70f2a2b6c27482e480172e2c003802d1712002c00f40539716014c5c58007005a09bc05281db1cfe0b542c1825b13fe2e1c148800b17122c8c0de800300b2017c56c40538f3e2cfc08a801f00a6102c0e7802d04de02943cf80070af2031c465808280e700b413780a5000e076c73f82d50b06002c12d89ff170e0a44039871b1646001c016826f16ca284402c8e8b0086193432482ef06f6102c09783fd10ee31e445a8ad702520f3c5e6407395b20f0c5cf805f19ca0f3c27d8dcb10de06fc6634053805a09bc052808701022c8c0038579002a2d9405e88d517c6109452e8a5f030e2e1c6248073037a0244016826f014a001c0438b2301022d945f1842514ba297c0c38b8700e6) (ReplayFast.packedGroup 6 0x34142888553090a32346f6800f06b22e2400b8309171600141b283670e3a32045698d050a220f341b48553119e237c1e083b511a20fb46b583091716073c1358b330aea214c3c988b5125614040f987710eda1e0c227800b08c5003e5698ab306b20da404b85cb001e36bc7628f2717162e242798931061236d42008da306d621f46868e0f035e210c7828ef31866316c3858f7705c6295c282883f09ea38044298a9903560a5c0298cf11a66184430b8e2b015e006c2ea82f51e4a16d4149820901ed005e00380971bda0d941b380051902336c6d1871d18f62e2c1ac8b891de60da40e7826b0aa6005c4678c71075a0c0c17f80931e4e2b4c02c836506ce001463d801715a631c404983a7119e001c04783cd0e3a2e2c1ac8b8906d2073c1358553049600cc26f8b671bb219e44e2844b118e31fc55d8ab716062bb40f88045003a0b6c04d8f6f0cda009442b883280670014125836506ce3204569871d17160d645c48369039e154c02d885f172a3414520851100660a5c429880480b72b4c0278b8880b338ac2b2837f053638046b58b950a2201641ac8b891716144456982ff011e025c1e6836909be19e43868bbf01b2112c55d8c7f052e311c0f882d9003a185c5ff866d1c79016602c8c5b0b963ddc171805310a62012029cb8b171213cc5698d6b172a14446da840106d621f46868e0f035e210c78281ab16660a5c6998a33147e185c72f805305ea05cc2e089d5022101665698d6b17162e542888f05108636d4200836b10fa3434707805d1e4a38dc7628f670a0a24643c981ab052e34cc3088f7700a6078a019c5870c2209fc08240178aa6073c1b4835917120d941b3800519021c7400b856518f60f3401988d115a60b04027c80510a6217c5ca81788067217c28283b50e3a2e2c1ac8b8906d21e4c0164017904200141b283670e3a31ec640835906d2073c2a9829b0056025c1e68ab9002d00b65c58ad3172a341461f402b800e37b41b28367000a32046da840119b6368c1b5887d1a1a383c1258e2b1c6e0a3c700829b035e1c7463d8b8b06b22e244218f051de60da42a988d107520fa407f8f271d8a02bc69981fd15a62e546828b331e4a006c0298cc5167e1e247bb80f6802f2e2c5c483b515a62e54682800f03762c3c2e6400f93ee27d4551400586ce073c015800f136a392438185531a6a0a545ae80170e5e0f34002829b005a2e2c4688a37076900b61d7855317160d645c48369039e1dfc3bd8b3310a62cfc40240179572001c1358359171200ac1b3800f136a005c02785531a6a0a540028ad3005a0a6c5ae8b8b06d2073c0198a27144a21fc5118a1d11a203cc07180590a3207e462788a713c62784381871b00e201946c3405986b22e24003826b00560d9c00789b5002e013c0198a27144a154c69a800510fe03cc5da85af06d222244688d7505362d745c581cf0f2601640a5813d1ee2144c46b88ab166d01660e7855306ce00ac00789b517161e4c45380050aa60d645c4800704d600ac1b3800f136a005c027803310fe234469a829515a62d741b4872f02aa16ec0188b32809f0b6c451850512ca05042f640338aa634d414a802b000a2b4c016829b16ba073c465872f033e0d9c00789b517160d645c48369172a01645878ba0805b005c00283670056003c4da8553000e34d414a829b06b22e241b4826b07d21c6c56988cb10fe00b41a0850512ca05042f3843b157202b2016cb8b12aa248448d89270aea278c365401786ce00ac00789b5039e154c01684850006001469a829905122d745c583591712005c0018005039e00ac1b3800f136a04e417f85531a6a0a545ae8b8b06b22e241b4826b11462ac42828793006200ca00bc5050282392440287930892005c397843f157220ac414858b16ea363c0d9403397162e24288804f16660a5c63088d10c2221fc3ad402d80062d7402087af002f00141b3802b001e26d40038553111234d414d8b8b06b22e241b48365039e05047248c630e062f2c4068131037600b445884cf144e0ed2002c553039e2d7469a829500560d9c00789b505360d645c48369000a1c6c5698b8b0a0a39243c9870302aa0ebc00b893f1aea31bc59b400596ba1cbc1ac8b890066154c1b48b5d00560d9c00789b5119e0e84002830b114614d41b3802b0aa60d64019836916ba233c5698b891146003c4da81cf02720bfc69a829511120a6c5c5826b00b613cc5c582f519ce185c5e0804e80b7073c2e081551c32229c0a589cb103639ba027cb891716144430b82970f2614642ca85f10079001600381cf02720bfc69a829511120a6c5c5826b18161c6c5698a9309e620ac418881d1af2144400282970f26013c381807f02aa2f2c2e082f50196164c5268237040d013e27982ff1c32229c0a581f9156617bc7ba82930195001617f86110c2e0be417a80051c4e138c2d78293176900ce46783670056003c4da82ff0aa6001c69a829511120a6c5ae8b8b06ca0d640e785050282392422587030066233c2a98d3505362d745c5835917121ebc44d856917962034027830b00520bd429b85c11121013e61c871b15a637c2019c485100a11245f5843b087e0b6c55d80331576073c2a983670056003c4da8b8b0a0a1e4c1d088cf1a6a0a5414c828905362d741ac8b8906d209ac5ba8717172a2b1c78988791666))) (q (q (ReplayFast.packedGroup 6 0x309a001c40b17162e1c58e86190a0a29044098f35004218e40018abb19d607aa000c005170e2e2c1468619053600240038505003200540e7826b0aa605245dd8075012e000417d8a410816159c3c986131aea222c04c88b319ce309c17a8b1d10263cd411986c31062000c01c4001926e002400381cf04d62eec04b85051b62329c0028b8717160a3430c829b003200542a98047082e14a417985670f263a3c0008613003a1ebc3f9881102862ae41a682f51b4216c40af8022805302fc106806f015602dc028402197163c2c5934019804200242828019002a2e2c00283dd0aa60da438d856505362e1c2058cf310a629045c580990c320ad459b8dd480430044160401984e6004416040158012001c0e7826b0aa62e241ac85091a820f2404a83830042052c1c482db00fa031417b8a4d003200545c5401981d2011402180190afa2d7438e85730d0e34440258057119e235408c40158012001c5c48359004235042138009000e09ac5c48383039e14241ac83c9012a0e2403e8021018a0bdc09281270006080c06980050aa6334400a8b890012001c0e78553141a0d640028b87079209ac1c18509012a0e2403e8021018a0bdc0268a4c802b3a641db80d506aa0fd4120839b073200dc4068523047d00460048007039e09ac008801517120d6428483c9040602541c18539004201e463b4025970e186401286650b2d00965c386190cca309a00ec7af16dd005e2828e9517722df442987af16390056004802506ca0d9c63d8b5d000a2e1c5c583690822141400e85c3002e00540e7855315a61cbc34887931ad900962088505000a2e1c00e85c3002e00540e785531d2a2ee4305885316fa2e2c6b6861914ce2dbc37f818b1182058c1288776803b00244c08005170e106c5c58a410c320f7400b8015039e154c28285670f263cd469888290f5a1eac6b188ea802f0024003801d07ba000c00a81cf04d600145c38b8b0c32005c0028009003a0f745c3807b1482268a00bc5b9148223ac0b48b47105a206c00b87470e82052c55d85050822335c21f401d8e361dfc0028b87002a375200bcc07168e206c63a4015801200145c38553001d00465c580051779003e14d88650ac900160048005039e154c00881d308223a545f28041002a003c38d8024801f001c00781cf04d6023c00881d30aa62f94002850500fa31ac085830111961c6c55c8b951b2a0f644cf4015972a00c43998b5c802300141608272801f001400a800f0aa6073c2088e951e3a2e241ea8ae7003a2d7438e81d317ca2e5444d8212801f0054003801d16ba1c742a98565000a073c2088e950082074c5f28029172a003c57e87b70f6618bc2e08b8b004a31842d180111716226c29b8b8f150a2a32008cb890076012c6a084350022005c07a806914b5003e007801503a600745ae871d0aa62f945ca8005039e104474a8b8b005a2b5c60c802f0c16226c015853700061dfc2f383af0e061c0422688b50066318449681b08067020c51b880e805f001c00a81d3001e10440028553039e3a5400e804116ba1c745f28b95005a30645c5850504d62e2401d8d410792080c1c184350866201c3578cdf1b26000c2b8402d9716001c0e98b5d0e3a154c5f28b95008200140e7826b1a0a00ac5c483c90406201c3578cdf164900ae5c580410aa6182c0dd8b330586020a012cb8b046a3b845698d05037500765c58015000a154c0e784111d2a00745768ae908a500760028553000e073c00a84111d2a1ebc0e98be50a0a09ac00e802b000a154c00381cf002a104474a800f0f5e007402081d30a0a09ac66f802d1a820f2478e8383029600c429b88070d5e3ab41ba8c19116215c40f38003004900b600780050aa6001c0e7801503a609ac2088e951712182c02087af19be2f942828031005a2e2402087af0716006a016cc41012e02a41c5803d01f100ae101887107262e2404b860b1882278c4ef8b370e2e00c428881e70b76142a012cabb1586364a00ec00f000a154c00381cf002a104474a804117ca09ac13d849f1b622eec5c48ec719be182c65c8c4f18ca3b846f2801b144e2894099822e8037277c0988eab0a21005e2058007171200ec7b184331a81005600282c104e5003e00285530391002e4298b3f100900161b28367000a31ec66d800b15721c746408db51b463c145c5835917120da400381cf04d630cc2a98ad3020631545f28ccf0a223ddc01f8b890206144416088cb15a637b4200836b10fa343470781af1d6624e455c88431de61b0c76e89670a6e22c444e8d1d1e4e2a344a988c30a0e06e42d78d33009200940688bad14c60dbc7928f670245002e20585530016159414d800f000a0d941b3871d19022e2c1ac8b8906d2073c28287930059002e007800b06ca0d9c003826b0a0a015c0ea8c72801f002c00381cf04d6003c28280a8801f002c1b28367000a32042a98ad30e3a001c0e7826b002a002c007836506ce0014640855315a60f3438e835917120da400381cf04d6141402b804f005e350a00ac5650536333c1a9801518e2024c28281fe802b0f342a9802b0769003e1b28367000a31ec160400b800a0d941b3871d190231ec5c5835917120da400b8309191a002c0208ad31a0a0054058400b8aa62f941ac8b89002e0c245c5800506ca0d9c66d871d190231ec5698007039e) (ReplayFast.packedGroup 5 0x1d62003c61917961bfc0064003800a2e1c5c586190032002c418882b0022002400381cf0aa61c6c0078001002a006c28c800319f604bc09680f114aa2fdc36988af02622f2c66e8765139a1662001c009000e073c00c800b16ce20ac0028b87171620c430c8b5916c60004558801504d6146467d81ff0296015400189af134e102c00a8001165214640028b87171618642a98009001e073c679879309ce204c0f28809026228d45e382b91ee619cc0a3401b8012001c0e7801900162d9c2a9882b000a2e1c5c585c90c32000400a800f04d6102c2828cfb19e61e4c2738243003608dc05c875d149900764bc89750025005e59489e1189d004e01380ed000500360a78d528017006400882010003154c008800105821b52001cda1001900060008553000a2e1c00481cf1716002c001836900321c9400a8a410132186415a8b37001e3752006ca731279000e2a98009000e073c0028001002214141358003001a004c04485e3006a21c403580ab016a065c0c88d350052035c20588188007154c00481cf1716002c0028b870c32003c00c80151482000c4bc86470f5a204a001c00305f6154c0e78b8b001600145c3861900320054008802511760a7c75a82728007154c00481cf1716002c0028b870c3200040078505003200540088e8f0c16000c3d78b871716050c30c800704d6037409686470b263d142438057062238fa001c00316ce2e1c46780e711e225c41bd85bd1d49000e71f80251116199414f8eb480032e2c00c8009039e00145c38553000234d40c081850a52008400182fd01ba04b430a86471d1e392c3318853002e154c00480011a6a06040c28a42802f2c744308a411e45000e2a98009000234d40c08185148600842a98009000234d40c081850a522e2c00c8015039e00145c38861001600742a98009000e073c5c5800b003200145c388610042000469a8181030a14a40b887250a0a00541358e9d029629046988d751166232c04c8d0908161ed400b80030d850076747801d0102008c6388db880472e1c4308b8b003a2e2c5208d7511361b0a010c5530012000469a8181030a14a42828015039e182c1fd40018a0a00540e7855300020da430583fa8003154c0e78b8b051a002c0028b870c320a6c00c80010f5a191c5208812800300145c38b8b051a186400880190e4a00540e78553004200044d88d9b1572368455084251d2a24dc29482fb05ea0a9c698400180420004002828d0536004400c8023000a2e1c5208b8a80472e1c5c5861911161c9455c8da100463c8c4188d5b054e2a82011cb1d047a08e440b8744804300145c38b8b051a0064076812f0e02)) (q (ReplayFast.packedGroup 2 0x1b52000c019001620c400a80010e3600145c38b8b003a000c52089a2800700240e780110032002c5b38553105600145c38b8b0b9218644188b5916c6005400088a30e36003c00180970b26004c00b8b870c3204bc0788a5517ee1b4c4578acb000e00345c386ff0eca007a006c7ed138627342e586a104ba) (ReplayFast.packedGroup 0 0x200640058b670aa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8400000a0000080a00000000000000800a0084000000820000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8400000a0000080a00000000000000800a0084000000820000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8400000a0000080a00000000000000800a0084000000820000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 59, 86, 91, 101, 103, 115, 173, 175, 183, 205, 207, 230, 235] 0x8400000a0000080a00000000000000800a0084000000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
