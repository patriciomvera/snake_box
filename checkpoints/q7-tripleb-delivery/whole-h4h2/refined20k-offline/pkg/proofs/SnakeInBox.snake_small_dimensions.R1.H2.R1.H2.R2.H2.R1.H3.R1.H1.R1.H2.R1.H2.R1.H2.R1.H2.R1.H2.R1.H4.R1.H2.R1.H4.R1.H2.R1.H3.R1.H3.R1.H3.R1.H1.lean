import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdbdb024a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbdd742e6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x5702e)) (.fork (leaf 0x17a2744a81d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf4de2258)) (leaf 0x1a233c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5388)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x121892)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1422741081d)) (.fork (leaf 0x1822844f891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe619431823) (leaf 0x101dfc260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe0dba24c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11f80e)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x17e27c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x13e2744d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xed5d3254)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd45a1246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x107607262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14224446889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12681c)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x11e80c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf8dea25a)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021c436869) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe95cb252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd0d9a244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x103e003fe)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x120810)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfedf63ea)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce31c53867)) (.fork (leaf 0xea1cc32835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17627c4d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15a2744680d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10a60d264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c440871)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63d479873)) (.fork (leaf 0x12223c46889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdcdb224a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbfd782ee)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x79072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12d8aa)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2023846c8a1)) (.fork (leaf 0x108a0f) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x110197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc8250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xced96242)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc758723e)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xeedd63aa)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15a2744888d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd5da4346)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1a228448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb824c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3b47586b)) (.fork (leaf 0xfe1dc33857) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10615d) (leaf 0xfadee25c)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722844c889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeb5cf252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd259d338)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x105e04262)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x128820)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcad8e240)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x85)) (.fork (leaf 0x17a2744d81d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c828)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd9dac248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba16c2a853)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61ac2582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d88a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023846f8d1)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1a233c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c7250)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844e899) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62bc5588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12781e)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc658523e)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d5254)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a2344580d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd55a3246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a224446889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdf5b724c)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc2d7e23c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b88f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12e82c)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca31452865)) (.fork (leaf 0x1e61dc39863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xd1d9c244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1318b2)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17a2c45682d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe45c124e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f73ec)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb9d6c236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ae0e264)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdd5b324a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc0d7a2f2)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf7de825a)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021c43786d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129822)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff3fc)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2b4558a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x104a07) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc7d8830e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfe5f525e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1d439835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b8a6)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124818)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x109e0c264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63cc59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b924c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc4581300)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc5089f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11a804)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a8a4)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe5dc4250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043f841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xcbd9031e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x130830)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d432855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xbcd722e2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x87)) (.fork (leaf 0x1ba2f45089d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4768b1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12589a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xda1ac32863)) (.fork (leaf 0x1722c454889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xea1942a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xae12423843) (leaf 0x11d80a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x5b036)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc6250)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1025fd260)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b23544c859)) (.fork (leaf 0xe21bc35867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe0dba372)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11f88e)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x1be27c4d897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13e2744d88b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19a2744688b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd4da2246)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b899)) (.fork (leaf 0xda1ac3282d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63dc79873)) (.fork (leaf 0x16224446889) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdedb624c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11e88c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239462865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb155b2b4)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd159b244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x131832)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe3dc037e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xff5f725e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc778df)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf15db256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2744680d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x10a60d418)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023e440879)) (.fork (leaf 0x1762bc568ab) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdcdb2362)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc05792f0)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf75e725a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a16f) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798e7)) (.fork (leaf 0x115197) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe7dc838e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1035ff260)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x102a03) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758730c)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f8ae)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110a1f)) (.fork (leaf 0x1762744d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12b826)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x19a2744888d) (leaf 0x141852))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd65a5348)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10960b414)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1b43284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a22c448889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdfdb836e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc3d802fe)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14620c11803)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfb5ef25c)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12a824)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622bc1882f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x105e04406)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668c5)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043f861) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xcb58f240)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1005f93f0)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d42a835) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7)) (.fork (leaf 0x17a2844e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1338b6)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbf57723a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x6d05a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d82a)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023846c8d1)) (.fork (leaf 0x10116f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3ac668cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xce595242)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xda19416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x102dfe260)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62bc5582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xee5d53a8)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd5da4246)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762b45588b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16228448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b736c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12e8ac)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb255d2b8)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeadce252)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x105603262)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe45c1380)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f87d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0xffdf825e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba56d236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf25dd256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd95ab248)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e41a)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1b435865) (leaf 0x134838))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a224447889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdd5b3364)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc157b2f4)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2402803004003004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf85e925a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1298a2)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x122894)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x103e00260)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe35bf37c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021f43685d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfedf625e)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf05d9256)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c416)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a899)) (.fork (leaf 0xda1942682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe05b9370)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63b47586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc4d82302)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba572))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb4561234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xecdd2254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2444688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123896)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xda19422825) (leaf 0x106e06262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c678c7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5250)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1308b0)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x126645274))) (.fork (.fork (leaf 0x105145) (leaf 0xbd5732e4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x5602c)) (.fork (leaf 0x17a2744a88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf45e1258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdb5af24a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fa1f0c7cf0369059e0b3898087bf1b9c0d1821c87bb0dbc4c343db8f5a1ebc4ca43d98b0e28842c243d790660ebe1b98986844b1b9c11243ad930e20ac419898505e20dc20c8c129032206ea1d5c79f148a1e721ccc70f1272216219ec33d13090e4e4bf86d50c320e4a1cbc73d0e061dca1c9c97f09de234431f438d93020404218815c86ff074434985df0bad08960cb822486d30d3c1a581b886cb23ec0b0c16113010d8e3d08a410f490d863d887ab03750d763a688e90f390d5e4a8898886ab124c22d433590120cd21a3c305060e06a219ec1890fc60cd640681ba8647260c24a808303d90c864f286ae863f125422d431d8f821f140da430188b60bfe18082ff03510c6e4c181f7139e07ca0c4c9850fbe06243f142ef85e60bbc0d442df930e0a9c14442dd85ba0b7c0dc43199c4e38da132c26518e10c5e1328c6e862b0994636430f84ca31aa186c26518d108161028b84861708145c142e5840a2e02171c20516fd0b861028b7c847308e45bb42d984722dd216bc23916e50b4611c8b70859f08e45b7423f847e2d62166c23f16ad0b2e11f8b54859308fc5a942c3847e2d4215ec00b16910aee12d8af68573096c57a42b384b62bca14fc25b15e10a760698ad48497092c562429b84962b0a12bc257156d097612b8ab4841b2a9c12e820d15310a6612e8a94852f2544149c72310e50a261c0837085030bec0d4427f8b82170c4ca406180c206a213ecc830e4a3212132cc650002319a0aec15d1301098e4bf86451422190a130c8e910f509665668acf00eb14f403a8984810f021c4c1423f969a07445a7423996d62db4081c9810206260a107cb5b13922d72105cb87171208260998980840b2de40ea8b7a81ab2cec59c89c11621030e0618b248017002c59a8b2503d6002c109825b166a03545738af71612002c12d80d3166a035459b8b1d163e2c445828af504c22b920f5cafb137e2bf206acb2515ba26cc56f400b84c6035412d8af904262bac12c8adb04962b2c10482050416083c11c81eb001638d47198a5a8017002c53441eb83d629da11cc2391501083e1078a8e8417082c54f4205840a2aba104c23f1579035612d821301a6092c12b8b0d161e2bf457b8ae715d22b7c56b8ac5156e09941068209152e2a645498a8701aa2a12132caa70b3e2a8a131c25b0426034c5908b231622097c5848af715d2098656a8acd135e2b3a12fcb1115f626e457e425d84ba2a0c0e28a8484bb0824543425b95da074c577421381a6096456c40d384b60974109820d04122aa45558aa3152e2a645498a8701a62a1212ec2571571096e1258ac684b3096412b823f157509661258ac884af2ac40018ab284972afc0e78ac0847f08141098aac840b082c1028a9c8417083c1058a8c841f08e41078a7e847308e411f8e331c62296211fc00b14cd08e60f58a74842708141068a9a840b082c1028a8a8417083c1058a7c841f083c1098e311c5e295a109c00b14c9083e0f58a72841b08141048a88840b082c1028a7a8417082c1068e2f1c5a2952106c00b14c5082e0f58a708413081453c8209041638ac7148a508417002c52f420983d629b2102c205041238b47158a528413002c530420594de07ae4bd8a6a801725dc52e40098012283c00541e98012283400541e78012282c00541e58012282400541e38012280400540078012279c0054005800a269400341d5800a268c00341d3800a26840034003800a267c00340018002267400141d18002266c00141cf8002266400141c58002265c00141bb92fa25e44c841b992f625dc4c741b592f225f44c641a992ee25ec4c541a792e6002a0cac9010015064e422800a83231ce4003418f8e6e001a0c6c735000d062e399800683131cc400341878e5e001a0c2c72d000d05ee302800682eb180400341698bfe001a0adc5fd000d05662fd800682ab17e4003414f8ba2000a0a0c5cd000504ee2ae80068253156c00341278ab2001a089c557000d04462aa8006821f153c003410d8a9a001a085c525000504262918002820f146400341058a2e001a07cc515000d03ce289800681e3144400340eb8a1e001a074c50d000d0376285800681b7142400340d789b6000a06ac4d90005034e26b800281a3001c26a8004819f001c2698004819b001c26880048197001c26780048193001c2668004818f001c2658004818b000c26480008183000c2628000817f000c26180008177000c26080008173000c25f8000816f002425e800a813f002425d800a813b002425c800a8137002425b800a813311440044097889e002204ac3ad0011024e14e800481230a6c002408f852e0012046c2630001022e13080008113097c000407b84ba000203cc111000901de087800480e70424002406f820e0012032c1050009018e06b800080c30354000405f81a6000202ec0cf0001016e04b8004809f0244002404d811a0012025c08b000901260318000808f0184000404380be001201ec05d000900c602d8004805f00c4000402d805e0002015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xca44c2432b86562612197c32f13090cb619689848b43073c0334033838a00ca08ac1d50229057e0af8980829b05344bf459f828e25fa0a1c14312fd052e0a5897e8b3b07442eb41f183e2260a0f9c1f3130507be0f7898283eb07d44c1459b8c7a25fa2ccc64512fd165e31f897e8b2707a44b64583924a26222c0c927131115fe00489748abb24844c444f59252262222ec92313110b2e22e89888567073c2934257801212d20f5c8dd08ea2162022c04509ea25fa050c2cb01422d0c59c85bf167502862ae82b3164a07ac1598b250aba028412b8b1715fe0a7c28e8259053609742a382991522269c54941eb96222c540f5825681432bec0508afc8afb065c1248226828b05144bf40ad815e02b40d4457b8da614ec2c54579930204b407d815c889f13bc227433185ce0da41984577877a06a22bac0090969151e2a38aa485670acc59645218a4237ea2b9c5211bf115761598b2e84b30964568451d8a3a2b820edc1db1396077a1c7c985071e1c3c3f3455b9baa23b46eb42f3839e0bcc28c45599a4a203c6934557989609346244555983e2fec601455399aa1ecc66b436f930e0dbc4db83768aa30d1c232454f91960e2a2a6c98505ce0e04197451186c214440dd416582ca26022a5c937126226522a4c37513e20dba26ec7c30f8e0d561aa898888a7127c0f6434d930607ec0fa42bd930e0dec15cc39d06ed0a76092822d0445097e21b811b080d096e30a861b036909361268982847f08d410e423988a62622109c0f1020e1dc2107c6290c5606d2102c1c509b903be07785ed12fd034e39f88c90ef5030e1a683491325002e1078549040a08e41258b69047e0ae414e800b01a6084c12d8b4916722d2c57d825f01862bf459d8573159d030e56a8ae901862bf459d859315bd030e57b8ae515ea2c2c58e80c316610a7614e8b05057a035458c42b9857a035415c8b1d1666002c5a5454984162e4a107cba7174a15245ca820f172d15261258b6505b20c2c166c20b1721092e166854905662ccc12582b9163d15265a382b3165a2c945a28b3b13862ce2159c24b16362c6412f8257841a2c02125c20d053a2c1a106c2b30a92152c12582570a8e08322a5c25915a5152628e8ae28a8f2a842838aa28a7b315c0038c588a7332440028c928a57327c3a18ca08a4b35744208d5e8a47372c4698dcc8a4337dc23a8df48a3f385c0f48e188577387c0048e2085730a7458582bb0a3a084c573429d8572147c12c829c8a3f147457241ed83da260a28ecadd010e2b7a28dcccf19c6339466a8cd7199227d4660451980da019a28bc98505d209bc197451589c2161a289c28b055a099a288c7090ef5143600082a50a19143e3ce87a709f6142c0dd87b71329142e3da850a8a1b09c4133438b9176292445b403787160e0401b858a8a171eec0dd4509919622e2282c56309c21372281c7cb0a62149a27fc5970b1513f62b08563036913e639f88c9117113de29b81cf0f9614fc22344f190ba28f442f44e58fba2612039c98300e6137e03e81b889b726244908a4d124d0a0617b828083ef07dc4c1445f88be262226cc98912a2248226bc97f024a10640a344d58c8225fa184c309130d11d649e84751311134e2d6810f09a316e40dd44cf8332066c0d444cd927224a2265c40b082a264a264c7490e9606d2263c3cf079a06a220bc40d082e264a087c5ad021e16a2262c7df1309130e23783b908c901ce0f681f300e613060ff81b8897f17242e58994897b2214440887f110606ec2e285c7132912de6d688871b5d12ce4648745116d07760ec89ad03b9107e24a841e87af14c42c3439788c621ea0b1cdfd094237fa01dc9cd02c500e61f08920806f14dc4c240358e8a1dca014cbc317b1009e60782031821008e01b897f11a2008a012c5bb0b7a118a011c037004e009401a803b038a00a400180390046260c1eb898112fe08941ec839706e626121cbc397048e1142224c7e71309008e011898287c721d45208878829f053c1f143f98bc2175a0f2cddf03ca3782112c6d50dce08941b2c9e30439008e01b8039006a00f401d80270052008c01284b3130212f44c08003048e25fc25b816706ca040c1fc844f022223442078449089a06ea25ec24708a112ce0128027006a00dc4bf8981096600ec01483d9088627f44c344bb848e0f9225ccd2506a2349a25bc9810202091c0b344b38daa091c11243df8daa0f7a257c2eb08bd12b64928a3712510dce4c3837313f20dba255ccf91a19078e6b581e31ad911fe700847e8953261c17c836e894f27ec2304497877211721cbc97f0daa103c1cb87090a6e14c424b44a582f6101443b44a38daa15944b4861908061b3224bc1b50376184c0b441e783ce382a23fc1e71c11108e211898488f3220443f899488c7253c4a5899488a7118c4f0845a88a3087c4ef821a889f1b542b28588889b25fc36a861902d1112e4b2894f0dde25d20b4c97f0c8205a431f417b82f625fa224c719031621da202c40512fd111e2b0852682f705ec0ba863c888b179c0dd444390660dc61b88986888311cc21cc19d08bd108e19589ed06590fc66d683f11b5d107e0ce8464881f1dcc5228770881320544ca41e79c0a079c703440582aa056431e44038d321a5c0da43e18fa20f821fcc98710660fb64fe837087cb06bc10d43e38282)) (q (ReplayFast.packedGroup 6 0x161a334c10701f21622053c65d0cd100de1c485b7006d029605280a7035107c60f889cd03e506ce0d981b1056d1a7e47088c3117909e64c2827906960cba34ec13702720a0234dc989092a08e2348c989092a1102340c939131211d40ce845e8cff138c102467d930607f407a81f68cf712d432e867989d212c2042c087010a16a231bc247044d184e30b8613036918c6318863710b104ee094813b000d139e27382048cef03f42d1467581be045c2d14673930607fc03e81f08ce32524387885a8cdf184c1fc466d8a6e16dc2c5466b83760d8438c87a68cd3218442f870b0bd206ea0c5c85f03162162333c7050b851996054863a8cc71254250855c8cc308bc0548197044d197e0d484cf01b1197644188850375196e4bf816f0082051a32cc9b1065907de4c181f5136a07da01dc9810076058232bc47308ea117232ac619119622fa2bbc3bb0aed194e13782668ca30a3c133464f930a11cc0368326888311044c4464d836606c40d4464b84e6099a324c16b02de0da2323c0fb0b4519161e583c90351050e0a189d10289190e0b5816f0371190605883a306f118fe1e0863d88de119231dc247046a0464113454f8c32153a31cc9891272117231ac56d05650e561ca882d13090ade15a82b7035118ce38e85c28c5f34cc69a84b91a3233ec68245159b621452316cd8b1b45189e6c58d9c861f35f46a9830e8c4b34ac69f45d39a02346a2e8cd011a29173e66d8cf08b9b09f466245579962331229eccb1199514ae29e852a8a8f30546144539982a30ba167c2cf17fd149e5f48bfe8a472fa4602420b84162f62051c0a3176914865cd8bb48a3f028c5d7430d97362eba168c29b0aae337214dc27d0a72331a13ec27d05360b441868c7a84fb09f4659429b888e0a6c2e98c40888f0b842e88c2a85c30b842e78c1685c30b3c2e68c00859f0b3c2a38bea859f082c2938bda8417082c1708bc48417028c1678bb081470b0c1058b9c80cf073c051806b035a019a185c7d10a5e073c34a8545088d0836106830a84bb0834594825d0a462d02161c20d0586147c59541e583ca14822f6c1e50bd9175e2eb85ec8c4736a46dd46219b5636e230fcda91b7118766c28d988c2336146cb460f9a920c5a306cd231a71182e6908d388c13348c69b46079a4234da302ccf91a1d180e6688ce68c03334c67345ff99a633a22fec2e51979099661a82648bf730dc13245f9981630822fbcc0d184517d65f08bf48017002c5e845f380162f3a185cb2905850836185820d16050c2e57f8b168577383c15d42d99c1a0aea166ce0d1c2502860508bb8853302845db400b8142002c5dd424b85322e7a050c5f3059a0c2c16c80a104962d9a2f9c299174517be14c8ba08577384415d41e79c06079a290cdf30a4117b66f885208ae737bc2b945e59bda15ca0f2cdc903c9175e6e381e48a3b371428e45d59b86147228acdc10a2914966df8514862f356c18b43159ab20c520f1cd5703c614946b241e383c635ca2abccc30a7309f465742e599020b92171cc7f05c50b5e63e82d68a5731e4168427d861a14ac29c8c7704fa321a29cc539192914ae2958ca284cb311c13242c9988a0b2214fcc43053d14f661f829a861b174c186853d187a155c626453d8a7a316a2e9cc270ba3304c2e7cbfd0b9b2f9c2a3cbd70a4f2f04170cbad059f082c5cc42c3967e0972105c52304160b841678b5f167a0b0a105c20b1715148e593851f95fe2c4a12cca9304b10c66548825885770c6415d851f1c390aee15d8e2486330c64291851f1c35148e15d8e2283cb07946ee85231ba507960f28de68a3b14746ed85231ba114760f28de48a2b14546ec85231b9d14560f28de2862f0c5c2928d68862f078c6bb4315862a14946b3431583c635d2187c30f0a4a358a187c1e31ae10b96172830f04fa323a187c53919390b962958caa85c70b8c172827d19190b9629c8c9a85c714ac65442d785ae0b8c13e8c8a85c714e464c42d78a56329a168c2d105ae09f464442d78a72325a168c52b1949099613282d10aae3152168c53d18c50b2618b82c90aae314a164c53d18c10a7e18a829f0aae314214fc53d18bd0a6e187829b0aae313a14dc53d18b90a6614c82e501422d8c16b429984162e3a12ec25d05c60b441648b6084bb082c5c64259853e147412c829b04ba0a642a344ff8e9213f426481cf0a621f2c27f85268a0b096c26481b50a021412119c22f045a08cc28a897e86032624248830081b3074409680fb01b108fe092823e871f0e141c7452d839e14b429341e983d225744b645cb839e01a4033437590820dd2289c0010a2517260e883b701c2036228cc389006d140e0e78502899b071428243f983a20fe225fc1cf0106019a25ec4cd131112d643f8881097e12f2225c1d1025603f406c4303908212a2148c1cf088d0986004844a83430a3c148826081572624181831e810302ac0e7808105da068428c4433886600241d284b48963162450e858e882b08744ea822082930e1c0f484150961051e4bf8147138a0522230c4611311053e0a7897e8b8f11844c4445b88b62622003c0070df51716323897e864f0c9c4c245c380021bfa2e0c0050e7516d60f484b086ef0ddc4c345ab86ea261a2afc1d30abd169e3f289848b4b1f844c242678002099a2d1c1d101b10c9619289848653) (ReplayFast.packedGroup 6 0x2f3230ec8070c390b964038d9485c70b8c38882e5197d23961718cba91130b8c65c43159a8e0c52373c0b3111108f611e86e712fd1f8649c87e090fb032443e48e3845e02a4098863691c30e7c4c3489185f2261a3f9c73d0fe51c9e3a2872684eb09cc13a45bb8aca1ba42dd85ac8c6b1f3c31945338d1a14cc31a4677931224e449143b5876a0a3c32542ad855a2242289c3bb05d209cc28942fb878e19da0afc15f130106b60d680b305f612fa20dc391083523661da82f7051e1432467c4751212117a3dec7bd177d148618c8520918f254427a48c5816216aa461c3c5115b0f1c0d448a58d1e117244ec989098e0b2a44dc0b506e1225e2758778912b24e44c448938e1e25243f447ef93121f0c4a887ee91230f14146488f9a8a0c5202bc0570065223611882291325222e2778772911302d40d443a5930e0e941bb48878f86262243ec65d0bd2216a43ac97f09c2183a148c531052121c60d787388c7f0efc1e081a88c7b18f431f83bf035121be38786aa8a5714ac308480b9a5e078e4058d4303c5060e5de8183177d07c60f8898290db162c508858c90cf25142c948578e0e170a312ccd513ea335a187c625061d10ae4c9842b02e2058242ac989059627fc2e34837930204c441b435d8c5222d2149c72306b905364bf814d1352052a091c8e90525047e08f81230351024e04981b88fab25fc27787d4909f02cc15b44c183fa1302426c2f108e61192425c5e710b11f9e05487e690932624249819d08c1211e1758495098521164a884bc9087201c6c94837886e057241ac9e90655208e29b81ba8cef04b433b433f868227bc19f48219272206240fc6d501be25fa40ec6d30a76161a40dc68f127e24aa40cc85b144a2182390c7210b85205646888be8f271e4c0da481192a224aa3d4c55319bd1e0e24984a10b0106363bd80f9031a06ea32cc989035e0c7a30bc82b1066261417383768a2f0ba413786590a2d13462db84d08c1f25fc2f588cb0b2d125e4c4846f092d17be2b3858a89cf15bc30b850109cd07ae38281ea864b261419289f7064d156e4c287830b4914ae3d4860e861f35e43d4830e8a2b156c28a45258ab614920f1c7a903c50c6618c85ee84fb1c44295425986321c4412c827d19950b5e38882d685c30c6412c82e1185d0b8e38882e28bfb1c442fe429986320a62125c3190495028e12c83190145028618c80a085370c6438882590535173612c83190e221732167c31904b20b3a168c25906321c441688cf08a3f096418c851e888f0c6412c8446901f096418c82e11851082e18c825904150b0e18c82590585035618c825901a917d600585f48baf156c2eb41e58ab607922f6c55b0bd914762ad851c8bab156c2ea461d9af21872308cd790c210c563d48314862f1ea46a58316901735e46c048079af2360a2b4c5690ad606d2401c8310b25200607f85a2807b051401e814a8fff04ac09781a88ffb04040fa47fb826e04e40d447f9804e30723fbc39f07b91fd60dd865d0e3221da3f9c71f0e4d1fc63e487cb03691fbe49c858286a70d4c04881b88b8b25fc2e28a2509a9057e0af89d702cd0d4e1a9835b13251fae15282a903511f9e11784148873262424a84388a9315244c345bf967616fc59c47e595f6159c57e420d930a33f425c820c87c719741f147e38cba217a3f0c1b50e0e218a3efc1310fbb091c11147d78e1a06ea3eac6e10b2d1f4e12c831904162eaa3e6c981048e1efe08081648f7b2ef439a868512fd0aee0f385e508fe0aea3ddc20f11691ee6054822f08291ed639f88b88f4b261c153838907db0fb41d745f3919222f2005c3190be61ed45d487b30f4a002a3dac29900151ece39a8b9486332d6c0778b5c84b3096427983188f53353c4198d4c8577385415d47a584960282085c42f080d04264c380a90df9014608581090b51008e028802300651e4e38288588dfb1bf44c3479180ea14ec19646d18b7213ac3688a1b0b1116f62dd85bd13291e0e50e84488f0306ec27d84d28edf10c420346d98e52232436c873a8edb1b8427783d88ed71c8c43e47658262093e12784508eb723340f447579302015c4c0843d020204bc0ae428d851a099a13ac275119221623a9c03f00651d3e4c382af06df0e7c1b7474d9272261237dc3610df606ea39dc36103761c2c3bd473989261192380c2470e010fc66da8db707e2366c6d0447d9b4236ca0c0cbbd03022efa20dc41b04bb11f42da420d9a0a346469740d5841a035412e4737977a1a0c5df4735977a05cc5df435f9a4a0d7c69347339b1e3682398c71b03751cbe16682d88e5b11c4232472b8892044c26247298e1e232436f47278e06170a158c2b1055606a238ec1ab035a06a238ac4fb0f411c46639871318e917662ec859c8877094421d82568e13347469947018262086a1f2c24907c91bfe1b081bb0e2e1e9a37ec38506e11bee385877681e7165c07985988df31c8c47487a68def09444c946f5930e16ac4f983708de72fb460146f18d0e166a376c36103761c2c06946eb8a5e0aca36fc85902ea218236ec21b13a6088236cc8c90e1e03e63b980f90ef51b4627585b90b191b2e46480a68d6f16dc2a185ae8d6b26240d186b388e60b2a358c41304bd1ab64c2870f12921312355c4ef11ba1dca354c54505651a9621284068d4320ac277853b0dc2))) (q (q (ReplayFast.packedGroup 6 0x215c397883d016a260c1fd822d0fca23ec4b4863913ea260a41ec72f05f22622397c9810e5e08b44c187e5832e1f7a397c857107a24e44b4872f130220f442b896911d21f9433b87cb0f92083c434472f92561f2c3e4820f12d223a4434435f83ca15cc397435986be06e469283591a4d1f9641e8983094225a41fd88e9122e067442687e510d3232439f88be8fcb10dc3f2893911d222cc4518a09110a21a44e3882b0e1e2812504c70f10c1208e3e18822907b0fec34d89828aff20f42bf4a0781961e02502c72b06c123ce6da8da111e60aea500c70f0989215e42b898093f71c344d6485790ae27ea4ffc7070e3e170a4fdc1a5053a091c4c149f78ab60cf242bc9f711d2215c05f88c913a927e649481f690af1a5c34c84c908061c7c42b4185830a271a1e3c0df078d27de4c482f907f61a6c4c145b3943e16ca4fac305060e0d1c06f865e93e7037c2d149f189a2162a359c98905e21aca4f7c2e705bd1fde47d87f68fcb1f940cb89828fcb1f9414e8981048e260a4f6c86d0b1a13cc0a249cf939e06ea4ebc427086a2782120c2670dcd08ae1158241044517362e685ce938f1e8c50c87a6936f08ac12182229263140433f491f897233ea397c16308fe1cba48ccd9b1b4224c22f2c5e508fd23c64e38986901f14ec35089d102891f96478896913ae1f243e5820f11d21cfc46488be8fa726dc3f287d28b9f24642e74259936e1f9448f825885c31f944db82e08c0b246430244ab923212aa051c7e5014517363f289b70b990b3e3f289b7059d147e3f2851e888f1f944db84468beb1f944db880e84171f944db820a81ab1f9406a4029936e00a20f3c9b70be9002e4db800b17c22fda0b1c16303cd11fe0b1847e93d3246467a49e7936e2f7a4f2c9b717b9278e48c8cf693c3261c117899307360dda4ebc98711e2275c34b8699132e25a447488c9117e1fcc10749d792d20fec4eb89db88ea11c422e49d78cee0be420f898293ab25a434b86990992274e10788be93a320ac27985868d5b20ac35649cf8e3219ac50c87a2939720ec280879c91e30fec47849c98e4621ea4dec371137a0dda4e3c3a309510b462b2883b0d6e1e0214dc9b712321f9414d85cf0c4a0b4215dc1630bda0aea4e2c0a9130d270e2f188ea8a7314e414f49238d2e248a4e0c8d3116d22964c4893b114926fe46488b687530ea412b49bb930604040fb49b9893e260a312c6251981058e0b189828aab30242aa4779931225a42c042138b16284c2c741078426041c5238778823b04744c040e181c2191a4dbcbd3034a2f523fcc98317f6301c3fc49b3931211bc17882ca9363262417c84951315125e4c482f1092d23c64c481a311e1262e4c4898b08b5263e24a898e935f210c6d249ad910621824d4c54704f9019e04182ed00cd269e2e8830e83bf13040dc807103bd2696441881893471c643d149a1868626d41a2499f81c603624cec83306ed266e058870085871f94161494397de300c4a144af892a12ba4ccc985105614ec27249978e8a1d1c0da499180ea075a220c49505d611024c7c3b905f21cb24c6c8c910c1262e502845e8d1b1a2c34681b4858716fc1614637826218da4bec403015e260a4bdc6290b3925e643b8a4310f125de07780ed10b108be1be822e92eb0a7c60c8c2c92e701e40dc497180be07b24b7c20d03c517260cb822281ff03fc2e4429f923e0a7a13ec91f04f90b2648f82c88bf7247c2fd4265923e099214dc91f0535173648f85cc85a3247c168496d925a16f22dac2e905070a0c133446b91d222f2037c5770822101a032c06f00ca052a1f7c4b71b6902be123821a80ab02bc02a8032809311ac2da4047808e01240f6433b82020fba026c345009a0cea4b5c38105ce0de24b2c22d0c6d256e277897e92b31c044c14957905613bc2c34583931224fc3e1858292ab11c424882f9034611924a6c4751276075a4a3cbbd0d0e2efa4a1c027183124f623685b4926312dc6d948239272204219ec33d1309202611e824d04450cf6411833c8ab72614404855a925308040fd8992924f04cc25d42ff802e004417f452d8a8214b2492c6930d2a06d2491c8fb0ab924864c0824702620e323f1c7e3142219b248fcc3b047a30e2050c0a117562eca48ccced11f633aa488c56b0cfd1bf617886fc921722144c2865d0a6e0cf22bec22d016204942be43c783320f1c4004285850a099a42dc85b1476217a2b7c981023605722b6c56d0ade06d20b8c17102da264a482c4031255240629882b291ff22f451688b491f304c41134365930e0b9c1cf88f8843f0d9410f48f9930e0a8447c4637832e18da409cd2f1a62156468885d081d325fc27480e88813204c20448fd8bce166233cc679037523ee17e89868ab71c342ad40e981d21712266c0bf099908be1c38992843b08bc054821c91f30e041bb46ab8e0a1aaa42bc7f110ad1e9605487a48fc714dc2db858c8faf24e432e87e31042179c3eb48f7878a0f1c37348f39b6614723b2c0b10ec9133612d84cc865b261419689b1065d23c64c4847110a917de2fb8bfb180d23b6263845a91d724ec42c41118b1204442c348078346089a388c4751272212230ec011002e0a04145839f0675039607286468897038c2254611930e0bdc3fb4317862e187216bc3170c210a7e14f82d685330a645e540a18142) (ReplayFast.packedGroup 6 0x16724e4c47512720b2a16cc9511391058e0b182d8947f1b9c51a4a2d86061b9c4c344c58a62131240ec82b09c62072515c0d50619285e67189e689230be424849e3868e0d523eec1190fb924c64d4853c8923124422d47a5823216ca345cd1f1a65185e29e855314190cf606680c7067912a64c3839f095117f630b89868bb71a2c2ed45fb8e82158c498444b8f4a261a0cfc3b7033e112a171c5fb05c50b362fd85fc84cb09942fe416382c60b32302c9e30c0927be4f18d0a93cf278c68442998532279a050c0a113cd0b2661982c893cb2f244f244a18942260a396c19d0e5924164b48904936726cc4c445258a4a26224bec1a512f923b6476898885c30b844c345838b0626224deca2d130d263e0cc8a16922b24544c24815902a26224bcc9ef130d19e647486788c671f04319492392462622220c441131112be257898892ab06744c749438766255237ec6fd130d133605c84cc90fb033443e45178a2e2612471c19711c51c9e51589868b9f0f042e740938842024a356c6ad1309041e4de898681e303c408345b584d616d2273c74109cd0ed63e4872685d30ba41da456d9286260a2a3c56d041909f62a3827c828325e40a084f0947b11c41654a39896a197429b821290cf20bc4334a35823225922fac5f504f928ce4c1849503e528c660c853892872fec4a145c1866a19742e081ba904725a441142e185e20a2214fc2e1053d28be464870f10b1172611685c884931c8c124471b892a01ca2d9c22d0346088a2afc5430abd134e26885b309a5169e40685a6805300a42914547859e009c2a3458392ba24d427a4525924a160a1afc5d50a4a0d7a2e0c71b0e1a1702516c2a106dd28ae17c8572919b037c323404380860d12371c95d119a1b8c40147538fd61d4a2c6c4d109fa163208bc39b1325038608b80e08e3316f410941858e32061443d45ef8dba08f42f74a2991061c6443d45cf822e173a512c989035e262a3fac0d10196033c3fa4a0985ca36922b9c573130d26ce31f89b28a1b18fc28648a39146161a4f4cb9712fe26045d5873514111ea63d489e894473324506411d91d213e408e88e914661cfc2f9411d823a23a427c411d9306065c4bf822d023a088c1238980943f25a4474873f0be523c617380c3068906160c78184869b260c122834c815b261c05688f0943b30c41644651930e0e8c05882810a910cc605a82810ca108ee038833081270e1c11d4043809a010c0494a1b978e279245dc8d31175194605986e70fd6194250bc0df1001284603e81f8941b337c4f4427f84fe1972504c30d005127764c382f906df0dbc4c348bd917228cc45e472f8e7e1cba0f7c9dd03dd28060148bee93fb00a429349f585ce137e1b484de8ae70e8c058854888ff15cc23f472d892a1cb24ebccb71991272e173837692f7337c4f48d04923f1874373491592722802487c70f131921e604181a889bf0d141a0828709bd20f6616829e90370a2c133480f8da6203a40ac48508d2117a11dc23b12791cb631f872c888f111c13e424f8162093a3cfc4eb0ee91cbe39788e9146617ca397c8e909f10fb61f689868e0725a432a456d9a0e3464409891f1a5d08162b681b50a02081233cc9690cdf186407945db8bb617c44bd45cf836203822abc9490d9514ce0da84ff8a8a14ca251c96912a2206a1ffc5570b9d0fd6381872087af1c3443142498992272a072c0e5032e260a072c98101ca159c2b287011305087642b89fd1079039641580e480e719f403940e593021cbc4bf80e50daa08f43f2898283430924058821a829f13a42dc84b081cb261c072819713050396072898081d303a40da40f38e7e2052074c1c50a09039650680e90f921f2c47d89390e5e25fc46583fb07fa0ffc47483d7141219bc079897f14120ffc10e87cb0f92096c49c88cb03d223a448a890f129e22fc4c1867b09921f94380824707f2053c1148231016a17c427480e481e70fd44bf825b119602d428281d10bc21b9c07982670cba06821fac70113050f5e4bf825b12d221a2074ca0d12721cbc4bf88cb07fe23a40748a0d12721cbc4bf88cb03d20ffc4a789830946087450487e50e02091c33d8229046202d41fa872f12fe13bc1eb43f58cde285c07280cb09fd03a6508866f12fe0ffc1fa83fd07f61dbc07488b1097a263c4c140e991d22844504821d1272232c0f489830fca1c04123898f045208c405a84bd115e258c4ff867b01d221e4072815902aa1662072c98307ea0fec1fe83ff0ede23a437681bb0fea1c34081886303ee0394100828113ad19be50489fb0fae032427fc5b90cf1128e1fd83ff141a260c25089390e5e25fc46588e912d219543a4874b094627541268639131e213433089f509fe1f5c33784e9029d19e610e8a090cf119a627d86690f3d285e4bf84ef11a205a250ac88d044d28464b4865512721d243a58904941f02c4478431f85f20c7a506c98713120fec17c869b1305282e1218229044528263f387e2940b134425843d79166186430d861513fe1f9c1eb81b493eb1c3c39549178e1e1392131c97f110a179c4bc815904c503a64bf80e909d203cc10285c50bc204140da85310b210f9605883e48e5f1cbc4c348a381e2162a397c9810e5e260c1ff896490af20cc1b8483d90660eba319c7070c650aee28e82ba8d5b14ec356472f9302)) (q (ReplayFast.packedGroup 6 0x260408d843703d116f611e82350b0d16964c081190b49160e4c288350651013e02d804f065115e62b383dc8a830b0c18c8bb3143615b2288c9810cfa10dc4c189850af203ec02981f706d2130413b832c878f20ac1e3427f8cba09fc27d85ac82eb216443081750a2114ce3d8889689cf2fec2fa44d59076150c402405583520adc02a44cf8aee133a1ffccad07fd0ace2a082b2883b1c7c333418180da16820bccbbd177e26040c0817886df1cfc474818e84bb096c45f41e982de014c01d41dd8dce1c7405741958db624cc3ad418f8e4620ec3ce407b883a097202bc73f11a6104c235402380460abc4c340239032008c0c7882100ae2064011818f1042261c2b887f680af0dbc3504025905613bc2c24023930e2064011818f108a1b542b284ef0962262434b882b03d214cc27387f08047186442288191312063c02b84db0daa159427784b10dae0ef41dd895714b6117449a802511ae276c09880751306065c51f81ad0dce0e4c03d857701de001401184c103b9015e40c8989032a063c42285650daa13bc41584b103d220640ca8057031e159442289830dae212c36a895709de12c426a853283d3240c34c86970daa186446881e9132e22fc46f802488a7260c08084528a67262434c86970c3223442c1899709ea22fc49788df11ce16f226ac81b00ea262434b87f1038a06b40d44195903226240c784370dae159442286d509b6260c02b881b1096255c277882b11a212c4299802514b611743ec8619109629ec51f841109aa06543b8484591c6260a416c19d1305206636b898712aa260a36bc9870dae2112240c70d1349052624081488daf1b542b286d7105a262447d89bd029e0e7c46588190fad236e201845c908b20b44c48939031e211422e481b85ee206a244c48903e922b60418a74905f232c24d482d930e20b41e783cd105d21be2558606905f1b9c254482d93ba20b436b898703461c1c46586d5029e0e7c17c8819027520b62b884a89033159436a803706ed1bde46d88668daf20ac46e870f09de103a318c0f503710ab615688ac8b4b05c40b245338dae14ca278c737128e06ea24dc5e7110a13c2121c2430ded063e4c3818f12d22622222c82b10dd063e4b4818f079e0abc1e686e70951063e157839f05f21d3c25483770ae220cc36a814f0fc60be453f8a7d08ea232c09d407b8aca1b540b4807a8277197442f89fb088901ee36a8a0480af015c157898680af261c24d813b077a0e7c03d818f02621b9c1ee83ed05020b0402b418f8e2620ac27788d1081d04ee416839f14de26243898939103204ec471898282771b542b2814f031e2694442887f0cba134429b87e3006e12c441788250c6204ec47d8376827712f423186e902760d942d2482d94de25a44c440078dd21a14003418f831e13bc258449b8936261a410c9890d1e24fc22e410f8b5a043c13f449b886e126c41089eb1501208653789890e2620844428883133e1c4c537898910422a0c1b784bd10ca20b434c8697099219524cfc6d50aca134427784b090d723a44ea449b94de262441686990d2e1c4c24d482d8c32260c5418a6f13121c4c21b886b105a117449a892f1502238c46989eb0826136c36a882b09de253c26a844f0ee206542de484b8332267a267c1a9099e267a416c86b086e20b44f58a80905b23ec1cf837711a220b4277884a90d729bc54189890e26208449c86770b021f2c435886507f2265c32a4a85905613bc207439991ba17841cc4a8394de25a44c441dd83ba076403a8956950304c42034a7b8262101a0bcc179037129ce03d88ac9053232c42c4533905214ca425c713081d211627387f30805164e4c487c31089063e277882b1272237440c884b0ee2063c268453392be24d42c9449b905629ca219c49b04aa10ca16ec1b905ba014c16d4135863a14ca096c135025919ee26384068b8b1ecc50d410589d212c408285c4896b19ec25a853710d929be5378a7b14fe0be44c34a7f88e20ee453ec1a3059529ee4c382f914f6261c15784a900f60f3c3734a7b930e0abc53d85650daa068c4e48a7d073e0dda53ec14f0e2620cc336865d103129ee4c382af13b929e6246899294ef212c0c6427f90fe220413f45a98a0e01642d44a439292290a53ac983092604040f647fd9306124c3fe471b8e36260a538c41904bd29be53789868bb317c42ec4a6f85f2260c53782af0aca1b540a78955119629c2096c12d035129ce27788d1132e1dca538c39f0fae0ddc41987e294df0abc4ee436f91f60dba536c73f13a723244e94a6b98320b2245ec8d3117929a6464873f1179207627585b90b1115ae2b5881c94cf08f42c4499994962662532cce30c09298e48d85f294c31cfc2f94a5d92fe08b452e477d8e1e1df252fc217016a23b240dc2ab10350ffe660855307fd2976076814a94b71b9c3fb4a59878e197252bc20113c1294e4bf8a530ce91fb639e874114850a7e5fd829e88931c943f68344831b1cac0c68448941f283c4c34a5586c219ac27d8362862b34bc18a4a5381be054c0a54a518dce12ea526c4d10425235646a887f10c1172612385c89493151c18a4a4791ca33323f4c8d30832104c430885902ea06322d3c5370b4d0f1e29b880d0fd1048609083c6948b11cc175841e948706d42f188588e0f11d449c88548bbb1c1c390459d8bba) (q (ReplayFast.packedGroup 6 0x1a7c1c588ef0d8220d410788f30ddd14e64c48969130e02c44a8899f024620b40ad82d10d8224d21a6c4030a020d32259c0a9130d02fe29c88550d8a1b1c05f84b30d19035e4308a2710b902fe29c88550d8a1b1c47488b501ae02fc1a6453990aa1a3c4c483cf079a1b9c4c342cf859e009c29c4855930e02d4059872f098e262449d89510ef109fe41d827f05b11f5628385ac8ddf15142d7457f92a61bbc473857e8b1f264c4c4436d8992201a01ec987016a00f4059863f131225a4474857714c10a0e2dc84eb0b1d07861cf89f4811b225c0fb402d811a00b40d4403d930e00f41b68217070a19e410b803d130e02cc141897f03c22602141c2b70e5d076e29a821280af25fc309804f91ba17ac3ea403d807a261410b804f131211bc42a404f930e25a401e89850432085c10882e7120618644c0897f03c21b9c139828300ae013c0ed490392d224d2354c7d10d510786070898280e311bc175849508c9013e4c2848301da01c402781e08a9b09ec2a64901873e17f213cc98505ce09e2407c41101ca101a2afc4ef0b2d13062db880d0abd09b606d84b083b7190c52e403d807a261c05a80b313060be439641458fe206d44818900807b262401e867912fd00f64e289871302085c10c898901da28143738969016a08542b88211050228844078679028a00f4136898300e6130425081db09b601d435c89d084db09b41414a2192d2015a502c6471305038e071880093db29144c149eb94761dd2456c8ad130527764c086491355276e42085aa931712844a8898a828725fc116814293b3065c0fb40258d421b8429d8a21004927564c484a10b8e06bc4c149ab930205944d581668f73068c3dc49bd8c3208240578980933f23a45144993927611724b9c2a7150125c646e866691eb109c21a899291e31ec41b148bd930e0abc254483f946a260a38ac7b10e29062e2f588cb031520d636486c508b91ce623a89390e720bc44c2482d91d20b62151c023054625fa403c8e911691fa605789828f770a8414941ef83de07b205cc0bf017223a43dd47bf87d605723bec8e90f391dee0f18773897234ba3b1c5410a6a0d82319c7490c651d0641584ef11ba1df2395c22d100d1c6e416871a8cff008c4bf463191ea09822e5c52f0425098641f82608b43260421887be8a8318c43bd44858742095a1cac48514f10e3e4c483e109b10e2608d876e83b3120c0ec4385947a262214cc7410cfd08fe0138982846b159429b882b0b6e01a627786d50b2101164c383cf08b20f3422b80a5008a0adc11a85ca808b01a439f804480d30f3c1e680a508b2115c11f81c5098e01a414c423f8f921f2c48d83cf079a02941dc84590fe20e644bf892f047d0a6625f8982808b01141e783cd014a116422b8371072a0e1448a80750b4208d60418982808b0f3c1e680a508ae01141e783cd0352071405283b908b2246c3e587f10f920e644bf892f047d01161b88389072a1c3c14c8385077224e41c78389079a0e54387872b0ff601144688a76808b25fc1ca870f046a1fa4022814501de28ba14cc8c90ee505d614c8bbd0142092c5cb8b9513b22efa07cc0f902e900ee01d8980820b04144bf420b855e20d2096c20b0a81015609680548daf082c36b46ed8daa1d8a062c0c50dd9092605c8248869b02e41a6432b865626120cac83103290a8e1518a709177106445e45a78b4e2612248c49113110cf6067833c90971b9c4c344a7883222ea1fac7c107e9128e3e184a288b72624253845a88bb26242c08a4f08b912b625689888def0ef442546e58dca1bda3f9c7c90fe51b8e49b86e289ff1f1427f437590660dd2115c1af0455045e08b88f08b0701c42c148c7918e26224b6c0bf018a26244a88038928b006c00c8178803b008400e8178849b09340f64277930a09dc1a5832c8b17162c11e89ec92831c74380493591d221a2497c8e914d90bce1b489a080c30adc04182f2805f02340178060856714a41594143828625fa488c93b014d0526118814884df09bc4c2406380c625c2436c5b710d9240e043845291e724cc4b648db928225144ca42ad94e60ab246bc8db1311225e0b287d912e52116465813a821b16dc08685b0907b09a414147478166297a15dcdb31bd20aea353c5770d61141628289690fa21f3c10788e910d111364bf88d109de11322a1cd870e8d14163e885430f9e06d4353897f038a14123b1c23d0fc91a9e6de8981130604c42e446a38d4e1a8c10945439302260c3e887cf0a851bb64bf825b11a21bb22a1cdbd026217243f2897f047a096c46884ef0bc2165a1bdc0cf0a8507f61c1837b02e105ae3b183610ebe044208ac1fd02d604523a3cd8f0e8d150e26881bb0a8616c241ac8f702152066347893b0b011dde09888f70edd1d1e6cd84b711e509be13783268c1f25fc370860e8ddb177c3ea43c5878a09aa0ecc07103b10a161b0873f0f3e1bb2135c26b050918c65098776869b1d1c1078910849323a41244053930606741a6403b8076059402986308fef23a447f47d982ca00c40ae432b80e20d3c19547718bd624ec0c545a98bd624ec42f431b9302260c21e810102ba014c2d484c1010e0c6a3adc98905f228922c7c4b10b1e162403a8833064d189e38287208a2b189c28a46d78a8220f2333c5eb11d517d642d886111a603bc2f5814a83d3) (ReplayFast.packedGroup 6 0x8542b888e9049a1cfc0f083e707d60574283879d00b2134413641e1800e04f4474887302061cfc381897f110622144b482150ae20784058898683c313440f0426d87ce0fac0ae8507027d093639f8969000e261c09e8885110602c426888e907d221cc08182150ae21c0c4bf81e1919217cc45f83fb0ade1b043ea413d930e25a4003813d11d221dc47b8a60827b26040038039007a086410b8215020604f4474898703ae26140f0896907f629820f0c15d0fb2141c1d589830cfa07820ebc939121d04fe2d685b1010e093209ec00709420fa4474887a800f26044c38007027a25fc09f898303ae085c4c1814b12d200f446482f9092a119423a8473130a20ac1da8729125e0a1443584f683af075c10b8983029625a41da834d0cee1f2c49741d7930a05c601c82e7042e0e7c059838f0dce0ac440d828b13420c441bb41658cba06ec385898c827f04f44bf80b5042e059409f828082cb001c10b8039054204f44bf839f043208441bb837d070e260c09f86e7029a206c14582bf058226842cf864306b6013424e8170827f0e3c4c1413d842e19e40b240f3930a0e041738217042a19f428883690a2e1b9a003c217130e059400389690c3223a40794077919624e4372814f027e04ec41284f708f213242f0885e800f23a409e897f007a085c4c380a902ca25a410c82150386001c10a82170ae2261c0588165027a070c4bf8219042201dc4f9814c800f1cfc49a8a6107561b14283815d02ce001c32189f30dce00042da892f130a24e427b882b0db1053605980b50dce1fac140883c810b2614173838104ed01de0fb897f12d2190c0a68077037201042cf88bb094e1d243628085041d070e0fb81ff130502160fb898312fe25a4321814d00ee06e4020859f094e1b040b3850700a2021433181ec82cb262418f8982827b261c10b813d0206261c4b488e91306040407d88770fea22140b286c1126905963738001016213444b485710f0216bc29f892e827b262418f898281fb03f40b2813d0b45052e18f8988827f19b43eb40ef922216dc0ed400791d20eac2838431007a09844c18219042e08541088743109e0fcc3d380fb0c8e1ebc3d587ad03ee059c077881f040604fc418875f0eb2216442e88f308f2001c529413f94a6237409f84ef089e1294268405d89f623c201cc98300ba086410b82151302075c01c898906aa124c3fe85c70386200417f884a807309b44b481d70072086410b82150ae220ec0a586bf0d8a1a6434b82d10992001438b898304fe0c6c3be414b930e25a44c181d700ba085c0a589690fa21f3c10788e910d1052e4a8838880f301dc03c814a8713157439c892a851b260c0808a7503da12842ae427f8a0e23a41c688b484db02c44c341d7930e09b402e821704fe1acc0eb87d10f9e083c49a41d784da01744c18a4504da085c02e86b312a202c413f857109ea136449986bf03ad09fe136805d042e25a4359426d84fe032c4c28571130e02a4058826d1046260c05480b104fe032c02e89850ae209b43f78217063d09fe4c28039066a260c02e821704fe261438389850ab61f0c055427f8376261429b870f1056169c27287c71391076e36981da821722fc469810a82ab05544c0427592c21b6c433426b8abe25fa0efc9691311071e07587a681bf03bc06f8596807300e44c14155887a05720a2c97f09de166a01cc05d007a05544c0805d0432085c10a8987016a09ac02e8219042e085401c880103be263c4bf40398ae2085c02e8987016a00e405989810432085410886e7028a25a4347893b0b1e1e0c3fe81c70aa105160a286290d2e09fa0a2c98703aa05140ef897f0e5e26042d082b7027a0e22135c98908ba124c400846103861ff20aac8850e4623a416c887710f605544ea847510b5077e4b489810a9e16840b9813f0a7105160008987100211744b4898103be1b14315820f028a0f8435489850cae26420efc987100211744b4898104ea077c2188a1e83bf0004400845d130204043ec81df130a13743888951049224120efc2ef04d6077a13ac743056a26fa01cc21700ba261c4c0810103aa086410a82110eae10f44d587d902ba05cc16985390b3a116c4a885fb007209d425985e91002077c177826b0dcd09d64c08219042a04044d581730a7210f40ae82d30fb21d5c0ea805d042e08442ce84b31002117417786e7051a09ac13a893b03bd00e64b486c50c5218ac01c45fb89262132259c13d0ede1cfc2598969137d16764c2805d007a1c44394453992fe232c30c86d511f9116e4c4849308b512ce4c7845d93c626221c7c0fb0ce909fe2f8859c82e705cc341897e83af20ec31886b711d209fa05fc83b0df1017629c898912d20174362893480bb02fc413805d0a7226240ca873f12d212cc10b857104221174496894d00ea1aa42bf896d13a6237c47989950d9e084a05fc539131225a405f847508ba1a5c41a88c70bf60f8205fc539131225a405f86c50c5218ac1c740bf842e084405f805d03ae01d4464873f0a7226244b484b3043215c434f88bf0b1625442bf88df11e6117427a86b90d2e0f8427183d88d3f0fdc4e04539930e02d405984c70e5d09b62dc80c90d7e1ae413684d2898314dc260405d930e02d4059805d098e1cba02ec9870162017437380010ae214e447b898912d220ec464873f14c2))))) (q (q (q (ReplayFast.packedGroup 6 0xb1606a8318857f238c4c342ad92d2153a155c501099903de4c18bfb004e03da151c4a10ef10a6622c88ad0c890a2e3bb88f8851325546c3410b82161f243e5891b125d042e0858981023217244c1428591d217ca13fc82b09c616f2085c97f130e23ec085827f073202d4059872d130509fe085897f0c2a246c4bf827f050a068c4ac8980850b23441c54281820626044c18247064509fe33c897e82171f2c26487c912fe246c085426d8e921c82133c6b10cfd098622b837083672324475406b930e0be437e81b300d50976469841312b6103a12bc43504ad09362e988128433145423f4215930a0b9c13b420b9292245a101ccfd130a174c3b941f5927624440dd8a3b10f9071e0e3879c81e313ac0788584822313bc08841c38e6a26020c6c6df0319069e4c482f908bd064e009800d05de0a22087c017001e004c4c484c7021d01ae15a82b7014a01ac25f4171854e101a0a8c84106ed03fe38e80ff0351042e46888e904b903f62f1867081a7237424d40a98232093a01ac8c90e0a00d2046c7450c4d022e4c18197040607d202fc7ff015d013640684d4807720cc37a402d8076013401689ec8077262402f804d130e260401d898280bf19e44bf40518da203ba026c0070f1e261410b803d005a1c1c4c089870152001c2b888c90e1e243c4fd88d51102018c35d86bd0db61b3c45f88b7034e0a8c4ca81930a81010e1b48583037100ee0b8802d805a262401d83cd0e5d00ee016898900760f3c397403b8dce261a016c8e914d20fec01680b3130d00b6016808b008600b4143805f0075010e37389868077086410b821503860232016c02d08aa128400388410072260c4da8987008625a40168455094201440038219042e08543ca879910e6040c0e1803b130a0d2c0464043868623ec173874d095900ee003879b0ae2136c25e86970d8a0a643f8402d930e00b44b486bb0db61b3c02880070f2a1e643c78261107202e446088be805b001c42080390432085c10a802d119200f449c80a90ae227ec031402d930a0b9c1a2834b130601344c0808d0076017c0a880f5008600b416d40b988f20e5a031c82b0e1e19b440e86df0375014610b8051017225a403140b980a2085c4b48491130d018e4c480d3079602e2028c05100c5034e00b801113120f2418040b98dce261a031c0070f321e3c4c386e714d2260421e8219042e085415788f70416042c30c80fd12fd01460038841130e00e417b8001016a02cc14a80d307920ab41f383eb07d2262430e804d068a021c0038219042e08542b887d900a20da4474878f00c602e44c2835d0499034e4c3800710820aac01c82f706ee20cc10c8217042a206c4c089b901a5093628181b481a710f4389829510820134047805105ba1e240694049846e1084024424b930a0bd432742418bfe18043128ccc841b0b0c1864155820205520f6c73f0dfd076e1b0879f0e75075e385888301ad024629987b109d627aa047c08f01220d120b7cbb31435059e4c482f108bd05860d787dc82a725443e1892a821f2624326831e81ef301c60e405b9982154c511404b8096016c1a040519302008407b808c800f260c00381db00a22904087414d898e2912087c9690cdd03ce17382f280a301440588986808325fc0b7804109ad0146028872e80c725a436286990d2e0db2028cd3b175605d4005898112fe1cd45cb824b1766286c5f985f7164a03544f48bef0aaa261c0548b110ada0b2417185bf016602d40038a4103b618c401e84b7007234446c3857100a2131c47b8de91b362fec16788e512d20fdc2a98869032a232430086c10d7601e40778059196e146c30280630ae200f40ed8007148225a443486c1032a18c44c082190a7a33246568cc10cb61e5c079810f03ad018e50689ef1a3a1834317852b111e187c4218da50a86078c1068a3903ad01665f28027088d01460ed89690e7e01444c380b5000e29044bf81db13021c9410c8217042a0844434819511921b1402c89810432085c0a9884e80b3018c31887850f5e1eb42dd805880c7054c373828104ce1c4c2a08419058a053454080630b3d01e6063807882a703ec4f94051930e05841b5897f000e076c4c08219042e054c47d872504ce1c4c38f8a4110d2274c46486c10f9601444c287850ca615020a9c8cd0dcd018e0a9806282c3076c47d898112fe261c003871f14821c9401c8219042e085410889a102c225fc153841906ee2a040328387070210d4213898501ca0b042cf816f02da0d4a0b0c86913a6232436087cb00a2261428387850c92059c0b0854101f60ff4389824083b7262439781db130e1d1c24a898283c314ec2c841db93120be44c340fd81fa2602015c8c300560e3203cc0c9140d019603c806503ed04fe26881da827b0abc48040eb87ce1efa02cc463132a24b44954007800e261c02c8989016a02cc263872e80c7070c32140598e7e016409e88650942220c4428969000e086410a857100c603ac058898681d7220c4428969042e08542b884d101d6017c09f80390ae21b04126413f919222fa075c1ed027e021c28385af106e0782031c79d0f4e141c075865d130e02c4268826d00be018c0ae808707f607842d7426d816215c4373800113a624d429f86c10b5d09362d78987010e247a0f0c6c11169016609e8883110a26040038219042e) (ReplayFast.packedGroup 6 0x10644b989691306091c14080570422085c003804100ca210402588fb05f22292025c983009606e4042808f01c9015e51a8982807709ac4c3897f0e5e04c44c1824701221cbc2b28057005a22f401d88fb05a10246330893b0e5e159402b80cf01a2024445081d700a213443a880d90fd9024602b80cf01a224ec397856501de0244420882b0bfa2614173837505ea213a048c09103b628ec053403b805a23243a7803b00a109ae4c3898905f219644c14195805a22f2077c05d019e03bc068826a80af1cbc4c182bf130e15944c1803d05fe015c4c182e70e5e0e3c1c8893b0d1e02f401e873f00d21de40ca894b129e0f6c1ee42ff930a1a8451a897e80af0b9c4c1872f071e0e4405e86d3007a1d0c51a897f01b6237427786c907e60bfc4a5894f00d20f6c2d588330842015c2c343db90820e8c2dd83db06c50cce4c282730c960ccc1974411893215d21c6c41112e5095612a84848593002c1644061879e018202dccb500b5011e283838c8057011c015442190660e0439e86aa868b1da43684203825a2ecc1a2851f0842080a1adc7af06b5095e24e825686871c3427240cf8aca0334067407d9a220d0a025c07d009607c223bc39f054225aa1a1c62f040e347218fcd110c16181c68e84b919f60422103c31f040e0d0a231c2f9130d11761b089a3037511361d188c4869f3304523837e85fb01f41a7833e82d70be417e863882b71e8c43d887302b605aa1fdccb719921ea21d9c5530b990dfe2a98a16827f2624347813e868b171415141e3868a078a11ac4211805029e43e8361014e23a445089ce8357121c2324171823605c207ec3b307f501a62b28068814b197407e4069930606ac05289890fe6140450c806912fe001c51a40698d1e06ac415853b00d21654281837e814b1cbc0d5882b014a23a439f81af130e117450c866512fe1134011823514a91176369882b0cda25542ab445b8e16218a0d5c1ab131228644c180070cf228d44bf41ab930606ac3978987130a29141e683cf147d015e2978056827b04f44c340d18192034209fc9690b1d033e067813e82bf141c081815e88ab06bc20e437f930624fc347853b0da606d430985df06fe091c190810313b110f6150802d0951108e39188e910f6056c091442185861ecc500441d848e00e4113438b8716217a101cc030405097e157825e87f70bc4237887087eb28341a143f38da6257c49b880287d7209c3d6877487cf1c3c521426f80ea09ba084ccb502110e4e5008028843f01d40d641ab92fe17ac1c941098636087a033c98705ce0424332806703560ada135c8990cd5036e06d897e81bb0a9c1c0864081b717ac13540a581ba036c05243d788ee23d21dec98504f611bc193436781920334068c0d103e909860168c24849b1cf41de4203804e25d20f0c20303c506c62ac8d111a31036636985ca814b1b4c0f0406d85d6130a035c4231066222a030c00f0c9a0362000c983130e00040d88459079e09344c2806103620ee4464898713060f3c126898500d6029439e87050e3e170c48686df135a134422b845913020004036883306ce113c51a897e80db098415b836b00da12fa030c6e700c20dca130c6e704c109363a4824c83631d241268985148a260a052c749000226044c3898307ae09344c28983092a261c1e781b1109901ae00080a500d50f5e0988a50849b042c4ff4203849a080a1dec7050c690eae4158914872f25fc08d84190cb505c620c8170868b34442a342ed94ca081c191421f942e0d14103c625199102f605e89868303020c1768180817b081c01680bd12fe28d44c04207817a25fc0928207045a087a103c0bd12fe0abc05a80b30d4e26020f9c07d0916081c0f9425d930a1f2c26240bd84ba02f41338980844b15943f140bd872e26141dd83bd0dce02f40d687fb1302091c0118450817b0abc1dd83bd0dce0fb415783bb077a1b9c1cf83dd017a20cc03a83bb077a1b9c34e822509de0f621cbc3970a260e7c15783bd0dce0dca1cbc25d1302099e15784371501097613380b3016a0e5c15789011406206c389825c872f133c4c0426794060e7c15783dd06e61a744c28981048e099c2284341892a0be41a04391931212543ad438f835e211a018c98102621f34018892084d725fc46e826a85470a8c4f28bab04190e2e23a893b08bd0e264de850886db1284249887a86bb06ec32e83d681bf037c06c4287964a16fc28f401b873e006c14380f286b7152c231858086ab27f43d982ce86a704642e4434d86221fe21a5c98317f6009c6018a6a81ab03544f28bab14550b16162898483870b0c50081c317290b16387894913321ab2051c2c501450d1667289e6868733944f7432399ca181218fcce313dd09064728240863723946674319911209020bac17517e5002e0ba800a814302845f8431181422fca186c0a100150c063e98522859f1f4c29342c38fa62fba151c2c30a4104b6161831881ab035429040438086261208fc12d059d03fe08f80fe853f04b414f4281892a0a8a0dbc1b705010976208825c8417082c4c241938326261a17fc8191311038e0cc80e285a30b444c442f78f8a14b2024c39100910bd60cc838e85e7259c2bf42498e8a0fd2062c0bb0491030606080c485bb1cf420e42db8f821772168c96911490b264c18bfb004e17e2155c74b0555)) (q (ReplayFast.packedGroup 6 0xbc42df8cad162204b45f283a701421fe41668c25143a0c641958d8712fe12e4522802f164a08fc65a831b05da007c4c18a45130e01941e483cb0dce028c1d54065995a2c440968be5074e02845ca87f9059a309450e83190b7e00bc592823f196a0c6c17684b90442081c3048983004e2fec4c38495077e36f4178832b1b0e366c25b8065096e366c6568b11025a2f941d380a1172a1fe41668c25143a0c642df802f164a08fc65a831b05da12e44bf8221040e18244c1802717f6261c1df8dbd05e20cac6c388dd09de34ec29589811756020405980b50e7e111467e8d050d16223c0c0880b0ba60a6c5de8bbf0f7a0fac47487f70e461a244b1895d01710196688801b05fa01f40bc82d71302020405980b517560d046838a491a32060469d880a803f2604025835b040e33f43048d050d160b5c00f83c9079607e200fc2ab0e7e36f46cd84b711d2019c3fb8a630712185448e89131a760b742b380b3016a06d4447818112de344441d84230566019200cc019003d0eae15884a88103091c05183aa805f260c4c3808107ca283c0178a44877f261c4c089830e0204e4059814c865725fc1df898713020ab419543bf930625544c34073930a1114387882b127209744cb401f9306007c33989cd00e5019e46880668443260c0138bfb17ca2c4459282cf12621ea20fcc6e70202127c1238197077e08840d6c1ad010606fc0fc43bf8dce017a071c43501c50eee2b286d5029d0cae17c832a84e309c41dd880e865711c44c18197048e107c1df83c10dce017c20a81ad01060caa1dbc983048e065c33e4139848e04e2195c1bf146503464c284830656030c06843298d321f442ae42bf97ca260c5fd8027057d02a63b2873f11d202a2035c06b06510e361c683d8876724a4244888c857f0afc4d440a9876602a44bf43b391a2093c09988b886e70abc1b941ff893e065c123810103fe28421d8c381139508fe5f28b95011e08fa195c231083508fe11f897484f326141738483065609e40dc43af807a28d2139c2730dcd01ae389806a849f093c4c343ab88a2261c09587ff056218421d4c6970d3213221d3c0a103e502c64c382af01610e8e277844f14ce088a1c6c71300ea1f6c19440b181620e9c1b94363873a0eba0f2cdb503c90d065888b2506810a1e588828686bf262424a819d08e2224422f4313843a27da144c3fb1a0908664478d11134e364410b831f062e086425b822684330fbc18941e59b3634442e8830f1b22246428e81e502c60664144821886270c4c1af8d8706c503661d080d886eb11a44f043639b1e18b425b8db2827304e405a84508303187c504826b1b6a1cb40c041d983fe07621adc70f11ba2a1206ec2e701b906060c0835e8083261c1738040868316fc14d42579b1e085c1a08257096e36d21aaccc107650d0625b82108627364410b83f10baa0d7c0f2891902c6250c0cc40cf930e0b9c067430d8b6e084a182c0b3016a26ca086c10d10d90c0e4c382a705c10c064b484d884ab223c18b8227141207bc6da825502c50aee6da8d8f1b42084415d40459076011217fc71304f617ac49d882882ab26bc6de815485cb10fc12883a881ab035415142d19b7a1752161cdb50a390afe2df8354830336cc6c3873282a724fc492815282df109c5404055860a015206ac7b302dd016e06a87b300b505560c08db502aa058a135c62304d5095e0f7825682ab17540aa42b78332058a0fecd8f03f90a0666085530c0509ae0f78db504af058c12ac5d50331089e1728620842f0b946d34211908618820fec8431b4d07d668f8d3483e70c342fb400b801617da0f3c1e70bed07be6f485d6833737a42f641999bd217920c0cdeb0bad05566f585e4828710ac4c040df8332037a077c00d0ea5038e24e825481b310b420840d18a9a2612067c44d130d029e0aa898080430eac4c2401b8042006a052c1ef1305028e0cd8180811f023c1804091876e038a047c2a3058502161d884310719019e47487b480cb1c540f6405b8146286a02bc65d08b606ea028c4ab0c11012e656805a808b1c5437f403b92fe13b4378400580ae25a402b8005130a1cbc025803b008a01443e587f3125d01464c289691041012e025800500ae15944c2853b0da615ac41582130756082c45187f102520292025c005130a0094002898512fe03b42b2803b0e5e280c29d86d313a2050a020c041130d001602b86790e5e015c025893b130e25fc4c18067048e0b9c2b28131019e01941088217000e210412b80050e5e100401d400582a22674368805103ea197451d80050bea190c0f981fc80830b7c153804080cb015c025872f130e25fc4c18067019e034449d82e70aca019439784010075019622186d102c9012e02b89690e5e261c4c1803d00ae012c1738069017a18c434780650e5e100401d406587ba23a442083a30b761b8c39f87a10f5a0d6a025c97f00ae00ec39783cf079a11644c386e7009618ec4c1404b8e5e015c01d83cf079a261c3738195077224ec034845908ae15943698983019e03441b0804b1082276c18182b7010612fc189834080970d8c3a1804a80af26244c18495035e091c397813100760f341e789870dce069c0e6822680970eb440e86ca8077261c01d867913120be432c898280830e040a8800680771cbc4bf8131130e09ac347893b0076) (q (ReplayFast.packedGroup 6 0x44c109407b93060d4c4c04057941209aa01dc4b704a900d64a2801d01e500864c0804f1306091c111823d00ae007c4c480af0ace0c2c040807b1302261c4c1801f1312232449d802100760d4c01a407b90761cfc1268951018a23a402e81b5008a19742f8876a80e71f3c04640579192015c419882b130a033c2df8b25097233f45098d11003e262449d8021096e34ec4c38c25195a2c4409689811756013c02d82870622070c0f9855504ca287418c84ab0c0e260c12380af0446159c11e808100e625fc5ca85eb028a021c03d81090e12223c18b803b009625bc11380891b7a02444c082470e7e011c2d0868702e6036a048cd9b141236d40cd8163033214740328d91061e17441ff8bfb04f9022625b8227130a261c0f78163033217546da8a09039607346cd8325012209ca01dc981009e02bc0598567106620ac480803b0561021e39f88c90e6e251c37d4073930e260405780b3016a091c688882b130a12e467e8c25195a2c440968833019e16fc592805b062207cc1328bab050e070c2aa8a1d063212ac30382e7096e34ec00f80730e6a26dc03d81090e12223c18b80891b36030c415898505ce20cc48080870561030e025896f141209ac6de84130aee038442786e7133a101c1cd83d70665022603980b3016a2604173849f01fe0ba4044836b134210ec32480c308521f32078c945003a09e202bc98113060d4c01a403b930a0b9c4c0804f048e03ec11189ab047a0204043897f0bd6051401d817300ad021e4c080fb130a03844ee83d307aa0cba027c1330232013a03dcc250dae0d4c5ca4021803e26241b3802080db24ec4bf80870dc2062c29785611499008600f89891276260c0108353130100864bf8087009e1b840c5852f137a159c526401f803e261c036802112d226c44c1401f803e03c4162898705e201ec2f4806d110a216c4678495130503c600f8021000a260203dc98700da00844c1807b05e225a4348407b9306008403689691362261400f80211292159403d40db91d2117203dc6d3130a14ec415890f0af6082c4518190804301ec4c38983003e125417c802113020d4c4c1402181b60082043c97f12e21c140bd40818a6a0c3203dc07b12fe007c0128985130e07ac4c1407b93020d4c4c14073870608dc03d406d930e01cc0368001003e02044c080050d1e24ec40887d1125d01b600f806d00e602044c080f1010e260a078c00512a203c2043c73f000a1a3c4df824d0c5618a4107856907c21bac1238087051903c639f80050da601a42b28723031a23a40ad408180e6007c4c1808101e20d9c1c7802081e304744c0408193062604039801f01ae03c41c7801f00da260406b89830fbe1c042b3807301e2000417880b50166131c0ca893b010104964bf80cd01920f8c46e8404823b1cfc123818d100e234409985b312fd020611e8981048e1cfc46488e903ae134410985350a5e1d8c0b281db14aa02043898003106608dc3c8815101c60d241b483fd01ea1692078c247130a14ec415810b127e00940c4897f09a217bc3ee40c190760d840ed854114261c2c37d84d109f616c42b387e8810325fc06080e88043261429d802080e72604040801f00e601b4034836e8103007c0398005130101ce00f807301ae261c1dc84970d5a0c241c24073930e01cc4bf835b130a020406b407380e62614178898301ae049432c810f079a29444c040d78e7e0a12039c983003e25244878181130101b6036801f01ae01cc25180051301035e4c380d71362260a06bc073003e01b42b586d302521c3c4a4882b0a76232412480f101ae0f9c3e28a5880db01b44bf8073004a007a036c06d00e6007c0d389830a7609240a989810ac609fc3ee406d803e01cc4c181a702161254415853b122a00940d5806d023906ae08588e1105614ec48a82eb11260d4424a833f010e11241b3870f105614ec46483b50366270c0eb84fd0b1a134427186a305220f9a0d3c0731306261c1c88495034e11d4487898103031c3c415801f0a7604643ee84bb047a159c33680f10cb901ce4c3818100e626120cac467035502e62b385650e0101ce09e8981003e01cc01ac97f006a013a039c2f1073e0abc1bb838300e6099c15e8195026226dc206839505ca119423380b882f725fc12d804e8103007c4bf804f05e200d404086b481b725fc46884ef0dc2030406d85eb127626f430d8567016602d431e85a90f261dc40bd825e83d725fc46884ef0dc203041c884af08ea036c2f5818b10b626f430d81eb02f6159c0da825f8a5e29320c6c73f08d5060639f88c908d5013e027897e806b13bc3b680350a5e096a094c005130104562e9877a81f312e434540e789721822055c0e70229007e4c38181003e23244c0872f0e7e046c17c825f130a1c3c4158983092a2554340897701f2063429b810b015613941fb81290aca162a12fc987003e06044c0872f130629141e783cd147d07e611681f8847f098451a4207845a046422a41f9805a18da010c985021600820c0c01f045a26043ee898281730abc15e841704bd028e4c087e51305007e00f835b12fd007e4c28473003e12bc4c14081930e0f341e784010dce0eb2039c3cd079e1b9c1b9401f803e19e44bf401f865625fc00f8985073201ca032cd9b096e11f2017cb9517ca260416787651649007e4c183bf130e) (ReplayFast.packedGroup 6 0x464024822b02c21b742e7823d0ace02cc0d4808d050618f400883770102121c2478841006a0af416a8142806b23a421181ec804b25fc4c3801907020bc401283bd00ea1db43aa8761017e0a8408b830b0069012e00c898702220bc44c181af00da2604123804f0976088c2b3823d0102012c2f5836511920dbc474872309f619741b6838a80db044425c8d1113022fec4c18c25162204b400c89871a760d941c082e719822eac06a82c9069a2874047811d00ce04cc0678115164a16fc012820319fa291c437837f0042223c18b8071131201b44c18353130101b65ca806d01da202c68c810d01e209f2076c98100ce04cc038898900da006407d81131b3501b61b3806c80e3234437089831302044400c84bb0ace02cc040807101da24441a28666823b26044c1835312fd045e4c38989035e0bc4182837080e306bc31f8070822b261c154889a8227017c4c140ff9b0e12dc07f40fb9412188c25b80fa81db06bc1c880ed029504464c280251302260c1a9897e81db03b43228d9a821b33041444109831227c207fc21103fa03ee06c80e1056d03b66c384b701d903d6370814e81e7154c1fa40ef80b608d2076c61f02a903a614f84e7196e0962018c9df0062260a008c011002a143206ac12d01aa2602073cdb5033503866da82d081b732dc18d40d99b7a07ba061ca650c0d0306191860880bb25a402e40b186522622057c3b1130d02ae21e898680c3003c0774017802e0182014c05b1756147c0e180291301023e1718280805300a43d9808e81531d9c3b08586814f2c445ca820d057d026608d803912c901ee01c807a8087085402140918c661492046c2a50552077202fc19f032e2364373805e8113261c150837d06c5021e4c380b3032501f631980e880d725fc370806a80f723ec16f405b80b62602039c2a708320a2a02fc415093e040412381ad00bd01ae30d887480cb094406c405d849e04ac328812f049d015e1808988809725fc4c08353130500d6039817a8043344425c8708803f2c4459285bf059d006600c81971305006e25c83148033006439780208033012c0108019000a260200cc035130625fc4c3857d00962c4401a8b97054604b41a68be517da0d2c4c1802717f6300c59285bf059e28c46568cb506360c440f982cd06320bb418f897f1a76008400f898117561cd4223861700fa223c18b801b0042007c4c489690042007c4c48019130a20ac49c870f04ba1fcc497401b9b3612dc30f806b096e260c0138bfb16220a8c5f28bed18062c942df82cf146232d4096834d06960c6c03e831103e60b3418c82ed063e34ec44783171b36187c4c08735175634444c382af03d208fc1a081e3141236d40cd8163033214740328d8f1b22361c35880ed07a2015c1ac830f0ba233ec00d805c80d70ffc0f18a091b6a066c0b181990a3a01946c783af1b0d01760ec81b880af03d405540199302260c24f8019006a25fc09084310236261c17387cd147e190c15a83c4809700d44bf89811306008408d822d083900ee4c4895112721f0c25640358042007c33c8988806308c41d94021984a32b4588812d00422f941d38265014201ec5ca82a30ff2287418c8bed12fe13bc00f8989130e34ec4c18bfb004e300c4ba8cb506360bb401a835b130a33f408480e70062015c4c0804b13361c043768d05164a159c07c85bf10760b3c4d483ff022a01ac6cd89510e4600ec09285050e7e20b44cf805d0cba134404384d480d7260c1238131008e1cfc474818e80af260403d897f09de23744c38035027a103c385835b130a0b9c157839f0af200c44c1801f131204c412386ed0746044440e895109a21974202816911561daa018c0211306009c6128be5162201ec5ca82a317da2fec6018975025a02843fc8a1d195a32d418d83a704ca0c64176897f06b6261467e810901ce261c01a8d3b1a2212e4384888f062e015c4bf835b130a260c4c382e7055e02c41cf8579027a25fc1ad898511ba13bc39f87750f1a1e1c3c4878b021a076c03581d5085e127c26f803080d71294376898080af2604025899b02621c0409c87df12de2c9450585bf059e26a41ff85d1061e364410b8057046202cc4c180e3048e127c47b8431137608040de82fb0cbe213c14787770676026408b40579b3612dc30f81e4806b007c4c48021006a09344c18027184a2f94588807b172a0a8c5f68bfb180625d409680a10ff228746568cb506360e9c132831905da25fc1ad898519fa04240738981048e1cfc6de8d3b130e237406b89510152019c391896312ba2c94104861b0c2a096c2df883b09fa0b3c11183e10a8a088440289a9047a0b9c682835101f2223c18b80891376015c01a807b12fe007c4c480670c2a26044c3824d0c360d6c4c283e104b615144a88723107620141a882e71306091c1048223047a237427789bb00d6240416980a680d707041c6840e80af07040df83ff00d6045402b40898a8a007c4c489510e7e01ec4bf88dd105a108c43f8881018214a438c40579b0e095a01ac02100f62e544bf801f13022eac6de8d3b130e34444c18027184a2f9458882a317da2fec6018975195a04b405087f9143a0d6c67e8109130a12e43848cb506360e9c132831905da039c4478317096e02a459285bf059e08844d4896f0432015c1ff83411b360e7c14a8034810f)))) (q (q (ReplayFast.packedGroup 6 0x6c4c380251b360d4c5ca8247032e04c4111838105ce12e425b80051a760edc00089891a22361c295861f003e000c4c18981000a1bb40cb80b90002262449c8048803f33f413b834f0042223c4d780e702c606641618db30e66202c68c810d014e09f40e682ff003d00f60018981130e260c00286ed032e02e400c82a7048e04c44c2814f00b201c401e807707da23e410e803700e60714119821f099d01ce4c288e90002262449c88cb0c321c0c4b487490806235c3f885e10bb20d72038c14f0002262449c800300320a9c24088e9108a089410e82ab000e053c00089891272006400182a70e0620bc4b488450e92134428c840302d6054202cc985000626044c38983000a1bb40cb80b902620064153824702721144059805900ee133a02cc9850002262449c84811196018a024c48100e1009600189810262260c12384510166065c1118139003226ec21881ff0202230c44b81bd0b460cc4134865e800b000c4c38d3b16222eac005806d01ee260c01385bf13022c945fd828701de29ac0478247032e0edc66080011312344400c897f172e0e5c116873506a6047c1ac8073000a01041d78a470092366c02c8cfb1b0e14ac012810d0e123464447880b12d2013a033c0670aee011406840799306065c4fc4077800609c400c40758486086a033c01900060a9c0438979016a016e001801904f615dc407404f9412361c25b82ba8003000c03a83cd079e0ee4033804f00b6000400c8003130e0a9c05682f90aca1b543618041145a1b9c4c2807906e200dc422898308ea10e203ac04f130e0be434d898280cf260400189870262019c1e683cf14a2260a033c04f00ce2602027c00112d2013a038c8dd00c5013e0018981130e04c402783cd079e29444c1404f9302013c4c1400b801601b606a817480b72604000805b12d2000c4bf898700e20f341e7806c80e3261c17c8659130501b651f898280b725fc1a989828003000402d806d0daa261c17c80030aca260c087869b06be110421c83cd130a11d41dd80190006261c15386e707da00dc422400180b6260c4c3800312aa0004036801900e201044c240718daa159446588e90c32195443586cd0c621ba403b406d930225fc001806d079a261c1e78a3f130501b600c8987000625fc08d82a708320e5c0b88435084e261c4bf809305f2260c24a82f5033a107c23489e102da09140fd81470e3607c401f883d10f1016e02d898080cf000c0988019130e0a9c022805f930e0be40d188150472282c165848d08da278202dc0030262261c02d83cd079e29444c1405b9306013e00189870262068c505804505f2006415387e501c6107c1188374808b006400182a7081605ba01ac0c50c6606d200fc945047605e200dcd1109720122008c5d301f2006a001c9810022000c4c480670032017439f87f68023017c00c83650022000c4c48067055a30944c1802717f62f944c0898706a62e5400f89a916222c942df805b0de625d466089d7025a028407b8a6b01b600941d382e30482091c0cb804f10761c8c474895100be00641c08d3b096e12e4173806d018203e44478317006a261c02f82e713062604123819700320e0422989bb01060ce41bb82a50fd60a4c3ff8507044603ac0de8646806b366c211882d0c3e03640b1819901c226bc6c3827b10a2214c39f8035008a1f441e384d5102e0cb2027c05f097234440088983004e2c440968be5014203dc5fd8b250b7e016c3798a6b000626240338019130e34ec4c083a7055a30941a98197048e0d944ba8b951982023c5238049003e26a40128021111e0c5c0368d191016013a036c2ad11d2043467e84f900da08242b08531044608f44ab400380be11cc4c1819d095e006402f898707020bc406b8969022a260c4c0824706a6242448d891308e6067403388cb06ca0edc20f829911d228a427784f90e7e0b74104861504b6088c27e81cf047a1cb4092806309a2010c2c4821300061d8429489ce80cf26044c1897f0e5e0d4a02fc05f1312019c4c2882b0e1e24e412e897f00db23a427c87f304b5019e4c089830e5e0d4a02fc72f130e260c4c082470f4a25fc0ce89851056232447484f90e7e0aac10489270c2a1d041118567016a02cc3d887ab047a1f8c0dd865d00ce034c2f3853108e218fc24a87e108c1013e4c08983003203fc07d805f1b35012e063837a80230044027813f0095019e0548018809f261c0258011003200e44c0804f07020bc417086f50a921d0c42088e90e4601a43ce404f80320044025804f01560312027c0110096013c4c2831d0bb600e44c387c714962604033806d10ad019e2b289850a7615ec03384d080db006441d80690f75013e0368981130e00440258019009e0a844748069031d013e008804b0032013c05580c4809f0044025806d130a013c16d813480db0044025898509fe15943a1853b007213242ed804f0f8e292c42b857b09a2019e4c289490685013e2ed8565130606bc4c284a30a7600e4369846310ae042423a849508bd012e0088005130101262a980c2804b33044eb80f2802301b40088989004a0c2c088801906ca00d600c80c511d21c8c39f8067138e185412d875d07c209b2012c98112fe0d4c4c14011822201b44c1804b004a261c08882f1130606bc025846f00da262c07e801904f60e0408a8981048e) (ReplayFast.packedGroup 6 0x1c4c3400d801a003c00188b1114e22bc00a897f11960004391801913022ef45df86850e6e251c4a8895d12c6261c41d80bf00362ef45df801512fe1a1434480010812005a00dc4f1006a143c0c38085125a2692006c00d1311005e00080071312254439189810006006400984d4802b1cd44c0400f9302003c39a897f11d21cfc47f400f930e003c00c88e31305003e007801308960002009c2a7000e262447d8bbf177a05f40c1801d128a1f0c4c28381029202bc02183a108f62782007c01d128a003c00c8001130e001c463859308ea26141c082e70085003e4c188e3130d00360038986801304c420e87de800f001c004872e800f001c3dc89808013001c4c088e31305001e4c08007060e02cc0018019054e0dc44198193130a00240d1800d003e005400981311306294451f80168013000c00380b31179001e00680030262068c00c82a7001e0be400f8007086e006c0118a0b0012000c00380b511790026263889d008a272423684690012159c019800300320a9c128802d048500ce111823d00aa053c1d28037108900260448074800f068c00682f9003e003c001813100320a9c00380010e4620ec474818f038e141c01e80b50012045401983df10ae232c27982c705820f6407285310a6e101c03e865d0786050201ec00105f2003400181310346006415384c711da011419b805f0072152200dc003026200644bf8009098e05c2007c00d0006068c00c82a7130a0bc4239838102ce227405a8379066e0002006c00700020064007800d0f9e0b6c39089850e260e04125400d801e02cc0e780150026003400180071306250451f897f0c26006c05d84e10409006e00781cf002a003400180b3130625040098a3f12fe184c09881b512fa06dc1fc400f91d2000c0d18983017200044a8872312aa003c00d897f0dda00f44c28939021601340a78844801f260c00180e3092a0be40008019054e20ec39182470262068c003818f038e141c02382d9052e1974081815f03ee057402980a50116025c1008339098208bc1bc800f130900f6001801908ee003e05a814c800f0be40034009816a25fc1168061007e1cac0ab84d6800f000c0078007001201944c040099302003c00380b7013e027404d8041007a261400181a3000200643a1824311ea002401c80b50ace02cc3d2822300de131c4bf823d1392053c422803707420dda004c00f000e026c04e8003013e090c45488a1116600240248041007a26140d180010e86215c395821b12fe098c1dd82250b82012c0dd883b0f6e1dfc285801f090216ec46d400f808200f44c280030e86015c0018019081601043a184250d4a003c1e686e7117a000a02bc981008a0ee41e683cf0dce215c4c184bb146a005e00b897e800f001c4c0405584522234016c22f0571001e02a80410346000400c87431076015c003854906e202541c3802c80af006402a800303460104505822f0e860ddc1cd89e10996223449e4055930611a4020803d130a000c0d180010e86121c02a893908ca1f0c1dc83cd079e1b9c42b833d1302068c00080030c6e12ec10380b9047a25fc0a7884480ab068c234848708bd012e4c287c31272242c16c40498e4e0062020c0030262260201ec019000627b41e683cf0dce0c0a01ac65d000221ec1318730805b090c50a400f826e003c009867a804b05fc012401f80060ee41c24017919609d436a88e900021c8c2b2883b05e619a43f184b5108a0db4340400b802e002c2b3803d000615944c08131003e12ec4c140178016159c00189790031002e0208987000600b400c82a7002e26040058982802f00b44c38003130200d40248017130501264c08983000201044a88723005a1f0c026894906a625fc07a88cb0275005e0d181310fca04e425d81c9039a02cc00b8347113900d64c4800100821fbc349803d0d2a00d2020c981130e000c016898500320e04020898913061f941a981cb039a25fc17f82e7064d010600089870006261400c82a7010e0e040d1847306060bc405a8377098e0cdc232402d800200b44c484a3130a00b44c4868f0002000c00c807b00ad00b64c08983000201244c284a3000600b41e1813108aa0734424402d930601040248985000218cc474894900d214ec00189870da60064153897f00d617ac30c88cb0d1a1abc190860f020a098c279835d005a0bdc093898304a606d428c819d14660744083807f00a900b6000883b005901260008003003200e41814041840e000201ec03d058a000201ec365003100b600080cd009500464c28cfd12f60042015c68b036207d2012c177037100864c1800302020fa4015401f800226244a88985018a0242005c0030dee04c4005401b83f20d4a002c4c90e0500060008005000602f44c140018002001400c898100360d944c2401b805a000c011883f12fd0006002801906ca26044c18247130a006c4bf8001131224e42408983032e000c05c88cb0dda018a00dc197053a000a005c13900ee0772002c981000a260c00580030002262400c8987008215f44c2857312fe23a402e8703075205aa005c003130600144c081971336261a002c9831302000c4c380e300320a9c0cb8131007a010404381391416019c00c8b111756002c03680f71306009c2df8981164a2fec14380ef14d6023c6608003007a01046128975148e)) (q (ReplayFast.packedGroup 5 0x644c28381000626044c184830dee133c10982ef04dd00466c382d7002233f45fd800b17ca260c0138bab0b7e003458883551a760782008c0370aa60042009c9811306091c0018001002600544c1804706dd00564c081310005004e00c8001001200cc1b28984801326044c180030002006400481a500261f7c3808131048e08f4116897f114e22bc458889f130e0a9c09c8015124204040108507008a063c219803106fa0e741bb802500360002012c98505de13bc06f40158012004c0018981034a260c3808987016604e400c82a70262227c3ef823d01720054012843700de00bc4fd8062805f00641b28984804b000c44f88a70012004c4c081a513061f7c11680011162098c00c8987054e22bc1148231047a091c05c8007031e061400d812309f613440dd89850206057c28c81d301c6085417381f7004a295a004c001005e002400c8365130900264c189810002000c0048231048e04c40178985000e0064391883b114e261c457879d054e0e0428380470246040c0ae82e7086a109c1bb839b00f1001e0038356800b001c0028988806f001c0274035800e02c2019c0070b25007e003801e805f001c3f74015800e0052009c007002500a64c18bfb0b7e002c0018001162200bc0118980801f261c0038029164a002c5f28003162200d45ca82a3001a0e4c1068ba90eca00cc0078984806b00a459280030afa260a019cb250006037400c402980162f9458885bf0051001e0038986805700ac07c8984805b33f44c284b900a1005e016897f0066005c4c08983032e000c3f389868067001c4c3402d930e001c06b81df13020d4c4c1401b8006006c0988980803700b43f781a50076006c01a8986803700cc00d84e90196032401687ef034a00ec27d85b9006e159c2698809096100de016803b0fde06943f48980806b06844c1401b806e00cc016888706ae22543918035007a261c05980b5009a06ec240805b003500f60168887006e22540018019130e25e41538312806f000c01680330bce22142c98357006e00b401d8003045a028a01bc037047a23a43b58159119622c42cc4037800600b401d80a2806b000c00c82a7130d00ce016803b000625fc11680a2805b001c4c3402381320d4a010c021130100260cb8008803f077c491401d80162f94588812d0141006e00e8988802f0ab44c44015920e2622009ca371311003e01d8000801b2604009800d001e25a44c387e7032e260a009c989000e261a006c987002e00544bf84f100362604001800d003200040098365003b261449c855a802f000400a897f0e6e251c4c38017001a0d9400c4017930a0cd400b401b9312) (q (ReplayFast.packedGroup 2 0x2eac4c0800b17ca00740f380f7001e260c0138a6b05c62fec2df800700062c4414089870846267c268800d11d200040048033130a26044c180070006006401a8023007225fc16f801f0009003661287e50eca0d4c09c8029001a065c4ba823d164a2e544d480b90e020d3c1aa80e9021a02cc016802b0022) (ReplayFast.packedGroup 1 0xb89810002260c4718986800300040048033130a00641b280131b360004004803319fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40400a00000404000a000000004000000008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40400a00000404000a000000004000000008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40400a00000404000a000000004000000008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 122, 157, 159, 174, 182, 205, 207, 218, 226, 229, 231, 235] 0x8a40400a00000404000a000000004000000008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
