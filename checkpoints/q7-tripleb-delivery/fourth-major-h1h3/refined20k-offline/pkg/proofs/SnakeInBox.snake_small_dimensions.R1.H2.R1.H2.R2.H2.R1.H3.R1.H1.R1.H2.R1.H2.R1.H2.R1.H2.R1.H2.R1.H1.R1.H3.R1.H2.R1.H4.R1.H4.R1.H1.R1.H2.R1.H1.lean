import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021e434839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfadee25c)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe05b924c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x123896)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x151872))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04406)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeb5cf252)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb4561234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x138840)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x2022043e861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x121812)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1005f93f0)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1288a0)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da394668c5)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x115623444)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdb5af24a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x133836)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c460881)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12c828)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbd5732e4)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc8589310)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x18620c21803)) (.fork (leaf 0x1422744a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12f82e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0x12e25449883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2d4568a5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x124898)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeedd63aa)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1398c2)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4d81f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe7dc8250)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xdd5b3364)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e821) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10de14426)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x5a034)) (.fork (leaf 0x1b62744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc157b2f4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239462865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc6d8623e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x146685286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12781e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd5da4246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10760740c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xed5d3254)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6565234)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x11ee36270)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x14622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xce595242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1025fd260)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe6dc6250)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11762726c)) (leaf 0x1ba36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2444788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdc5b1360)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xde1ac33863)) (.fork (leaf 0x1422744c821) (leaf 0x15687c))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x87)) (.fork (leaf 0x13e2744d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf4de2258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbf57723a)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126645274)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xca58d240)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xff5f725e)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x109151) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x114621440)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd95ab248)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10a60d264)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf0dda256)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba56d236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd1d9c336)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x131832)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe95cb252)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb255d2b8)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x143856))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xdf5b724c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1348b8)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x72064)) (.fork (leaf 0x1b62744d81b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf8dea25a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc357f23c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3a472865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11f88e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfb5ef3dc)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213425845) (leaf 0xd4da2246)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12a8a4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb5563234)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x11de34270)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c63867)) (.fork (leaf 0x20220430841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcd593242)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1308b0)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe65c5250)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be35c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1368bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdbdb035e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x85)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf3de0258)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11d80a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x125643484)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021fc3785f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x120890)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfedf625e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x13625c49883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe35bf37c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x113e2043e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x109e0c264)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12b8a6)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x129822)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12689c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10e615428)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf7de825a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11e88c)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12964b276)) (leaf 0x10d1e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩,(bitC h 48 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758730c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12620c09803)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfcdf225c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x14227c4e89b)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13583a)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23a473869)) (.fork (leaf 0x15626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd65a5348)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10d197) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xee5d5254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b806)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x11fe38270)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe75c7250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c678cb)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c)) (leaf 0x1f637c6d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10e1ed)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdcdb2362)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x105169) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x4f01e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf5de4258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc05792f0)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13b846)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043f871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcb58f240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe45c1380)) (leaf 0x37c3f8600bf1742d84f03e))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc568ab)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x114e22442)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12581a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023fc60881)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf1ddc256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbc5712e0)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13a844)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd2d9e33a)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15a29416825)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x105603262)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea5cd252)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xb355f2bc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11be3026e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4768e9)) (.fork (leaf 0x14224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x110619268)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12e82c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xc3d802fe)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13c8c8)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12a824)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1388c0)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c638a7)) (.fork (leaf 0x2022043c861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x121892)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x130830)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe5dc4250)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13683c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x142854))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdbdb024a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f821) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x125643274)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x120810)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xfe5f525e)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13625449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe35bf24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394568a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x113e2026a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xd7da8248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x153876))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12b826)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10e195) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe7dc838e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de39c678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12681c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10e615266)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x5b036)) (.fork (leaf 0x1b62744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf75e725a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e80c)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x128e4a276)) (leaf 0x3c43a8730e41c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 4 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc758723e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x11620c05803)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfc5f13e0)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12789e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd5da4346)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e899) (leaf 0x152874))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x132834)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xeddd4254)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x11f637270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xced96242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe6dc638a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xdcdb224a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x104169) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4e01c)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf55e3258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbfd782ee)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x126e46274)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcad8e240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f73ec)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe45c124e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23a472869)) (.fork (leaf 0x15a2744888d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd9dac248)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d418)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf15db256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12363f272)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd259d338)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xda19416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1318b2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x10416f) (leaf 0x11b62f26e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x144681286))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xdf5b736c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x73066)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf95eb25a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13c848)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1a224446889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe0dba372)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23a473869)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd55a3246)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x107607262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xecdd2254)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11e635270)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce38c63867)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x101dfc260)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xe65c5388)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x116e2626c)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xdc5b124a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7)) (.fork (leaf 0x13e2744d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf45e1258)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11d88a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x125e44274)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3783f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc9d8c240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x15222414809)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf63ea)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe3dc024e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11462126a)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2744688b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd8daa248)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda19426845)) (.fork (leaf 0x1c22844f899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c416)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf05d9256)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd1d9c244)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4b81f) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1298a2)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb1d5c2b6)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x11a62d26e)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xdedb624c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629c51883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x134838)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x6a054)) (.fork (leaf 0x1762744d81b) (leaf 0x14b866))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf85e925a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc2d7e23c)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x129e4c276)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc7d8830e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xfcdf23e2)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1f636c5d89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x124818)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x108e0a264)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x115197) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee5d53a8)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139842)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe75c738c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11862926c)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdd5b324a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e440879)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x5602c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12d82a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc0d7a2f2)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043f861) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcbd9031e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0xda1341680d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf83ee)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x128820)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba354668c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12589a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c48821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023e460881)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf25dd256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x140850))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123816)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105e04262)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeadce252)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x11a804)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11c63126e)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4768d1)) (.fork (leaf 0x16224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12e8ac)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12be50278)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x98a215c2f10fda23e2214c8f70eca08543b4442791d61094169824f0426095a212c8eb05a601a405f44238b32166c47983f511f5108647582d300da02fa20fc29d0536093a20ec2830512098a20dcd791b110c361868bda88330c345ec4417861a2f5a20ac30d17a910261868bd2853f0a7c5764401853e2baa1ffc29f15d10fe614f8ae687ef0a7c57242a5854a2b7a1f9c2a515b90fbe1528ada87cb0a9456c43d3854a2b5a155c2ab15810f261558abe878f0aac55e43c585562aea1e1c2ab15710f060058ab0877f0b3c52c43bd859e295a1dbc2cf14a90de61678a5286ef0ab451b42bb8576289a1bac2bb14490af615e8a1885bf0af450b42a794120b7c15389fa86e30b7c4fb436f91d2132a08dc8e30235088611086c711f10dae45084ab0c650d8e47d88bb0db220aa1aec23907090cd6304897f0c0d0cc62ca8606865f001c33d86670d4d0ca62ad855d12110c9e13584a3092d0c3e06b88ec861b2f3c0008bd0860f2b0c2c68ac485bb23cc0fc859f0c950afe03480628073095c01c825e857328bc51882b5895a23c2155cab504e22ada152cad315aa04b62d085a311e604b447d42a3958624f4562429f95c209ec57140a189ee028447a40d395422a7c539893714e9033654480cd1515002e0058a9b15122a2c14c800b05820b3c54d80d314922964535800b059e0ab454d80d3153a2a045418a7314ea299c52b8307148d0a6652e893514bd034e5458a89147e24ac520400b861a034c1678a5b0582293415f8a3d057628b4151829f054a0aac15a82990016361c6c289bc8017002c4e542998532276215ac2b513c50aae15589f0854b0a94500429f853e2842151c2b9143d034e16782c1055a0aec15e8a6f14e2297452f8a591492292c51f8a411472289c50c80d3054e0a8c4fc89fb13ea27a409889e681a728245018a0501a60b72186c2cf05820ab45428a8714e629d41708a6b14b2292c183ca37145e249c51842e194ea29cc52e893114bd0b7e16f89e504ce279a16fc2a313d10b7629a88ec859f293c13c8a5085830ab415f8a3a855b0b0416782ad054e0a8c5058a0d140a27e44fd89f513d204bc4f342cf857a286a160c2bb14510afe15f82bd0572287215fc2bb14550af6509800314290aee510826b14450ae614f82ad141d0a7e152829f13fd0a9615582a513dd0aae15a82ab13c10ad615a82b91b0a360c4dd42b98016272215ac29913ad0ab614f82a713f90a7e152829f13d90a9615582a513bd0aae15582ad1b0636044dc42ad8016271a155c29913a90a9e14f82a313d50a7e152829f13b90a9615282a71b0235fc4db42a780162712152c29913a50a8e14f89db05460a946be8d7b13650a9600589c085470a644e7429f853e0a8c6bf8d7d13690a8e00589c2853f274414cc8e71399002e47189be801300244b9800a852f00244b8800a852700244b7800a851b00244b6800a84fb00244b1800a800f00244a9800a800b001448c800684f7001448b800684f3001448a800680070014489800680030004488800284e30004487800284d70004486800284cf0004485800284cb23a4472890484c7239c471890284a723944748900849f238c47388fe849b002c4708008848b002c46f8008846b002c46e80088467220c00542319102002a117c7dd001508b63ed800a84571bbc00342258dda001a111c6eb000d085e3748006842b1b9c00342118dca001a106c6e3000d082e370800684131b7c00342078dba001a102c6af0005080e355800284031aa400141ff8d4a002a0fec6a30015071e350800a838b16dc00341c38b6a001a0dfc5b3000d06f62d88006836f16bc00341a58b5a001a0d1c5ab000d06862d48006833f169c00341998b4a001a0bec575000505ae271800682cb1384003416389be001a0b0c4db000d057e26c800682bb135c003415b89aa001a0acc4d3000d055e268800682ab125400141538926000a0a8c48d000d053e2458006829b1224003414b890e001a0a4c485000d051e2418006828b1204003414388fe001a0a0c47d000d04fe23d8006827b1134001413b8896000a09cc449000504de2238002826b111400141338886000a098c441000504be21f8002824b001c21e80048247001c21d80048243001c21c8004823b001c21b8004821f001c21a8004821b001c21980048217000c21880008213000c2178000820f000c2168000820b000c21580008207000c214800081df000c213800081db0024211800a819f002420f800a8173002420e800a816f002420d800a8167105c00440af88020022053c3ff001102961e1800881170f040044089877e0022043c2e1001102161198004810708ac0024081841a000203fc20b000101f6104800080f7081c0004079840a0002037c2030001019e0ff800880cb07f40044061827a001202fc13700090176099800480b7043c00040598216000202bc10900010156083800080a7021c002405181060012027c0810009013603e800480970184000404980be0002023c05b0001011602a8004807f014c002403b80a2001201cc04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2f2348c7bf0f7208e412b43af90ea0ebc47d45ff84be246c12d452d843a23da283c8fd05f60f061d6837a877b23e445088a511ee087418a437b870625741bd43778f0e1e0c484433b91f208741f1831483f323cc262848083e71a4447a81f303f223cc34b88ec85c323d40ed85ce839723d40ed81cb059f06740cd824e8583131429e42ad8b3e17fa155c2c90f1623da152c8f905d60e3c18a42a3867623ea14fc26708a103364788631132a18b2065c5830c5101fe02d807f049d028e47985970cb21932005c2a30f220a7c15282bb15a20aac1de837700160ab416082cf15622a7c5598a5d05c2032c52f8a5d15422a7c5178a310146141c47540cb946e292c0668a5f14ba2a8454f8a3f1482032c29688ec819b29645238a5714da2a040668a9686ef0ddc53383c101a629f21dec3c101a60ef45408a9900162aca3c8caef15f50a8e5878b0d0f222bf41518afe8f230aec56683f308020f265778af885770f243c883b715320aec1de8a828f232abc1db8a9315122a2c5568aa112722a7a1dbc2bb14fe29f417082bd854e298a15dc2a706ee29a2153c3b70f221e4c15d82bd0f1a0a9a3c9c2b914691e4639d8a448f1b280c23c8a048eef2f040038bc28ee32fec0028bfc8edb30243808c0a8ecb330c3e88cc087430e843b288f91a4621a469243a191de348c1d08d248ecb348c1c98d2489cb13946a686ad1a95139627288f8877f35a414b8d6a801335c40048d72877b0ddc53683bf0e760b045244377877a1d9415c83768ecb1cec52342b9945e23c451882b900da23aa3b1cbed0db62fba3aec1a711e51d5e478889f0e9f162c314473b947e01dc5204569953e2a842b7856904c91ce661c8c4d189e30fc6208c3312c230aa394c2650e4f09e4131472588b61782391c5950c091c8607b82628e3f196c32c84408e371d0c375471991e2162c478889f0d0618ba383c4a50c651bbe31788f08ddb162c31746eb8e920992374c8f9044a084440844e989d2115422846e78a6610f2372c12d00ee19140d346e391e2228431543519a120d4468546e18c06067c0a882648dbf23e440989a310291b76476815d02ca14fa363c76311ed189e31388f0833f17fc0cf86028d7f0a5414782628d672ddc5bc867111e106c60d888f286bb23f41d5835c8d5f23bc1cb816e8bb7176c47746ad915623c2355c8ed0a820564354c54d04c91a961c58395120d149e29388ea869304a40d34347868e0d2413146a3812e026412746a1860a0c0c127415991da15040ac853c8d3f1d9447b469d87c60bac1ec456d901e23e22b5c77f092a1dd22b3c56b0ada24222b2c83f107620e441e82650aca159c484469b9a12210468546958f421e941324685931e1ec21c9c39311f919f647c8349022e0c62339c8fd0706257c1be466d91ea07d4233442b88560df2334c8f307ae0f3c0d341bb96ee06ec5bc46658df2094a331c59b04a513966a58d4d09ca228c47b465391f60eac1c0464b8f361e54132464391f61b3c294864190862124484463f96522cfa23ec5bb08f9188e3bf89890ef1036e06d88ec8c3b23f417b83ab0b7d17de3b688f68be31b6443984928bcf1dfc4c5877c8ba713c43d845cf839623d22e5c82f134e20ca2e3c5810af1170647e837b12ca0dfa2dfc37b11f90a3669b828d1a7116863e085a08b6f25340e540dd91da07bc06e449582ba12522dac6f50f6116ce6848d0b0b63213c42882648b5f1b6445d87748b5b037447645ab84ca1afc3b644c78f9e113a06bc8ed1252035a03bc077098e23b22d4cc6118e9080e10182528b4f333413e8cce8aef355c2bb45a58ca623ca2d1c6cf04c9168627686f50f61136e26d8d608aef136c6af4575907620e4484455d89da148a23fc5bb0b3611fa2adc6930d1e1a6c26588f28a7720c447d45378a6e150a292c8ef0bce17c42ed45098a12143c292853792f61512297c8f30a5e23c229ac8bd0b2e20aa297c6590ca5069647785db034a176228dc51b11dd14a647d882d136220c2292c5090a1e150a26fc8bb09bd139e27384968a37070c0de85d689ff161c13244f78c1a184448444eb9a120d2c68544e59a960fac6a644e390f20dea270c73512fe1cca26fc6d90ee913763cb890889b7356c1498d5c89b31be435986b089af167c41544d389a623b226ac8f3117e1922269c53d131a14fa268c6d304a5133e2788520899723d40ca81c8899317fc4ce860089671cec39e89088963059413244af91de17644ce85d6895b22c445c8908893b1b4c395431b8632256418d4495845609920d9cb7703662de2249c72d13561caa248c6c5113a203a0e6c1cd11e910e621c88f6891b23ec22183628393072447a448b89e2125a03bc077099223ca0e9c1d311e91226178836288070a4c1658402890f08ec11b824e890b099422086cd0e6501b603684af11ed10ce11f843289071dd4105877a890323cc45f864888ff09c42bf857888fb166c2ff447b8dae1dd2233c1d3129e0732227c77d13521dea226c8bb0ee9112e44c88af112d1126332861d0d4d111e39789a70e65111645088a5056d110e3f787f104a5110639f873904c910fe47a840b0336072221ec52511d510de3c2843688771eec3d98908887310a43b484378f12099221ac52911d5109e2128427086708f4127443180ea069a217c6091332180a216c0e101c6) (ReplayFast.packedGroup 6 0x22966828d169147341c68a489b9a0a345244ccce319e9224e6718cf2911f32c420c488d99123282443cc8b193d22166448c9e9107318463b48819876314243fcc3d18a121f661e8c5290f70ffc613430d973e0c32437cba1061921b65ba8b8890d72dcc5c4486396ea2e2a42ccb4716b9002e0058b368803002c59a43f3951e0f4a153c3f3054e29921f9ca6114f500266b180088793358c6b3429985322c7a1b8c2991639002e14c800b16410aee1b88b06853321641e4840107e60a6415d8ace90b30dc4585485786e22c22004cd650011136e6ac84da89cb352427248539a8e13923e8cd450fa121266a187d0851b348414647659a3e0a32391cd1d0e45163e68d858e883332fc20c4417997a105a2d3ccbb0b4e1d9466345a78b4e334a421cc7b106b319c419cc571063310c3c9cc2d0ee31d8c60c43ff97d60ffa1fccbe907f10fbe5f383ee8edb2f8c1f2476388121db43b88be10ec62fc23b8c77117fd1db63b68c0c861b2ec418643c5975e0f121bccbad06f11dde5d48374881320bc2048777174e1e4c5db47778eee2f12417cb91105b2dec415cb650fcf2d3c3c6cb3d0e772c9c392cb1307ef0f0c58043d3954a0b7a1e1c41b0e4a0fdc1e98ac715460f0a392caef15e5106e54683bf94c229da15cc9f505710e864f982b880130e8400483bf1add00260048d768743106c1d083bf1ad90e860048d74851b0a3469a83a11a550a361468d3e8e471c8c69983a11a511c8e1468d3c8b1f163c69883a11a4d163e1468d3a883310643b28cca8833169c66b4417882e1d9466444178b4e335220ac4150eca331220ac5a719a10ffe1ff84150ec62fe220ac771180d0ffe3b68c1487f30fe41ff876317ed0ffe3b88c0487f31db460943ef87de0fe43b18bf487f31dc460143ef8eda30421f2c3e507de1d8c5f943ef8ee230021f2c76d181d0c3618683e50f262efa1f2c77717990f1620c83c50f262ef21e2c77717950de620b83790f262eea1bcc77717910dd620a83750f262ee21bac777178d0dc61b883ff05322b2c1f7437195de2bda16fc2df07f20f941e28ac885bf2bbc57a42b986f21cec15c837505be0dc43c644618b1e23c217ec461006a23aa178c2fd11f60bc43f388f88d6334b41d78d2e8a831fac2c187f8818332dc65a80c1196a0b5465b40c18f7e23da05fc8eb0066030405f825512461afa0ffc8ed0d1615040ff860086ff23f446b837e822309c409381108c63000437e86d50d6114b63058722863b227c47c88a5114214b418e45c784e20ba408981108acf23bc3078724877b227c1de44e984ce13a22b2c2710b8d14be41c883b0ace159226cc00109b1142613584e689130b94244448b84d6122a199c50911d90cb60ca852e834f23cc1968333034d0b760f782dc86f70dec47e462f8a060c9a291c8eb0a46260c21a40db91e218c44c2862e81af035c06d431b863623e223fc7f108fd023613c808c866f0cdc47d46518ca223ca326c64d11e518b631688f08c5718ac478464f8c9e23ca353c0070d4d17862f088ee856f0adc47b482980021ac2408c81111f1208641688fa903f20d447d4817905e23ea378c0050de1205641588fa882720cc47d4297852e104a061c0c311d5148629088ea8a3f147c47548138a4623aa3b5c76b11ed1d9e3b388f686df01dc1b7420f8002083a3b4c76911ed123e001848e8fbf09f43ef4315862a23e2407c27102210b8e13e82e28b7309ec2dc406384d6018a05ec0bd11d5031e06388ea901b02fc4754805818223aa062c0c511d5200613380248ffb0c7447c4313862623e218cc31911f10c5e18b88f886830d0447d433f867e23ea19ec33d11f505ce0b988ee82df05bc477417182e223ba1c1c38311f90df61be88fc87030e0447e47fb86fe23f23fcc2710af106ae0d588f2835b06b447941a9835223ca0d7c1af11e50e161c288fc8fef204c47c47f5902a23e22eec5dd11dd175e2eb88ee8bbf177c47745d98bb223ba3f9c81711f11fb631488f08f9b203447c40d581aa23b20e7c1cf11e907460e888f488cf119c47a45438a8623b224bc26b092d151e2a388ec8a7b14f447645458a8a23b229fc53f11d90d4e2a088ec869b0d341a98906878f166447942bd91f2219c356856c85330f1c14c8aa915562a8454f80d30f9a0a6455480d3153e2a84555855311da2a2c5478a79057a29740508a5e8f9b23ac07488ed15122a3c53c82bd076f29742808a5e85331f341db8a8b15120a641db8a890fe61f343f682bd14f629841bc873b05720dd416f878d06e227cc48e89f48fe70edc54487cd11d629d453c87ed05790a665398a7905320af23f6ca5d012a297a325cc8d0c96323a3eec8f1095622842c6862882db05b447742438482090c12747db91d619dc255843c889b1b6422647d99646184c5924491892223e23d1c2ef049d036606c88ec88a3099c37b847508a10cc63058330833f10bc0cf860f04c91e7e3cf87a312111e363c68a06876f0edc54944e589ca35423e8c4e51a9d1f361db8a9485730ae4519473b8e76290a3e4c8f109521eee478865b0c591ed661f828b18811ece5bb865f16f11ebe47e8391075e0b941c147a1991a1e2c647479d8c32062c1328799800a098a3c9cbb503e62eca3c8cb85170e2ddc5bc8b6b12a22d8a3c3cc3f0e823102324c64911e51a5e47580bf125a))) (q (ReplayFast.packedGroup 6 0x150e2a181410a7928a6475854d0296149a4b6c9811025154647984b912d9153e2a785511211088647b8221130712ac34f45f7930617da513ca251302240201ec8ed04ca11b43554027804e00f4400490191e219644804a2591e219642c486ee94471b6441b4a2191de219c2c584ae87270e4c47c49658d0e07320dbc7ed036e18b23e3c8f10cfe2592113c227041d0b5616a87c711ed287e0158800943b053c0a5851e943723b426284d29433182c2ca8600942f06843004557841a20522aac5570aaa24224ebc15f13ad285647a81db0399284e47e8a1187220df2507c60b0b260cd2506c7e1112d282e1d7872e94130fd41ec4a0582be281415343898712241a503c8f503da0722502c15b02c614fa501c60b04c905763ba89bd0efe05741324661917e13143ba415f82be055c29f439b96ee19845bc42df87360b7a500c8f10cb612a4153499191e219ec32b80da85bf0fa414b42a791e218ac4c8862c81a70a9c06982de93a7076c4e988f093ff307c619461b9646186c59249fd8b0a0dae33f836a93f7342442f8d0a830f2c8c0c38b248fbf1f7c484444f886e188c22786d1097609924fcc4c104a527de133824e93eb1e2425d877a93e733ac67e49f191e223dc0b084a90dc527be1e4800893db2c8c30c8b2493d72d345aa4695991a1a54647416182d605843b449e98d6e20a24f3c1910326093a4f2c1eb03990236039808c93c71cbc4d2873093c323d40ed81cc92ff25fc24249cd91e219644e649df98ca31b24d5cb230c2a2c921a2c8fb19f213ac44d8d011a2226aa1a1c345068527763bf815d0ee9276e5bb866b16f115ee2bd87f88cbb195c32e49d988ee23b24ebc6dd0ed12756305860109c5247647986591239274e2c588ee93a3076c47781e10dda23c24e7c06d095620324e6c8f103c2076c377858511dd04065508a9f01f6040413149cb8ff2094a0dec1bd0ddd272613284370d9a1e0232ec65d1211271e6428c9a938b2f7410f8bde938723d40fa81c893830eac1c242298452083a4dfc147027e14fa4dec6cd0efe088c39a49bb936610dc3bd49b983de132a4dbc44104ca26d636687349367262c25e895e829317640a485de93630aac13149ab915e1c8c26d8849079215dc00449a78b16175a1a1c343120d268e0a2814f0a7d0cb60ca88f312ae262c196499d8cb609924cac1ef11d9263e2dd85bd04a526365aa8b6a92e7128c24b497191fa0eb42df496f88ee17c24b6c65b0c9d25ae254876e92cb16143f649638cb612f4327495b91da1f544ad495f886e0994366877e92b723b426284770a79256624f849692af23cc2c986590ca1254e0e281a30ca116ae47b8439086e12a42d5494791fa0e44339494591da152c25d8542865b065419688f2927324e447e49438982125a4a0c8eb0f8a117c49ec8eb095619fc2904939876a16fa49bc8f503b207a40e7432d8b260cb249ac8f30b3e13144628648915b099411282110f990fae45683eb11ed243e47b84a9121d24c60a7814b102524b63f681610ddd241647c88e3120924ae47c839711de162c43487f4924f0ebc3fd421f8442087c47b46eb8dd619ac33789268dd7199c33786710cd61bac48449278e9a0992492c3af076a1caa35ec6bd0c61248e1cb803304ad24762cb865092370ebc3fd417391de05bc49d81728dcf0ebc1d5872a8a1323ac25086e70a11171643982ac8b8717142e1825292331ad43648828922f21c430886028b97172c47d46e18e561cbc10486e0922b116414f491384b2255c12e491191ee128c454890f91ee1b1445a490d91d6129c2a5843c9217099422086cf0e69241647c87f30fea1b042c4826492071fd410b856c9203162431548ff8fc61f9412948e98d7220a2473c8f7095218b40b5876891cb1adc31848e18fc62382088c1910221238e41e883f04c90ad615a88ea91c31aec31847a385da1e8a46fc127101d237618082ff049d236e10e839d04ad1c5e17a871187c60f62356c7110e2e15b21f5c6ad07d623e2467c7e108560e3c47c48cd80522002465c7e90fd6094a461c7e90da620a245cc7bf05aa23da45bc7bf0f721ef447583970066096245ac8f70f721a7a1aec38f11fa0b941ae40c791d6031c4928804908733a467f483599d233ea20accdd19721052419cc93194920c62738c82905f31a4641482d98d231f2415cc4518b11f9e1ba8c2e8f3b306c6174777983630d23b6c7770ed91e4e5be8b928f1b2df45cc477188922d9a3b1cb5116cd1d565a88b6c8837106c59f43c387862c6a39dcb0316351ca61e18b148e4b2c0c58a45798af2210c64a457989ce20d463f44e789ce20cc63544e7881220c462d440987ca1e4c62343e586ea1dc4618437589ce0dd41f2840917c9139e3b18c1c86eb139c1ba882f1755139e272882d17291396243882b16fd121e22487e716d11126224878d16a5112620d873b1681106e1fb872516550fde1e183f7162d0afe1358013083e0afa1e1c3bf07862c12012c00f001a099c02184870049001e33d800708910a5614a87470ea20a3c39444118c2a06243ce43fd8b861f94138859b0b0615e21f9c49f04d6130427343d391b61d521b6c3fd06d90eee20883ba854f0a9c1f942df854e2a3c16f841b154d0efe15383d3077e2a42146c28d09c91d963b284e490a70a3442948af8eca214a455cd071a2d) (q (ReplayFast.packedGroup 6 0x103c47e4b15881e23f2589c1f303de19220d8c12d0b3e06c40f788f2961f0be417d824e961b228444b420f8d42083a585c57f0fd92c2645d8a0c960f23c4255867f0ead2c1645d889689f31ec434281cd09f2026c4754b0391fa10cc580c38f06f92bee656841695e32bc447c4af9873e0a5a57bc4750dc12bd645f877a95e7117c17e825695e3238c2c488108ff3160c3fc412791e607b409381b095df183c302459183e607222bdc5910af528260ca8a0885e70bcc17a824e8e2f1c4438b82f3049d08de25182368143027404f824e812b025405088ea95db03044494aeb982e307a574c69b11f524861fb841b0c7e061c58842cd859a1e8447b40d991da036449085ac94fb325c2d3ca7d1952169a42ac8551a1525d6475843d12ea149a501c60f14052b9e1d688fa8387070c13242cd991a0b3464740eb8042007c5508a9f020203ac4758a5311d92926524872295cb13ac2d988fa95c731041488c3e92c330fc4b08c40906720cc20a46658df61992570c7d308ee1cba4dac7cb1369103620688d911e92b7e47687d30a79193632789970c990fae1f588f095bb13c424f823681f30d0c07c80ff068d2b6e4798b610f662b665b58b80950723ac53a8a8295af1f4c47649839142260a56ac98311ed2b4e0dd81b3120d0236216808c95a323c432c82a6890323cc2618480846f130c24b42278536084c11b8226959f23e444f8a4e81a323ac04980d1018d2b36006823f00522b121a6c02904ad039607280e7069a10b21c4c38d07111e465c3879116c22daa565c1d1125e072229bc53711d92b06475867f15812b2604f8800958f084c1304ac5849e1a8c4004ac388ea16f422a829e86af0d5c48344518b7a1142560c8eb0f82117c4094abf91721f0454044e98b7a13a255ecb770cd62de24aac8ef03b605ba2c6c25b12aa096208cc1190b1a23ba047c08f0122093a554c34b06ca23ec131884f15510b8e53d8cee85b70b6c17144a7894e099255dc8fb075a0cda55cc8fb075a0cfa420c359108223ea55bc5050a06094a0a6c14d09c12ad603b877495671f2c3ba4ab1875e0eac47d88bb103d045608981151021266613e89089327264c47c481791f6207c4cc8816856b23e444e87e1132501b603682b4955b23bc1cb8aac955f28c40018262932720444c987f2955b00cc0b64aab91421fb2554c00304c92a9e36b8828954b1f2c2f8492991e606bc49481aa95470b4c49148e98df223a254ec8eb005e0b4c0624a9585a62a5254dc87306c52a6637c8828952f07cc328446191e2045408987ed113e23e208cc11908c223e204ac0950a0223b24a1cc2b1892312c3c38c170f39062e27d8942809f2034027880483132c8c59281890316098a354c54b0d51111644f8445043a23e254ac21d071e095a549c16d00be05ba4c3c8ed06a6261c2a24a918432097a547c47706a52a3607280e7120d2a1e477838f11f2162c43485d8950b00ac0b64a8381a60efc0748a88857b23e435c82bc950309544ae825c911f09ec132476591ee228411045f791ee17dc3b343a191aa23d21a2c3a106891ac61d087648183030444744158d62030420a458f8742163a2d3c0c10b4d215e18388568edb27143b64375860e271415c837518690fbe4e283ee89cb0c1c15c84e517310fe64e283f890f7271443d4371860e0dc215dc30705750f0e15c830707850a66183829889cf0ae44e2830709ce31f21f2c307138a0ae41f247e785720c1c4e287e68ee30c1c15c8770890f0c1c15c848688130ae418389c508123162394c2b9060e1ca253fc2b9060e13945c9441b860e0ae420d43f7860e0ae41fb43bf860e0ae41df40d3860e0ae40694449860e0ae42248b6c90b3002c42c4831860e271415c8830915f0e84457428d87420a32429c3a110a51c8e1d0872291331ac444c48938d62224a20bc0c1082d10660608cb3083129f63588cde94f71ac46704a798252203a53bc2e511f529c647b82530d6e1a7a537c79116962d52536c8ed023a11ac3554a6391de159c22d860f14c519ae337866b04c929ae47d826511c61b3c29d4a6991de076c0b6487590ea16fa4f4c6d513d1267e3b3899f0ed1299e45e8a0d913a2832532c8ef0bc2298e4c985da94c330fc14a8c4093071ef44c14a5b88ee21cc3954a59851200bc12e406d80da23c252bc4bd0ef1295647988bd0b3e1942529caa10aa62a7a528c0f901ee1a92527c7e111c61fd2526c8cb0802094a525c8f503da0742524cd111a261a6c67c8cfc948f1b0c1324a459a1228c46854a4391ea07bc04981ce94830ae418383f70fb218fa51fc397147b0df44b487fa947722e43d8428784b20a14143890688cb1194229829e8def1bcc37b8252946f21041ad88fa880323e444e86bb0ad9002e183840114762c4451c8a37001528ee1b8800a9473061c57e46b191fa33641788cda860f2b0c3588ac3158a28e418388f09473046447746b191f2118456243a18d6223f215cca3905720bf41d04a3991de0e8401b82b8946f0aec14c44bf89f612fc24b491591ea024c0fa89e0870f0eac1c344fd89fa11c448a4a358fb22bfa519c1e113a61fb2518c85f10ba09920abc8f111e6196c15381570c9d03a655080e9153d155e2ab8412945f054c0988252945b23b4515c4fb09fa094a4b1c96311e5053611182090efd050e0a1814d0a7d) (ReplayFast.packedGroup 6 0x1f4c37043e187c20a5a59cc8f50816276a016c8eb005a031a2d0c7d30b412cde450889695ef0ed42e04aef91de00cc53449eb970a1e443d989ea952f07342db8a969577000c1a34841908228dc13142f185e223f2557c46f15dd2aa633588f0949723f41cb837c93b723d4525892f140d26be37f8af692f323cc34682530b32169230fcb230c3e2c924afc6cd0f0a179a4adc9db11e1254661f875118811f365c18b4b0ec51b7e1cc838f0f9919a651b8aae838705240e185de8aff256c34988ec878f07cc58e83c70669159637f84750e5514f647d8815135e2082281c7b90dea1a1226ac46f0ea21cb2240ccf7065633e2234c6930b3e1952217cd091a162144554429b9456094c37d87b0823317844bc85de81030c5403ec11911e101ee14d807d0102000455d842f11aa01ea217c8f111ee23ac3de88a1095619fc3b4842f09e213cc129857f0c5110be3c488eb0cfe12ac45087bd0f9624f4448845b12be1614314407b8102005c1e8807b11f2005458143cf91e2128c3f6407b87a2020403e807b06f90cde3dc8b3080f711a4000808100fa01ec14d83d107ae0f3c47e8abb085e0e641c7833688fb1b34501433791ee23d419b847d133d0cde3e588f3117e267c0f98481025a167c2cc8593066e26ec1d7846f0c1e180c47885bd046e094a240c8f3117e120426a84750b7a275459c860889ab094c46585bb0ac911f644e87cb03e607bc47684770a7a0564260898f08fa1bfc2328891112a257c4ea858703461b7a23ec98f03de23b423b81f304a6232c2c0847d1206280c19a8b1d025a0ebc19b442f8002020403e807b053611a455d88fd07ae0f4447b8501169e0e641c788f9113a13543e588bb10e61b6422688d50efe01dc0aa88f50f121e14501895108de2cdc45d812d0b36167c33482530b7a10ba26ac4d5071e23e41cc8501079e0f5c1e8807702aa2cf40968337075e2d0455b825311ea173c2de8b4889ab13541eb8397071e23e444e83990a020f3c1e8812d066e0ebc28185bb0fd616042cc890311e6235459f899e8a07140455b88f50b9e079c4e984af145e28ca26acb3d0a06054c27d88f5146623b40e78a4303e613525a7c3d100fa02041be4b49826207825a0c12d071e23e444e83990a020f5c1e885bb0fd616042cc890311e619a446a8b3f91ea173c58e81e7125a280a59ec8f9167a16ec2a088f0967b14043e58ab71456094c47a88ed08ea16f409881e1039e290c0f988f30c12275445f8b398c1e26ea59bc98f0c092cd62cd848c966711bc3078602957723f41e888ef072e0df221cc43911ed2abe4208aae92a30e641c7839712a223ba0d6c8ef0c1e114c532405d91e607bc0d6805d0eb9113e04988ec885f14b40f982ad085e23cc30781ef089e23b2253c1e703e6074221cc4a7087117de47b87850bed041e47e83970ce501ce08181070b7616042cc89ca80a723b4479807303de037402981ac88d30f4403e8081000211a41e8808100fa0df447e83cf07ae01ec1c788f90f962aec3f0844d11aa23d44b881ed0b7e1b941d7836288d32ccc47983d108d20f441be88fd0fc20e3c47c4b3391f625c2234c8bf11fa25c42df83af0f961b642268363103e130c2ce85970ad6094c37f846912492aee47d812b15752cc63e585b4965701cc06c45b98b0a196430585b8932b26540e44a2d974a079c5d14299945a0a644a58b1885330a64598494b96462c944a58b10955334245548d0a965323c444f87ec9397232c4e54b2791f2162c3628b218f9a15b64d7856c8ab315642af82648d071a0c2df49c190e21d3439648dd85ee27020c2c8f9102226843fa4183830a060c48342a38026003c47d88dd07ea04a41514b1f91e222841534b0b91e2228433f8b0a85e70b3c179880e830f2bfc39d88ef165a2cbc0c38b110e492c760f981ef13b2180a2dbc8f50b6e073258dc8f70f7e1da24dcc9b911e91f263e48af1836e0992523c8f3117a24744ce865089bb1e3c26e4a1b91de182c2c385de8bef1b0c2fb495191f222744718a4f056a161c523493391da1f5450d486d91ea173c49981d090c721b44318b7716f22dbc5b1895116c12b2e47c889f0ad92a1e478889f125929ee0ca8a4288fb21cc23e4a7794ee103c47e4a7791aa173a44cc8ed15120edc0694893829e05142a242878d4a0a1a060c0c11131106620c889887df1064449437986f20fba1b8c371166128b614c8b32913329ec44c43ff94f633c21fcc3f9138a0ffc61448c987f23092343c3f91845105e65784168d070ebc47e44ef812a13bc47643fb91920fec4794501812a140447641e78d0623c434381e711d51a0e477868311e1026e55b88f5013607340fa8a2c915b23c447c88ef0b1621a449685df0dde05440df88ac94db043c578408d80420232527ca4f11f1293652688f891cf239c478418b8946062a26cc7ef0da2136251fc397150d13f62de84fc944f043c53649e991fa21e44398a770709259637989e88bb328fc47e41e183b607844e985d89257289c47848cd8cee259235ec7e30d79223e1c7892a85ff08fc46642bf801a0afa113c2ff044d13a623884e888a31d1c35f8751111d0d5e22c845086a33424685835106ad2aa61b38aa8933f2b2c47a4339933e23da16fc2d105bd020e47d8083010a0ce21aec35d11f91cee42b873a89171284261848a962f)))) (q (q (ReplayFast.packedGroup 6 0x153a578c4f115e22fbe5f78520977f23bc0ed8bbe92c323d435182e092872f5c4b08942977f23bc0198bbe97d708945f540fd81fa03e25cdcb9b078930963d589d6984734244208d0a983b1b0c3b74b2d965a2d0a60dca7311d62bfc477863f060e26ac2b44a9185062a42208c4111649306625184be982b31245eb4c1380662552608c27b0ab1303e19488e284eb09bc13a85fe981b1c9431f423b84762002305c60b1a15302e31f8b568fa318fc3b145778fa215da5d5cbab105530263ce83d71055301e6108c32980b1d8c5d34c0398922f5c6364c0188d6180229dc8e30a752ffe5918b25031209e430a4a85950a23ba5cbcb9706f128c631f8b5716d5247e53988eb11da2a24529877081eb03d448347f984be247c12e460b86ca0d9c13145879a1228c468543db8c16161c2ee41e38e8e26d20c1c8ef07b628b40c181e302dd0bfe2ce87f88123010404882fe91bf065c46f4bfd91f6165c42888208fcf1f9c3da882a97f71e744154bf9821a10dc25d84c697ef1e2419c474f91e222a43a748e796ee2edc5bc47c791e219fc3e388e704c92fd60d1881e8bcb1794501452388b61534291419f86620994235819e978b1ff418c83eb17891b1e36787470e59084610886c697e7199c48445e191de182c2c285e094af1e2452b499b91e222a44bbc58b0fd9213e42786f08f9313d427689b911d9172e4cd85ca828f23c425589770a42051c3e44a4f9622293a5f8c7d30f612fbe0a3843c819722a4065408183ce0202527c729149d2fb65db826293df0a343e889ee949f18fc51a83068b97047409185ca905323e408781210b12293a3f9c8f90d861fca2fbc6bb0daa20a221cc5f708712fae106897c8c2b185430c826497d31aec46149898d52289c23585479312151a2e5c8fb11c6207c2e586cf0b2e09925f3cb7717012f962cb85ca97c709e41324bc9914223c250bc1bf142d25de291803712ee2f2421e47c58f8a29c25f0c8f503ae07a40e84bdf8fce20aa28fc1410a3d2f76423884d1211115e27984570a4125f6398897d0e692f6e6378c8097b318540b74bb98c3205ba5c9c84f04c92d7e3a38264968f1f2c3d849e591ea075c4f2480180562004136825a9677196c32c865d0e8a09924f7c4db0aee27ba054c0a912452126424857695071ef44e24a2d87b60f7c48349c589da24863e787b08af31b4c270441596762e4a04ac09515050c1e59d809512410ae662a8095167628b420a89c505720c1c2bc8ca494832cec04a8a40868b2ee41a2482b98aa20aa1bacb3b012a28b41ba44e5812a2cec272488398aa220a2d4cc550b510f0e04a83c289cf315404a8b3b145a139a3f3c09516761f9a3b8c09516761dc2243c0951676121a394c0950e5129fe04a8b3b14fd106e04a8b3b0835034e04a80d28c7f2cec31f444996760254224485996762162005cb3b00162d1c5af483198aa2cec04a8a2d1061136e5dc84da8aef2ee42bb4bd798aa31725a2cb3b16892d0e59d8b42974b315462f446388c62e9412f44638f8a118c2904bcb895619dc5e581470a412f2e33b87db1796148a5eaca1d0e5903363ea84730e550206066808097a7287421b826504221daa5e8c6d9103d035e13680d6974b0b545d24bcf91f6165441f89a8979b11bc4e0499d8cb22672012c02b00492f2e01b8bc985aa095a5e3c113101d020631680db07d602025e2c07d0fd907160d081c50a75029e18a80a7063110260f385b687cb2cec62a809507ca20ac5dd84089463210413c8a30978711dc0ac86e08f1b1e341bc4bc191de00cc4778113177f0e740b64a8f91da1f4c5474bbd873a09525ddc96118552ee65dc88fb1aa6231c6aa4bb99aa60fec6aa479196e21e424bbc43d12ee10d20dec1c503792ede32f81b911e5237e08988de976b23dc3de876894df23cc5b18b6f14dd2ece1788672976300ec13145eb80620a242c645e58bca17ac2ab4baf85c634025d6c6fd0dfe094a41ec03704ad0d36169834c8fe723e441e87f297430b4c5d042a591f208741524bab8f3a2e9e3c9876c85fb23e410e8ba6806f0bf401b88ee85bf077416f41358f6204d42904ba991ea07bc05081c8974f0f8c3fe4ba5806e14825d1c21d04bd2e860178260958713cc37f8ac2973f1e8c1be4b9991f220f44c94b958412089440b4b93812a1f64477818901d624825c8cb77036a2de25c5c1b916962de45aa8ad883ab07bc0ed809308160752115c20b0456205a52fc8fb0da2205c115862294bb0e643fd43f79052094a1dfc09511da2a2452983f6876f02541df8a82812b297452f83b7012a23b25c4cb5716d61f325c3c207042e205a5bfc4770faa1cda5bec7d30e6d2dee3438c3696eb23f42058b72877f0efc0698a5315151bee47e82eb0816251a27ec6fb09f92dce1cb87fa96db0a5427049a98a7626a4209493591e61a4c49a4b69843e08744c1402d91d6038c0164b67987e1afc6204b6586f22e045cb43d7987e114462043d187ae0f442e74b5d91f20b9c19d4b4f8f7a2d3a4c1c98311ed2bc63dd8af096a7044c18a4b5188f2010c3984b4f89561dba5a4c6150c01171e09485c686f328b41bc476d945a1db21e2ca2d078921be516886e861b28b418643e5945a0f923f3ca2d0fcd10265168408968323e41f182e70ff9282e1d58a0a961723c42558b0a967f23d40f681c8967b) (q (ReplayFast.packedGroup 6 0x2bbc4aa805500a1022647888eb095622a447788fd11ea02a41cb83af081a1ef404482f1060625a4182837311f617dc08d811f032a0b3c479802b02f624ac12d814703ce2a14549807d052a18ac4ce813b15921b645a8413b91da1f4c3548844823f23ec2fb88eb0f7a12ac45483af023e23b43e987b0811323bc52588eb0f7a23d411e823f059e035c5a34055860625a4182837305d60222028c8f503b600cc1cb83af1496041c11f823d03960b3c4b08c3d0a02024c02a81f302f223b43e98477151e2b843d88a3b15be0564395814f0a26095403b820904ca114430a80fb0c0202f42ca859300a223ec47983f50355047e47d88f501422ea443689c3039223cc0f381f302f614843f68af10b06094c09982ac823723ec47788f5072e140427684f30f9213c447688f304a605ec2c1859d0fda18ac0f3899d0b9e0734336846f059e07cc300802b1771035e3de84ab1152140427984f10b9e079c3f685890b06094c35d88e10ede23ec3e584370da611bc37340bb91f622ec5e8400987920022058c8fb0b3e2d12054c11b11fa31dc478870111de0e5c05488eb0bfe09d44b482f1075e23ec36c89ad156e135411d40a9823e046c47e8c7712d20bc447888a90e0223bc1cb83af095619dc27a87bd05fe00cc4918aa30bfe02a405880bb15aa10a4556816f15261aec03e816112d223ec3808397075e0ed440080d7083a1a84347827907fa09ac30a82530b8604ea0b0c9ad0c6605840e242ff8f7a046c27a88f10cee12ac47e8c7712d20bc438088ef072e0ebc5e5836109ea08ea0e2c8fb0db2071437882950e5a050409f852a827704ec301423b91f60ff45e78bad16be1bc208fc11b11fa31dc4b488f1075e047c479417b91f6172c535411f91f6261c5a2817d05fd046e47a88fd18ee25a4175830506060bc447888a90e020ebc206808911d612ac1dc819517521f2447688eb0f7a23ec5e787cf023607cc0e881e7087a14cc629411b928a139421b8c1d04c9022647a88ef072e0ebc01985ff03b61a8c57781cb12aa022461e8a93023608ec0bd811e877323f41d78c7712d231ea08fc0b3023e0eec1dc4c7b91f623cc2cf8b4498ef10344778701149531d62ca8820930f1bf44c38bac97cf00ac3504967982e30545eb8c3f1882259c3ce49a991da23ec5e787cf135213944a288e28f9b1f345f3498b8b4a262c4ab4c7395b62e5a638caa10ab22a7a52bc9a514ad021e043890698d7034c3924c55989a2cba621cc7910592e2e03a8062851b33b467e8d130e460a341e48b8b00113016515857e974b30545eb89510f3a2e7655e8ba6926723b423b86931265185e4788b4b0f663012134c617091d035e13480d6971715dc2c78d0d1a1e13ac6728834956f0ff455b45038f96140a5a2c8fb118a1b6429e4a2d945a23e255bc8e1156d26166438c9a8ed726143b54987956e08da3e6cb6311e6261c5c587cc8823104459146699a1219a46854acd96461854592486f88d6180a039c10b00e50046008800f15990fe643783f8861b0c341fc487b90de21ea26dc30d10f50f2626d83c891072e944414b43974a31ca597cba518e10dc61b88b4485330a645a243c5973a0f121efcb2f1685060e1ef818295e32bc447547c788521f1a5e9cbd311ed2e7e5cf88fc8a47148c47545f78fc617da1edc3db11dd115e22b88ea8f9314043e441d5832a075258ecb7311f9237646e88fc94f729ec47a4a6d85e2103c1c148df824229b23f2c1ed1639023600f808c85eb0bd446f42ff8fca0bfa4d4c9a911f515ee2dd857a823701f408d476d98aa1db2189c31311f10ab623a82ac97bb11ac1a9410195422a7c621810094ff2f7468540cb819623c24b9c4c312e5207e47d89a9103e231c372446394fe1db21b0c46311d50d7e1b0835f04c5182e3058d08908f211c685404d8eba01340d74b5f896e25ca378cb5f0de1118e231825a98d32e043c64c4998922e224c4cc7919011bc621b88e30de20992272c8ed023a26221bcc4e506f1319e471881e98c313c4279825298bf165c21b46ab8272094a2a3c8ed0d52151c3554c5d8e7e11bc39b4bf396ee2de43598bf28c7f18fc3aa4c5b8f9615925fcc12117f131664548b4e98af23d40f78195039131565a58a7e98a723b43e784c70a6e1e1435449ef9936325c57d85a705c633ac6808cfd1a223434391858f13dd314626085368de31b4436186f0989723cc46284c50d26167c3244187830e2d0a5ebcc4b17ad28b61a18a2c978323bc0ed8bc0989331145c0489991320edc48a8a72945b28b407a4b8b8c7e00145c5818898232a840788a9e92772a8454f8c1102010c5e4eb87ab02b103d647c87fd12760c5a012c09f004903ce54f80f301e9311e54b81e70c5931163d98b628f271e4c3b647279a12342c2d9836706ca1c9a621c0050ab130f647a899f08ce026416742f3813a027c050811305e530ee47a866d10da066c0504c3596ee1bac5bc4bed96ee2de40dac1b517d929ae092811d024629aa4c3cb6317021f344c38abc83732ddc5bc8abd037206d43cc4c3196ee2de40dc81b5083930be023880c985b0ffc6804c1b806e14823a5cc3f0e9631024b3c747051e1db45ff87938fa21e4a189c31912ce0c4a20aca7315fe306c31f8005082930a661f8c4112a22d7a613c6d514b5261e4f6863e908b11b44c3454f908a) (ReplayFast.packedGroup 6 0x305c60f873911e2220c2558177188225443a58a611676164c623417799ce23e460f8c33182a2d0c4438aed068a0b8c57d8c9b190e31bc41581770f39072e38085d882e3235446b88fd03c6339c47c88ef11ea076c5c7887919461e8457f82bb16222c645b088f30532002c02883ab12d20e446a08c2b179219f445f87cb03aa346450982e1142a1c040f988970bee1c941ef8b5b16de218c4f58b9b07f2072c0b888ef03b6142c2868aad00fa1fb20b8c17111de28540f988f3117e0bcc4784171982e2ab411f823d17821a1c0b8824f186e23c45a58c6304d621f41dd8b550b52298456d8c4d172e2cbc60f888718662bb460a8c6d190e326c57d82e3068a1b642b2844283971c045a387bd03950bce1dd84e483c721e447988ef06c223f445f889d075625a444b839711de23f446b88f311ea075450a81f305c21f2c44e81db06fa1c040c181cb0f56078c47988ef11ea075450a81f30d8a0bfc47841e3955a08fc11e807d00ae05c412789f104d6232c09e89ae83971c04477857f168e1efc0198aad0d2e015c023843283071ef42458b4709e6232a0bdc4130aae254c132417796c2185c4794171806623d40ed839705c2015c213416193b22b7a0a3c093028d045e25c85a481eb31b4642889b190227ba059c1e304c9020635b88b480e31dec4d2877880ab015447c840d11de0bac1c8837d0e0202cc0b0840d11de0144040805511f20eb417580b305ea2c0c1c8837d0e020ed411e823f11f60ebc01981cb022e1b643e58735124a1a1423c88b904aa0a3c35f80710b0623b40fd80f482c308ec47540f5811e10b42d640b391de014402a88f9081a0e44175837d0e0208f411f88f1016623cc02a88f900a20eb4040840d11de0e44175837d047a08fc38088fb076a0ecc1d383af0066072c08b86d90f96231439a86851172095414a829117fa060c07a40b391d612ac3de817911da02cc47587bd09ea2d1a059c8f518760b3c0f389c309de05841798521022605dc01b817081031034477805511f20e44175837d0e0202cc475823b11de015447c82eb072223c405988eb0956103402883ad06fa1c0447d83b5075e23cc28186d9066e2a0c3e5850111da1cd4336871f010102ce20688ef00aa23e41c882eb00a20df4059850302f502ce02883b5075a23ec36c840d11de015447c839105d60df438083af11e623142818915016623b40f987d5098a25f432487810e7e317a0bdc8f503da02ce47a899f033a066c219405182f623bc02a88f905d60e44206837d0e0202cc11d88eb11aa014211dc7bd0f922d1a059c8ef00aa23e41758391081a0df438088f1075e23cc22888eb0f7a2b745a384f30c2a01540bd840d11de23e41c882eb06fa328c60b8aff05762d2c5888b190e0219cc2fb872507be2d544788adb18562d843e5845111d61ef43428b8f11e61ecc5cb8c1f1866259c5a38501047a08fc47a82cf039202cc0f9893310da07740f389e515062a2c2558a731a320e8c4508a2d0fda03b4571807d01e60c6419583bb0475185647d859f09191146206805511f20bac0bd88ef072219cc1be87cb11e6257c38088f1075e00cc028811708a21a1445c825501522db414a899d13661b4c4f1862f08ea25e208bc8f911de045c18c806102e117de06983b7151629d42bec7bd02f10146477803307220bac47a8a4b177e25543808050839723d447781cb17821a8a0eac501012615fa0bdc8ef0a061ee402a88f905d60e441d7840d0c2a1ee437a87cb02f6075447587c90f6105ee3e586f511f20e4447888a10f7223cc3d8850102f617dc47584ab15ba13cc2be82530d6e1b4c44a8a9882f723e417588f111420eac1d7817b038a0f8c254865b062a01f4315461591f60df433987010b861f2c476861518ae14043d8461591f61b6447988c50b3e225440a457d91e219642be862a8bef23d41708a1503e60cb22e5c6190c010dce509819d06e51146479868d077505ee228844102f503ce0798aa08b871f544b745838db21f5452d45338f1a31141bc452b88ee0562272c963038911462548bf682f7278c3dc817a882f043c27243c98882242c23684468773325c20b40d7919230da02ac3b901ae015420688ef0a060f220eac8f503b607540a385b6879323d40ed85b70a020cda17fc6f50f721f2c17f83bb91e6164c32c898a877323cc1b088fd075e02c21b0c0550a06015447e83ab0dea23cc47888a901ae1ee436283af081a23bc47a83b911de23d40ed88f111521b144368093142a07cc1b043b991da1a4c3e987b10a020d841704373833610ca1b0c6f50f721f2c19682ff838a0ab63c4896a838b11040e289b684771e8457f82bb05322d645b78b8517361a1c61b8c4d168631e46428c9b001621ac1fc88811106221c57d841919f22c4447783070ec62e9c3ce882b18de320464b85a707fe3404455828d117e20cc4dd89ed09cd071623789e282f711bc2d5411b91fe23a412940d781ae140c02a40d791fa0154206811b11d61ee438088f111ea08fc11e82cf01ae2cc208dc8ef11fa23ac02a87b9075e103452585d905e20c0c47d88e511e222a4255811b1661051e280814682f313b45f841618a0202840a3cad70f6104ee3aa8c48823f289448081e700da1a5a02ac8d500a902a6237875113c5022635d8aa680ab02a447e88ef072e103447a80890066))) (q (q (ReplayFast.packedGroup 6 0xb945fa848894a30d5c4774a4f8b4e310c64c4945928a23c23fbc8f513ce276a2a2c8f9107e20dc0cc87f68a6b0bc43f0894711f114a62a288ec837b165c29a8529111206f23aac6d90e5622ec37383570b2a23bc54d853d05e2251c47c45458eaa12ec0b28544948325bc47c4a2d897a1e2445f8a5715e928360288382940f23f41d682f7070527c647e82fb0b7d261e24f8252896b00dc21a449b893612d424b4953876e254a183ca41060e23ba463c3a906850fee1fd88c711f5095e58d821f04ad257e091812101d231c4476494991da13b43e78536907b08e441e485580ee21524a2c89f0fc22392495c1e70cee173a1b8c37116460a6415d8aff15fa252459245338a6623c22d5c5ab11ed047e495811e86f3106c1bc4449930e23d220dc41b0891036e06d88ee830f257c0c347f58fea23e22f0c5e111dd14d629a88fa8fc71f8c4a249ef96e623f2180c301032e29e2326c64d11e526be4d78c8c8a1b14340c3401d803a00640c4401f8046007c0c449eb806a20324d9c8f513ce281a259c4b3088d1c7643987af11f500c601889b28933126438e490591f21f8444f890480730e3c01c49d9871e0e024ddc8fd071e2e7a4afc85711fa14344af8afd16322c441da8b728d4b0b14352467991d619e45f749b791e2162c33f8b2893670a2448949b184f6192a40ec81d0ee9254e5278952927f22ec3bf46ab8e0225921a0c2ed16050cf647d8341127e0cf20bec17d0d5526be64782cd1361269647686a904ca12ec2a247bb806e096207ec8f1113e24aa07cc7bb11e103de07c80fd01ee0d1a4c5c8ef11e2162c0f38719029226723ddc4a50f75261e0f789e7039125e61cb858c876723bc1cb83b292ef23e42c5889f120525d647e850705f2093a4b7c89f112d083e107824e92d7274c54349698f9622ec36c89dc8feb162c44f87f484470e3c5d1420b8416088c396496791b223d2434c70102f118be31788f0872721a41c9496591fa0e641be494191e223dc45088eb128212ac58584f309e229c24afcb2d0fb2061a4aac303060a0f544b04953962223bc57e87d9181925461d183a91519178633f85e0928b1ae4553490b89fa23a623f825291cb065444b48b590e62dfa455c8bd112d139e3f088f88573139c41982b9113b1e84632487991f621cc29e45e78f96179a42ac7cb09bd16b655a85ac893b1f2c24e48479932169a047c8eb042608640478263085a2a72352c2cb0d4921163e7847a90832aac47844b197de12c241dc58b159518c6221863104a520ae47c839110032d4c47c47f383e610f23dfc92d037a09923d5c8f111520f3c465408d976e023205ec2a9056602f23bdc8fd0816292a2d8cb5514de2dc44f5443d825a167c3ae40b191f621cc058436991e219fc4bb40b991d612ac3de843c816f23ec05b80b900c2098c1b482790b6111261db885716322cb45ab8449189223c23bcc8ed11c6155c23683528a67121c299476f96c6118a3b5ca7f1a111d563ea84bb0f011d2e17882eb112d1ce64768a8b01d21ca238fc8fd05ca0eb41c1471d896e125a378c8f10946266a0c4c1890fb223ba0b9c17315262ec236fc8f1113e18aa1b1c36311f91a1647a81ef13ce07221c3c397070d19b622e8a64837f06fc47c448389062672328c5a91109128625089748c5f128c3a740898fc602222eec15b0ef115865508561153d161630785dc837f22a431740db91e216142ef81bf01b518ce255874e89ff23e447187f50fe613fa248c8670b161242317c8f910ce2c9a30bc35302b2155a2c0c8f910ce16043f58490886323ec0958ab883f707ec21840ff94a203fc420456d8ada1b7a2d5c5ab086e1daa30acd190e4517de5d68b468b4b2154684422191520882232c46504a515fe26087748aaf20e441d8c0e8a432b645cb450d8e761f6459645038db61dd2272c8ed01c22caa1c2c869070912e64238d0882772d2c5aa813b11e111463f7896486bf2e041e240f195422a7c078835e8857196c383435f81d60d7c07943af898a193a028c18311aa01420c1c3af11f901460288183075a23f2213c07d14d1060e47e8055030508de62688828307014447e83b511e623ec45e88ef11ea23c44508a0d112e2c5447c82f114261c040c186d90fe21fbc47a81db122a026c4768237084d060e47587bd0916060a213c0cd088510565d387b311e1104e3c38c168767304c47743a78d8a1c721cdc2eb128d0d8e1758b0282f719240bd865086c3024c50a434591ea067404e81c885ff0b840cd819d05e505ee0ad817a85eb1d0c59d42f391fa10cc52541e396aa2b6a0bbcb6111e630cc60a8967073629820b8c34b16810146479817111fa01441d788d511ea05dc47c8b1511de23d447d859f118a078c477839111f62314380842b166e23c20f1c1e311d62f044788b3705e2251c581826b0f961b642b2848c83c7122c3de88fb06c6060e22184f3168d05de58488fa82e3235457f82bb16222c640b88a73076e1c941ef817700a223f20bbc8fd10f20eac4b487cb1a3230ac4778d4111e62d8457f82bb05322d6c5b789eb0016218c5c78b9b07f223ac24588bf0f7a328c3d088d711a2234c0e58a83168e05dc44e88bf0306225a0bbca8b0a0213cc47c841507222e2433e8bc9172e225c4648443186e21f40bb88f311e212ac1798997188e196c32c81c482ef) (ReplayFast.packedGroup 6 0x101636c8ab2873f0774202839f07c11e3643e887f177630da3bcc7d30daa2eb439542e991fa0ed41744725876e1c923aac2131545152626287d50a911d4e3e68b96814b23d45c780a5172d1d1e58c8b2c8e7f2e6c1e280a51719128647587bd09e212821a6c1830b7d058e11f834c82b7056c0b1853685cf0b9c504455d91d61aa42ae473d83d207c44834173964223e2027c805009e05ca365c7cb0da61dd22e2c7770b891ad636586b507ed1c863de8b468e3f183c24746498d261314324470d96de2e122dcc5930b7117162e28ba4858323b434982c08e130bc41be46f78d4224e216ec61f05b91a9e1eb8c148d1b025c35184330426248a329c7010472296a327c8fd04722dd2321c2391639185e30b88ec8bff23b4471855717b917e624c82648be31f045984145828a1cd22f7c7a113bd17ae12986650fc50a0e64682c5191d086614182188bcf0be40504379969614ca1aacb9102010d3e5c8879915790b5647d84450b2a21e43fe425b83060e0a09dc25f05aa096c01b85ff102500161838b4b0ec60edc286813b11e21e341bc88e7157a00140c44103960223f2072c0e5069e0d5454640ef81de040c2edcbad0f961caa0ccc1990bb5178e1cb82390bd5176e0d086ee86a705641a9814f04c917165dd8c148b2f098c5d340ab986630540558c408aeb08e457b426391ce098a10cc21904b915b606983b715120244539454585e21f84329452f8dfa1272294c23f143d141647684770db9139e1c9856c89bb23bc22f8a2084c71ecc55e88f300062e4413144738faa1b644ee87750882130437b88b4888b214463a43d3832a24d21abc47900862a9218cc4bd0f121e02174c8fd048616fa043c4c5118a2112042c38f11f900fe01f80850e42021a16ec61b17c606220f1c2cf07b102960ca88f11696078a043c0a5010d0a5e0ef8296853f094c36983f6853723e408982e9063109063258003135d08b647888a1095618b2112c1f30d1a07320e7c4370d9a179a0dec99d11e104f603982528273219c056413787221c7a06cc1f30d2606ba066c077098a06aa04dc7cb0dfe026c3d886ff0db21f2c46b88fd019a1f8447c838f08ea21cc3958bb2819b1bfc36c87cb01b204e40e786ff019a235c06c813911fa04dc09e822d11721b6445d826704720a2c2de88ef072e041c58e85d90ff209645588b9500de00cc47588f1037a235447a88d711a2234c36c88bb016221e42ba88f30bde178c4f3885510da06c429781e70dd61a9a0dec1bd11f1073e439872a838f007c530413d8db21f2c4398736826f23f406c813911ae1bfc36c87cb026e071c09e88ef026e23b447e80d90272235c46888d30136033437f81cf037a160a0e7c8bb0f961b6429488ed11fa23e42c182390ff6176455888790bde1de20e3c737088e08e448d41bd917208e41458223116e23da09ec0d9020a03bc4c7413781b223f408280ef072e263c47740d991fa22e404d80cd0dfe1b643e5847510e60a7c3958737006e08e414580d912262a041cc8397043e23bc05688f082630f4c3a940d98e561cdc14f828b0f7502b641d88f8815730545d28747187d026e3e588fd0206041451588ed09e623ac098813d026e141406686ff0db222ec46988d111ae026c4798855037a02ac11c88730e5502ae0818105145623b428288f503de13cc47581370a021bfc13388730aca1cdc14580d9034a23d42ff838100de279c0e780ad015609620dec8f111ea0e3c51f88f903ce251452141a585020a6a04dc103020a28ac476850511ea13cc475813d026e1bfc36c87cb117621cc39b872b0472026c2e2859f0d1207cc3028361046623bc0fe852d14061c6c1128643106e0d74273409b8206041427988eb026204f409b892501361fec47881e7147d04ce034804b05a61112066c87302661f2c47e824114a223ac06688d50dfe234c46888d7038e23e447988f501261b6445d82dd038e23e447988f501261b6445d81f513c2073447788f103ce11641ab81a507321c3438f8b31026e1cac0de8673088212242fc896286af11d439b42dd88ea17c42cf87370b8a0d5c24481f3026219cc4a381cd0732079c0d288f083fb12f426e8780834b1cf447985db034a110425e89630f0207f426e41c78db215143f088f311ea024c36c88bb0e7a11cc25e878102d6137416e864f039a071c4b544738e7e11ca2a2c4750e6d11ce22088e30b2e20da099c7cb11fa090406688d514a223ac37f86d9117604f4099813916621cdc46988d111ae1cf4384870d08e61b6439588f306ad11ce47c847311e623d404984bd0f0205ac26e82dd0c9e07f41b081cd038e274c2eb44738fc21514220435786ae167c4778489128d090647e88d511ea103c52888eb11aa033447a824103de267a120c8d511ea294447588fd081e235447a80cd012616dc43988d5019a23d40f788fd06c2024c13381931176251447c87a310aa1bfc36c87cb03ce11cc0f388ef08b2235447a88fd04ce279c37f86d90f96090439a872b027204dc598870d034a25a422044738b82259423988ef08b223f40d2813d02721d52239c47312d21102239c7370e6a11e4239829a94a31f042798b30853709fc06a40cd8dfe1b643e588bb020a03bc08188ed14560a6c23988d70a5221cc47684730db2033439b87090e1a110452888fd0db222ec29a8545128e)) (q (ReplayFast.packedGroup 6 0x2a0a042c8f90ffa02141a583eb062601f42cf8873117a20dc46a87cb028a1efc0f3886c83a707cc0e947fd91f202143fe41fd881a1fbc3b782f7021622f42cf83cb134223dc478819510e61b5441b817111f2234c468859f0fde21cc36a88bd106e20e410b8201093a1f2c23788e3148e1a240fe4171843e021440481709343087c36a86bb11f202144d0410b820a042408586308edf1b543f786fd10e622ec29387cb0edd135e45e84d6892b165424a41e387c6078a553cc6d18de2fec63287b9182d2a7645c87b088230bc43f0837b15ce23f2075c3070fa203ac20848c38d72230a54dcd0910b6342a54cc2371296220a549c3b710fe2bfa4e9cb1113a5276616e87d092e331544b8894b977630ca2c6c38f0446163445c8c1a914f23ac1328a0308b628742b7848e8ceb079c33a85ce8d1f07cc34781c890430b941d5823913b105ce47c858b114e21940b942a580fa162c47c83e305491fe610d87f887bf23ec410844517250ede1db8b2d07be252c3924a85969623c45b288570f662d8c3e847438cd6199c338874312112a0e3e5815c8d8323e43608b988b4f169c1208c9694ff23b45448a530e5129c65968a3901a50ece3e88a39060d017e1d9805f155929ae47b88a90ecd290e521865c94bb14043424197832e0d223cfc79f1405296e39d8a6e89bb19fc26e4a518e4a1f4217ac2f51339290e3a68b3a8f031f2c3c049b18f9626c251fc8f1095622a41b44a098e0208e43e5814493c321cc36c87368a43305c62a897114c230cc00f8b91183e302c29047c58f8a23da024c049185d034e0698b2d07be252c63549d38e1a2c641ef887f15fe31aa42cc4e718161f6457f430d90b20c3246bc6b50e76218c53788d687871c341e14971989e2cba4b5cc4f1685220e6278882919331345a1478d91921e32491c8c918711a1e343878c916f1a1c61c43c597060f1242bcb83172d0dc61b88b588ec70dc45ad400b86e2002a14cc29916b11cee14c8b5a8d6b0a640054307860e1d8a273c30716ad0ede1db873a88370edc42b40d381a61cea1bcc6b504a503fe20d837881db139c47c40cf81da033c07f450d8a1a23f243ec2f113a5003600688b68fe325ac47e477982161de214fcbad053d14ce20d85328c6718cc47847d78fe21f5a1cdc39b11f9190e32188fc893713ec24d45758aea23f20e7c125039d04e609c88f8888b111447d4527953623ea1b0c36111e9124e0c18492873f149c47542d185a20e7a2bfc7cf0afd1f8e0878922810323dc27e808104a51be637c87e28a1b0bc4467850c8e0722ac47d450d92e223ea0c3c7e1115502561d080951512034c0c38857053227845a58b590c3e0fe45cd88d5171d061e47e840f030d0c36431887c830f025454480d30a1a025447681870fa6290c60b86f508ee23f404c8097061a1c3c3818447030623ec587837a8a1b2354286430d8dea051a0c3c8fd012a2a240698857053208e40c38a3f16b623545c7830d17362d2c2d849ef8e0616d2286c50d1133076c2db456d847e08f44f3450d971e215c14c8afd0a1a28fc5ad830d17362d2c2d8409594a2290c60b856d14b6235452e8899012607d448a81cd15fa079c28684dd0129226643f8a5b11aa22645c7809305762bf40ed8a090b6e0c345cd89ef0c3d297644c8b8f147e2d6c1868b9b169616c252dc40f11f9235e5cd830c8adb235c5a5885911f2294447e88d5171e22645ac8863061a2e6c30f85b103de0d8457e82bb0a1a21fc4ed856d0322064c52bc7a3160521f643e830c94a32bfc15d829911aa2e3c52888d503de23bc47e840f06c129464f0830d1736187c5a58b589487290c46a88d71131290e0058b4b16b2218c26d88d5171d1c3606988568c3f23cc5b087b30e1901ae070806b01910d3e473801d0c3e0d3a234c4c5118a11a251fc00b16b6218a504c00b10c627be5a58b5893c32d84479800b10d6218c3d98b4d16b1277e36c893e908323c42558840882b121c20a45639542158c54f4119823223ba4e9c2e50912068c05d47d78b362a6a28fc13f0a3d1dbe2ca815d828a05722d6c87316660cc4132430f861e1f5c2d64415882a1dba3ccc0eb18221e642b449a191f2096c4d0438987120e0a4d0c837102a1ff61a587fc81f703ec070896289cb23b404981ef09c9256e38087b088c723f41d689ee86ab2e9c231895b06a9241647c889f0fc2241413289a111bd05160a2872a93631bd40e246498c9223ca4d7c2f106f5250e5918b25003a18642c3442d9286305206ec8ed012610b406e479d8a0213d40e443d9881a0bdc1ec42d9982a2f5c5dd879c83cb0b640f28af8934f0cac18e496d832a0e820fcc8f30d2616640fc42c191da1f3c16045b58fa616d244cc29906e20aec42b8b1111322bf2381c7030e1e1cba4b5c7a3128d258e62888ec92a7279c2e3824e8a4f25b429349459666265c5574939881e002249ac399071e0e5c47c88ef0cfe269a491c1251551244e17882e510211bb6478867f0dd922de4f38b8a86ef20e41bb434991e60fd41a4469f91ee1a7c02a48b588d6123a1d7c8bf075d1a7e10f869e90ff2c443ec874690fb16c45cd4879969616c2249c4790502124a422c8fb166a18c241dc3a30752241a33ec8f905ca19f2409c9530ec51f3652e88fc87ef1b5c1fb47bb936226ba097c6d910e61592077c12f01dd) (ReplayFast.packedGroup 6 0x106453e8c2d10ea229427588af19ca24e41658722842313b434982108693053c21a42cb9a221a6c1a442c5991a323c16282cb107528e64198a3911f52b5e6158ad707c92a665e188ec95270b8c452869b19f104f6561813c947333e414649f98b9a2cf24ecc4eb15d126fe47d8873080d211e53e8847059a302441649b590d631944ba8a3d18da271c60a8ab70f7526b62cf887308ee1a4c2644641917e21cc36c859f088620da2b9c5730c81172e23785ca92eb31e44358c81111a28f2464c41b152521d657d841907fe30b44578d110e4624e240ec8bf166d206e3b18a6e887f035c21f424d910e31b4126479385122e822ebc84912710c9e26083268593098c4ec4189991a323c16682c90f2a06242eb478791ea064459f4745917e26b237bcc2d083226622ebc2630f25144e2898a8e89f730a45fd428d914a0a32193c4fb064d0c66462831885bb0b743a3459d97f620ba077c0ef0bae235447e859d18951a9640d881c8baf235447a85d7081623f22ebc3c111f5167647a81951671095614882548a7b0bd44da4143828626fc2eb44cb991a1a9464744678da628aa232ca2b08c90c6636c87cb063105f6464817d129510fe11b8a9902fb1e1c57540ef91fa235447a840b01de23b404989c3033a07d421f824301221bda077c8d511da23f447a80930816270c0fa843f033a03bc1b188f882a3052c0a840ef8e8a23f446a88f511da024c0fa843f0816270c0ce84cb11e6119c55988c50f961b64048843312ea0b3c3508965000221d429e859d175a094c077872b02fa14f2077c0ef03c11d1646a88f511fa102c1e088fa8e87305c0e342c780da0da2161c2c3058e241a1a4ccf911f634446898d091a1627ec67e835b069115563a187450cd50f0e1c7831c849b261451e4007849a155400340d381a628e41e145af8faa27e42d74999914a2662451c8af11452bd64248008929f33ac4a748819856220420986868cc31b4c3304af1910a2bbe4e38a3d95da2bec44d8baf133322bc68888a380121c8e3918848906b20d468743ff87fe228a4acc3ff1a050b8e17188a2929f0b8c681488d990e3272435cc851119218e6428c9c8017002c43546b58d6a218a457cd41115d214e6a088529093350442443f185e20fc21fbc3f704a51bde4a786f681db0e3c07647798dfa266208bc11711e51dbe3b788f080bb017447944d789e22562203c4d711f5003604e800c821304243bc4297880e0a5a410ca3d11f9065e0cb88f28faf208447e45038fae23ea0e7c11d039d0c4e189870e89cf0edc273433f8a060cfa1e1c3c316591a9e2d48886873b1a9c6364201873a08021b7c35910ba28dc1b74a9b95aa3052399c7d50e65036e0a4892d01b60992281c3fb0a060cf24bac3ad012225d41bd49998f961b4c39b45a58b4a2a6c4cc8350935b130c3ba443d8c3610f2398c14f05e905460a885d6842311b42a68548841b0834270420b8e5a082c108452988b61efa1f4c21d02c500162b78004871b1cb44d6873085af01042944297871a0fa416b829690b7169454d832910b50f2637a83c893b327645d341019a12342c4fd835b02012b9e6088adb8ade06e24a5c8c9129625aa2b7caa10ade2a7a56cc5a515362422387cc2b01ae2ad205fc70f017d10b66108c3308592b5e2098bde8fc7305c5fd402396f21f8c5bb4021804600845b34ad5821a043c6144ab9824604946144ab78032006c5b34ab598aa104c3f746f791fa067437b485b9a12342c2d28a4510b6155208bc65b022d282636c8a08803f007c080435594ea1c9447587d106a92ace46284c308092abe0c289030f7d2aae45d8b3694e318fc5424a1185b231b24eecb1914e109ee5b1827a93430bac0814707933a1c1a40fc8e3103d25c60cc892d04c91c1e3838264927f30544b541c7983e071a1b7ca6106dd0c4e06b8312918732341658c8e916f2d941a78a848edf2d8c3b788f2838f305c0e347ef983e1fba290cb6311e6305c5bd852112e2186c5428c1e838f071c055861b0fa1071e60b8c33015630540e387d084f7302c13d4839981618fa404c77705b1163e47d89dd18cd05060a0858e8ffb087c62c88df086d1bce60f80ab18d903fe37980fe8fdf248c4b8476f9696263454286f3869e2d921e0c8fd05ee0f02336c8fd05d628422c7c13f086915de2bb8d190b1d14ee0878121024a2412266c8d5171d001654580d316962d545b588f111da00146348c11037101760ca805c889b1bcc461443d860e2e9c60b8bfb038e0f921f8c2eb05ee14ec47c43eb97f62e444738b6686df098c5d543498b4e33aa189c7b518a909ee5b58a84842f0fc41f689068403087413041fd91de219c50d8a030cda09920fdc1fb11e5003e009800f0fe105c630f8b4d0b6104c660f88b682172e9c1a7876c810b30843bb405380a6235447a4053821221cc02988ed08ee1de2029c8bb010a23cc0f781950ede0fd4085820110e61fbc36a8855087a20dc09880850ede23cc1fa81ef032a042c42a800106920284100843d0f961b5443984e10fde20dc10b870b0212014a098c8f702e223e441f8a8280a7160c439872b09c205140ae844d127e277423c827b0b2a0dbc3c180530d7e20dc2668231026102160858201043e1dbc17b88730fde1b5420688bd0b3e20dc10b81fd010a1fbc45e859f10e61b5441b8201107e))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec65185a111a2234c5618c17183e02ac636898904e625646728a4f071e0b941be870110d21edc165871d10e22bf45f983e485971cac4db8b330ee60cca139c989153633e416588fa803b346447e8a73151223ac4768a5301a6106c39d8b8f16960c3400d85b11736220463285a916aa23c413987d51856259c47a8cf911f607b40958b41075a11dc47c8ce50a0e10441bd801d16c62dac65185a109da305c1f688fd12ce23c447c889f0b1623ac33f819308660dfc2ec87cd111e25dc21e43ed87da10d221ec529095d10d663c862b16ca008c5c88a5104822272183c43d15ad0b2e4ba895906d6293a139c8eb126623ca00ec8bf12dd006e47d801b0fae23e200dc8eb11f609cc47988fd0036259c11c85d911e223bc33f858b11ea23f40f78967075627c42df85e703260be45a1401b92ce23ec47e82390bb223bc4758b07194623ac4768a5314e6259c47a88fb11fa08e42ec8afd076e2a241df8859171e09cc20d8a5b1736235c47787d719ca34645b18cf918ca1f6400e87230f1a16a447884dd182e307c49182cb171e09cc539841b12ce23d447d88fd0472176457e83b714b62e6c47588ed14a62a241df8859003a23c426e8c17183e248c5b18b4b060e23bc33f858b18ca235c3c685a90e46328c3eb8ce50756346467c850d0f9a25dc257801b08b62e72165cb110eda006a13bc9ab09a62b32001ca9b18f209dc1658d091a1627ec001427391f609cc3eb88f884e723ec47e83ab0e3e23c200dca9b18f23194404877718da09cc1658989190227ec00d824108691c7e45f896712de26ba32dc8bf15ba2cca12bc2570ecd186660f8b7b171e02ac4a5888711ea271c51e843506d62f6a1f6cd091a1627ec32d800390ba000a059c3f307d902a605480b28c232b6c5d3446b88d61c7a284c45512790dbe30686110f3d068661981a101550dae6848d0b13f60dba069c0d31191068660a8af7123d045e08b861904c902e62c588eb06d619fc23b88a109561ef42768983158602e421486bb0d5206844ea8509131e272a5a8cbad0af90e1e11c838688c3176411f81ef0d0a279c0e8809d0142079c587812908c2203a5a6c239081e17625a4c8f50bb21a1411f809d12a51a162ec823f0d090b5e04f82d6968723f41bf824f0732010c56489ed806e12ba2aec8eb1a12342c4fd8a4510ba157200ecb6316d623cc13d8b6511e200744f681b88e471c8c3f747e398521f8a21fcc2b087d2d0647e83ad05ca0dea59fc8eb0bb21ef4434455d88b6157259dc8eb0cfe117c3e084ce851b1064146479995161e6420a448d8136123259cc8fd07220e0c0c189b086232e445b2416d87220c440b6495995f610644ac4b3591f20e44112816906352cce44f88cb112d25664ac89d909f9228e45188fa965f2c6c4554b2d8db23172582c4bd18512b9e3f08b04944f289c522430794e623ac4768a8914a60c1a4d1c9a304c928f6435862b147a2b063d089c6946f1eec4e3499987e6110c555435f94e60edc5aa8b6b11d60d7c1e28ae7060d00165458b6314e61c945a587d111e623ac00285328597319463c82771a12342c4fd8c23146e09e416545e791ea27c40e485e70b7d1c7e2a6828b0e3d16765968bfa8a9f2adc2ce44fd95f6106461689671331136647587c10cfe117c26788d109fa110c45d88eb15822cbc26c86d70a9e205a427c443109d2ba654588ed003a2ba2598cc550fde008455c8bff04f52cbe47587c10cfe117c267890a96572d8c53983b711d62a241df84e716552bbe2738b6a8c572dec6328c1f0fde18aa37bcc29059630545c88c6d174e26245fd8afb149e1bda165cc290482305463689c719022bec20c82ca932b19fc2c586288b13162450b86ee930323d427784ed1329061e44f8186913b2a6c577465b9a12308c190804c8c9b29f444e8a4e8c5730cc13b4623930218aa274c215040e188a269c10d0246134a25ec8f3097a196c32643ed89d2094a1ecc3dd07da0f62596c02117fd2cae5b5875296531a6c47c4b2793122bea592c4d704a5137626e88ee899f23ac24f84ce873f00dc1cf49d993b23392527c82f149d26264c4888c953731e4435483f91f620fc5f249b583062f3a27fc2f109fd212e47a80a11371153e354884b0a9e1aa2330c7d50cc10ebe1d788f284ef09dc54d89b492cf2c544b34b198c1e22d22b9c2990d6915c65508a9f0ad215c42b9484f9632094a144c289085e152c09d422b84562e1c4274b1b89e62c6a117c22f121117be25d853684ef252c139c86b147a25d42f789c681ab09dc13980d49643140c2d74b1b89e2110a58cc6d7080d186630c8c00909f23ec3688b95109d2c065d38084934b2c444d24ab594e62ad44754af9962229cc4778aff0e4a03aa53fca7314fe23aa51ac38f13d103ae3e88a3501d52bde0108ab917fd2ad64768a8914a6204a528cc2b17362dec55a8c5516ca008c53049a591de2bf43ec8a508b2310b463644d391da09944d284bb09de16442694a3990e6167c264480b985a28e214fc80b053d28664398a188007000c4d24a498b2a2d224accceb12b22a4c457800914922122575c50317592ba6608841491471f842c740eb94e623ac3e889ab060e03ac091856890eb1f4451a8306859729f41658c2d19ca27644cc483b99da2562165cceb12b22a4c16588a28e47168460b443595f6) (q (ReplayFast.packedGroup 6 0xc47e840b1a322d2c5c78b6311e6318c67c88fb14e6106c47c8ce709d60d745a08c2b1622232440d8b5511ae2e6c5b588810b52221457680ab11de2bf44d2872510ae25045b18b5516d614843a180f4815723d447e840b05ee2d2411e877a803b1aec535401b98560c1a001c8d511e2000c00d8c2b12ce2e3c67c88fb14e6106c475801d11de2bf41db8ca31a3202ac3d087bd026a2d8c52d88d71736220409b88f919ce13ac5a08b110fb21c9413d843f169605a463189410e1e1d0c126416991d62c2c4b388f911fa0b941c78b6911e619fc0b488eb0cfe1f2c3de82a902ee13c4267895b15e505de47a81ef11d62eb439084ef02ed05a63ee8314826f12ac33f874e826b23ac00e88ef0cfe006c3e580ab09561ef409a88d311a223ac56e87bd09561f2c33f8b0b163e094c5d686d309c2287417a413591d613cc09a40ab91d6006c68c8ca314e6007457e83b711de000c6158967171e33e447d841b18ca1f6405588f316c6296c46b8b9b110216a40e38a73003a02ac5b188fb11ea23ac00d8967026e2d045a589a51856000c26e8c1711de1f6457e83b7171e2c44392827b183e30cc632841b11ae296c5cd88810b521c3c54d88fd071e162c44f88f303de2b0c651867f19f22a1c3768757093e2ccc1fd8177119623f41c784eb11e607bc68c88ef1856027404f8169035d071e47c8ce709d62d04588872504f61c3c4ba8c6d085a2d2c4d28743174e16840118b910f3106be63c86f7143615ec14f41a1893e18a209bcce511d623ec4b38003003a23bc2c5889f14e62bf41db80ab11ea23cc0f78b63158623f433f8b4b150e1bb43ab8b55093e2dac59988cb07f603c40bb801d11de23ac00d88fb12ce000c56188cb09ba305c6328b8f14e6106c57e83b70156235c52d8b9b110216a447a88f303de3464651867f19f2027404f816914c6291463c813682ef23f447a81c90ada20820b4c8fd161e23cc3e585bb131e0df41bd8bad06f2000436984330306279c0a28129155206ba055c16918ca29cc20d801d15fa0edc39d88ef11f6259c00188eb00361f6405588f916822c443928c0b0f221ad45c78b9b07f222042d488fd05ca0e3c2758ce71a32328c67c837d047e08f422484ef0be2305c5a5863f18f204da0b4cc6514e6106c00e8afd076e1cec47788fb12ce23ac00d87d9015623e45a08b110e4a302c3c886b5171e2e6c1fc88810b5213ac67387b31a32328c6158cf916c231cc387897518da10b45d38b4b1349059e32c89fc826f2e6c6328c2b0c562d940118b910482294457840f191de23e42c588eb0cfe0e644478903087902ae561865a803b000c00d896711f623ac47e85d9072e1c0411e88d111a61f2c00e813716d21ebc1728b49070623cc05584ab103a1c840288b1f0cfe2c2c4208c610b9208144a28166815723ec47a88eb003a2da447e83970036000c4b385d90e02234446987af05ca0e0c11e8b4911e622fc25e80f1117e1f2c44f865b01fa25bc27984750aca1ffc3d88a0b0d9a1edc132874d0cba02aa078c67d19ce2e3c539841b16960a6430f8b9b026e2324186888116aa31cc21f87b307460ea458884eb194634646158cf911ee319416f870f12ea31b42168ba702d22d844798a7311d613bc05085f10536305c0788c1f102630cc5458c150c92164c530416993ca05a416f88f3117e12f45b08a7311d616844d88a8b07762be440980f1166905a660b8c1f186605dc60a872515c6298457f8343166a0eea0b3c2f509c102ae31186ee803b006c47d88f50f96234c4688a730836000c4b38b4b0ae60a6447e85d9047a08fc3808ca3072e34646158b8f19f223ac47c8ce5113e007434289e709de0274050886d17c21c842f887b1161e141c53c81e703ba23dc60b87b707062c44464807d02d2059c16284db0b622d5457f8b2317361c945388881087e02ac37781830f96196c31d86350cba11d43008233141502ae5b187d118f2186200ecce511f2006c47d88f50f9629cc20d8967169615cc14c85d90e02328c47e83971a3230ac5c788eb11e62d8430f88bf0cb603f45cd84bd12de13cc561847518520fe4440841114da1c842f88aff0dce2c444648c65182e1c943668b550b522dec5668c7318aa1f44055400392ce23ec476801d11de2cfc00140eb98561db41f58ad6800723c4539841b151223ac4768a5301a61cec00e8aff09ce1e4435a8b8f17360fe400d888118ca16a41df88ef0faa30ac4b38cf911f6328c2d088d111a6072c47e8d19182e2dec499847716562cc45b18c1f1536000c27581370f5e2c44570872b03421b345a58c6d186a03ac4c48ba709fa071c5274003803630ac47688eb0b42305c499801d15fe23bc5298b8f1656307c619896714e62a24069841b0e76139c3c88b9b16f60efc6328b3108ee34642768ca30d6a0fe444085a90faa33e447c8ce50005071e2ce83e481571bcc139401d91da23ac47883f3003a2c2c5a8401d94e62a2447588ed14a6034c20d873b171e2d2c186801b0b622e6c44088f11856259c67c88fb18ca16a468c801d162224cc53f8b630ede1c3c05588f919ce13ac65185a112ea305c0e38c6c815729cc54488eb11da294c069841b0e762e3c5a5830d003616c45cd888118ca16a400e8933162229fc3b7870f15362d8c43a84770fb2346447e88f107e61f54615896719f2) (ReplayFast.packedGroup 6 0x2e447d800305ee091447988f5032a0fd404f88ed11d602cc00188fd11f60bdc01e83ab047216fa01ecc2b11fa02e447d8003048a23cc47a809f11da23ac13b88ef16c62e3c5398a8907822c445298afd01fe137460b87d90eda021420d80d30e7629bc5cd8131049a235c3c6867f054a227c3e784ed194633e45a5833902b603ac632829d11da1f3c47584ed1a12342c4fd855d10ba00f43db87c30d320dd214ec233149e0c944c48c7915f6106461683ff05be0fb41468c8d191e0b3449c82ab0f2a0f5c2bb826305720b42059c8f90d3a0f8c10e87d7053a2c0c23b837b020609c441581830e0223bc24e80b285a30b646864277848a29cc475809f11da294c54480d308362e3c46b873b14de2e6c47e80b911f6000c17b88f311ea168460b868708ee1f3c651819516c633e41cb81691496281c5f0838705a22cfc0e58c2b06f621a458882c518ca282c373889516f6234446987b714fe1b343698b31186a0dd413b86a704f627fc5a58813174e28444c48afb0832226c1f681e317f62bfc614857b01650fb65278c2d05be0a3449c85771a1a0b64621883287d70a341ecc9f3127234342bb43bf80422ae42cb433991e219fc319415b91e212940ad8626817323c404f88ed11d623dc00187bd11fa21a420688fb05ee0f6447b88fd0672000c47d82f7013e23b447587bd077e23bc434840d01710f6647c838f06f90efe47d8003081a027c47688f7167d0ece0428a1119010e1e09084d286f323ac33f852286eb23b43e784ed10b62b644a4868b0976289a1aec93f082609321a2c211082608ca1a1cc651805081e5f586e91022081c4be433991d6027c47680030f7a21a420688fb05ee0eb42df4333933a09942c98654864b31e413e4245813e24cc47542358a661054610837481ff2bbc07f4007846a0914003431588b611aa183c9d30e1a2772180cd130c290bd6688885285bf344430a42d999da33f2165cceb10850aa66108922853f3464457428d9a321ac213ec88310d509ce2d4886a846f08dc44242699106221212bc883110d093e6058790849b0b644b5423385b231ba108cc1518dd08164f588ea83c71f9c56b41dd928e2ce20ebc58911e1071e42788fa82db05b447741c5891a23ea0d0c33904ad05a6205816882fb13d44c04177875626d2079c3b3102500560c885c6801b005400640f187f22202055cb9b061a220204fc00311f6071c47e82f7013e08e41d585be813f000c05588fd11f60bdc07988f307ea071c47581c5000602ac47e88fb05ee03cc47981c711d623c444f83a111aa05f447782a50cfe1f2c44a889103421fb449680f111e607bc4c789b900021b2c04f809d02ed03c60eb870106fa040c07841d791d623bc33f82a50ace0dec3e481830f6226f428a85e104c9071647c88f107c608744b683a10d3a07bc14e836304e220ac0cb889111de01dc56186cb164905f646a80f311e623ac00188fd11e20e840f7889f12da23ec17b83f5038e292c0e58135130208f41bd886d04e2065c09483010306079c03b892900fa1f2c4ad88d111a622443db846109ae1bbc36589bd0a2a143c333867104a619ac375890908ea09a2079c003038e03cc47e88fb075608e417b85be82bb1b2c09e40f3838e02ac00188fb11d623f417b88f101e62b0c45f87cb15ba05f447c838f05fa0d2c2dc81c5053a0dec0818b0303061c0413884d102b90716001817d11f20e840e381c5033a066c1b141c582fa23e447d80ab000623f417b838f05fa071c388832506f505f600180ab11fa23ac4788add0f9603cc56182a50cfe227c03988cb027a10ac5d688d111a60de436984e101fb227c07e86ed04ca03e638d874d0cb903ce00180ab11fa0e8447d82f7038e23bc5258397047e08f41c181e3000602ac47e88fb11d6077447883a111de071c0e588d5171e29cc20d88c90e762d2c18685b11736220416882f7072e0e0c525823f047a0b3c43681d7058a222c0f380f916aa1f2c45f818319462c4457f87251a3230ac67c80fd038a30a460b8b7b046e03cc20f8c79137a2a0c1388885159a09942b486d318c218fc10887210f622a145458c65183e10542438c550b8a2fec55389c7149e20b457d8c2d10660a32079c00311f602ac47e88eb03ba23c41d088ef038e072c44588d505ee292c11f823d059e21b40f380f901fa30a45c78a730836232439d8b4b061a16c45cd888118561f2c1cb83830306071460b8b7b046e0b440eb82c516aa234c46888bf07520e8c6518b1115fe1c9468c8cf907b203cc483827d18f226f44428acd04ca18fc2378211150a278c5458c1f0e9a105424385c50cba2fec0be822d18de271c6328afb149e20b420c880a83c723e45ae82fd02260c9420f81e283bb000c0e388fb0781071e2068002835f28dc57d4177849e01dc0cb40f58a1223aa055c0f511ee23ec475817711aa23c425581af11f20d7451680ab0cfe2c2c0b387bd0f962b745618bd304a62eb42bc40ab800623ec47e82f711d623bc055837b16d201420d7c8eb11ee23c425588fb000623f417b8a3f11520dec3de869e82ef23f4001840b11b223d20b4c2f7070d04d647a88fd08160d1417940f591e223ac47d88f711e6235400188f5032a23f4205813511de328c3d0813718f203d209bc67f11ee12ac3a741358396260439040f591d623dc3de88d511ea))) (q (q (ReplayFast.packedGroup 6 0xfc2150c7cb00061b6447e88eb11da09dc23b85c307e20994363859b12f2104c2ed422191d605f400181e70cee21b40e888ed03e604bc23b81611352042426086628197032c47c819791fa000c0298434819723bc47e8003072e096c3bd8a09047a23ac0ca817d0f961b6447c88f10ca604bc47681ef0113000c36c88fd11d623543f0805310962154138825315ba126426b8197103d018e58a80f511e2000c47587bd0442018c04480cb11de0bd458582a10e021f2c2e986310eb2277a150c8f100c60ffa065c8a1000623ac3de83ff0e021f2c46a872107362cbc479408991f223c418c806391fa018c17580f5071e23ac47884ab07661c0411f823d01120b3c19d872100fa140449588a10fd9018e47c808906ea018a044c8eb11e212ac47e80030e0208fc11e8089059e1c842808c611256032a031c8fd11de0e5c47888f91152088447587bd095603d40018349004a05a43fd837d030601541788303060a1a845e7821f05420ac405082cf169e0034031892b086e23cc03b8bef118a167c589879c869323f4477839711e223e4454822111d61ef425580030db21f2c49387fb06fa208402a82f106060c1410f80a1169e237c21b834903ce19dc2db839287a7079c33b886c872702c4479422191e223b41c988eb11da08843de886907660dd2110c8eb11fa1ef4476886909da23c4255800311de0e5c1d988f9044205a4327867303060154178821f07a62f3c62c8785086e1aa420b8bef0fb6129a1d9c9a111f9088647588f109561ef447688fd11de0e5c0018869124e088447c88a90ff60df402a82f10ff9088600186d911d613b42368a290719082e576829e813b027447e40f591ee088447888a1000622ec10588eb09562c541d987bd176a10a407a8b3687ff23f400188cf15550ece47e88ef072e23dc4508003117623ac46a87bd0f961d9418c88f9073601445368b368737000c45d88fd0e96292c11f823d14ba256a18cc00304772284573422191fa102c47588f7044223bc11d8239147e23e41c782eb06f908ee47888f7114223ac47888f709560884477867f0f7a000c43986d90f960d243e3422191fa102c47588f111ee12ac3de82210c860e6c47c88a9147e1a7a110c8f711d61ef447e840b041623c425580030db221cc3e582210f96000c43988f711d61ef447e840b095606540be823b12b6072c336877b163a23e41788303060a22a45e78439175219e434f422191e6167c18c83b311ee23c447e88eb044202c451f82f700aa0dea1d9c8f90cda1c0411f823d1412256c39a82cf0a021e7449581f317a604945234393800623ac04d8998841723ac47888f70956000c1d9820b117622843de8bb508520e4c07a8b36872723dc45088fd081e000c45d88ef0a6a225a105c8fd041623e41c783b30472102c175837c841723c4475820b072623ba105c8f700062c241d988fd081e190c47b88f11152000c4768c4b11d612ac0ca86fb0f7a082c34f43b391e20ffc1d988f7087e23ba1ffc8f907fe23f400188ed0b06103c439870111d6292c244859b07e62eb21ffc8ef11ee23b400188eb11e2160c1f98b0b17590ece00188ed0b061c0447e840f0bb223c447583f30a062eb21cfcba707650e4e47b84ab136d0e06178838082b72ebc171815a86eb23ac47884ab136e23e2018c8eb09da23f411c8c31006206e44bc88b9073d0ce661580d706710a7e44d829e84bb23ac47788f1000611dc43987d309da23f411c867f0b1610d437e86d50d7a2a745be828b04be09741c989ec8217253c085429f853e2bec2068938829723c40a5833085eb23ac3de83748593034c601802115720b220adc2df05ea175a085c00907fe33dc2758b288037305c00d40eb96c623cc08580eb068903d647587bd11e2000c58d80f511e2228447584ab0cfe000c22181b702b511d647e800305ca269c1c143ed85de0bb41f6433195162d2c4788a73066223aa188cb9b0621118657d8c8108c111ce53e800888d7279c0d3446194fa1064004443591e2000c475847f1586261c4db43ff87fe10d204ec025020e1fc4176809d089110fe47588f1095626da21ec8f505de0bb405089b287db279c5d44009985a229414f800910920b7c18083ed13e50b366158b7b13fe1c3c13e8aed11360a7c004884905be2ebc1668afa881b10344244435853e0b7c57a442d9a1a0fb441a441384d62f9a1cfc54d073d0de64758ac306f110365d782de86231c3c1888a5086f323f4001805311d1082e47584ed06f219fc3de890d0006082c27f810687db2764673439d860e1d8a166c9c710c6323464782cd19021e941ce43c197f60f0453e43d790722a121e0c34519010d0e4e389890f420d0a1c3c4f5093e125a00ec01d11ed0d2628f8bd482970d3c5d3414182821cb40a58348839323d40ce809d039104be3e5812e86eb13cc07a4339985609a411b841313fd0c566158c0706b904ee2a6831502750cc620a8ae90c210b466328ac115f50a2600188eb0512182a00dc0eb069e006a155c11d0aa90a7645d850308e509de476854b0bdd095e0428a10848b1e8412b420b91d61ef40be85d51279056e47587bd09e212c425040ff8e2a305a069cc2b0b2100c60188c310ff22fb205ccc2b108d02ce367820a813f000c47584770a4e1fcc2a3403d8a5a25ec19840038006103446a88f111fa) (ReplayFast.packedGroup 6 0x106c14c85b1005600dc47988eb11aa2e3c04e830d173623b455a88570f1a168402e8ce7005623cc006800311e200dc46a809d11da2e3c47e87d719ee018c63280f5182e178c3f7813100622e9c0428257064a26241f7809f11d623b4276800d11e20fcc46888d3005600dc00187d719ee23f43da806318ca105c3458ca300821dac3db8aeb1389027e3dd872702b60ee463c8c8080bb00ac006800311e214d445d889f112d01061928140806f23c4006800311f2227c573402b805623f404f838f001a23c400188eb0b3e21cc2448add01360714221864111560d2c18e402b91fa027c1c780030db222ec47888eb11e6032c08d87cb10aa00ac01b8701047e08f44f388d511a623444e183d3087a028412d8111024e2824395873500fa155402e88890ddd00de47e802b023623cc0f780cb013e0e3c47888eb06fa249c2e082ed05de122405088d5119a11240208ac9006e1f2c00186d911fa140c2fd89250bb61e9c267405d8bf62052015c11b11e6027c47e802b047e23541f688eb11fa00ac38088d111a608f4479823f13ce000c36c87cb09c221cc50480cb00ba046c42a809b01ea027c10e838f117623c406f8b1b0886222424f849907a62f1431683df0aaa06c206fc8fd0056235411e88f3047e279c651811b0196027c2938135025a2f1c5d4402b8196140c00188730f96046c479809f0db203d447e88eb1946037c17882ed05de21f409a80a111aa2c741f68a1f005611e424989790bb61b1c26a84f10bf1037e65188f3019601746738a7308362d2c14c88c90b620034281800310e62c4406f8a8b0136046c67b8b6301ea027c10e88fd071e1b6461588bb00c631942b988f111d6284c4778afd0cfe1f641af800501e21c3c06b81351636110c17a85f1093e305c24c8bc513fe16cc2228325185205065768c03164e056a09acc2b16c6037c54588f1169623cc08d8a7308360a6446485b115fa0d7c58888ef0fb2001406b806318ca1c3c2b980f1134a032c02e8ce719ee027c00186d9001a22ec47e88eb0a4e205c46a88d311a216545c785710662034c603808913120c946848afb07de08ac1b2800904c6078c52740df819623c447583f301bd046e06588f111d623b41f980df8006140c5d68582819723cc07a809f043a23f41c788f1000623ac172812f019623b40f7885501be23bc33f811b0fc2110c24f8bc506560dea08dc8f1013e23f4172838f019623cc47681ef000621541bd88f3000622ec19581a7063a239206fc8fd05ca23cc1c7800314260e0c11f823d08d5032e3e5800311fa0e3c36c865306f9027e02e88f8811330ac0698c0713120c94105405d801a000c478889f15cd003647e800d071e0bac02e823906f9017602e88eb11e22b7400680f501120de44774089800604bc43986d911fa0bac1f188bb043a0e3c50983830e02282404488fd05d60e3c001832b0c8225a447182fc81130b54541405d91fa23cc00682eb071e0174339407591fa08e44758279094a10742c6405d91fa03d4478805d11de23ac33f800d05d6000c1f188bb043a0e3c36c887300ea1c041bc8a83093e0b5423a81b680eb003447e82eb071e0df202ec00d0df601740f788fd01ea0034175821d07c601d4001887311fa017409788eb032a05f40f7800d11e219b411e8a09011101d641588d50269017600686fb11da23f400682eb0006160c3808a12801b003447e80cb05ee02c447c400d91e6003447e80cb06060c1446a884a801b0034476805d11f223c447584dd04b9009616f83ea801b23cc0ca88fd01960c14181805d000623e407a88f111d6190c0be809f0142212c1e9802507fa1a8420f826b00ea003403680df0f82115c2f540df81ea23cc0f788fd047223ac13f826f050225e406f81a50aa612d204fc05d11e6065447e864301960bc447c817711d605f400188ed0f9e09dc08d805d11da1f3c47e80cb05e223e4321817711d623cc0ca817d05ee04742a6853700ee0f3404f411b91c609943688ab08197046c3e580030db2032c45d88fd00ba08e447c88f110e6228c47588fd08b60df430789348237017408388ee8197000c45d88fd00ba08e447c8169075623bc1c2800311f21f8447888fd02d223bc3fa882501ea0a94475867f113e12bc22d8acf094a189c0b585dc80bb01740cb88f880bb017447988f911fa032c17b80b0819723bc47e8003072e096c47588f100ba23cc56e88c50f961b6447c812f0162167c47f81cb106e051425e88e280bb01740cb88f880bb000c43988fd0006017450480cb11d606540be83030f961b6447c88f10ca604bc47681ef0111017647788f111f2065406582f111fa0bdc1cb892704422dd4475817d060a0c0c07a8bcf01620c641fd805d030205fc3ae807702361f2c00186d908de0bd41c683fd1096224a08dc2a105ae07ea02ec8fd01960bdc47c80b100060e5c49382f1179e04bc4788195044223ac0be830506061f2c36c80f507f6017400188b3118204bc3e586d911d60514237814113821bf41c6849f0e9224c412987c307fa166c484884b03fd017615081ef175202841fe82b104a6176c5d6811b0d7a11e42708a9d143e097c350829500ea017218cc8fd05ee0bc400187cb0db223c440a859b05ea163a0fdc1fb0d410bd63e580030db223ac0a28141093e2eb2158c8fd000623ac1c386e5096e)) (q (ReplayFast.packedGroup 6 0x114423f88bb01363174129843702aa1e020a5c93f077e0932040c8a10952126c04041458df6020c4a3400b91e61ecc5b0800b05761d1c39d817110f62e6c343826915da226c63587d1174e09344e38afb175e0b7c14689390aee34344f98a7d190208cc5fd83e51852059c53a41438cb2273454b414191e622f437a80790f961b6443984c30f0231740518436827b00544b0413585ca0a0c46182c50711044647687cf033e12ec263847b0f1e05943cb84f70a6e181c2cd8a2a81eb0a0c461873c81e723ec45d88730db20a742bf8595038903be0ed8947001e16dc17686a2810f0f8c20f82e6806f07cc0f788ed010e11a426287cf1456150c01b40a1975e0092048c59f156601e4293405d93a62c444778afd0fb231ac5184005812223e402e88f303da001447b88a111fa235420789db0822064c0c8843301de024405088f881df23ec1d6882101ea118c3e6888f013223bc0568977100e073435d81e70c5e263c06d409191fa103c09a88fb00ba23cc00288f711aa03bc088809104ce03cc476413591fa103c5a0412b938e049e57d811b91fa2bb40ad405d823603bc02e411b962a23e4077800511ee22845a088fb1156037e559807881070bc4172870280f3026c22140638126140449088ec804f1d84632400591aa23f408d800501be23ec0f6840f142a026407a4005800a01e4169813511de162c03188ed0f9e03bc44f812701be23ec08d812b03da23f41d688d5081e0dec208850701ea0be444b86a3047e00a41bf83fb0b6e009c3e6888f03ce1c640568903150e1efc10f81c31502020c0da81a900ee17cc0a140f591fa0eb41bd82f90fed001603c813511de162c03188ed0f9e227c08d81ed11fa037c47d8867081e001420881390d5a11dc37a870b0e2a03d44f185f503c104ee0048c8106b6169a002c8ef11fa235420789db0322064c17482f105f21a8c204800480f323f406f88fb05ca018c47687cf01de04d408d812b075a235420789db070616fc0c88193061610c419e833f07f601e426089f7166504d606f88fb11f223f42078b40824f03bc02e88f911fa037c47d840f1681046e07788f300ba23f406f88fb11f2103c5a040df81be028447c40f18322279c219875481bf03c406f88fd11aa08741c78163081e044647e89db0fee06440c9834081eb103c27c401f951231ac53a88ed06aa186c1a7801f174d03c607880a111f103c607880630b8623b2079c8bb166e062c22140f191fa235406f840f11fa0ed44ed85c10322064c12140df80c623b447984c5117a101200fca8911da1f4400f80f2814303bc06a40759856035c47e870f011209cc0c48074812323f4048809303ea267c0c980a081970c1c1db8a8b0afa29d2010cafd057623bc3878c5516ca008455c82dd1319018e47e88d500c623bc207891480c7018c07780cb1176024c0fa88fd11aa103c4cf87870326024421980a10a1a2902050c0a111f9035644f8ae681431e8c05040cb80c622ec23f88f30b3e032c43987cb0db22acc5d685db028a26f42fe8a468197018c07788f3030e23e447e83b51896024c0fa840f0b821f2c26f807701a902863c38b02813f22fc4b7409d91fa2dec18989ff04e601045768ab715aa06bc0ad406391fa23ec1d6809311aa0244031809d081e0dea04ec2f9081e26ca03acaed138e0a7a031c8fd01de23ec479805d11f2103c5a0405d917e259c208896e806f22fc31e8482806323cc45f84bd0dea1f2c44f8a25144226c422e897e8033227c00c402b974e022200cc369093e04f2006c2d3187e2d9c123806a800b23e42c58a2110ce1174557400391fa103c001800511d623c456e800d0136110a006c0050006167c015800d11e2061c47c87d70a4d001601580370aea000c475809d163617c407a802b11fa0064001800d013a328c3f08ce7006e23ac58d8a7308362d2c14c88c90b6215cc5b1898d006226941e283f915fa2c4447787d9000a1e3447988f10cfe1f5c67b87b500c6319460b87ef0262017403a8041010a13340a540758006342468585b306ce01d204ec8f1000600c4477847f11d619fc01580370fae22ec04e8b3b08be199405088f1006223bc04e8b3b0006003423f866511d6117c3e088d511e6006447681ef0cfe00ac01b87d711fa0e3c11c88bb021e043408e809f09e6140463083f700021b5c38984af1236112440a88970086149431288a7061d028604f84f318c21eb41fb86d70e26205c28d856a813f23ac2f8809d8056000c01b87d71176017436c87cb10e602ec29381a30ad5017607a806318ca00ac3da8b4b16c629cc464898d08360a642d88031134a0f1457e8b1111de1f6400c800511e6003446a8b8f06620aa462a8c1704ae26242b983f90f1a021419288d111a62a2c478800308fe23ac33f80370fae33dc47e8239023a15bc22d8ca315f610640048a4f07ca1f2c2378c31186a088c4f088b9099e2eb200cca7308362d2c14c88c90b6215cc5b1898d006226941e283f9001a23c447788d5171e215c3c688eb09da0fcc001847f0cfe00ac01b87d719ee03d410e88fd071e08e43da806318ca234c46884d9182e04ec3f781311946006447584ed000623bc47888d309b2097200ccce7003201040428ba716ee2de436c8bad10e615545bf401991fa0e3c11c80030e4e0064144403196962d8c53988c9131a) (ReplayFast.packedGroup 6 0x1f4c47b8c19014219844c740a182d207e426288bf097a2eb44e4866108c9011e47e8a3911f60b941bd871d03961b9c39784c90412164c1a9402f91ee23b404980470216259c47e8047005e23ec1d588ed0142010c11c80930145042e47781c7021504de47b891102ce12443f48196814723f42df82f9089100be051802f047623da051c8ed11fa0284049840b1371028601788f711fa011c11c88f3117e2c54050802f008e23cc58a80b111fa08e430e40a194ce25bc47d82f1075616fa017c0050fb223dc3d088fd008e08e43da8b1115160e744e988ed01d222846318b8f012a23e467387d7071e023447d8cf715fa31ac1278b9b014613945a583d70f1a04dc01780a1008e23e43eb814081432d8c63c865119462bb45888c6b0fb2274c1eb839d049e2e6c23f88f70f42318c08d889b15f602844e38a750fde260c60b86b70dea07ea017c8f7005e10ba0a0c09111f504de02388f911fa0e3c11c840b05d60df2050cb1118d61f644e983d7073a093c5cd88f70f42318c47e8ca3082a04dc1548c8118aa223453e8afb014104de58887d9082a31ac4e983d711ee318c6018257046a08b460b40a391ee011c47c87d70145042e04688f901ba23cc58b889881bb23f40c38b4d11f5023604988a111fa259c44c814511e5011e476809311ee23f406e808d11de076c0198397038e29a402380b512ce2262023c08d11de23b404988f701ba23e402389671131011e58a8046816b23bc1cb88f3013e2c5453b87eb0fd21c2453681cb00ae10cc02881fb04920122046c96711ee0884046823b19f21e840028a8b13a62c441ce8b8f11da05045a585b10156318c5cd87d9026e29d439c83d70e1e1a9c04980e91946226457e841501a6261457d8419001202d447b87a114ce33e40048a7d18f2320205aca7d16c620bc57e87d916222b5c00d8023122211344c78166811b259c1108b8f000a2c44545839d13a623b447e8141169616c45cd80ab0fb223dc3d080dd012603a46318ca311322bf463583d70e1e1a9c0468ce715da2d2c3ec88f70f4230ac4508c63140220741018a75082a034c4c28afb035233e40858079103229f44b985b9105e05543f1408d96c6090c53a88f7114212ac5da878b0f7a1d9433f809311f20e3c172808d016a16da121cce719462bb43ec88f70f42318c20a80d3130a2bec0d48cf9021629f44178ad7003608b60118155066d088647688fd0282024c20589b882ef11fc029809b04a5023647b84ab11f2228411687c7178a023455d41678b1623dc43387b90d8a05dc2d54141812a2e3c0028b1115160e7430f8b9b110223cc47b8b150f662d843d080dd13a623b40748c6319462d2c4c68b650e1e1a9c0a088f70f4202545c7800516222a2c1ce861f1736220463188f30f66274c5b08b4b131a2d9438786a711fa2c543ec80dd11da024c0748ca3036e2bf463587d1174e034c4c28afb0832088447987b316962d843ec8b1118d61f445d388bf097a30ac47b88a115ae29d45858ac30956122c0b387c50fc508864178a7d0442162c0398991048622fc439859f11a6014c3f0809b0db2094c4688a2309860ddc3c0424399f208ac4198c791059088647c8ce709d60b8c1104141903a080c53a8813174e034c0a0898501aa2bec20c8cf9001229f463c8c80840723dc4c18b0b1586122c101414199ce2bb447b88f3103a22fc58a84bd0f4230ac63180d3130a2bec0d48cf90216050440c8a7d182e16e427d882e845723f441d82d9114a0c041468939085a15da110c4eb11fa23dc3d08c63105e29f44a782df051a24e42bb8d0d059620cc63c882c842b33e40d44047978223f417288ef0066076c04982e10bb20dec1798051008e2da41248696838f23f420581b681bb23b404988f7014608ac5c7800516222a2c1ce89d311da23f447b809301462d2c2d88b9b015623ec42a87a119ee03a46318ca30fb208844b388d111a6226457e8c6b07ae1c3c35380dd162231ac47d86d90136140c3e5887311ee228420a8a75130612ac5da82150f06071c5b187d1174e2af45e68bf281bb03546738aed11f230ac069898515f6046c0048d091a1629f4428836706ca20bc53080dd17f611e45528c16845723bc4b38898838f122c0e34221881626e2051c8fb0db2026c45d850310e623f4479859f168a071c4df8b1511f2130c3c082f1071e028c21b8a0906f906de47e8955036d010e0218010805f182c2548789005e0682105c60f10dd07fe5b188f3162223bc57e805d18d622da0fdcc610e4107d661281a483db2e3c5d38b4b0fa1078e47b88a9000a2bf415d887f0fb22c4413d872514ea12ac4ca41e196c62d2c4c641d394ea26920e2c8ed08ee1f4c380865315c21b3c1a941c3881606dc04b8362836b219c0da41b788160bfa0dac485088211741d341b185d6102c1b982e0835f10540f18bfb15c62b4a0bbc17711dd06a647c8ce709d6046a0d3c8f312ae27340e941a591da1f4c29541a391fa23bc1c8816d1419067e57689c715f6046c004894314fa1f441cf4163974e058a0a1c8f30b26255c0a18693089d043e0928121021e1a4c1994163810a095c1928162832f219c465898f08b20f6a0c0c57b04a505fe24d890a82fb13044c7417788ba16120b8c67f085505a63498a0e804b32045d78a7d0049058e593811a82ab1f2c37a86d910e6)))) (q (q (ReplayFast.packedGroup 6 0x13647e840b0099013e47e801d11de0e5c01981db11ee228447c8bc10142259c051889911e6020c1be837b00a2086c1248b69009d028e47e80970132295a050c8fd05d6070a00ec967003900f647e8239000a00f40c187fa809b23f44aa8106804b0304004401d804a23ec47e801d04720eac4f885d90fae01342c580a111ee22843e6837b05e20be448184010d4616dc0f383cf131e036a012c04d004a08ec47b404d91ee007447c87d711f623f4012804d0472233a026c8bb166d009647e801d004a08e447d861c804b23dc017801d004a23e423f88e10136062c129402591fa0e3c1758672803b259c47b802f03160072010c44714320d4a00ec01d11f233940518c2b014200143ec88f71142318c5c7809519462c4401086f50dfa1bfc5d68c171196060423f88fb03962bf415d887f103607845cd831111022dec0868021175a1bf44c7801d11f2162c37f89cb025a00bc3e98477014223dc4508195084600942548a3314f6042c06c866f054d009647e88f7000a007401088f90dfe232c5d6847f11f61bf44c7858b1396108c0508195012a2e3c0518b1103962bf415d887f10362e6c4408c630dea305c0f0831119f204b40c08ce5185622846518c29004a23ec17b8104804b01343348c790f42078c13989c713fe0092086c7a7021a09ec3928b0b14e904364ff87a1048a2bb409087890219048623f8cf911f62d8c6158c6311ee23f46148c03130a2bec004815b14fa20bc1b58b4b1616074a086c4a90ed1042e0d287a913ad00965768afb1806226c01241058e021aac271890314060f1a010c01d19ca23e40518b631856028400287d9005e23dc4508c6311fa2e3c04a8ca3162215f453a88c910362e6c4408105004204840868123121e1a5455e8c17021604dc2c1802e826f23ec67c808115fa07843928b65062207b435380d315da261457d800902b629f42a7858682171f4c23b88f7114207cc0f781f48043041404a8b8f0146001458888f7005e15f453a88c910362e6c440801d11f233945b18c2b01421f6463188fd1946008447d8cf9021604f40408afd0e4a09ec09b870f01ae16043f5857b182e30a44ff8c030f4209144c28aed15f600240ad8a7d0cd220bc473815e826f2e6c09b415f83da2fea040c8fd0102176209ec005005e2c446518b8f0146007447b857d14ea232404a881b17362204082802119f2042c23b81f3167a21dc05081ef1512245c4a688f90b1633943e98c2b0fb2228463188fd027a16042a087eb161a15ec60b812d0bd2059c1fd88d1185231c41328b7b18aa1ca413d89ff0f4222c41228c0306522bb44c2853f15f61dcc066815b09c20cbc38d8ad8827b00bc002801d11ee0084085847703e62cf40c180a1129a23ec47c858b0fa6228447e837b05e20be417d81670d46280c33a860912e22fa4232413799ca23e463188f718f22fa409b8465182e2914166410b91f223dc5f4898e820b00bc47b810b003a23dc01780a1032a04144cf8005004223ec47e82f711ee22843e988f90b1622540b38a030fca060c1bd410b8fa622444fa410591f22fa44c740218fa60084613898e803b00bc47b818b11ee0414254801d03e60284450899f11fa0e3c0c98191054e10cc581816b0f4600a40d04105803a07cc08288fd005e0014050802111f60b94059c8fd020602062b6899e80431f4c23b847f10e614b45d681090e5611942d1401d820a23f401787d3000a11dc47b88a1003a126c25180b311f60b940a0401d820a23f41c7802f000a11dc47b88a102be048c254801d0e0227a430188d111a61e9c0cb401d805e02840af816911f623dc3e984771142007413888fd05ca040c581823f047a025c2248a04803b23dc017857d14ea30ac5c780a3000a2c44464881b1736057c01788f70102305c5bd8095110223f4050816911f60b94090810d0d2a048c55e895f02162d8c6318103047e08f44f3899f027a2d2c0f78afd03c20084544801d16ca1a9c12140b390e616b437087a70165065e1b7876882d32fe447b415f800a00bc23b810511fa1f4c0af88fb05ca05020afc47f10e605565d686e0821723dc01780a108ee1f4c450810b11fa001401784770fa60414175814186f6040c0c187010dc1042e0ca899f03de2812082c02f11ee062c2dd88fd005e1f4c23b898f175a309c47d82e506f6060c24e40a3805e1f4c0028477014223dc4508c1902aa01cc5d6815f0146001401780a108ee23dc60c815500e62eb40a088a10fa61a4c4d688fb021604140b481cf04c9028e05188f7005e3064330898e814705a40cb81050145065e0028c1900e62eb40b4858b0fa6228444a816704ca198423241678d861ba4106899282bf280447b41058d26183c2328609020a191c599415591ee2284500800511fa23dc01788f91142028423b87d318321a4c4d688fb02160e3c0aa820b0c1e27a430487010b3219842324155800a05a447b87d30145042e47e82e5071e263c1be810b000208fc4f34141800a00bc4d688fb0d2623dc60c87d308ee02844508195021628b4002869302d205542cc83350c1e05020aac8f718322eb4002816902821984232414191ee073c132410b91fa0b942dd898f06f6267c5d681830dce282c0f784c90d92280432285931345028e26288bf139100763e9847702be0694282801d14550286002802f11e6) (q (ReplayFast.packedGroup 6 0x1c1c288851711a2234c23780fd091d00be5c7801d000e00340e388fd11320b8450a81f3007e23ec67c85d911da2a2c0078ce518ca00145888b4b06e2187c5cd88f30f662d844e9898d16ca1c3c61580d7113e0b4c019811f03b601ac04a8881194610cc0248069009603240718c23005e33943d98b4b000a274c4c68b65012a220463282d319462c4412582b70076162c00c87e9057900ee57f8c6b18f201d2017cc1713fe010445f8b04805b05e428e85190fda0da4213402b93a626345b288fd14ea00b44098c230055003e479889f05a623f401981db00d617641cb821d052e020c1bd802f00d2012c064800f056d00be2198bc1022605d401788fd113e23cc041803a805f2ef40228347063e0f9c4a880c7058e0322007c3e712a1003647e83970066007416988f9001a08e4339864300aa003c10082ed12c209b40998ac4801b23e447e83970066076c00e82d3000a1c7400684770fa6013c380823f047a2b843958209005e024c04b850101462f040898175008e08fc23b89ad01b223ca023c8fb12a623cc3498046805f0014006847711f21c743e9801d05a600cc02787010e562b8410488fd052e08741cb81db113228540f9802f11f60b9433e837b0752013401981db05a601ac06886bf157e05e2026c04d11f20e5c0198049100a03dc14d404d89da144c0bc402f91e622f42cf891d135a045c0b7400d91f2001438e88fd072e00cc0ed88ed01260d8444c81f311e6013404a8b8f11fa00145888a8b073a23b44e9887917362204049889911e61ecc5b0836103e6071c00e81db11f21c74615821d19ce001c632839719462d2c4c68b6501ae1c3c01782e509d619f41bd800d00be23f447c82e50075017e60b89ff008233e424083c305362c0c13588ab104e206462d8640809b17641be88fb05e222f42cf817b08de172c26486ae807723cc45f83bb097a0772017c8f3012223ea003cb17007600bc02680dd11e623f41cb82390a8a228401981db003a0b4c339864301de176444c83b111f6024c04b8501013223b446988d1000e0e5c11c854500661ee436281bf14d201f4565870500c5001e4bc8aa30d1a03c4142821f055e01640e88be103ca2ab40ba81f3050e1f3c05682b50bfe0a4c430800708760ab201dc96700761f4c23b802f114223f41cb8033003a0b4c030803b0fa6001423b802f114223f40ed801d05a61c0411f823d0afa012402f82fb06f6060c3738a0b0412019c0498501028e1d7c037869312020d4a037c8f30102279c0f98a7906a601f450b86e280cf23f401d87d3000a11dc380805f03b60074169857d00920bec1bd86e7141608240c1802f11420e5c01989cf11320b8450a880511e6015c0f980d1120215645568175022e14fc31b8b1e80c31c242ec837d163a23ec4aa8183007e234c455804f0126025c280809911e6234403081db037e2a8c078821f03a20ad40f9861680c329a402c868d0f7216d202fc8fd03b60074169803b0e0215f40248271047a08fc3e9800508ee00bc01988fb11c2194c51586cf007e024c02888f301b2279c35781d103e60082028c8fb10e61f8434988bd107e071201fc1c71132061c479403b92ce0074169803303b623b404989cf038e001401788a111fa0e5c1b0889911e6061c47d85d9047e00fc08f81f311fa266c58382a7140217342e88425066a2c3c31b863906f61f2c01d89c8807f02d4534403b83062512017c8a1003a001447c8051005e259c02a402f92ce23e447e803303b60b4c38e804f0e02017c47c871d11fa0a5c10e83970066076c16987010afa2b8402482ef022620ac1bd802f063605d405380bd0116203403086130076019c0a3818d0f72063c5de836d051e1d44148803f118e02da02fc57d17820122028c96711f223b4046801d05a6076c0198093139e23f40d8821d11421c7444c88f30106292c1bd870100a22b4450089b101522ef202ac8fd028a03bc479404f91b6080437a874115c100be47c821d072e01a415988010865007647e88f7005e00744778033072e29a4027896700aa0134339864301ba016447988990a021a8c03786910b6a09d202ac05f00aa00bc3e9800508ee23dc00e804f12ce02fc67288d311a223f44778397006629a403e81db15fe22846318b8f19462c4406d88fb19f2072c2be80cb14ea1d8c392810700b2015c170837b169621b40e88501028e060c2d880ab03e61ee41038b9b062e2a3c60b8acd10b60f5c0504107803a23dc477896701b623ec47e85d9047a01540278397006629a40ed86a3113202d206dc05511ee08ec02740d990e61c0411e844713ce07440f98a4906a502fe47e88ef072e00cc53481db17820c240d180a31131017e02a802f0fa6001423b8967009e23f400e88ef072e00cc53481db15fe23dc6318b8f19462c443f587e10fd229b438488fb19f228ac38086e71416256c2be80cb147608243dc8a750ec6305c39280d911fa23bc0ed805f072e00cc5e0816d014602fa06ccce50092015c1708b4b10da07442d880ab173607540f98b6306a626344fd8753014331e41664049847a00cc219804912c1015601787d308ee259c02788fd003a23bc1cb803314d201f40ed88f7114206dc4aa8891112a024c04b85010ef60dec1798701047a060c02a8bc1187a081c570872b043e07cc1a986db1022237c42f82a312ad) (ReplayFast.packedGroup 6 0xc9445f84bd059e23e414b88ed11a623446518225039a0eec0f58c29006609ac099874b112e0dec03c818311f633e44d882c50352305c57d8bfb068a2612019c8bf11fa08fc11e89e7097a0eec61482cf19ce23e44ae8701185610cc03f805706f60c6c0c184811362305c5fd834513122bec0d48033141223ea006c9670b9e00fc45f803111f20014588800715fa004c5458c6b11a623444b3870111de007447e81e71696003400988ed12ce23f411e823f0891003625e800d054a222c17586ef139a0dec0c1804508de03e44f1400d803a001400388ef0fb22c4457e82bb0e8e2e3c1eb8c2b0f662d843e88ba7180e1d8c1278b9b01ae0254440835d064a22fc25e87cb0e02328c63c803b001a1a244cb80470db221cc06f8a2313be112c02484e0801b0eec6148265068611bc57d8a3900190126118822e808f339c47c88fb19f213ac03a82d1035100ce45f84bd15ca011408d8a5519f100c601f87b3012a2e3c002800711de1f645888afd05761d1c3b18013151631ac1278b9b110223b4074896711fa08f411f8c2b194600c416789e7030e027c5a58b6119f21fa41eb87d10032035c5d38a75180e0d7456b8325068a262457d80c10012193463c8c808063259c2e78c2b171e001400388ef0fb22c4457e82bb0e8e1d8c0098a8b18d6093c5cd803f0f6623f400e823f047a259c476844916c201745b280d7117e227c0d384bd1852025444080e91946079c4e880311696305c3e889ff174e24fc5fd8325068a262457d80c1006609ac63c8c810c9a011c67c8177030d011e63c826b117e30ac3ec800904560afc15c807702ba29d2019c7cb000a00fc05888d311a2259c47e823f0e02001c4778b0f133e0dec0f98183008a047423784c90066282a022c53d133900fe00988ed12ce23f411e823f11e6112201dc6cd029900be15586ea804b26246408afb0c9a0092015c4bb0dba1df2009c00500261a4c23b800711de259c47e802b11f226b447d82e506f6060c26485990e021f4c50586e7041222fc262849d005e15441998a2b029e1522009c02b12ce23f411e823f000a2c440038afd057623bc3ec8747003a2e3c4798b631036279c49b844917361a3c4cf8a8903e207fc5a58c2b01ae00145888a8918d6025444088fd11f20a5c673823f0e021f646518583001e23ec67c801309d604d40438c7900ea0ce463281a90afa2bec1aa8315138d00ce2c9858b113e234c468896714ee19d44e88a8701f225c2015c005000e23bc01589ad11f601cc34987d308ee234c468896711fa257438088bf098a043c01783af0aa200cc3e988d311a21fa45368a2b14161cc42a44033813e0bdc1bd8a0b0e36290a017c47711fa08f411f844905821984515402b800e23bc00288d311a2259c47e823d047e2c4457e82bb0fb21d1c00e8b8f11e62d8c40d89e7126e11242db8b9b0d1e267c33a8a8903be07c40ff870111fa00142c188fb001e09ac00a818306f60bdc00284770fa623f411f823d13ce1c042c188fb001e09ac00a818306f6008463c8cf91856035c5a58b11151231ac04a8881194600ac38080050b0633e447d8b1118d61f645a587d10b16227c3e98477185623f465182e5026a0dec0c18a0b0dce12741048c35174e0c54603832518f2271c57d80c1001229f464082c9068a31942be83cf14ea263c56b895f028100ae672807518ca15f43d0801f06720c5409540219a12216c2d28321064614fc306832f019900562c58477093a263c5438b3c801f1c042c188fb0fa611dc47e823f08662c3c138837b030612745158a9902fa0582006c21511f5001e4b388fd072e0074006889f000e08e4339864300aa176447d803f11fa0e5c11c8545012e08e41cb803303b60b4c137828112f22b1c1308ac5043e016409c8aac800f003444f800718ca23f41cb803303b600741698b8f012a328c0028b111856003c04980970a0202644768a8908ee1f4c4e9802f0bb2072c587823d08660dec0c183a30752282c37382090db600ac4798b631036005404080210252279c5cd8ce503e607a467c880f169622040b0815915320d4c4c68077159a008c4fd8b6501ae1c3c01d807d11e604a41f0889505460fd442f81ab030a0454057821f04aa241a01dc089174e1f446358aff099217340cc402f801e024c47687d3000a11dc04c8501012e003447e83970066076c00e88fb0fc2234c01788fb001e024c4768501001a23f40c3805112aa1dea017c8f300420df44aa802f03e61a2c4cf80f108961bd446884b2805f0b4c0198873012623b402788d30fc21f4c23b8501113e076c5478159005e1f4c29d83c8805f1a345518059043e2ab44c981730aad00b609c86b90e16227c2c5817f0d8204e44688185120a280c38a8557116900ae476869306a6164c2648bd90c01008647684770e0208f432989e70d9e074406c81f300421aba007c00d113e23f41cb803303b60074169800505c2285401f81f311f617640e5800f08ee1f4c016804901a2108402d805706f62ab40c18a0513f21d5a007c095171e23f444c80051622003401f88fb16960dc430f8b9b1102072c47987b319f228540f98b6105c2071c615889f000e31941cb803303b600741698ca311da2a2c074806b023e274c4c68b6501ae1c3c0078ce5005e015c55681750b16184c01580190cfe0da40b887e91232))) (q (q (ReplayFast.packedGroup 6 0x1f643a38763003a0b4c47e8b8f012a328c43c85b7028620840e681030b7e25942718b9b16c212f44d8839503d607dc67288811852305c1628b7b004a19fc33d8a750b4a1c945188b6513fe24fc192811b15f626141088bfb174e2d2c3e8402591de162c25780210ead008e0758024804301b428b8204803323cc00989670b6d005647684770f9600ac23381a48027001c477858b113e1f2c006801d171e077c0ec80131466274458a865f002a006447e80b105ee01b445f81e711de0b4c41085bf12ca0e2c1d484af006a145c06280e712a2039410b83dd08061dfc03886cd0da6130c4c7898a803323bc03988ed0cc2006a00ac89f13a2195c0f388ef0b162a1c5128a33162a00140398b1115fa0aec3ec87470ec62d2c2d88b9b015607640ef8c2b030e027c67c88d111a60bc43f4801914ea1c941eb80d7185202c461588ef11fa328c08185bf12ca138c67283a9095e26c42d28a2f182e27fc49f804118ca1bc43af85f6802723f400a88f30816004c4dc401b980a23b2009c1e7000e227c5198015000a0034476847711de162c54388fd0816227c2ad80130dfa1bfc00d85bb131e28ac010401b91da11dc47e840b0f96008c47e82f70206006a011cb2111f5004e47688fd0b0623ec17b80128043130456f401b91de23f417b882112ca138c45685df08fa1cb200acb6311e62e3c0028b11000e2bf415d88ef0fb21d1c3b18b4b0b622e6c0f3858b113e0034615801d05a623f400a81c114662b9c03688fb10420e3c1cc84af006a145c0628a750e4a26941eb80d700361c3c18a8c65003e2e9c317876101c606e405684531195006e5a5800511de1f645888afd05761d1c44f8a330b16079c47e81c115ce23ec4108399095e145c53a872507ae0e3c6728cf9150e23cc0c88b630ec616c45cd80ab194631e401080e1003619a42de85bb00ea31943178a4c804330ac0028b1115fa0aec47787d90e8e1d8c5a585b11736227c519858b03ce23f41cc84af0a2e29d439283d701ae2d8c47980ab11da007c23b80210dfe008a00ac8f312ce00540f7899e802b227c5c7801d000e00340028b1115fa0aec47787d90e8e2b9c67c88fb0b1628cc63c896716c623cc3b18b4b0b622e6c0558c2b19462a2463581ff0fa2035c00a86f5182e27fc0a5827d133e01b40ec81df03ce0b4c47e81f110420e3c1cc84cb19ca12bc4e380350a2e2bec062811b1a12342c0678350802b2e3c003801d12ce267c615800516222bf415d88ef0fb21d1c3b18b4b0b622e6c54481ff01ae227c5738cf911f628cc5b188f3015607640ef81e70b161f2c47e8ca303e607c44108013071e0e6425788d111a6145c00f8014804730ac0028b1115fa0aec47787d90e8e1d8c5a585b11736227c519858b03ce23f41cc84af0a2e29d439283d701ae0e3c6728ae719f22a1c5b188f301561f2c65188ed003e301c01086fd004616ec4c78a2b094603ec63286690111008e67288fd07322a1c47788ad0bbe05246208a03148a010448187ab18c9008647688fd071e33941cc889f15ce33e4477858b150e1f2c65188d111a600842dd8023131e28ac251896318ca216c0444023873223bc2c5889f0fd21b4c48c888f09c205443df402191de22b42ef847d0e65006e0028b1115fa0aec47787d90e8e1d8c5a585b1173630ac00d86f5182e2dec37f86fd01d2227c5738cf9146601b40f3858b150e2d8c0558ca314ea1c944d283d713fe09f40108b4b16c6001453a89a515fa2c4439288f303ce23bc16988fd19462e9c0c48b9111ce271c047866915f6046c6728a95007200d40dc860f14c9008601880211516319407587a11312118200dc0e903ce23bc2c58a87113e27445198b63000a2c4457e82bb0fb21d1c3b18b4b0b622e6c3e58c2b006629d439289a500360f5c38780d718ca0c543af875b174e1db45a38b770d662a2c46888d30a6214e4017866708ee245c3ef401b913e2b9c67c8b6311e62c4457e82bb11de1f643a387630b622e6c055858b0f9630ac6518725134a0f5c06b802715161054603827d004231943d0875f138e2bec060800914fa32041a28ad70036008c08c89b10bda06d2019c5190a161ec2013cc2b01ae227c5738cf911fa328c01388d111a62e9c0c48b7711ce0ce44e3802f0cd22bec570811b146a3392018cc2b13fe227c5738cf911de162c543802118ca1e840c587ab138e060457d8c2901820f04004402788ee1f2c61588ef1946301c13e802118ca2fa43d0875f138e2d1c57d8a2b018200243f5857b14fa30a40da8c81182e2fec1a2402181a600844c48c81024a047457d864b018211ca010c0d31312320457d80c1001229f46468c8f0f3607f460b80b8802b30ac603835d11da11dc67288fd05e2008405680270111004e4768477113e1f2c47e85bf09c61b9c505801503ae1b340a98352801b2e3c00e896700260014588800715fa2a2c63588ef0fb20aec3a38763049e2e6c01f8031001a23f411f823d16960f5c3d989e716c21f445d380331856301c06b809511020d7419288fd047e08f44f38b6116960b3c45f8ca3008a09ac099889700f231e4023404599ce328c57688bf11fa08fc11e89e7097a0b3c47c895d185610cc03f805706f60c6c1de8183090227344d88c29182e2fec1a2898915f606a40ad88fb14122b92019cc2b180e035c04a888106ba) (ReplayFast.packedGroup 6 0x23e43f088fd081608e43fd837d0d42234c0148011005a09b412c400f801223f4205800104720bac081400b91fa00242058001047223ec30e400980020024005818711f21f5c048400b8002004c47c87d719ee007447e8239071e08743c98ce7171e0014588800715fa0aec47787d90e8e206c5cd8b6311e600243da809519462d2c00a8a8b09ca31ac0ff860b0fa21e3400b800b003a0004479801311f22e3c003800919ce003c00a8ca3000a2c4457e82bb11de1f643a3881b17362a2c0ff88fd04720e3c10e879309ca182c5a58b6318d61f4404a878d002e03a43eb829700320e041d283b1003608d453a8b1b0be1006645d87cb0dea21cc29389df080a1b6405d8c5d0929002e00580190551006e16981bb036630c45f68ad3151a0b0c16d4019974e06e43e586f510e62cb200bc7d719ee23cc47e82390f6a0b4c5c78c17044604c46188b010015005600e80070002002400988f90fae23bc23f80f311fa08e41698223051611dc439809b0ef216ba007c7d711da03cc3eb88fd04720e3c10e87930f6a0b4c60b8223107a2a44145800f04ea0e02007c00516222bf415d88ef0fb21d1c40d8b9b151207fc09880950f1a23b445d8cf71946297c46888d31276003c0058d091a1612e4393884d06522c62007ca8903fe23b45b188ef08fe1f6457e8b11010a1db453a83f3001d004e06a8008801b23bc0068c170f9e22ec0ff87e10b162d8c23f87d915fa2c44042876d10e6026c36c88450176003c53a88a3100619fc0a8400f8f9e11dc43986d9175a1cda006c6f912150026000800912ce23ec3eb88f911fa0eac04f89ae8013000447d88fd075608e4479896713e2003c17c86a30012010c224400991fa000447d83ab0472259c4f8800f05f21a8c17888f3000e23bc3eb88f9001204e438a8a2103ce16da004c8fd000223ec1d5823912ce1f3400388ef001219fc5c7800516222bf415d87d90e8e206c5cd8a8903fe305c09880950f1a31ac47688fd000223ec1d5823912ce27c400782f90d460bc45b188f30fae23e42c58ce519f200741698ca312ee02b4257821f08b6115452c8abd0b0e16dc0068b4b18ca1f44391816280132e3c0028b11000e2bf415d88ef0fb21d1c40d8b9b151207fc60b8131012a1e3447688fd000223ec11c8967001e2d8c3eb88f90b16227c6728cf90f6a00741698ca314ea00541cc886110ca2a4463c87cf002624fc1a1800b064a2bec6848d0b13f60404576800910ba0d6c1208a7d04c632041088b4b07c900565c780051622001c57e82bb11de1f643a3881b17362a240ff8c17026202543c688fd000223ec1d5823912ce27c400782f90d460bc45b188f30fae23e46728cf90f6a00741698ca312ee1fd42db8c7914ea305c54488ed11de162c00287d915fa2c440f384af169600d400f8219010a24ec131893f0686002c19283e515f634244fd8aed046604ea009c0850eda2a8454f85610ac624ec2af84ad024a1b34274856b1225003e4b3800111f623f41d5837a801731e449f8343064a049a000c00b03aa002c04988ed0002006447e8007002623ba000c005003a001c477800b003223cc47d83f5003623e444f8195012e23f404c86a1054a102c049892f0a02003c00a8001002e084c03d820f0db623e447687d308ee23f41bd81d109c61b9c0f9856515be069426085db131e232c082401b832a025c47e80990d42102c049871700f6003c00a40198016075401088f901aa001400388ef0016024c04b809911e62e3c544802112ce003c476850111fa23ec67c8b0f18f223bc47c8ce5000a07fc57e8005162231ac3ec8b6316961f4461582bb0e8e1d8c1278b9b01ae0254440847711fa328c1bd837d09c60e8c1d483950032305c4ff814b064a009463287a10036271c53a8afb0046040408d402593fe035c192809d1a12342c4fd835906b621741208263033d005604988ed0fa611dc04c85010d46279c138899f09c607cc297801515be13044c78154801f23b447e823d13ce003c4cf4021800a001c005809311e6026404b88ef11fa1e8c4b380211375008e5b1877111e630ac0d78022804323b4059800f83e6003a00dc4ab136d00663e989ee801b079c47c858b0f5602b447c889f0ec228ca005c0190036003400588f911fa0e3c4b388208037024447d401991fa002c47c838f001a0074479896713d2040c41082ed11f6140c00c812f08ee04242d7401991da1124008835707d1004e097847f00a616ba005c8fd0032102c009800711de162c44f800d185600145888afd05761f643a38763003a2e3c04a8ca30b6e07342e783d111e62d8430f81f30e7e0cb40ce819b07aa02943d988bf00e602c4440836306fa16fc4b284e301ae2d2c0ab8ce5072a0ea446989b11852305c4ff893f064a2bb400d88fd07520e5447781f311e622fc44f815716960f2c2c580050fb22bf41698ca3162201b401084af0cfe1a0433d86210842030c52a83af04a2019467c88ed15160adc2d282c501d231e4005401b8eae0da436f86810cf629d44d28ba717f60d144c48afb004a11bc4a28a3919f22ebc549852f0036263c07481eb097e169454582df10620a3432683d8804b06f445f87cb0d9a00ec3a28bac8033001400c800711de01cc04f87e900360bc446988d1030e33e444f8b15016222fc3d98013001a30ac5888afd0576)) (q (ReplayFast.packedGroup 4 0x143508965133e19d434184af159e07cc09f84c8801f23f4205823905d6040a006c8fd0012102c00680931371003600481950016001c477847f11fa102c006800f000e23bc00588f90fc223f400e8001001223b4008839912ee227c44787cf032a22ec002847f04d6025c15f807708f6131c3ba86a51456263c1298825104614dc00984710c0a05942f2400d801a00dc4cf400d801e001c477800b11f21f8447e801d000200244768011073225dc44f882918e20a94076838b072a33940ca847f081608e43da8b8f0c3a267c07a801704ce026400a867518ca2d2c25780ff0019005e00e88fd000e0004004800b001e23b400883950716102c0ca899f01ea07cc11c861d11de23e43f0839912ee227c4148c71054a3394002847f0f6a2e3c350868311a600b460b80130b7a00546328b4b001900561938a4c801b33dc34d8ca318f2025400288ef0fb22c4457e82bb0e8e1d8c5448c6b049e2e6c0ff878d026208dc576889b16c623b447e87ef138e2bec5d782df051a24e42bb8d0d13e629f46408c0304ae00341f9801e8027234c45d88ef11a20442008c8ed11de0b4c00888f90fc222ec47688fd0472102c46e8a5f0f9e0654477847f05a609ac04b8069057e01dc23d84c71456094c4c78537007a0594354855904ca030c0f381ac8023) (ReplayFast.packedGroup 2 0x1800111e1000e46a88f48003000400183a08003235400e88fd0012102c000823900160034479800f11f21f840028303042601ec1138229080e0d32002c00d11e6002c00e800711de00040048c4b11da22ec25e800f11fa010c049859f054a102c11c82cf000a0afc03b8b1303910016167840b11de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808040008848000000480000000000000000000044020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808040008848000000480000000000000000000044020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808040008848000000480000000000000000000044020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 86, 90, 175, 178, 207, 210, 215, 219, 234, 243, 251] 0x808040008848000000480000000000000000000044020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
