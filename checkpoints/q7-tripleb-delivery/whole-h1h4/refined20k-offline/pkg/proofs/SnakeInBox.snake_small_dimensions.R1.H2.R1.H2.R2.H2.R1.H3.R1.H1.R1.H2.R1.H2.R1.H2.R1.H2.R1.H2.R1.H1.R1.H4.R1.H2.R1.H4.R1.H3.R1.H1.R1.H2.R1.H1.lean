import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe45c124e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xca58d240)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba56d236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f89d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd95ab248)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x133836)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2844f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x105603262)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12e8ac)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x10e1b1) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c6a8d3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe75c738c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xce595242)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x102dfe260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x116a2b)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb6565234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd5da4246)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239462865)) (.fork (leaf 0x11518f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf23e2)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762d459833) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe65c5250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de39c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121812)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1308b0)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdb5af24a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb4561234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xecdd2254)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf025c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1298a2)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x122894)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf85e925a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c456891) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1348b8)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8569236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf05d9256)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124898)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10a60d264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea39462865)) (.fork (leaf 0x1a224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfedf625e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x114621440)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e434859) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1288a0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcb58f240)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1005f93f0)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e821) (leaf 0x149862))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12581a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb355f2bc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a824)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x105e04406)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e639c71863)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcf597242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x7a0d416825)) (.fork (leaf 0x1111a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1035ff260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5702e)) (.fork (leaf 0x1c22844f821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf75e725a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdcdb2362)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11b806)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12b826)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd65a5348)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10f1ab) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x109e0c264)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758730c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe25bd24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x113e2043e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe6dc6250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcd593242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd260)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d80a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1822844f891) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb5563234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1328b4)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3a472865)) (.fork (leaf 0x11018f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11620c05803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13583a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x112a23)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd159b244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x131832)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7506a)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12689c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c456831) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb956b236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf15db256)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x111197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd85a9248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x120890)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xff5f725e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc024e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x128820)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcad8e240)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xffdf83ee)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f89d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd9dac248)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3785f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44e895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x105e04262)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfadee25c)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc8250)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xced96242)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1422741081d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d8aa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac33863)) (.fork (leaf 0x1622b454831) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd5da4346)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xea1cc1a833)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239452865)) (.fork (leaf 0x12223c46889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc758723e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12f82e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12789e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe65c5388)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x121892)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x101dfc260)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbdd742e6)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdbdb024a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4d62234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219431825) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x107607262)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d18f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe05b9370)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x103e003fe)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12681c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb8d6a236)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf0dda256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd7da8248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x20230440841)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d418)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca31452865)) (.fork (leaf 0x14224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe5dc4250)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x130830)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3345686d)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12589a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x12622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12a8a4)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x106605262)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728e3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0x129822)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x122814)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xda19416825)) (.fork (leaf 0x15229c52889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf7de825a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdd5b324a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb7d68236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b8a6)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124818)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe2dbe24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11462126a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe6dc638a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a626c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238440861)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb5d64234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xee5d5254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x151872))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d2394628a5)) (.fork (leaf 0x11218f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1358ba)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xea5cd252)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1318b2)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12e82c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdedb624c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc4087f)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb9d6c236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd8daa248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xff5f73ec)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe3dc037e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11562326a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ea266c76f141a1dca265c86110c60d2a264c77d0eee0d7a263c2930fb5131622c877d0e89130e289894e89771fac25d44c185d20b4c25fc29905360d22246c48d0fa212ee3f7835e894b145c4a7425f84be0d22247c7910f2a0d2a0dfc957038226840df448d92b61f3412987d089170a441468348885b01b4059429784c210b214ac297052a0d22244c281050e0d72242cdeb1bf5107e20f8c3a8907107c61c4481883e30da23fc41f186911f620f8c32879f0f3c5a7447b879e2d3223cc3cf169511de1e78b4888eb0f3c5a343d387a62d02239c3d3167d11b61e98b3c88d30f4c59d446187a62ce21eec3dd164511361ee8b2088930f7458f444787ba2c72222c3dd1635110e0058b128883106c560443f88362afa21ec41b157910ee20d8aba88730f8c54f4407880e2a3a21bc407151910462088a808843104453f43db94e210841ed8a62886b108452f4433929a12ea218c94d08d110be3798896885b0b8c169442b89de24c433f44298a9a153c4b544278dba22a4385441f985e00046184413828e2552202c06d00c9100e54b8a9900f7129403d895a87bb2c5c1ba8b1887a72cd459b80ed92aa03b42c8895687a32c944cc8b26879f2d0c1da8b44879b2c145818adb13262b72005c00b15e22c02005c42707a2106c5618417156a104c5528407152a10141e783d307ba100c1e6800b1bf237dc512400b801628ca1e6c3cd1481100e2018a4a87bb0f7452c43d387a629a21e7c3cf14f110162028a8687a3106c20b83e3080e104456b8ad9158e2b045588ab315522a845478a81083e0f6c1e88a6114c62974528813f149d107e538841f14d9109e20d841707c62bb45778adb15ba108c5698ac115662a7c54b89871531108e56e8adb158a263c5634421884229341b48a4e88430f44528441f8a4e254220dcab706f62ae220bc3e308262a8a1f1c41708360f8c1ed83d114e629d45368a6114c62974528813d149d106e2088a82882f101c5484413882610442028a848827101c549441194f6000c53e440795120dcc5454405879e0f8c53b43cf87a60f3c53343d387ba0f4c52b43dd88060f745244403880610146fb8df5144510160058a3088070f3451f43e3879e0f6c53243cf87a60f3c52a43d387ba0f4c52343dd87ba0f8c6fa8df314410f8e0058a2e87bb0f3451e43db879e0f4452943cf87a60f3c52243d387a60f6c6f98df1143d0f6e0058a2c87a70f3451d43d1879e290c1e883d31bde37b450d43d3801628a21e8c3cd146d0f3e1e783d11be237bc50e43d1801628aa1e7ca39079b252c51a400b928e289a004c00913be002a1e5c00913ba002a1e4c00913b6002a1dfc00913b2002a1dcc009139e002a003c0091376002a002c00512f6001a1dac00512f2001a1bdc00512ee001a001c00512ea001a000c00112e6000a1bac00112e2000a1b9c00112de000a1b4c00112da000a1afc94d1292259a1aec94b128e25921a5c949129a258a1a4c947129625821a0c00b128a002219cc00b12860022191c93f00150c5e49e800a860b24e400543039242002a180c91f00150bfe46d800a859b235c00542cb91a2002a160c8cf00150af6429800a84fb1c2400342598e0e001a12bc705000d0956381800684a71c0400342518dfe001a127c6fd000d091637d800684631be4003422f8dee001a116c6c9000508ae3638002844f1b1400142258d86000a111c6c10005087635f800284371aec00542198d72002a10bc5a7000d084e2d280068407168c00342018b42001a0ffc59f000d07f62ce800683f7166c00341f98b32001a0fbc597000d07d62b8800283e715bc00141f18ada000a0f7c56b000507b62b4800283d7159c00141e989a2001a0f3c4cf000d0796265800683c7132400341e1898e001a0efc4c5000d0776260800683b712fc00341d5891e000a0cdc48d000506662458002832b1224001418f890a001a0c6c483000d062e2408006830b11fc003418388fa001a0c0c47b000d05ee23c800682f311dc003417788ea001a0bac473000d05ae2248002828b111c0014143888a000a0a0c443000504fe2208002827b10fc0014127800e10f40024121800e10ec002411f800e10e4002411d800e10dc0024117800e10d40024115800e10cc0024113800610c4000410f800610bc0004109800610b40004107800610ac00040fd800610a400040f78006109c00040f588460022079c421001103c620f800881df101400440df88060022066c3030011032612c80048173095c00240af84aa0012056c253000902ae1288004814f093c00240a584620002051c22f0001027e1168000813708ac0004097844e0022049c2250011024607b8004811f03d4002408d81e60012045c0f1000902260778004810f0324000408581260012041c09100090206047800480ff0234002406981160012031c08900090186043800480bf020c002405d80c6000202dc05f0001016602e800080ab016c000405380aa0012028c0530009013e0288004809b013c002404b809a0012015c04b000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc43938369004a000c017803501ea25444a9894f0ae21e1c2b485210d7115a64a7857112aa1e1c29e88bf118a15a44ae88c7070a0c541c388cd075e15042a1856f0dd2228445a896b109e19c44ac456f86be15bc4ac86df12b2253c2b8857712ba231c1c383af0ad223341c28315118a22fc381867103fa25ac45086cb0dde17a435d47878d422562393c0510062009c0128023005e253c01a8369005200cc07a88070446255c4a884b70b31144e289878712a9180e420881c8a27255c2c685130e4d16664a9880f0be2080430185990d4a1d2a407c68d12b1180e4ab858d040219a430f86030e4d1e1e3c387089017255c2c6861a844725444a789530ade1bfc334866d0be215c42bb860504461ae40ca834b0b5a256235cc6b9108e183a403c02501ea2544014802f006600c44a9803500061f1a402c4ab0c411ff62c787268fc7279c29c47c7929e15c42b785770a0a1ae43f189f103b61f1c3f247e3908e196a3ebc7ad0de21f263f289f10fbd1f1e34b835e8f67257418d83a90df51eae3ea895a8f4712cc0cc87e08b3f167c4ae422384462334384459f86360eac37d451392a619a4346895881eb03d44ab803112a6009c01489550b3e231c2b4895d070a0e1c1d985130b1a145a289c9550062254c2cf895d0052009c463838707660e142b480f512ae000c1b483150de6145c42488a10b1e144c330459f8b3e256238ec71d129d1e1e1d5895c8ebb15042e786bc8e9725540a8899f09a11c9e26586b19136283444f42018402254a2d2c957096e254c38086b10b4a1c9c2cd859d83de1672393c957048a1f843ed835f0dda07a42d386208b3f03d44ab85fb005e253c01889530d1a00d4001836912a2213426c86a7096e1c9c30d85350a7a0d7c122859f0b351c9e4ab89530be2080431147218afa15ca384c70912b91c7628f85270a211c163c387048e130e0c4e883868dfb1fe44b546fb87062572332c4cb113518366d283bf1b4d15be34689588ad315bc4ae45138b361f94110c1df0ad103d60188033005e014401a80270052008c01283690cca25644a7895312aa254437e86ff109a000c26c80f5133a08840a685b5119a09ec2d6851303b60654265834b0e1a1bbc3b587750a3e1324350872f0d81144e4a9894f09b216d442685ad0cc103d64a7895312a21bf437f884d02a2134426980ed01ea09ec28986a103c21c0c30686f30acd19960128027005e253c01889530dfa008c028803500520da437f89510aee25644aa894f106219944ad88490de6131c37c899d12a2053426c88cd04f61bec252464792aa191c4ce814d07622572323c64712b91c1e6bb8d79117622f41af47058a862152330c6f30cc11c0e45f88c5118e25741c288650cdd1c0631f895c8a27209437c85128dff2554075814d0756257237ec68d12b11bee28f85668df3054426980ed0a9e12cc4a846f786be1b6c3ea46df909e25ac42086cb85a21b1c4ad87a312021b2647a8a0511f51b1e16a89cb05a1165e2cb895c897312e44a846c59982335a361cd37077234e233fcdc50cfd088e377822311390c0e44088f7060616aa360c6690be2227235fc1fd114119be4a786a10a861504338866e8c1b1814306865f113219a41af46bb92b2139449886788d731e9c3d882d08be717cc6e7467f8be63732337c66f0cfd194e329895a8d5f229c452896a8d4b1ab44ac46a1929e1a3426c85108d2f08bc118873e8d2b163444b46258c561892348c75b0e9e1d0a33fc94f0d1a1364338851103c215042a1835f12d61ba445a88a08ce324b435589408cdf25ac45b889e8cdb254c2e281ff0b8519a633489528cbf1ba412a88988a0b079432f4201842608042e044fd89fa141429a465f8cbe0d7a2f8c5f112a516964ab85a50bfe14022b6c56d129d135626a84908cd3085c10185c08ccb20dc41282d28adb15b42d189588cc3166c3ed465f8ad6095c39f465b8fc209140f2835e8cab256c3fd8653854e26fc154456b83ca15aa328c35f09921c3436787448c8f25541d884d08c8735dc1b88d788c8336ec1f88dbc8c7f25540a884d1076603b41d5854f0f5e183e37987da8c1b1d2c3aa87428c0b1d04507873e8c031ff44b545f39b920f246e545a98b5225422d2c9570b3616922f8c1f703f217022f4c6090c0e0d2a2dbc4cb11e1166e3d7859a8b6b19dc502867c8b671dec45f87428b5314bc4f985308b4f180c2ff834a8aef15dc4a745a58c361f6c30185ff0dda0d2a2d1c94f0d1a136428745a183aa0d2a2b6c8250ad9167e2d6859d83d6170a2cdc7ad069505460a889548b3318744ab4597918e0c3c1c245918ef21dec4b545778a1e27cc2864571906e209416a41e783ce0d7a1aac355137e0d5a2b7c8c70a12274c1c2456d906220dc4ad828f05a515ae129835e8ad309f41af41cd97ae07345ec45138de6144a2b3c76d141e1daa285c94f0d1a142a284c8c70a111236246895a8a9f132c217454d8f660d2a28bc315085d10261e482b90811144e418883712b6131c169450b929e2094272850e8a130c1c1c4450786be13243738772811b0d441ac808d06da0d72281c95501d60eac209425f84c6097a122c7db048a1f82280c61b12ad13fe1ba85f30af615ca27dc95701c20702279c5cf0baa12ea276c6f10fb513863c987da89a72334268c14b12a9133e4928909118a) (ReplayFast.packedGroup 6 0x2542248c373092114e629c89508a5f14bc4a845378a6e2542298c53112a114ce33e895888bf14cc4a844498cee256221ec67312b1010e021845f12a51046224843d161a2c3c1e68411087a2c345818b050a8a2542208c94f15e22bdc570841101432b140508ac6887b2bc421e48e799de1c0c67848db92b21a34012412f825e254a46cc24d09c1235e176882105a9235637984e08d43253c22d86a091a72554070815502a12346499893105a1233e1898348918f25741c589c70711214e4298a6e887b10f457d46418c82370245bc6411b7d100e2018a9a8ac3158455548b58346266c0d347d592b60bb437087d48513327c1448ca08c632f5c3188bd8913b25741cc88cd060e0e2a3f8ccef0fe233c2448c35f111300141ae487f982a106c609487797ca2f9c5eb8bd9179626e45e14871993e1dfc650461b8c36255a434c2d1131a0b6a432c6870ce91f5e12182a28f3b12fc1ea446788ce25421c1c3ab07051ab626487d706bd053e0a789548a032424481896a87070e2c4e0838289f3090c1f7835088971fb43f4896a888723dc3c9895a887f0b7c17c82da8873255c25b850088470ec4080838e88372564356895085fb0bf44a88417896e14ba1f1c0dd04a90f7615a87f112b50f4e1b4844a87a3255c2c6862b0c3d0f3e3ce87990695002e1e88865079e0f4c2038b3307ba10fc21c800b07c6105c20d8b13162a108c2218ac7158a2c145818a97153202a427c894e88872a7c5598443158e2c14554851b12a1110e5608aaf157e2b545748af115f910e621c8acf08860f34572443f88860f3421f8ae915fe002c58a4865821a2d721e8cb7116de21945af83d116c121962038b2f08e611ec226c10d16b5101e2268865087a2bfc203843f15d52196588843d15e22bea21ec40715ce2b94211841187b62b2a203c3db08722b421edc43d10ca21a4203841110a60f6a434c403153921962b08aac90a72544535846714d9213661080071845211662d800518b920a6634871318d5206e4a88d29109a34aa40acd9103a6364a2d8cddb07963772220cde30012379221fc43915aa11042b08417156110e621f85b1080610e22d8c561155d100e54b8403129e01e454c410d96a204345a889590b622d4a086c95316a604344ae4811989a1bd462741bd837a255a3a8c3070119158655384b91551156e5818b050ac2156c1af474d993232ac6568c9f1942324c4e48c8a82971d443a688a0828f113c287408992aa051c044814a901f0dec1ae4807862208ec1ad47d78db61d223e6c82f105225aa3e5c62d0c5613223e3c49d0c251eee26b844f08951ed63e5895a8e0323c450988f8838307044ab45c58b8a254a37fc5b112b116f64a885330b7a1be629f835e8d7f05b40b783488d77242c42b88fa8d4b1bcc3f245158a2a253a337c1c501aa069a323c16f00c90db61b6836f06b918fe4ad86e110421e6c48585b88b7b254429981dd0a5d16e63e6895a8adb0f7c18783d48acb1f9411087da8ac7071c1ae454d841e19d2289c55d0abe25aa1cdc8ab114e2294454835f0aae15644b543039aee22b46bc42558342260c0d241d3873625720ccc95d071627141c240f5862a0e12078cbd703a62f6201accc50f76331a019c5630aca25aa018c4990a1d00be2ec85d512d500a62eb85dd12d5009e3da854c804b25642d686070ce9008e4ae89510a2603d40188953006600bc4a78051006a000c00c80270052008c01283690022256434684d912661aec4ab86ff0c8e0ecc31f88bf118a03c44a7870d10c21bbc0cc8837104a1ccc16c87b10d99066635086bf04a903c62f486790cea1a9435186ab0b7216f42d6815109a21be41a580ed01e2168c35084930332150c292852312d615b43378567081e0c0c1af463f929e254c4ac868d0d76255c37f83b31266136431f894f09b2254c34688610dde1b04328853d094a07943eb463f8bd219e433a86a50b5a0d2c37c85a30d420654292863e8df320c441b882512b60b6437986f9108e131a320cdbb1b7a1904488895a8a27008c0138051005e253c018895312a2256434684d901ea24cc3c389570a26213401a836912ba191c37983b30ace1f1c352852b0e011f1e3798567129e256426c868d0b6a19e42d685e90cc21c3438e872f0ee91afe35f88968f0f256435385fb0cf11c9e34686748e07200436fc7fb06bd144e0188953005e253c289868d12b1144e4a8851301ea00bc4a780510062009c01180350dbe19a42f886ff12ba0ecc37988988dbf255c35d89588dab1b54365c3ef05450ece4aa84d3076616964ce814c8a2700bc4a7803301ea00c44a98051006a000c013802306d2144c34689588a2721344a985130b491aee26c89330d4e17ec33c463b89b224cc33c45998c7625aa289c84d129e1bfc4ac84d90c8e24cc28986a10a7a0d7c32886e90bd219e4352852309a6159a289c94f12b2136441688350a2617a433c86750d4a1a8c35585ad02a2134c1a580ed0ada0d7c29e8493094915b637488990ad322bc45a896a8a27253c26c81130ca2253c29e884d094a076c33042238b3623c207ac025004603d44a8803112a600cc0178051006a000c013802906d215a42cb856d12a2254c4a787c7044616640ca85128d7313243a14571971a2e8a2b7cbd703962f6212ac53d06be1324374874704aa22822b4c029004e))) (q (q (ReplayFast.packedGroup 6 0x273e35186830b69273611b823281ff00dc04e80ff0059272e06b8134938b1a9c4ab49c18312061c1a449bf847608ca4ddc41b087926d63518681123d26ce072891a9363254c1d180db135304b44d1812e934b05540ac835c934301dc15147d787be0f521f8c95b07e2256c24582e30fad267e0358512933b082c3c3499b80720464016499989ce124217bc2f71066256a4c9c26f04e20d224a1c07712b5217642e885f069518ce2c8863309911a7642e84cf8dda23721e5c82307961a74267493b872e09741c449399aae35a223fcd4b1a3e11fa49bccf51a1124d63ea8ce49267332c672492b9996337a492cca51971248e63d8c8e909b31ec64a4829909a20a248ecbdd17e521fe5ee8bf890cb11d45e3485397622f1a428cbb1179911862308ba2821b04345bf484596ca2dfa40ac10d16f120465b28b788ffb1ff449d8cf68ffb1f5449c8ce08fab1f5449b8ccc8fab11f44998cba88fb11a443f8ca688d310dc4228c90886f1f5421b846908fa31123eac81118f910de3dd84371256302a3ddc75d124a2fd23aec70512462f7a382c47510a62f2223ac475102a2eca23ac4610faa2e92230c44508ea2e3a222c10d08c22dea202c37300260a54202410d888a04345b3464192b2040408d886512a50ee641683b90e0917d634c80070eb91426284895c89ab1ebc24b83730bea12cc26a45e1821203f43fe447190a211c22cac91d0b2912f648e84bc8b6324d42f043db87b6250a210c3db15ee10843dd8b0a888b0f6c22285b115f1183630686409037206c320493f8c1a24fa4c8c81b127d263e6ba8d84931b35cc6c2498b9aea360a4c3cd731b05260e6a98d6492f7354c6b149799a2a120a4bbcced1a0525d66758d0292e733b4680497199d634024b7ccc119b125b66618cd692cf326c6574965993a32ba4b1cc9d1961258623c8c86883f2ffc20f495f9802107a4a6cbd517d1252e5e98be892932f545f5494797562ef2005c00b173525160058b9892872bdc22243db92860f6c566494395922b8a220cdd3088111ee6e8844088e7374c6eb444d9ba2375a203c407170510d62038b808017101c0058b84882310d45b444079286113423d84730822101c5984943886a2db24a0c43516d511066ea84408be7371c2f946419b72190249fcdb70c8122de6da88b6927b36cc45b460d9b1e183240dcd8d0c191c866c587208ac336242b044839a4e120a240cd2509011b0e69186c3103634c2361c6c31a7d24ee66e8939999224de65b8933994621fe6468845902231e223ccc4b08f111de624847688db311c2364829988611a2408c47d10522114620881118a121164228c5e905320a4636441f9822107a223cc0f088d10ee606843a909b302421b447d925611f44268c0710fe305a426c84d184924ae5f8892597b6248e5e28853975e20565d087d5971611d65bb8461821a2d8a222cb09084104363dd810d08ea11845948b07088904360868b548f772bd42d8cac915bd100e52e8402890b296c2014441890a11042d88de0888311046f44485890a1eec2d88dde8f7711046f3460d8c1a368c40a8d988c1b18346d647218e42368440a8d968e4318346d545618ac2367c40a8d948ac318346d444838906206c69a44838d86350a240c481103634ca240c6c31a8111fe23f881b1a5d11fe3618d3c88f311e423f881118b111fe4228c6688f320a463a447788ee11e44088c5688f321146324477905231ca236c46d08ee204462a4477908a318a236c82918e111a6234846d1022314a236c84518c111a64148c6e883f107c234887f183d11a64268c2c888f120c223887f1839111e4268c2a8877120421d887f183510ee4268c28886f11fc21b887f183110de4268c26886b10d423c8411165a11b221ac10d16b11086210847708d2111c5954421821a2d5a201c43b0ac2100c21b8421086a214a366cd9b119a3672221c3e107e60fbc221463b883618ea065c3750222039406546b380021c6437786cc8ce30b9c3ea406586e601ac032464786d21eea28bc3750e41144e1b98646873722944538513073500c64a784df00611446183851689fb13f44a84009801219c2213c41b0d6510960028426875b0eb400482fb081a1092099c94f0a2227ac25240f9876a0dbc071815501ae03e2098c95302622654099459d8b3a254a2dac5b512b102561bd80948c47188c4ab461f8c3e255a310c62112ad187630e89568d7b001c35e45cb8b96254a151c2a312b5237600086cc877f0efc46e43c98792248a385c0050e1510761e5841c816b02d44a7450f8a1e253a286c50d129d2486288894e923f19e44ac46758cea25623e9c7d312b51f3e3e7895a886712e4219459381da25342c94233800208ca3e8c7d112b5121e001848690ab0ee442a491b86ea032a150c2a112b50a96152895a854f0a9c4ad42ab8556256a154c2a912b516ae1da85aa922f0dcc03240b18162253a059c0b3129d02de05b894e805b0da4016414d829a255248ac3b501f10ede1df83b6829305244aa4137826e254a489c13112a5015e0018056825b04b44a949118266254a09ac13512a50e2e1c5895c870b0e144ae4389871225721c3c38712b915ce1ba85728453001c114438d871a25722e3c5c712a517062e089528b9317244a945c38b86254a33ec3cb127519ee00489408cef19ec4ac45358a6a) (ReplayFast.packedGroup 6 0x1f562018a85090a1f5466f4469890a2a14201846890cb121420188648e0b1214201870488fb100c2428a8508fa32e240ac403090a20523ddc48508061eea58ac403090a1d745f94461890a100c2304445890a100c22243cd890a100c1e64475890a100c23a8bcc928f002c4a34935890a2a14201893493231b344c8460d8d9a183249fc6cd127d1c86366872093072a1c4c1497b950e25ea240c2f70901120e17b8d1709052c4e5438d4e96232a1c6a84b0f89be138c1a546e3906a19f2123c6e3048e256a074c0e912352c361ae836d04820d4a585c12f00a204d2584c94f05d2013a583c95b06961e8436885b88c9315bc5f246458c9219141af4a8b919a1bea05bc0b712fa02d2503c6ef15151f463e78a070fa11e863cf87a106952c061d580e708252ade4858ab695ff02ac1ae49fb92a6172c4fd85c495fb05244d581509363254c020820713612bee4ae83b102321bea57ccbd703b22f62563c95b00ee0fbc1504ac58bf623c22a2c95b05ce194a26ecb050a8a2c0a050cac5158e028426e894e95ef27b442b86b08ce725642fd89590f0e1a9c4fe867295eb1a6c2e14aef880612145ba846095db1c6c575c83d10392ba603b80790b712b9e4ae839f02020e220d3c071038e069a572c0eb029d2aae1f78aaa95c70a246498c7718fd175e5c38aa50bae254a570c6cd1ae22ab44c7893f0e422b5e2f9893d0cfe2b5a4ffc61d13fe186a56fc70d0e220d2a56ac11301fa169a4a2c68d00ee253a005c485128a2b7c5b98aa915aa002a56fc43500152aa65528b5e950f25746a283151a8d121659280dd164d100e2018aa9129e11742424a85950a2a1c4ad42f79a36346417b8ad9906e253a56bcdd908812b5620884068fa71f4c4ad4ad392a600dc1cc8ad181b604ba4e5c15513951b9636786e511b90b7617382dc8463095c11887dc949b29344ab422f84a608bc3f24acf82f2062c298452f8a6a05dc2974acd929e14fc22b8a4713d327a44904a4f92ae12ac5274acb8a82150c4b54a47948e253a564c95b0dc6128c2dc49eb93d61eaa03dc07b0946194a2dec95106be118c2de404592a214f425585348047008c022802c95870eac1c74ac1929e1a6c22d8576949308ec12542518e8609443a0471d929e147c2938a490e39092e1258232957f095c11887de957b00ec01645a992a212dc2d445498dde0d2a1ebc3d707a9151e2a4854712d52aee1cc838494bb132452e835e812302441ae4ab989920d7c36e8748956f215c47a4a7b94f61d2255ac4b70c4d2ace1ff83d480cf01f40334a65872225a20efc7db14ca1f940ef835e956312dc3ed4aaf9ae2263c13d8aad9afe36043218d671ad52aae03b8a94900b2e1c0b48b888f972dd440843e987d21072210c95709921f2c40243db89921dd21e6c3db079a1082554c4850086100a553cc7f192502ce5c385d31711013e05a804f01652a965c3815d171118ce4a9835d134a00f43194aa389761f243f086eb095a0d7a550c4b306952a7e3f784ad0fc12a766ad8d6a8c7b18f41af4a9b889a11ea54cc06b11692a5e5d68bb4952b036c0cf4a9387c20f52548cbd70c7a2f62060c0c106b92a3e06d835683f718840fd861a951b1eac0f285b895171b4446e4a0b84d609941a4476f8ede282c3b84a89998e333a543cc3d048e30fa17bcd1905ee346a542cc3d0dc630fa541c7e503be1f6a540c6e110f929fe5eb864517b115d62ba857294fb12dc21c81fb0c4129b63148a6c94f727943a34a7992ae18ac31b40c388ca133205fcb05160602fc061835c94ef15cc1a54a7582ce0eda539c35f097629c637387e694df1bfc4a94a6d8c5e25aa535cce719f9019e033891694d3012407f424d849a08ca533c18102ea14c2532c6e70fca095c3ba4a6194c212ec3f04a6389920d7c373877494c312bc5254a5f85ce0b4a52ec6dd0e89060e2e181830b91296e6af8a599ade35fa52bc3dd06b909ee4c887210be624f4226867f08f506360bd818d0a6109de13b827b10d118b6316835e93870b5c4e182d294ab2ed45e549d593aa2572529c743140e1d12528c4530b8d079e4a884b70fc209140f38534949f18b43104a4d8c5a12bc3104a4b89760d7c37387e4949327a428a46f7892e12420c2c741030a1d22246c95b091a12ec25086f6948f115c29f85148fa712ec1af86db0fa506664ae8399033129164a8853d095a14d2521c399084529064ad86e1123216e251fc4b3092128f64a7883108b6253c251869b0a1d27c64f889569477026404e8348947323341c34a37919a0ec43b546d98db21aca51ac18b0b81244e0c48187132518de2c686228c67254c4898997026d031e26486370c65031606380c512d128ce21e89fd123d28c60bf817d132528be22883d2945b27544aa4a2b820a0d2236ac6d512b528a62d785ad0695289e22983d2944b0c3418583489447039c48d4a21819e03ec48d4a1f8b5a145a50ec94f093e14f4261462592ae16343124a1b86be13243748774942b216442d834a941f1b4c46e4a098202254c34386ff0a6527e61cb89d493e312ac316862093b321644ec49ef86921afc06549ed915222ac1af49df8202254c37f872693bb01ec4a749db8836247a098c95302b200fc09845a592aa1694268499b84c202744cd49d98dae1aca4eac38513560e32467c311119d274e10a821f12d1)) (q (ReplayFast.packedGroup 6 0x103c4fc47df86962d1446e44338f9210cc3ef4bdd81a6032a5edc825106e0b6a5eac0a112a22bc426e844497a7158c0e04b1d963a0286050895096ff2edc5e58b7e979b1a7c64b47b592b620c425187b4951f0e645474bc981b62c4a5e3c0d903410b464ad82d505a220cc3d887aa978b12dc3f34bbd873e0e1a5d9c111023212fa170c2f905c20b525d8c10b020a12fa046c35d048202325d7c43b17c22fda5d2c08f06b92e6e5ab8d5a888f2e6c478407f854601fc155443b96c610ea20fcb6312922f4420f8be512c22fec4b384470d8a1a7c4b88c9716a632ac4c38cbf160209ea414cb6310512e8e5b1844692bf2d8c4af4ba196c6107a234cb6308d111f65b1847c9737280447d438f919e0e5c1c74b999ace12046b786cd131e356c13d8d55060635fa5cbc95d060e2e561cc838886d703ac1b5425183a60e64128845b12a52e3e4a7883108b6143a5c6c90f0f2623d25c5c26912db0ec438441cd98fe32643a68963197e25b4669897119ce2d4c67e898716ba073413d4b8592621e9c4784b8381b20dbc1ab4a9797ca21dc3188a96862b0c544ae4b81970e176c5c44785993e1e146504b7f8ade2f825aac18316aa172250bc897142e22625bdcd7b1afa0c0c6aa8938944735dc6bc88bd14452de64858b2693cb172c4f285c896ef047409087d296e72a7c5254b71800a0d7a42fc4bb130612bc3f0451790be145a5b7c1c9038625a25b6c58f0ae52dae3d888f08abb0fcc1ef88f88aaf155c2ae870696c730141058c02880f101c5ba8b7c944735dc5118d78967b138c5174a7790ba29da59cc40f16670a3c52f454b8a9615441af4097833e025c0d04b1380ee081c588c19f135f26bc0ce48279042209c59e80ab054510b64a78349147610b20adc4e709d60d2a0abc15b02ae25a224cc4990921205e3ed8a110fb90256424883d05b5018e40b871305a5017e1ae856300ea014e031808100be0252025c04b00a60522580ccd31afe339c6b78cfd16ba2d024dcc7ad09d926265ab87f119f118063fa8600930712ec1af86eb0fc925ee4a888470b5125365eb81d717b10aa64ad82a913120aaa4a4c94d12922f5c5ec8bcf178626e45e0481d90421e6c40e41e192420784287478d993e1e3465042f785ee260a241c483130511b6241897a887710ec2364435886a2e52203c407172d260e588898289032c446b04479890233d4687447788ee2a1423c8c888d8711dc642469f88ee320a240c6c31625083e68984808417082c4a9820f0d3e253a278c4f112a10fc648783f0949309941468a48927724ec4ae49a192b60fbc4d04afd87e62ce24e5c9cb12a5281e3868a0694fb04445804a3394fa255a22fc4d90d46150422f46d990b21b6236ac6d10da928b6516895c936b26d44ac469d8f5a1a722f6c5ed093626624e7c9cf12b127e64ae826113f11016006840484cf099c5b144e98f5213a2511c37916651f4618f8a228bcf1f444ad44a795fa255224ac5e7092a129c24849d9946625622f5c5eb0af616b42b947998f3227622ebc5d7171121164a0884493ff27fc4ab4b69921e23da5b3c5ef11e52d963c98ab696c70c741254b5d9a2212025adc79509661f821d2c3a508391d0622d87408aff15fc2b94b5385ee25ea030cb530fe2256a02fc05f00c2068a5acccf916af2c4c68686c2810b2e1c0148b88810301fc04281a280c7018c04081a293c3253c26189e10a292d5610b835e96a733bc15d8cf096a3007c00e80bf129e13744a84b4f8d4e25425a6cc9f0efe32824e4cc9f1392328249bc93708fd25fe6aa8d5a826f254c09b897f026927d64ac843d13ea19da37bc5e7096a1bda05bc0b7129d2d2e4a9845b0d3e170a057c0af06b901a60cf806903492d264ab8bc10c622bd65e58be094b7254c22d8af4839b2c4452d403d807a056409c40f181e207344b44563838a158a5a3c28f07ca0f520f3c9570a5e07ec0f34b458f4a1ea41a5475187de09043a84a65872a299243bcbe710ee2f045e5464597ae19145ec4943899623f2285c0790a1620844a14b3386ee0d7445d8b329673243c59c4b4399fa35fc6888d6f09022d065888d5e8c7f01dc31f493b876224ea59fc4f709ea0d2a511c11114452cf64138821054d2cee41e87da930b256c155898505492ce64ad82f300ee0a9a393c95914521c9a59ac10701ee2cd44ac461b8d4e186a59bca290a99277634484a30a1d01e603c89dc966b1a1c51486749667000c1af4b318de22372597c207033d2cb638a8a0e96571bfc1c44b29841e067a352c83d0d49142e4a7845b0a152c9e42b88fc964b106c0a84b2392b60a9c155806f046e0d222d0c16b04561682590c87119512c7e17382931385095e3a4818504ae0d7a274c4e9147d1be629e86f88117067c04581a2963b2bc41e64b1b87c22aca58cc48b14bd2b2627585af08ca289a557c3e50545038e4aa80e302aa0532543c82d106a25aa4f5c95b121e2b224bcc24715be23723e7c95b13d61f3a366c6cd155d10462428b7512aa254c5b08aa508222df45c8427b8d9a09ea40dc6cd10350bde17b897888ff2a1c17b847e8ac31b342b046c385ee1b0a4a0c485128120a65428828886f12145428403086e3252236ca8508d91d7624284030eba2fe223bca8508ed25865428960886b121421a4b17890a1042086c403090a0432203c485080d) (ReplayFast.packedGroup 6 0xa64125495f99ce2e6a255c4ab12a1135e38884d7150911de4af847697432e8423b496192be25822f9cba112c111ce2f98472889b17cc226496f981e25ba5d4cc0f19a92e9e6078cd2886b10d45d44407880e2ea25d1cbfd17452e4e5c98ba697f72fec4ab49e193c2253a168c6c705a11f8e3f18950988331044ac4bab9756256a60ccc19129d133e3c884ce981b30344a74b77824e2dda128c39704a12e2e5c5895c8ea3007c00d875092f3043c089897898030c1c080839915850c66624895880730c6401c43d390b60f4a520ca4112b529265cf894e86170c2c5244ac98e222b2253eca7d12a9117e22f89508bef17dc42d858f143d22264448c0096ff2dfc6004b9b99fa333c5ae8ce3123b2d0467c8b9a905324744144c6782b2203a61cc82115d52fee5e185fd16fe2fde5fd8bf7174630e22a5c58f0c3502fe5828b030a9602fa632c28f05ce270a3c6cbeb0f192d8e5b18d788c37255c25b861a98c7163c55a489f9156162c44f4c6199fa336c6734c5f849208ca58acb1510511abe34986850d5d26ce4d98d7698bb22cc6bc4c5b97c221fa444c88916fd316666d8ce2960317a45bc475d992e261c655827b181e2c0221dc75d087527764ee894e98af27b44504c2399fa308a62ac1430695314e4238660952b0f8454a4a59930e2962628c57110a12476432856f1239313e67c8b5d16ae2d046ad8d6f1ad635fc626cd7b127b1c842b0893c98971c8433f497d826a25f4488441188222e9a624c4d90d4e3102444c88917c1311e4aa8b75154a11a245bcaf3079919fe30685610be622dc239867f0881265e1ac899706a52e6e5cd86cc8bdb12c42f64c3d93e229e41af4bd995962e7a444c631178517962f28828901f35dc6bc870706f20ddc407454b800a152a127c6e9049e2282322c8a90dd2228201cc0fb007107461bb8358839f2f5c5ec864503a2073c4444c259ade2b844c78d5b1aaa0c0c6124785890235ba218c467086117963c4891c87a717941e94781993e32843c28780830306042874c1196c2254c4aa8b75154a30f2590cb21182131166498c3e84b330042b78be0849f09641274c4397f62e8a620c5e30d12247a3f1c0450df21f8a5c8cb91174d30fe6548c10987b20442b84c3b82fa05fc1a44c398d3e10ec0e64c37999e338a4d9c9b31af1308e5ae8c22968732ac4b88c0f16a6334c4c38ce7168526560d08995034530d62b88bb68f1b309c0e647898ae2214a29ccc9f19421e343c4896a895712ac29c4c33916e19fa618cc81192530be6718c2d995230446674bab92162eaa600cbb718012d0e5a1827a985700142ad4c29807604ba600cbc116922f2c6004c2797ee10ea612cd7f0e422b5a3ddc7bb1051308e4c38b4114b3296413d49b386ee0de41ae43d38b1e15fa060c15b069611941e940bb845202ec0604039830e26ca016c039005930861a58c1f896617b2492c2eb0839248e4918924983b1b445984c1b8fde179a5b3c90f16cd246e069891a9833115429f813296e7211c5b945f98dd61f2224cc5f90931305e45d870a830306042614c1583d2132224cc4b509311b5e26c8950899f1b5c2674a418946290249ec60d116e24f2041c08306b92de63c98b789097212c33d4c13823a04845ce4045808a16f25dfc11d0b792eae37085b8849f093c54d408f84161a3404745398242047c37c853913ce01125cec9ed11421ac43748b998b1a0d7a10ac215038603b425c81c0819f033c48d49e193c2145422e812e87af0fdc1eb4b7b88ae05dc2864b63916622e44b54a9b8ee2279c3ba4a8588ca28ba3c0c78106bd1ff637987fc927b17cc33f8a9a8ffb211c3cbc4b7102d12166b38d6b16f511fe49e867e839b1e5c6e181cc8807370c5cc40a18f2e02845ce8b6308fe2a1420184850ffa342220fc7971b86107a366cdc30d992b866e18ae095df2e740508aee84f7370c13d49258f2e249221bcb9d01422d8c21b475d81422e743ae496f8f2e25ba362c7970d890436050810c8fab1e5c0508b9d16c61f52432c0a1173a2192382c0a1173a1c1240ac0a110291eee0508b9d0f752c560508b9d162911860508b9d08c111160508444879b02841e64571973a15c223acb9d014211d24a3cb9d128d002e5ce800b17562efa49ac797173a02845b189348be7370c2f9467f9b8619fa608c79719792ea65ce8ba8974f2e745d34c0f8f2e32fa479c3f307c223ca606c83108ba143a520c8311481302e4a886a70df214d63f1853494c7211c2318a629813211c232876a980f1bcc4504c0589b21be428c462d8c5618b2522c0db07c20d4223ec95109b2211c52285bc88d32e743cb80a108d224944e4847c95af370c49f8ad6834b15bc5e0408f92a6035409b808f0349300e003896898032f8c5d6885290ff21fc21d4bff88b20d7a1a1c343068e0a8a4e4c9c919151e5e6598bff19661e5c65a4bff92b60a4c65a4bf997a221da5fac3df07e623da5cfc4c313c612920ecc4d912a1075e0ec81d706b926ce06889b2973b2e740b98b9e8c9325741cf89d48bfb255c5e18bcf0c9105ce4ac85fd02e6255a5f9c56311692fc65a08d6e8e331c6438d834a9457042c5154bef923a20a25f5cbad0ade2ed457a41a781b6069a5f4c30f07c22a3a0d3c207034d2f9e16c89c705ad155650289588aa72c1458185550aa625aa5efc95d061e)))) (q (q (ReplayFast.packedGroup 6 0x287451d8cc506e6017402a82e105a202a42aa833f068a07cc0d08c9d035a06cc1d642d1978617f4621869f04ae1a1c4878b8d07f20b422f6c96117ed100614f8a5e87f3132c3f687e908a619b465c425787620e3419e8d77068e35545f68c77079a2504203800b0df604045af87cb177625242f98afb1a0a061405487930fe2336c6d78ca70136359c10fc401043e0eb2116ca3b1631026e1c6833d1aee0e441ca80f1068e35541a2833f18ee0f344a0840700161bec0808b5f0f962eec4a485f3197a361c3f88bad17d632745b78c270d7e31fc04d823b0e9a32646628ba712c6329c67386c51ace25dc67e836b16a62d741fc8b4114ca031436682051ab606745ab807919f2338c6678a8517de214c5778add0d1a20c422d8b770cda3012113c459031e171a0f9c793171a17b461084eb09950616054818512a2255c2fd8b850f2620fc30d888d156106164a880a912ae06142fd8b8d062a0ec43c9890f11ee29dc37d8111071a074c3538a330c36308466581f302b6253c4fc822d1992095a0c2c9510152255c2fd87930c3612dc0c28a77158a19cc0f9815b044e211c40b418592ae12dc35385fb0f260ec438481111996253c0c2823905d228ec16a854b0c79061655b83b10152255c3848bed17822eb40808b5f162e101c5dc8bcf0d4e332c58e87cb176a21dc6218bcb128e25244a781110232361c6aa85fb096e188468287f119b636bc63b818501460c1c1948a3b1ace35dc58c85f3198a2dd4408869f039a309c31c8b7e830b0ec465e818512ae17ec6648869013e28741b9854b15bd18f64248b9509da056a31ccbe10ae22f5c5488805170218e20c2c957096e1a9c2fd8793048e0ec438481111996253c0c2823913f20ba451d831505aa2cc42a5815b172906164ab86a707621c24665894f023217ec3c98247030a0c5446783731662152c1a5815b08ca289a0c2c3b10e1204444ab85fb0d4e12dc3108a330f260e3465e8345067e33241d88cbd048e21a404f8a3b143a235c035805d14f606140d08abf0c79332e34684d90b6933264ab85fb0f2621241124ab792ae02a42fd8793156d2e5642481e684af091c434809f053e28ec12b45c982022e521e4c1830b92260c10b82130ba2112c1e4896a99871bfc3844cc189de308265fc6ff171532f60e9838c9843178c3538a08891f123c61043c382320f0a48ecba9199e258c4b7897319ce338c5a9891c997703b42094cb98c3e12ea65bc57d0b8532d63e58cb395522e42501cd870e411d960b084a68ebf1d943af88a08c3f00bc2e2461d8c3a187c501895699630d2425c8caf82fe019242fc1730a65089625b87db0d4e07ec2a5822510bd294e17d82d4844b11640c6852f14a608940ad405380e2014a653cd870df607340808ca7184d32a625987da994f2fac5af87ca994b1f2c5dc85fd17d62fda5dec1011779328e22c873e837b255c1ff80eb037927160b98171138a276257acbb515ea309a3e5c8450f962e4a20bc6a7082d327e2658b30993704440be80e7123509ce0e2827298bb162c2ba4ae98dfe1bea50ec3b115f60f0c37d47cd98ba35da054c30f12a2103c13480a9129e1a341d886fb0dfe1b5c2da838d0202253c3468c1903a620c422d87930d422874336852513050e3e11c838f078704441a4427381b2095211ac957096e1a9c0f341a98092266a054c0a912a224c4277883f0e1e2072054c269081e0ec405483c317661bea054c40f04d21e4c12383b110d221244a88273061e1f34471840f04d221a417c82fb0f260ec437d838d15f604440b8824707c20f5c1ca8391068a29945b789d3040a06a4035807115d20d2441982350152270a139c9570bf612dc35381fb153e09140f3835f09e211640c689c304e620cc39f81d304530c3c1c640a9815208a40af816306b91f36134840f10d22544187817105f20bec1d883e11935063e2ec802f0316063c22587cc993b0e541c8834516de095264dc6fb071a1bfc1ca8391068a2dbc12a8c958bde1a1c6474c9190c2281a647c67513ee19da636cbe1174518e631c8b7103ad29de20c895c8b13214c58e8c108a97152c4ab45858d3e31b22bcc5890af229da23dc1170b0a11ea646c94f08ae14fc49049dd929e138c4ee4c7d896e1882508c70f12ae178c63e47b594221ed2644ccab12dd321e5f78631093110e62d381ef0871321624c88650c622fba09bc155026d320e45b881095a30c3c0cc4923991621c449142658bf623d2125c265049524961038ad088e709bc188838486b70e6406d83ef06b5095e46b825687d70fac492444188e6110260dc9310c052a3638983848f5705c45a344a19232128460d4257951a095c3d54c7d90821a9c4f88c7a8c0713bc3014c7b8992286c63cc463099931d667c820e8c9309843244c738d86325a421ccfb041d19ee49788430cf52cb650a8b2d069500ce5828033160511ee2f1862d0c251136226847a923b33f45ae891c98e331fc5a4cb49184d27764a7883108a22772637c3cd102131b664b8c6b99562e9a634ccdb1255031658280c5160531266ae8d6b1b021c843068473088230cc2b086431af5303e63b8a84931324cc4c44bfd8de6285a12ccbad176a214412c4b9b99d233f23e6c7cd10a92a164268871187d19fe6bd867e89eb13d461c4499975a1c145f781a516290a6626f84988497) (q (ReplayFast.packedGroup 6 0x3160628950837b074c1c640c5861e0314476826914ee0ec4574838d0df6074c080894f0d1a136460c8b8f08b6127c336844e818b0c3c06288e311da23ac496892704d229dc04b83b115d20e3437d89cf03a604045d98869109206f453b826907621bec5d9886905f60be4424838d03a6031457489cf11da23ac502892d124e025c34384e907220e541f0821507c209a41d886fb17660e340e98afb012e092c61d8ab319910856112817107ae06a40f9806b143a093455884e1042a07220dec5b508361a9c1b5895704d20ec437d811115f60e3412583ff143a06243ce81bd06760baa1b5c6f3153e1f240e487ed0fd20b840fb83c885d712e41b586f509c10896112895683530f5c53240c5861e29dc2788c65198a2fb4327866b0cba238c47688eb140a24b44938d0504d2025c1d8838d0df6074c0808111176606a446889c318ee212417d8af105d62a7c2448d55018a11642e285d9159e175422584b9096e1f244ab824d143a062403240c5876209a41c6839109b22b7458e8941080e002c37d810116be1f2c5dd89490be62a7c5d987f119b6361c04b8707018a2a7c13483b10df62ecc1258a1d089e28cc1ff8189152503166b3844f047228cc2b7817107ae03145778bb717a221dc621869f0a6212dc2c689b90aea056a298cbc316fe309c63f874d19322e9c4b18ce70d8a25dc67e8b5316ba261c5a08d6f1afe1c84306844d186615846bd8d6b1ab62d5c67c8ce3199e2a145f78b7510c9122633886e10fda1fac170858316aa21f2227c4bb0bf20d7a0d4c26903521302224cbc312ae2c5c2038687175a2c74652413b8cce152c0ad40bb89f604ec05d40938126053204bc269012d0e3e2f7890f11ed014e2b1805306b90cfe1a2833f04a90cbe51f88470de612cc3e187e685d305b45ee42c18a6e27dc298423f86921afc5ee41859062116c30240a98d1a0b0204bc09712a1026e2fd88f6812f025c3c982d0812f026c05480970b5a16bc3c988f70e022184265815b147e1f0c4238b5a81370ec404b8a771985025e4a880a9047e1e4c04d8315012e23ec4a784d90d1a1e4c1978cca813725441d880a9030a025c4a7823f035a355404d8243198a2c744a0868d05121e4c66d8daf048e136460c8c8f0bde18242fd8bad178615bc5f6844916ea2df465a8beb184e0ba404b894f047e1a3426c84490f260cba174c7cf0fde12ec38380b311f6132c2e4844f16be04cc17485250a420e3c6b34437961e277a1c7c88f102d0ba63f88adb163a25042038bb9179e2f94005894b188611dc36189650d8a25c44a784dd102215c44298bef19021d345d38ce719fa11b41748cf919c6333c61f8af1086d0cbe42386f311aa1f2429087b70f86130a174c20f168235bc4c78d7f15ae361c39042d587860d24024850285832c3c33a416182c20d7211fc097013602a43c98a0509d20c5447a89510801027e20d8cca812f026c0c280a9012e027c18a8701047e254204fc09f12a108fe3c982d0847302cc5c0898283931f2444d88970582112a04fc09f030a02a404d8097047206a435f8bdd06920dcc27584cb0e0217a43c98c90813f061404d80a9012e1e4c16c823f047206a435f8bdd14760d24035809f0f260b4204fcc8f0a9a1a3445a8b090ac5025e1d88a771262155417481a9047e26f4274838f062a0c4c1978329066a02645c6809f05aa270c17d805d00aa025c1398255033e071c0e48563041a122453a896889d329dc4fc40a3905e028a200c94f08b620c434687930d4215dc66585250a421f0c3f042e18fd212ec22c861e8137026c4a842d98bde2da20afc15f12d1026e3c9809b05a32b2464885e8813702a404d8a770e02218c4238ac90cc20a7e25984ca84af26bc594422d82022e5a0d9ca3b05b106b63c986ba8137026c1d88951129e116c418868d0f261a8426c8c8d0a82150c384810119961aac292852115461f8433687ed118a22fc4b540a3924e241c33e409b8152026c0d98950813725446828c77030a02a43c987f119b636bc1d88af1079a2504203800b035a026c18a80a316ce2b145d68bc30ade2ee44a58bed179e17cc5f28c430d3e361c1838313066e0ca43848d67147635546bb810108022d7c66287cb0f1906ce49884ef107e207438b87150bd220fc3c9870111ee132c27487c316b5026e0d68af1079a25042038c7703662f0c5218b5f0f962eec2fe8bed18861a7c64a83b10df6044404f8bed15f634140c280a90f26336c6d7809b04ae0bec662829f10d1027e17c82e110d2027c51d41f392d22dbc10281a2836706b405487930bf619cc27384eb0b6d06b657883cd1282101c0058d0518ee06143f88cdb015236bc1d885551b0e06b418a80a30ffa2f0c384830706260cdc19481190202359c51d8d551aee2c645f68b5f198a1f2c5c68bbb0bfa2fac4a485ec835b02a44968927030a155457883cd1282101c63b8247076232f437d838d17da04040888b5f0f962eec0d680a917da31dc57883cd1282101c00583b10df604045af87cb177625242f9811115f60e3465e8d87125a249c0c285551a0a1e4c3f88cdb1b5e212417c82fb0ffa2f0c2fe8c430d3e0d1c19e8d551aee026c3438b8d183e218443184cb02b6114c4e7866d0b8a2a8c5ba8b81031e20443f685710f922dfc4478c271ace0734662823b045906b6434809f053e) (ReplayFast.packedGroup 6 0x15bc3ea41a5963a25045be8b91102215c412c8bad0e0a10ec0d2887e844b05cc4ec403584d200d210aca29192908364a7883108b614320d1c0d906de0d4a01ac03512a101963878c38806b1e4c1688065034600d43c988f7065e2b240c641cd84e6014a0e4c395081608341f541a981b62cba0d1c95109d6068c30387a105a1068e27384eb00ca00d40c6c4cb0e010196032895111de0b4205dc4cb16d901960328950812f218c2b94065806a0194277883f0e1e2072032c3b1081e019438440938126104a032c097006a103c65f82490d0e254411a894f17660f8443482fb05f22124105830f0762019405d895109d6139c26540bb93b22714339841b1526255c1fb838d07220e540d481f316de01ac05d83c280cb0ec4187840f197a00d411a894f012e32fc124868712a22ecc3c983e110d20bec17c88490d061a3c10581110232290c10a8065061e103c01a8235129e025c4a88bb30f2621a44248111023213c427584e71286095c0e687bd02b600d42078235129e2ecc27889c305da046408884c112a227dc1d8830f197a025c65f82490d0e1e4c1f088691092082c1128c5d154605c4139800308b2014c39f818d097232bc125406593b2271433986ab1526255c47e8a9f156624040e68267044e113c62e81c914760f0c03580650362068a0e4c233049a23640e484b303f229441a5426787c20c3c06e83e306a2070c0d442578fc21f9425c824d195e0f0a125cc5f0785092664789508473106c65d42358dae277a10ac03516f107de070876481e3004c00a80f0839b00042768a3b1961054e25687dc81e30c9450e40c5820226940a940a38d1e028a052ca3b05a502160598b8106bd017622d8cb680ab1a5c3ee403592a200d407880a5062a03143d88d8712623414502892d124e36bc53b8b8b060e0c4c08c81010786359c2458bed16be017402a8cdb198a2c5c3f88b65080e35545c688f500162eb41f98901177202144a481f70ade1ff45e18bcf17ca310c23b821517d6309c11a86c3039a31dc14489650d8a2bc44b883cd16a6261c13d8d7f1ade2d045ae8cfd19ce2e9c3a68c8117de214c2b88b75102108d66bb8d7906560ddc45e81a10ac6000c5b94215962e2e445ba8b7c83ef1ff44ab413b8416095a078c95101e21bcc4238ac9053e1382078c951018a00d43d88a7704d22bec1d886fb0222281447a84e9091606f4574892d124e03c44e7813a810b02cc5c0808510762a8a09dc901108e1bcc1978ac91922164454f87c906961edc3e187bd18ba328c3e940f1818a29dc134803507621bec50284e918ee04040de8ae90f6224c468280f115e21ec41d8826915d22bec37d811102762e342b78bed02022d7c58b8407175a2ee426c8add163a1f2c5da8bd110ee310c34f800b129217cc5b28d550fe2122c6628cdb1b0e36bc3fe8aef178609644298c2717de31fc542874d1932247209dcb051606147428d8551154613b412440f18c9e1974502892d124e04ec3788a3303821f2201ac0c5140a29dc01a80f112a20c5465f84010f2623d2078ca7704d200d44a786d70d1a0ec457481bd0df604042748b8f08b620c424f866d0b8a04cc0c5835f0db6181201aca7712622814134879310d22544424803517160c4418983c3147601ac078806b03ee144c25c88d483ef255c09d84b7137103c611a85130972235201aca77018a24c41348869109225443c98b1d1282101c0058d871a0a281449689271b5e025c1d88ae9037a1bec5f6810102222d7c3e58bbb129208546aa84e918ee17cc12589cf01e220cc1698a3b049a1f943db803505d623d2078c0c5126229dc4a883b104d22ba412589cf042a13a463b8d550df604440808afb037a21a417d82f910921e4c58e8d05140a24b44938daf012e03c41128239198a2c6451d824d04ce13843f284b30f82112c26584530e7e1e2c16682cb05fe2a8c0fb889884731e4c54f823907622ba44e78941080e002c37d810116be1f2c5dd894917da17cc3f88cdb1b0e025c1758a1d06e6132c229836b07620e341ca83910d0e2dbc19d436b8b6a19b435381c116ea1f9440883c881e303144988a7712a20ec41348ae90496273c58e8941080e002c37d810116be1f2c5dd894917da08542748c770be60e341ca83911aaa044457d81bd10d20bec17c88490f263414502892d124e36bc04b822511ea2e340788901175a14e45b78bb517a221dc621869f12ca0f5c6628b190f8a0dac51d43d797da250420383b10df604045af87cb17762eb45da8bd110ee310c34f8793153e08e457489cf001625242f987f119b6361c362897116a60cec2da86a717862dd45f58811184e15c463f88530e9a2fbc5d38a8512bd07de0fb85c68793223c44085711ace35e45fd42eb96be093417584e10fca12cc1fc436b849a1f9219dc3b10df604045af8afb1b0e025c10582eb143a1afc54c42eb8fe2336c12682670f2e1f946b384490f9a112a170c90f0919092e53b80c5126209a41d884e9037a21a417d82f912a22814496892709ce13ac32784cb12a213c41d8838d072a0e4437d810115f62ba443488490f26025c11288f5171a0fcc5b7824b000209340ad87e518ba0702125ca1d0d7e01941f184b9030626e4551824998ba056a10ac0c5140a2d920e0c7ed05c103160628930817709341198249102e12e425b80bb0381))) (q (q (ReplayFast.packedGroup 6 0x23960b985ef11c925f612f867092bf155c1db493f92a628a42e1426d92ba09b457d492592ba0eac18d838a924717bc34489da923b25743c8891b806a254a420ca251235032605580c9069d00264658008817b210405e484f84c21e42071c46701c500264278008922f25541d58ae486a70d4c3a448e5840e2aaa06bc95301ae05541eb48e380460d2246fc10115851b361f786cc91b31c4451748d78ade2a444ab48d189b2127c418853d116b116c3468518911b13242664795881e15b221ac435170e101c58b8b6116be26b45c4408f8d12023a0e0c1c112a5063e2ea818e85ab0b544aa44f58f2a13d2444cb9f129d11860b88b1a834b11840d240bb81fa02ea2aac4610aa90bd617a895c815302a44ac447b943a2572093c12708f522060878c9e86771a344ac433986720cea04bc607012d1426284895c85d705fc175450d8a1a2552168c68d05a115c642c8570845b0eac11645c98b922572078c0f112b91e3e64a895883ef07dc4aa40658f1e019220bc41712a121de665895886430c8464d4791977a2572250c4a112b511ce239895c8c9319244ae424b9892092a108c791183902c610880b088eb11d44a940a3918a028a174c31305d10b06160895084d709ac5344869991e25623cfc79f19210a663ca829890771e5460f478b8f1633ba111c1070226088a00dc01b002e0582010c021003a0582419c9590bde1a2464744c38986082c4f04135934a0f5a048c357012204d2417c50111f913e63c78c388927036c27c42fb89260bea27cc3a309f120764ae86fb134e0e322dbc9a912a5169e2d385b6900b257418889f8841f083c67c8cfb0fe2331c4954237846e256a1dfc8c9077d200e1e1859e8fd7256c4a282388fd317a405447e1876a239a3e0c7c112b51f560a7804d17491f4e38985828f9f256c12186ca8f830f940b8895b00ee0a8c153808b0156014a1dcc7f310760ee23d0c99316711e761878a4282af0adc0ab419f80de05bc0cf47978efa121a3c6c1210a6d1cc60f78c548bb7176c2e2472f908e25421b6c73109921cbc0f040f9838a03e21adc30706ba0db4120835a8f1733c40308a568dcf1b9c2b3453792a21be41af84ad0a6d144e0808952811f1a3404785128ecb17bc48688f881232c2c048474d92b6090c4d04237846e0a8a38bc8cf137d1bd64a9857b14b51bc630087dc883b102c20e46d792b60b9c03682a28d9b01d40d046bb959a0d7a1a9c9e30e890b360ac82cc853f08ec1a9423992b60f9414782a2809b053c0268412825b254c10380db053e268c09641498472268c0a446b381da104a34bcbd312ad19f649887a70137026c50c8ac48cf717bc48688f48ce325741cb8667861e275231ec83d0de61e9c54146398d4e232c33d46359b5e12040d6897f15c1187e4ab8a6d0bc61882306cce912ee2d4c4c38991088211fc39085ed9afe35bc5a08b5d0bb3316467f458383a60e122bcc133094a248403c82ed054515de3fb87ff12d515c63698b30812f16b404b40a18faa24dc05087f1198d15560d28c268a9b33ec5ab453180f20a8a28ec0030e0513b641f84ec8a37132c1a580270d65144e098835c818b03840624475820211d2286c15501c2053a284c3b10b91124648687a7164d12160a680ed0b4a255c35389fe84cf255408083b104cd0bd61d8849085df081c2b1805301aa0952125cd671aba35ac2428d81189502f6387881c81630bd41254073929e01cc17780bd016113864a0895516ea2df465a44a9976a17f45e88a96892300d42e48952891b254c1cc80db134a04041eb44758732272a18fc0fd0af1024e2338092834b2c744a08b7d17222edc23a888903490c7618f831d14750bfe39082fe89131064207870088932574080839908e510ee22d88c30b99100e35185b48803257408083a707260e1a1fccadf099d07760ee862087d7200c56543e997862c521dbcb631aed09661f4895514ee249c4968a0512ba254c080825907322e2c19784730f260f244ea8271118e23341db895087d31e4c37987ef12a20f6e42384ad0fcd0ede3c983c9151a1bcc4238c0915360edc63d84cb0ef60dcc25983490fce0ba422586a310150f5e4be895287930c5418788f4876f1bcc47a842f180e0c3c0fe8a8d07b509664a9895512ba04044988a771426238c46f8daf07322e2c1978259108e254212ccbed04b226c4130894f147220c4379842f180e159c54187e503fa1f0c5bd8a4a84b3254c4aa895d02020e641978b8b154a2d8458b8b7516fa2e444878d87076e309c12c8b1d18210ede4388c8b18ee31fc6498c3f121621c46458c7716c22c5c203895312aa2a945ba8b7d17222eec4878bad176a2f4443b8c430d3e325c6558ba9001625244b0896712de355468287f112e62d4c1db86f314261f143f243b7998a333c6748cfd16ba100c5ab8cf919b6338a1d0c06b03510dde5cc862686df253c418803086d70eac284423f919e08fa19dc635018d0cbe4ae830707560e2a195cc7712450bfe49f8ad708fe29dc22642fb89521242145c28b076d0bb61768ad885d7003414a806f122d05865c38b8912aa20140b042d192a6082c06d812e859b05a42e2429f924a254a144c953040e2b4a133c159008e169212bc6f3102d093637988470ed5092e1d083e884930a3c5b5423587322572119c8e50d61089e5d689571786) (ReplayFast.packedGroup 6 0x1e4c36448b789de24c405e48818226166c440489d84d21034529488f89e216d242cc5c501ba074c1a847498732040446344cf83a60e5c3a4422b90b2133c1158a0682f705ec3b5488b92b2136433941e1929e116c0f0488592ae178c35389f08f971bfc281474d954a255239ac3ab13c51b2e1f28655881e0c6c1ea42f392b60bcc3a6441d92b20764344867486ff256c3c989ea84a31ebc04d40e7916e1f2a028c95101ce1c4c13484c900a213342318c7b06be283436d84bb0e15039e38982690992107426680e712b2181c4a8846308ca0d7c2f4859b0dc9039e4ac80e7002609c44ad848b060e1c4c134826112aa09441bf810112a61bfc4a884c9083a0144266846318f611941af8895141a254c4ad837309921b2c39a834b0ae6037403783ef06a2091c53d870b05da1952420c4b70fb909463898269099213344a8846304a20d7a39ac95312b61eb444386e512f20d441af86d701ba05d40bc894f0d1a172a365c5170696166c507425181ce004c138895b09160c1c389826904c2132402889c7023a1ba450d8a57138a1b2c009827112b6122c389824707de196c36b82508d970d4c385894f0e0601b42a2425185da09444a7465b92b601bc36540e78e2609a426484cd01ce11944a840e792aa264c073826f078609c432d81731081196e44289c70e2609a4130895504de0f0c44e8953060e271450684c900a21cd4262835f0e1612ec4428a0d04c213243898735138e255413783c3113a254c18389c5098a1d244c9895904d21324389805106be1c2c1ba841d12a2196c3d688dc8cb7256c38182ed0696056c32d80791425196e32982930cb51cd644289c70e2609a4130895504de0f0c44e8953060e132426689c5048e223c39a845b02ea1ab44a7835f12b60b9c44589a0911f09844e3871304d2255413783c3060e22144e284c9099a264c506837512a2118c1af865104a60d2c3d787c891170a4c117488787e60f7c36448858e2609a426486f30ee9171e4f085c6883b223c445877487db2574080892480a3221c44287748057014401584a685cb0fb410482e508390c96080896c819f0c94067466f840e19ba28ac9e90a292cc64a9810701ee230c229893e925f1e4c16c484b91961aac497884a965f118c0fe8564952318044f640f582020e6407a49998c1226623f7c4a918850f6e3f783da92cb0bb44e1427f88ce09fc2b3414f829e25523f0c7e10f15258e5488cee90231bcc59d477f85ce02922ccc96312ca272464b40578efe015a29dcb1d10210ce625b88470a75031e3bd877906721664063488d8e262232593c69f12ce325c3628b429637152c5a2430596fa2e42180c3291aed0af618282bd060225aa58ac8cd14012c2642b8b8493070fbc13948fd92b6260c4d046b183f2085c358463f80f218fa435c79311f91d7e3af886b06a52c163878c1a96071af42bb4afb979e2f92576cc8b10e23112572c5f712a51eee5d6856f0f752b6608a8ad88a33128c28c4ae18d26249c3714ad9822e2efa567cacf12b92b5e37c8ab695a717ec47c4acf876209743c84365862a23341b288a086cf0c54076836711352b0e0ba89ec957f27b44504abd950e3232109c6810425053e0708155029d011645488ab008925fe231897e956f1a2424e4ab599de33c41588c030aed06ee07681bb0c3510ae215895282f705ec3ba4aab82ba053a54fc8570c890ea64ae83a9153d1ece4ae82690f65091625b883f04892a8e41f8ab0953f09a437d41fb92ae1a9c25b81fa95131fc45444a998f5232a2549c6a715690e961f683a49443039451045d382ba174c4a9487f99de0ac4678412b96be04ac5b048658c0e2e12209c467119a104a359c8650ade21fa2bfc6b30afd13ee0e284fa952315dc678408f811e222253ac4570af129be22d85a294d321843778978893b12745244a57919a0e2a528c953145228be461858714b528963fc870a943b2d440598c2b02c128661cb8ac282c7058c4b44a138f5e28fa1f3c3f307be23e215bc95b07ce0adc1504a1192ae17ec30d46f592a616b437a475d89961c6a309c69f0eb910ae22d85c2825f30345c7812e84271a8c21540e981a603a20ffc1ff0426184a500c81d14de1bea0e8c24103a127fe2c3893e93fb103c49249f784ba25b24f9cb1d1821085610a895893c70c1c46349e193fa1702165c76b05961dca3ebc953073e233c06d8c288163102c058426392a2211c20b410b8216098c55e422992ba0984114469b851e1f5a106c94f147a1a6c25189f3041908a64ae839704511e6e1f983ef07c2256c3cd88f68cb712cc32d899893b71e4c58f895a9303255c50886a714f105463798898829f25540a7898102a113b625b84ec8fbf0d2c37687de9397239c001878a938b074c466838a937b293426449ad89962e124d4c85d121a23e24d3c31b168d268e1cc832e92ff1df426645ed924a0e2c466889687770fcc1dd88f88bab09041ee82a084f7333c674897716a6261c2f6827a890f1754243423582e608d238dc8fb140223c227ccb5718d233ea096c12d12b108d61e288f0825b1c6c49884f709f21e9c576882512fe253c4a8810701ee03f456480c112a6010c11a812d12a9260e11d823e92ff24c43d3871b0de620f408380f71452050c4aa895312ba040451b897f129e256c18a830f11ca23c24bfc399118d)) (q (ReplayFast.packedGroup 6 0x17f4347457f90b615fa086c64f0219250e6568ba6928332b45d4491b995a25ba361ccab17511666361859892271b0c64c469f8d3e1662459cbe3174522065f18c26886b10d45dc486b886a2eea005c4350015101e2038bb890a7101c5dd4851880e002a427caef10a12116577885290832bbc5db4819963a211238acb1d12810f361e688448d67230c38a4149938e05220d2c1a50d65080e18a82028fbf21244204749860e28622eac5d512b51c6620789a68bff1c643ef431f8bfe0c7a27ac70f09e91c1638289588e6b1d244ae41058e6a2572067c105019d2036568895c864b0c944ae44fb89f6255a3f7c9fd12b91fae55b894e81d305b407447bd93ee2572230c84f12b90c261848460817717fc05d45358a6a25423dbc107110109fe466827e8a2b14544a747a582da28823cac83f153108d618a8234845b08b44ae43cf8e1e20841e786028e2b161c4f686e1123221f22b8c7150f4a15c23b5c70f15d51c162718b348aef215c132457392a61a1c4ff44e197da2dd421a8957178215cc58e8ba109c215da31bc41116ea10d431b8b1d182116465ba8435082216445f68ba1188627cc31b46f78af605742e646bd8f5e1bda341c9490d051a3e6218ba08d071fbc5d045778aee310a32ac957178615bc4a5464f879a250231ec95b09160bca31bcbbb176e2fe22e4c957178615bc57d45c792ae2f043188afa8b43178c08485ad0af602ea2c8c00b177625222bbcbbb179e2a5a2b9cbc112ae002c4a589490c622eb45dc45298b8e254a289c6f30fc913ce51485c912a512be1f983e10d9110be1fe8b6e87d300d428942eb841621a213bc70507d109ce4f28952845323341d5854e84070c1c0e0851080cf019c4a784d912a1078e00982ea83ab16745068954838307f4603419b82f205dc4b58a6d0d79066645e81de830f23244598c0682d716444b588c90ee905264898ab28283255420d80ed029104fe0b8827280cf06640b581c112ba0c3c379840f00ce13c410188c91196255412981870f621e9c3d681d513b61e4c2d0859b1452256c1b4813f02820b9c3d0872f02221dcc52b819b0efa256c217866d0e0601dc2a2419b8fba066c34387eb068a078a0cdc66d099212bc47e8956830f019c4ae840f061e05ac101895504a6232c464819903821bcc13b88490fca1f6c0cd842f030e1e7c051844b069628a4279813f0b89061e3798277109207043ed819b12b60b9c1478187027e0d2c53489a0830f256c14783df02d6080c46488cb0de609dc42487e5085e0704466895d081e08a43ed819b15be2a0c033830f12aa094c0cc84f10a52103c33685f10cd2080433185af0cae2c5431186651326061c1ff86548a5313243a1880d12ca13342938950885f1a3c341844b0aee256c173828f128a194a13bc95112ba070427884eb09de139c0ad84cb140e256c173828f17cd094e46689c5197a09bc1e142038382257418786f3081e019c278820312aa2544273884702b62b7c3ed80010a5209a423d42038f4e276c2d0859b02821cbc3b541998332211c4a841998de6094c3ed819b040607044ae8adf0331094e0e0825282d70704129816b108e2542129c7ad02b625420b5c95d12a60e640e0830f0de6103c03387db0336094c389816b070a0d2c0008a2a84a725744a9820303331bcc3ed819b061e08cc1cc840f03321dac0ef814112aa132c0808735114207f42174199861e09a40cc8277103908ce466874912a9080e277895083830dd44ae830f081e019c278899312aa08cc3d0895b099e0704423895083832574207837500ce264c4aa84f104661e844ad88630c0e0704435890704061e4c37987e504a61edc3de84bb061e25f420244cf9486246a202c56713aa05d40e9860484a70c3c46688c911962c544ea87490896074c2028952846725540e0837512ba019c4c98607021203f4187840f0f4e18f43528819101a250c101897d04a5077e0bd81de8407218c303830f081e162c101811b162a167c21742038b16218c187840f18ba15cc4a982030732237c1194253899227541cc81d3099e254c3a1825317fd07061ba895d00ce264c37984f1126219ac32787a112b62554476892d124e218c303830f081e27541cc81d312a631740e087c912a109de5d8827689832a2c1e1895487d3321c1f444058d060702033c067108e2542033c29b00ce256c27888d5097232ba14ac2610981019e31b84f100ce1c4c59987a702fe101425c881080cf019c41e86f300ce1e9c0068013052a13c43ed84b9195d019e033895084230dcc26586f30696166c10889790dad019e31b84f10e5e13ac509837309960034009829518ca1cbc379818900ce101425c89b90fba235433085e907ca06244aa800d00260a54173872f0de601b41b986d7054e02ac40087fb14a626944ae830f0e921e54466827f037206dc2534a5392a628a462e84c918f20d7a509c957142212dc451c58f0cc118de207895c8a5314a4293876a83c701dc59c83e514622ca20edc1db03c618820eec637018e07721b8ca571146225c1b88358941f1bbc2f6409193e20242506c1d313a927c6056835093d7103c53b838e93d30aec15046998d321af231bc4c9018e18da4f1cb75086a002c2088bbb129225544a78b1d18222edc5fc8c4308ee259c4b78cab192e1a7c4d88c7693c325741d5879092db) (ReplayFast.packedGroup 6 0x85c0fc846f0c820f0c47583730aea03044a8446f938a0d643798898845f257403d86f5045e034c587422f92ba199c5d1822f08c62542117c4670d12106c4a9845b12ba046c0a886f50286166c03d8bdf01a628a41b986bd09aa0bec53e843109920d7c23787450b2a08bc2c987630cbd2e8e4a9845b12ba199c37a807b01a62e7c4a8415192a616042f886690b82174c3a584d1119a05425cfc4d501812e662728b968ccf1c4c3b386f503a6199a3b3cadf09aa254236fc95b0f260b8203dc9530ed22574134803512b62e2c0888119091607645cb83b10ece1d843448b99037a0c44101877f12a2148c29584630d4229243f587dd106e1b7c03d4b998ece1bd44a8852b08ca19825cbc93114552e5613484ce972728ec63246fd8fe61bf250fc74f0ed2287a5abcb9316ad2d9e6508b6696f32de44734b938f1633e25c7c2b51349250e639894296ff33bc15c8cf096f730d45a44aeb98fe2baa50ecc35143a21024a2c465091d058e6778cf10fc20ae415881628f8f30d44a241e983d21f1a548c4670de611943ee859b0afe233460388a515212de62e8896296ef2a0c62b4b7382f205d42e0491d876224725b4cbf507ce07d42cd4b6799163112575c91315d502964ae80a50626275228cc8310a312af66bb8d790f9a1c1c45c8abc96c72fb44774b5b8e6208a253ec95d075629f45a8c9930e112d3e50c86bd099509ee663827a95eb19b435c4ae395c6254a30bc617142d0e0e4ae831b07052b8e2c38a98957725741878aba955f05dc0ba851894f725741878508943f328464585848ecb215c3b245619866361c2b049d79472275c1c4485b90b6287a522c52d12a1009e412802716091a76386869c94571e9c5b145e592a60d245158288828f03f408381468abf255c5e1856f0bc9155e2ab87070abe0eda4a1cc6b15c6250a507c56f15e925165e588ef8ade2eba1fdcbad11010fd61fd83f512d12376121827491370c545c2477d80ee2aba3a0c2ab130a0a944a78079106e1a2428742e185c2256a367c6870275035e4a9839901ad014e00f801d002e082c343868d00a6253a360cb5102c1165e2e38bad095114a64ae83b1103903c64ae826901e1146634485188a37081c06d8399007b040401e44c18ca615141768741129d0d8653d895a86b3074c19742538dde1eb40ee40d392aa2d6c38689510dde034c54d8a0f148a1e7c4ad83df051e0c3c430840f0002256403383590026003c12987b7048e1b3c1b0870d0f3e256c3db8247051e0b9c4d04361929e116c34685790df230ec2f8866911362acc50840cb801e2704065435992b21e7c4ad83df051e1c34187840f0002041c08984c10422019c5ef870d061e2184377840f129e0d6446e835311da23bc4ef89c486b3253c346845b001a019c3cf895b07be0a3c386830f10c2103c00082470d9e15e437c8c3b07aa0d64176865a86b31d0c0e989c506a20d6408d80dd06c21ac413944c193261302069ca0f148a1e7c4ad828f0e1a2544187895510c21bbc207800101a62564033868717be14a461d800d001e09c408c8a971516165c3608107021e044c013851b0e522c12360c77f129e2d9c22d88dd0d821ca435c45298bde1ddc3be89450f3e256c1ef87770efa1c3443086ef15661eb442387b715061cac396835f0b021ac42944945928a255a069ca0f148a25444aa80d295af2b5c4a749458d4e30f20eec8471561034e3bb877d0f3e256c147870d10c21bbc083811312b2077436582e90f5a211c3db8a830cc21ca4395872d06be12e45828b4f12b60a3c3468945129e0b9c0698caf0f412d3e2f88669113507764ac80090f3e256c147870d10c21bbc4ab8b4f0bf61a9c476892703ba2374534872914f61a82507c40f061e254438686ef04662a6c4aa839902022184377810702260cbc50788a103fa13242568c52948b2d6c18781070226254c1cc859b14d229125b3c1070226166a35cc1e10d712d8e412876a96b7043c0898adf0d392d56640884c8d531aa46204b4f92b2019c3394b4387322912369c40f01491a76369869c8237046c4aa4b3b90622eaa585c95307322c2a54bc40f152d04c64a98101073e04c2562c7ad15892ca66448ad112352c7626c89df12a92c5604c8b18962731bc3c44afb838a2f1a577c4af07412bae635894315a327246494ac18d2e12e43ed4ab7947e063254cc953118610aa54bc95d1326167a054c109021e182405442d18d1a254c1cc82d09503082c103850e94430c54284481990322e4c5ba853a8bb711642ed49db97de05843c4488198a22ebc440860d8ade276a2eccce712ee2d4c2ec8ce30c1a2d746bb8d79144222f45ab89cb19f129ee17389a0948725445788a4294a7166c47d4a4389ba2052520cb9115520f32510c481184928662cd871a941b0b9c5064a1397b2253a506c2ed1581281e5f789ff8f122aa442240d392b626841f7823b0276034c51d49fd87de2c4a4fbc8c3150127ce50486fa88a7254c4618452828f2c3c346814693cb1a9c4ac4817969e247a408c8530bf91b2e1ff81710d9515ce423881688a7114c2b947a98f5220424edcbc10f11269e4ab8bc30ade2f2c636497d869607bc4aa822908c10fe61fc834a879b0f345c98b7518dd25be3da895a8e9b210461a874d16bd1ed637089190f6a2902341c9470d051a3e42888531292))))) (q (q (q (ReplayFast.packedGroup 6 0x21045548c34845f2bc41e6895109ba2f5410dc64f102205445528b5f1082269a10cc8110d1e310c593421794ee247a0ffc365070d07e64a8824f08f907de565853483d724744ae41e98e9e1da45b341cf8bde24c424840c5818a0d720a8cc35134d01ee03d85ee820709a4207879c811b2f2c477408992b61cec17182430a62143a03dc07b0d4e254203dc1cf011201ec53b895d0206050c5cc8d0510e2336c04684cb09aa2542046c41b0236119c4ab8503028624bc4ad876516d2361c6aa8d6717da2bc43278b7516fa29044088c4311a61a3c5e18aa5198e36bc5b5844714321ebc2d6808d02a22d840ac876918de1e2c6458c3512ce2f2c3628b6312e231cc5a98c6b19ce176467e8ccf16ba30fc5a08c931ade31fc4c78c7705fe090c1718d7f00fe26ca0e7c089020601ec53b81430cae254c46d859b0eba13544a841418996168450c410380f629dc344886912a1023625384d101da08a2044c07b081e257203dc07b011a040c4ae89a30282023432c841b08ce01ec081895d125e331c5cc8d051b5e2fb40a18657154a21c466d8b7515e2193c5be8a4110d6359c3b28d551b0e2e2c64581cf062a23c450c82230f5e16b40f7897d02a22d842c8822918ee134c63789670112056461a86c50f162fe44b88c4316a6287c6738cfd16ba2d0452c880f08c625420e7c449073208cc516827102a20dcc35e823f12ad05463ae854f03de166a0a0c95d00f605041d5831b0e6905064ae830f02a22574046807b0cae0e64119814102d3050c06986bd0e62153a0a8c95d011a01ec4ab830f00730514081814300722aec39a80d313260dcc5ad408d80f61a24046895b094620c44ae8101073205a403d808d12b620c43da895d02a105a65c6890f0f260c5432485e705b22a3432e8317124e096422d88b50b66086c2254151861e0dfc5a1414584d214a20a0c2690845023604684d912a102365cc807b08361a24233895d02020e640a88315061e0c441898307171a1bcc0468333066e1d9433d8317124e1ec40a087b10de61a2423388cd1472104c2bf899306ce166c36b839b027a15e20a0c511114205041cd83810efe1fac5618578811b01ec4ae810102a20c1c5c586f306260c4418a8aa515e22dd43278b7d148202345b08c6f186a2e646828cdb1aaa2544291852d0a56118c26387dd028a106c08084670d4e255c4698463060e2e2c6458d87062a0c3c5c68cc71ace36bc4388b7515e2193c5be8a4110d6002c46684d308c2056463b878b039e203c20f8bec828b080c0a288a10e2609f43bf87eb06bd05464ae807b02020e645468b8b065e1cd44668951028b1bcc34486ab0d4614b4295846308ca135454d87dd0cc2153c3bc877b03d6162c28081e914350256123824306a50236046846312a1023604688bf118a1bcc0a2895d08b6025418a820318ba1d6c2378950812b257403d81010732116c546895108ca135404a846e828b18044a8409589963172046c07b12ba0e64080845b08361a24233865f011a2e2c19786f3012a05a40a883150de6119c20d8101011a05143ad87570a2222840768565094e1bdc2cd41518b2a05444a8416992ba119c03d8095073204043798b8b0d12106c22d808d0cbe2a342ca895102a31aac351852d0c020d040b5409580f60e6408086f308ce1a2420d845b011a098423089f905c628e41b2851101da129c0ae85cd0af602543d88a450ac902362c085cd02ba085c0fc874b09a22334379889880f7254c22d807b12b6023432b85190a462542046c07b12b620c4251895308b61a2448787930b721b4404682e102f22abc139857b161d02364a9858103fe172a03dc9530d1208bc0a884e309be197432b807b02f209cc2bd859b0eb901ee4ae822f08e605445f684d90cae197426f84e309e22e6403d8c8b16ea2bc44a9845b10e2336c3278b7d14821a24233843108d611c42d886b70b26254c6c388bf03a635546828daf08361d74265818d0f62166c1f38cc7052e15ec62e85a118ee172c473895710221a3c10c85df03ee310c4b3842702d22f343628323101e31ac4b88ce716a633f45ae8b4114b2359c1d58307197a02341bd80508b2708bc0a8865d09be138c37a859b0eb9160e61f894088e7254c3448ae3121a19640a185ad0b3623da0a8c22f173234144ae807b19162dd4578895310e2336c005864f16fa2904435894908361a2423385930cb2050c08d85ad17da166c49788f711e2331c486831513f231dc2f9815108e6118c4a8447391ce259c3628d5512e22d4c2d6859b1b0e36bc5a7875d12ae204417d87cb18861c1c6b3861282a3166c478831512a6116c0a881d30b0611cc1388b4f0eba255c1b9823e8b27164c23189508b271bcc4a98593117e23142e989510c031aac351852d0a561f7430086fd06bd174e4a981d30de61a244ae845b0836119c2c085cb0ba6085c0fc84a7012e0d9c4ea871308de254232fc689124e24243714595905a1de43a1459392a6116c37a876712a211be296846e812b1d9c04a895108df14ac4dc8b9e845f019c11781d312ba254c18789d500f6034c2378a2906e61af44c982e912ad11be344895308b62574333822f00f611bc47689510aeb14b4295860e88df254c06981d3061e2754137846f118a22fc32089c50de6254435586a30a5a14ac3788a6288df254c18785810b96) (q (ReplayFast.packedGroup 6 0x1a9c00281730c72221438784b7163601cc53c8a630c4230f4538892911921fcc53641ff8eaa1d6c55f41f790ae17dc1fc41ef98ee303c426894083d7256c1de8077054506ee609862d0d4e178c4428621157e12c42a4417592ba09740f54159804202fa094c1ff13a9024e5a284b709da0914049862d06ed04960bc817513f500164ae800508c62542002c12502b20014092812902020c3c1cc8233151a254411586f308ca279c41d8945142a227c63d84ad0ae505664a986f30f261cbc42b8a830d6504a601a810312a504964a88005024a118c232872f0de626ac4668a170bde019c42b800911422ddc4f6859b11da12b40f789b510d226ec3458a90824f0fdc1ea412592a2253c187895b05ce0a3c2f7806700ee0d0c4638641141223b42ba4123896a1ea2049cb4503ed01ce42584ef12ae2c6c35384b70ed62604411881f1192187a002c093000a01cc4a986871186161c5b987930942215c359407392ba0c6c1d58734800b024c4ae828f0246119c002807312ad048e4a986871186161c01a8b731662049434389190e5e034c3c98a61024e048c24d83f914520c7a092c6cb12ad048e48c879310ba298424d81268127257418d83ab129e256c14782e70e6a15b41ef895307fe1a1c2c3807712ae2cc40ac83430546034c3f7823b02360f0c1b983d3069501ce4ae831b0756253c1f6881d02020bfc13780730b4900164ae831b0756253c23383ed103a040417f826f0246001404941238b4a01ce4a782e7024604a4092807282b325742f787b3023625444f285331982038e2788c6481271c644ae40738fa210b2002c95d07560fb41ce8393020217bc4a884670d4e12dc0dd846303f6024c0718a4f090a0d7c1fa815902520494002807306b90bfe13880fe8293052426c89508293052403d803905fe20c4557895d06ca17bc01c895d063601ec504859f04e203a4193436592ae178c5048a79149a167c492871303a61ab2193c4bf06110bfe17f85ee8647254c5af80b3162505260a484d912a105260a4807b12ae178c5268a7900722574504859f00a2279c4a8414992b617bc0338039051e01ec4ae83ab0636282437d83df02910c06404874685ff25745048382807300e426c895084af25741f48b8a807317bc01c807b0d120bfc01c895113ce20c425188b50a3e095a17fc91f04b109ee2f7821683f3215c2cd867a83ef12541a541e98236040457141c1904a259201cc07b0d1200e42f7821709b2254201cc03909aa25420bbcb7d148105a60e085ec807301ec344803902d217bc48688570d9223e43d68927125a05dc379895108fa13643bb84250c8a1fe43ec88c903ed066e433886f06a505de08b811f15ee162c3988b0f0a6505a601c885700f625742f7836502ee05a4454847c82ef22ac0b4c95d061e034c603823314a100e601c85ee81131cf4044412182422b5a01cc03909b225420aacd77060226cc193807e829b19ac1118a28807300e403d895b12ba0d943448a0902aa255c53c8a4d02d214cc48f8143124e24b4265819b03f22574344807b12b60d9401c8a0902aa255c53c8a4d02d214cc48f8927125a066c1898bc10c622dd4005894b0286132c5f68399154a36bc37988711916361c6aa82ff1a0a336c6638d67119a232451c846104e2264c63b848b0be6259c36281770eb623344ab807b08ce116c1b385bf029a1654076821882ef2d842088b1710a6171c6218a1f19ce25dc5a983230006118c0bb8af304f631bc1b881e883f314442c78adf03f10dc661a8c70843329b4311419b8286132c1cc84c90de61cd45468317045220e42c787310b3625e444388f50dca265c481835f030e066a0b4c07b02aa255c34489530a6628a4129895082ab01ec4ae83650d1205a41b88381062a14cc209868900f60bfc4ae8d8712b60d9464580391b5e05a41b883810a662dd40058bed06260c541cc8aa514121bcc4388d551a0a336c6638d6708ce23341d98a3908c205640aa8271132631dc3c5848b06ce2d842088b1710a605dc10c8631083e14ec61a44138a221cc438681f882ef35dc180880f064e1b5c0bb8a7487030e6403d8a0906ca1a241198a8d0a66050c26581f886e325740b48399154a01ec50480391b5e256c1b286f310e2322c6c38d5505fe341466d8cc71ace1a242338117023e29fc3838bed0a66050c2658b75001608741898203119a0ecc51c846102b209c463b87e109160d9c5b08411162e214c10c841f0b1a18ac31384b7190630d21b3c75b0e9e1d8c4ad845b0b7e28a434880950f5a20dc44387e500fe2e3c3a0421d8e6a08cc26581c1045105a603d895d1412256c379868912a605a42998143145216b426587b70f5a25e4372888708fa254c22d85810d6217040e98733043a0c4c10187631472198413889930916084438e8950843b074c3798371138a07020b4c95300f61a243868a290b6900e60338bdf12ba0c3c03d83650d1228240b4807b12ba0d9434480d30b6a0c3c514803912a505a64ab8a79149a14cc10e823302d108764ab830f12b60f7c147895306ce116c514838109921bcc4ad8689119623243b189c5012a0d4c3a186510b2a1d0410e883502ee05e45368b030fc90e06531895086cf2b7c3e986f486cb07645048b8a8647359c473870718450c5e46683b10ee90bfe2728b9685c32f0c3e3895684fb) (ReplayFast.packedGroup 6 0xc541898b8d1476256c2638a5e8a5325444ab85e30a962b2428fc847096e198228cc8e70e0e29ac24a450387ea1132276c98d0862190c6b344d396b21c846ad8aac89a3356c21644b18dfe21a2158cc8b10e2259a0afccef19e21e2c15c82b102bd12863768ab089371a1c3c384e704290fb663b83ec8843108c6718b53084212564c38b5d07f22fc4248c441090b35fc237404d93a60132240ca6b08ff2d4c5ae898717e211e61fc84739afe11c6226846f8e420fd2235ccf908f1119e49c8d7c88a712044c54447890235c2218cb41131510b65a08d70884b33a467f442399ce25d2210cce719fd107e428894a8833251c4a5441390a22522005c00b1291100e4a3894887f336bc4c843f59b5e11fa1f4cabd129d0536331814c87ab205c4ac433394520cca1dec8cd13ad0e9e401895c8027004c58a439d952e2572071c0e312b1044e089895886030c044ac4093812625721b3c10113450d0e1e68a1c828b05144ae4339861e226a196c77d12b50c7e2ed8952861b2cec4ad42fd81ee114a054c0a912b1051e0a3894e85cb0bf4427417d873a0b92067c17d019d03a618680e88177042405d431d9286050a17ec8191081084e56e8213190108ae35384d9074d08461cc899311bd07de6778cf111ce1ffc0174005800a2572086c10d1721073e362897283071bb405b414987462372092c8e70b9e2de2031cc77063d00160028419081e17bc486885711f100160028063061e17bc5b241138d02100a031c95b05ce0014187832d062206ec0e787b100c609c40524005800a051400289510de604044d1823306ce032a071c92d0d56247a065c8470acd00164a889530d0e161c5988005123220ec01a8847142a08ac37989f707f229442f581251106159a002c9530d0e161c59888c312a2256c173890d10ae01dc071895b12a6001403b81cf10ae243417386870b0e2cc44618951051e0f7c0a482a3048e08ec1a6887d01961b4c5c987131326034c12683730422220c51484fe81c707e40dd810902261bd42d684ff0f6224fc092834313aa1c4c134824d1106224c43e872d016f211c3b9406383ee233a002c00500c6103c3b2406392ae0fa4002895712b6018c13489510d4e02dc4ab895b00c62544071867d19821eca05bc3670eca0f5419c406392b600144ab85e30eca05243978951077a098c44281fb09e2223459c400592ae104c4ab89510d4e0fd420c82e7000a09a40718367067206ec0c187b105fa0b6a002c2e712ae178c4a881fb0a961a9c25b888507ea10643798847098e00144ab8951096e1bcc42384c70bc607ec353888507ea10641d5805114be13c418e89f2800b0d9c2d4826309e219ac275829700c607e405b80048827256c1f4c7fd12a10ce6173828f16660b6c27882fc858329e44de40e38d4e09a41d585e305821a9c2f1831b01c60ea2160c90d0306282437d831d062a2c7c47a418389e2139c2758b1f030502de4a8895704c6139c2788847096e0b0435385e3149e1084283877314ce154437680c1016e0dd403687a08307217433d400592a6230c2c3868703062dcc002845b14b9060e353850703060fa4335833887eb204c4ab86f307e905260a4800487eb2a8c4a8421992ae178c10c43ed98fe2bb466743e992a6116451a43d5907e0ef21e9c4b50fb501f603e8696877b25442778416876729dc2078764874f118c29f8338871720e43b9438392be15642ab438187220e9c1c5437783a60e6452d437180da194a1b6c9d3122d0d9e01c812486cb002c32a433798ee322c43885848667193412c431f98fe2bb213ec4670a05024e1cb8104811b1c545be8093102a09f40464301925a1aa217fc40f171505860598b8102c104864a784d9023e048215ec6c315a2250214ac53b05c1050e6458c73028507f63b888a1112e07f41b642459416238a109caf1190907fe6408c93164107ae2f78212824b253c2f781eb03fe1ec44ae811b0202254c3438793024a254443488e9052a0af44f38244857b149c2958a08852b256c03b8544848b119437986610fba317438141ff800a06ea0f5c1ff12a61a1c0f587ad0f5e28a40928857129e25443c9895b00ee1ec42f7846513ce1bcc2cd8c5d12b60b9c32987030fba149c295853283ff253c00281eb12a201cc3b28b8b08ce257417f87930f5e1ec4231846513ce166c1ba86f312b60b9c4ae8449073228ec1a4806300da194c0fb8a57043a31ec38184ad0fb907de19b83330dad07ae00281bb90ae19ea0a1c87118d504f642e896c80e725741d583070e690016002817100e625444ab86a712ba00140b9894f08c6119409e888513da050c088811b0202046450483d312a613c4273852702b6161c14a8a150c42189437781ff037618a431684c90dba230c55c88c9119607ac212414392a204f44428957000a118c4a781430ffa255a0a1c95b05ce0a3c0a140e387d22824071895a83d70af443e4143878a215c5ce8a57068e07aa09ec95712a200144f3846500e61a9c4ae8173129e12dc09e81011412254c27884e7110a18940fb80511666256a09ec95d000a28c42cf409399662062039c95108c600140b9895112ba255c6608073076212dc353854b107e13bc61e86eb012625744ab8cc10f79024e36e87090e262ac40498231028604f4180843c82c32dc40b0407392a2279c232846312ae))) (q (q (ReplayFast.packedGroup 6 0x1b044ff415790e21b0a0aac2ad056625a2020ccc712b62d642a68cef19e2018449582b513b60caa002c0050082254445b41538c321f6a020c0050082257419c85ee817f272c26940418082254c05f895d02020e641d888c6817f010400286f312a224c43d3812d017e256c4a9870f12ba24c43d386030de620f40808399118e0c5c39487b7025a103c14789d508f2218c0ef40bf8f2a1d72020c95d02a6254434385ef000a24c43d380bf0081054e00289510bde04b40aa81eb0b5a054c05f8b8482ab00144a884ef0f4e24c43b5881f07961c3c379883f001217bc0b58341017e20ba0a9c0d308f104d60308160821b336c21040ff92e62e6c236849481af0fe424840d188de1102058c973173611fa057c6f303b9029655483048007058c001815e80db0f34554810c800b25744a88005107601b44a98073073217bc3c9890f13d60f2412b89d50e6a1c4c46686f31812032c1ed821d14c501b64ae8005006a1a1c4a8883b0bde1e4c487800907922b24265879f0146123c514857b18ba1bcc3c983db108e23543e48a4b0fda054c0c78272800b25744ad82e70bde0014134806d000a25744ad85ef12a21a1c057828d05220f0c5c580bf014902be4a880bf015d01b64a98a2114f604041cc832504d61424058840d14ee0c4c18888cf16d60f9c0d9806d0dae0be43298241066a0f5c0ab89a4817f218c4308ac908f102be002895b12a217bc34380a512ba09a41738b8b13860b6c08c8111013228ec13c8716814b257453b840f044601043d782148083257447884b105fd00164ae89510de602fc4a98005062a218443182330196119423c400592a200144ad80bf12a6211c37985ef01a201044ae839902020a441248a7713aa1c24467827f01fd010666d800512a202fc068895b12ba254c208887100e6359c5b08b170732040442386f3191617bc1738cc71b0e34146aa8bed04421ebc3d681990b360dd40e8830f0622029451d8a77077623e42c889670d8a01044ae80bf12a604041448134808333c43ee8971095a12dc5a98811188605544ae89530732256c1738311014a29dc187810101ae17bc121804107e209d457e807f004602ba0aac33714d62d745f8898d07f211041fa87211afe288c00b815483a300144a880bf01a2256c4ae895308222dd4438810101ae01cc6b38399154a2d843798c8b0bde331c6c38d051aaa08cc1c2821d0196228444b8a77081e0eec4e5846300720744398858f13c60bac31b853b12e218cc62182e116a60dec0a18518844300144a880bf01a2256c4ae89530732211c37982e70f921f6c11089530de60da43888c09026a08ca110c153061e0c4438d8a770149066600488470de617bc27584650e22302405b82cb077a28e43bc8a7711f226d42804153896601cc379895d0466087406588a108c60882068cbed12ba09c43898953073201cc42386f312b635540a982930522122c46780d104660d540cc88a082a725744a988470e2625fc138826f138e09840398d670de6361c0ef87af02a6336c6638c8b12b621c463b8b7516c22c5c2088853001617cc4b386c5108e1bcc1738d0506260c3c51d8be7026a33c43ee87df12e212b44088b530e0e0b0a0a9c2331812093c10e848506be1c0c0a942c398860f5209ac95b05ce233c036865312a60e6408082c3056a0aec198813483bf2574138871312a601cc42386f312b6221c3e487db09660b0c1198c09043a077a161c953073204044ad82e7119e01b436b86530baa0cd415d8134817f254405f886110c62b2423c40bf8586254442386f312ba256c2f780bf0526131c1468291049212cc1e18a770e122b2446683ab0452032c59788a0817f0b0c4a8895d017e256c17382c50f5e1eb410a8a7714be026404e88fc858b257405f895105860b144ad82e70e3629dc52f8099013a23f2162c95b05ce0f7c14780d3159211e41ba86d3047601dc15142c392a225741378ac9058628ec1ba82c510c211e2162c95d12a20b0c16283708587257405f8951058609c413789c712b60b9c16b8291047d013615c804c85872b24161886110c611e2161c2c306e112164ad82e70ca601e4036899306ea166c443898514d20d2c259899886e3256c389884712fe2b2434386f30bde0b9c1b887af0f5a166c51484ff0b1601dc32987030fba12b4283852b0a4e14ca1b8c713108e25fc1b88a6906c10dc642386f30fb612cc3e48ac912b60b9c23c8a2906ea13fc2c589930e060dc223cc84715421982239c98d08f111c66ad8453085a2ab41fc847087ab0cdc4c38a6b07f22d745f8847284272fc424240bf9b0e257468280051aaa255c5e085e30a3e271c53b840f17da24bc6638951110a1a9c25b854b03f6186c18c878116ea138431087150936254c5b08411154a01cc080853b10a630d46b380d70b8e2d2405f89cb1886084c2988a21158a23e40ad860b07a914c664586f312ce1b140a1897315da2d4c6678b9b16ba2fc44c683f908820fd43908d7f1af21c1c44184630195126e339878f0936139c430814c87e30c5418988cf11f201b41f8452d89be1af2294cccf0841147e4ab85e312ba2544353851f04ae09a45c5895b0232044450484f11631147e4ab8951096e178c4ae86f3108e14a44a981010732112429689570bc62544379854b0d4e1c4c16080b708ca147a296cabb13aa) (ReplayFast.packedGroup 6 0x28c35080310bd2132c1a585430a8228a462e84c90df21ba436d8569030a1c2c45f83ea817f25444ac894f1732341466d8cc718ee2b6c38a8bad07ae101c4aa84dd15e201b42548961176a361c0ee8253154a2fb4621869f0d8a02fc6638c7715b61c545d683d7080e25544a7895109ba2bc403684a912c2256426c830504a62fb4621869f0d8a2a940ee8d870ade2e646828cdb176a2dd41a0888118fe2bac48980c511160b2406840bf96c22f544408c7f15d6244c03080d1181e2dd413b40619aaa336c2118b5318ee31fc6b38a770822018c6678379017e338c6bb8d7900c2109463a88bd04250c164ab821d08ca098a129c1dd1b0e253c4ac8b991a0a336c6638c7715b61c545d683d7080e25544a884dd15e201b4254896112a62d7c5648bd505ca08742b78c6d0d3e2fb436283bd18fe2bac48980c5111603445e18a07181d031666d842318ee31fc4a7868d08b6361c5cc8d05108e002426c8af11ace355453b8927060a249c53b8bed129e1a3422d8d8709b2137463b8adb076209a40628cc31786273c4ff82ad17de094a182c063199e0de405f8d771af20ab41bd88bd11761a8c2de4253950a0dd2125c6a7095508764ab8a1104a6163c23c41dd8de62544423895912b625544a7840f061e077406d8101073220345a182330e6a2aec54680d3048230243ba827f146211e42f487770212152c10e854f05fe11f407689a5164907766638c7715b61c545d683d7080e25544a7895109ba2bc403684a912c225645cc8bed18861a7c362895b051e103c6c38d05108e336c26c83ef1ace254c1de845b0d1a2b245758b7503ba35544a78959173234146638c7715b61c545d683d7080e25544a884dd15e201b4254896117da310c34f86c519b60ef4575842316a631fc5af8bd512a61a342078d870de6211c00484d91ace23b4057860f1506255c5e184b30ade27fc5f78a85199e338c2128b5d17e226341258d55129e25645cc8d05198e31dc56d8715175a0f5c203895512a21374578806d095225845f68c430d3e1b1466d83bd15d6108c5a98d6718fe23b405789570ade2d7c5ea8bc313fe2fbc5428ccf19c610945ae8bf1131a05c4423860f0972254c5ba868d08b60c3c2078d8712b60ec41348a01037a027c223866d09f60d52125c0d3008228a46ad89cf155a35ac1f48c4c83bb236c0ee866108f2166c5c58a69051614842bc40279592136449888db004d07766aa8bad16be0ef40318ccf19c610945ae8bf104960cac13b801b00422e0440781dc85bf118c3cb42c98abe303a145c11b10ed0a164a7877709921be40edc1db14910a0e16f82a6850312ec5e2418d8bd206320cac94f12a61a3422d850f03fa1ae4514858d0402065430e425b929e20c41c1825b093e130a12dc94f0706096c1b8830484b7117422d845718ce24420fec94f12a6116c57a40fb91d607f2074c0fb01d101f64ab807d06b9042e0b3828a818b222c53b848e80930c741ea403f92b6096c171803f07460fbc06d8243069e257456783b107ce05f4024803b02160524164828505060a0403f82ab018a03bc4e943bd975a2d7c40c8bb512a60b94222848081a335542118b531ace0ef46678a6b19c60342247c95d1716046c4ac84858d4e21da238cc8d148e082c2384481975e2be45d68881175e235c0b0447180f22a52237ca6f129d119e4ae89df1715111e00f801d002e0fbc17f805f01ba2d2a05fccdb1ace338c21280be8853333c5358ce3189d01a649e80691af5108612384c0827b2eb4628813c83bb1e2c0ee40c98192256a208ca77064a09a44ae40c981920904155425d92ba097433843f18f2623ea1f3c95b04860b8c2498289119d0f5e2038412850f253c418849f0a7a130a034ca230e0e01a41058c8c833f0fbc105868d033d00fe143803e825f2a0409740d196ba2d645f88d5b131a2ab406843d598fe29ac6498b5d187e30dc15943cd92660f2e5cd8c7505650ef66b38d5519de33c403087f11002288c663852880ab141402a43b785c60a2205fcd5516ba2fc45a9847f017e047c511427390b209ca1aac9cb06a90de615e8375884611fc1278a8914d50dc6342813284973554211892b16a615344c68d5b04962ab46b58937127a33bc67880611af6200451142d795b60b5c4a7403f807e052216bc95115e20b5a159c97316b22d4c1594305860a1c1a1aacd5516b2356c5568d6b127a35ec23389b3126e006c234892a86832b6c521894e866331ac240413d98da183445940ff921604f2058c0b114ee03fa18bc1ff199d0c163e68383076e112c415878310722152159cd5b05650bfe0e386cc85d7215c5bb42db8dc2230c0c242d789ba11a2162cd5d088e0c0c06b42c39aba111a15ac33700c6333c12742b3888e035e22980d6855b253c1db8383105a24820cfc19f0fad0a4e14783088513256c148865a84f3331c1278ccf10e230fa13ac97316b22d4c238424b931a092a127ccdb0846338c212847e818712dc423858f0cc21c44061422190d617f2109cbf1017d077e4b98c3f16a6077a0f5cb7b00c5077e4c38ccf07f22e6c0ef40bf931a11cc1fc8d771af211341bc80bf07e9077e2208b5d042503461fc80d083bb2fc46bf872112e62d645a98d5b08a635ac33f41d197e231fc5ae8c93185a2e6a0ccc42906bd0296052881882c72fbc607415f8f12)) (q (ReplayFast.packedGroup 6 0xfc438087c30c9604ba018c94f12a22554001805712b21364039895d020209845ef8d870746036c02584dd15b61c545d6840712b6331c1f383ef04860b8c01d834f15e2052403680b9176a12a41688bed0f0e1a0c62189571786336c2b7803f1796077464582b1175e34145ba831d0d8a0d04068803103fd01a642387ad0941015e4a7895308b6012c4a8800312aa25741cb8959111613643468ac912ae236c02b810502320a2c58e85e90dda000411f804d026614842b9405792a62b242cd8847129e1a3426c845b08f21bcc289810f0e1a1edc39b87390b4632342b585f10cd21992026c95b04860eda025c00312aa29dc4a789510096118446680730c92257413080f502022b3c1d180db108e1bcc1018511180e159c232846312b224c44938a050aca1e4c3d887ad0f5e166c4ad87310a960fbc1218297033e0d3c44781870c01012e0258951000625544ac89531592253c3468a0509b20c5422d8a77009a23443c9879f18320dbc227847906663172026c95d0de6211c4a78261072e20144a9845b12b60fbc12182e305120f0c3de8a390252080c288856708c615943d8859b01121672025c95514ee27e400140498c121ebc4784031975a255c5e1856f017d000e4aa800300e601a2015c30701d2103c184829b0421000e4ac8951000600c44a94003800625540398068804f31f44ab4003998e2eb456d8b5f10322ed438a8407095225744a8894f009a256426c89530d1a29dc3c389a718ee2fb45ba853b17862f2c2408aeb18fe0f5c4b0869f0d8a2554034895701d615bc0138d05138e103c1d583071b0e2b244ad83ef09ba190c6aa800303a623141b588bf0ea22e0c59581190516277c4e7809f0d5605cc2f48af112c60004422823f17de01f4542801b199e0b5c1e64003929e35544aa8c7700d225444ac895312ba361c0268bad15b62d7c40c8bb50e2a101c25484d90d1a29dc3c389a717da2dd429d8bc31796120466383d712c21a7c362802b09b21a3453b878712ae0ba40138d0511b6102c20689c7081e0eac1838ac9198e256c32188710e1a2b7c2f4837301522c7431d8b2b122e0e440018cdb00920314645402b92ae03ac2b780271a0a102c206840f07560c1c22d895b07de1374321887119b6044408d837d13be19b42e1809f170605cc09e80dd088e01241a88b0d19160254015804b059a011c02b4111998e31dc5758c7f0e2a0f5c2038b5f103212a44b0869f0d8a361c4ae895b0c8604141c8811114d62d741598af119c621140b18cce822333bc678887f00060ae41b640c586160b52026c06912aa25741d583071b0e31dc56d8715175a0f5c2038b5f103212a44b08bb5129e25644a9868d12b60fbc663895109b2137432188711aaa2fb40138c4316ea341434f853b0d8a04443c38957178615bc07582e905262f2c2408aeb009a074c4628359117e32f43a88b8302360a2c4ef82691326273c04f86ab02e6322c0318af112c601f4667801b018901364a7895912a62544564806912aa25741d58bad16be20645da8bed0e2a101c2548c43004e34145ba853b198e31dc1eb89610d3e1b1408884d911b60134389870d19861fa2026c68d0f0e2f0c5e5848112ae166c423830708b6013408c811b13be07f42e185e9106e037400089ef14d20a22026ccdb198e31dc4ad829312ba0ba407583ab060e361c1f7864310e23554384832f07020ea4137827113260e54645848b0d7e01bc024851303462bec43f804d0f1504464ac8927125a331c63b8715175a0f5c2038b5f103212a44b0895500d225445f68c430d3e1b144a7895316ea14ec0138d0512ba0c1c6c38bb512b60fbc26c8643022209a41378271066e057c0e98359117e1d445c1811b05160f0c4e7841b0d4e258c4ab8bc30ade03ac14986bf179601f4240801b00c60b5c125415f95b61c545d6840716be2064254895500d225444ac8bed188631dc4ae894f022209a4663833704e209bc3898847124e24b41eb89610d3e1b144a980271a0a361c346845b12b60fbc26e86430b2a336c10e82e905261afc11f848b00de2bc40d18afb077a018c6678ce3084a1bcc5ae815f19e2272c3ff866d040205ac32c85f4843b2b2410e424b999e24cc5cd8c7502bd04466638c7715b61c545d683d7080e2d7c40c84a912c22554034895112b22fb4621869f0d8a253c4a98b75004e34144ae83ab060e361c5da868d08b6256c1f784dd0c8606f437d8cc302320444145866d0b86122c35380dd12ae2f0c2b786cb17962ebc63f8aeb19b6092c4ae830712b60fbc4df8363053d092e1e186bf00de111c5788afb108a272c5868bef14d6006c5428b5d05ae333c109c93302bd077626d8a2a83471084152415f9aaa09d209ec9cb11ce068c12384c4818b24d41e540bf82be2fba034c06912b902c626c824a80d302fc63b8adb0e2a2eb41eb840712aa253c4a884dd15e201b42548961176a359c6aa8959116e3414018895316c22a945ea82e5027a1a7c66d87fd0fe203145e1856f108a316c5f68bef18fe2a1462389131652055c668897114d6338c5a98b5d16b2361c6aa8d5b1ad62fc4556898d129e03143f880db09b225540808399050e22dc6828009106202c41f0840f02e201a2058c6350162249c12d40c592ae17ec0fd88470de61e4c1158280806300243cf894f1062116c3468ac911a2) (ReplayFast.packedGroup 6 0x2a1a012c94f12b21a344a884d9004a17dc35385b50b5e166c057402595b61c544aa8b75014a214c2098c7717da17cc4a7895109ba0d04578874d17f2310c34f895909b205f4552802b0186215c6b38cdb0d1a34141708c7f12262ca4012895502fa253c4a8810112b22554346869d159217a423c885b0b5a15f4076809f155610ea012c06305b61a74564800902ae331c6c385e908f2333c09780250b5a15f462e8ce316b2249c21d8cef19e21fdc0fb416582ca1eb40dd41818d3a17dc58785fb08b61a3409386f310ae230c0c087af05f615dc1e984c90eb21d7a0c0c69d10ae230c346845b127e15f4587816315be1da43a9819b180d05f64a789590d1a116c4a888c30d3a2b2404a415d8bf6094438289a8825f331c0318ccf018e01f45ae8483025d030e4a7895112b205f4061895109b21a74564868d02d2255c0ae847881872b2434e847902ba030a0bec94f12b2254434e8ac911861a3422d809482bb2554080868d0b5a15f404f843b02ba245a04ac5e9012905a64a8884704c61a9c25b87610b6a1f6c3d78a2882cb1bd417e81f882930ba45a841458a5a0522097c30301ad040e5ae80fb8906035e3c2847314ee035a05cc9570f5a10e42cd406f98d6077a015c0b9129e01bc4ac8689005610544aa810312ba043c379812f007223ac03386b101f61bcc4ae8399020208cc0b440fb92a6116c2c085cb0b82046c3e989c501f504f64a78689147a0962097c94f00de00ac20a80b912b2043c4ae807312a604bc1ff869b12b628f4033412f92ae178c1e88a79096a197403d80d302d5043e4ae8b8b028a09a41d8811b12a632f42c08a5a82070c3c4ae40e98bc618ac2c68a928173255405c806f005625644ae8415061e253c34480e9025e1a6c08183ff0de6034c01c810f027a0c3c20a8399020208cc546824d12a104f60828950821f253c037802b082a257418789590d1203a4097869b02060ffc01c80b90de6034c475810f061e10541cc810104662a341268950821f254c22d81e10a1e132424b81630bd6075438980b712a104164a9894f0d12135409180b702c61c8c37a410380de253c4ac80e912ae040c4ae80b901a62564037802b01d2253c4ab86bd12aa01cc4a98a290d122814299807b02bd040e4aa803904c503a6033895881732564015806f12ba03a46aa830f129e1a2420a80b900ce04bc14783df0d36043c55983fd000d02e64ae802b12ae04144aa40079ace336c1348415129e1a24033812f051e24c421f8d051b0e249c496830f18ee2b6c38a895516ea2e5408183b113aa00e40528cc712a62d7c50081bd17da2994429845b0a761714003816508260ab45c385f3186a2fe4621869f0d8a02e44168bdb03ee21244a88af112e2105c26e855516a62f0c4148c7f15d6261c607842881731054134830f12aa0ec4500894f0206254c22d8689037a1714502806717162824476892d03c2143c28a8497031604141af80b90a0a109c3758433097a1ad2097c94f12b604bc2518831030104164a784150206254c247895081d300ac20a895d061e253c037895901d20f7c147810515661a244aa81e900722e2c4a886f309aa032c1198148820b25544a7806f005625644ae8957020a034c0be8073027a29420bec03900ce098a0aac1210d7504161348415129e1a240f483b10e1100ae03789590bde253c09e802b020a2574069815500ce25620b5ca2902c6218c62e4163945223641a5415f8d7a1684514834b15be2cf20aac9530e4d052634e8a50827b13544a8402b929e01bc4ac895500560414379803912ba0c3c11980cb12a100ae09e89550056257209ec06f12b225544a78957027a019c01c8262827b01cc4aa413395b6253c6678cd1198e0cac16d8bef16c22112097c95b10621b7a093c953023e045c57b88c30be1048e4a7877709921be424e40e992b6128c0744111929e1364509410592a22574037894f081e255408289590bde119a087c3d9024d041626c895881eb28bc4a9406f80de103c4ae40eb926613e2063cc59084901f666d842280df01bc03e807312a901be4a7806f0062257403e89591062254426c88570f261bcc423830f08e208cc5bb406f92ba0c3c03740c3908e255c25b86f30fba1a9c2fd8a111016009c60a80c280df257403e895b02fa0a3c1f2895112b200c45a380c707fa01bc03e814512a901be4aa81010f4a03ac4668a8b14ae264c1c9806f132a06ac0e381c3035e10bc3ea8155050503ae42386f30012215c4a784d9153e301c06588ab08c61be41af84ad0fba07943fa86af1491031e4a7895912a2136403e89570d4e17ec5088027146625540a280c300120a1434980c681d3256c3c9830c81a3253c29e81da817f0ec44aa40b98df214142fc40a992ae253c412870f032901f64ae803112a6230c4a7845b12a20cec054894f07c225544a8840f12a60cec18780311186116c1d8826912b2136401a8ae912b619b4215828f10f621cc01888c3129e116c4ea8877068e15e437c85210a4a1bac118870b0ff601f439f40a981a6256456485e9012b11e4044c59d10b501f641b82a880af25c46aa87070f020cc2025c4e9060e257201fc1230b4d00c600180570746036c025894f12a225544ae8bdf04c204044ac84d9006220c43cf88470de61e4c46a85130966063423284d70e22114451b8ae7062a)))) (q (q (ReplayFast.packedGroup 6 0x1194039868912a6116c1ac86f50696194431585f10c4d00ae012800312b22544090894f09b21374578805910e2322c6aa8d05005631dc56d895516ea01b41b282210682211c4b0821b12ce2f34644809f026a29dc4968927027a04946c38073198e1c4c6b38039066e1bcc4bf845f00fa0b2c383847f12c6336c5354135813e01644388c8b18ee2dd41b28af115b6253c4a884dd12aa01b4110896112ce0d0410d8bcd19122f0c3a68bcb12ae255401580250006253c4ac812109b201642f786891aaa341463b8bed01c626d44778c7f00c60af40398d6707d205446c38cc7199e0432092c1010732300401c86f31472032a04fc05910e2322c63b8b7506ca2bc456d894f12a213744aa806d044225844b3802500060d0410d8bcd19122f0c3a68bcb12b2211c01584d512ae048426c85ef12a608345648cc7066e055c53b892d124e04d4389818b12ae25545ba83411786253c4a884dd15b62bc4036874d179601644388c8b18ee0d94110896112ce0094001821b179a32244a9820d198e0cdc4ac802b0242055c53b892d124e04d4389845b108e135426c8689013e0094321802b12b2253c001805912a204845ba834112aa2b6c57884dd00da086c5e1874d179621c46458c7706ca08844b08967179a32244a9820d198e055c6c38927125a29dc19b845b16be211c26a895709b21a2468286ff0cb228a41ac8bed15b223bc3288063016619a42f882010b02333c41485ab018e0cac0928b5d0425027e04f814f0e26254c22d85ef0d1201ec02884cd0cda05ac39587b6829f0a2c13e814e831700e437984cb12fe133422f82cb0a0e1de4280816b0f5a1b2209acd8712a200940018953041a331c4a7845b00b22564423802b09aa13642f786891aaa34140c18d670072117c156824f199e04d40314183929e211c4a981871592116c26c868907560c1c3848cbd14121bd4336807b06962b7c0918182830f16b45148cc315be1bb41d58039146d055e4a98ac909aa20cc2d6859b0eb9053e4aa8359122e19b418f8506826b2fb447740ff9986107202cc94f12b20094001805912a2255406bc4d90d1217bc353821714122e2a02cc26900562564012800312a201644a7890f09b217bc4aa813d11f20c5417a4059998e0094001895912a204844a784d909ba2bc45e1895704d200ac2f786891aaa341463b8adb12aa2dd40368365102a08843a6821b12c22f2c34f86c500b2359c06b841104ce04045528a21124623e40a789091206361c3c58bed01c603e44da88ef16c20fa429c80fe81af01646b38b75129e25444aa802500060ec44ac84d904d200ac2f78d551a0a254c5af80f914ee336c6638c7706ca2bc456d894f12a21374036822112c2205410d869f0d8a255c5e18bed011a2bac03e8c7f005625642f784d90d12038c6c3845b0242330c2338113124e0ab413c847f01ae213207fcc7f1052244c037c84d00dd03e626a88db042a2cd44308a1881af29ac09a882880b32554039895300560094001894f12a2256426a85ef00b229dc10a8861044501664aa80250006253c4a8895712a6256410f895b06160c1c1d8826913aa330c23d839507220ddc04f8291087e255c3088b6f08de06fc02c8964816324144608ae081430a6407f409b99b62bb41bc402592b200ac0588a770eca00944aa8b7501622fb453b80a11a0a026c012895300e6255204dcd67060631dc56d871516c22064429841312a62a9429d8c3517f22584621869f0056256404d8793198e1b1466d83fb15d6108c63f8d870202253c4a88af109ba13644ce8499181e333c0638ce316ba120c06b80db08ea2c2c5ab40a1816229dc0158187014231dc012895312aa2a9456d8b6110322dd429d80b117da0b8463f871510a630d45fc8c431226104c4b0869f16522f0c4ab895919b63414015894f12a22bc426e8829181e07bc21181570162256453b802b01f217bc486885711f103e6012895312aa255c13380f882af359c18180fb0766331c5d68ccf0ade031c2348b5d01d6120c6c380d6814300944a9895516c22dd40588bed18ee2a9456d88190a760b8463f871510a630d45fc8c431226104c4b0869f1652336c031815708462f0c4ab895914ee3414015894f12a22bc426e8829065633440638b5d090602842f7890d10ae23e20c3c1ad12b5028666d88190a760b840318bc312ae20a41958cd119c621c46458c77175a089c2b7854d0142361c16240f981b603e417f835a81632564058894f09b225420a8c793027a0b6207dc85712161e4c36440b192b2253c4a8884701f6098c05884b7045611940a8802512a601cc4aa415191462bda07dcc77030e322c56d802516c2206438a885312a625545528b750a7630d45fc8151179a253c4a884dd15e2255c5e181a500c6055c438841312c2259c644884719b634144ac802b01f62554012807312a503ee6b3830310ae1bcc0048d8701f617bc01c8b8d0eca117c663812f124e333c6718b59019623244b140fb90e2322c63b8adb0e2a2d8440c88530826254c4aa8aa516ea14ec61a8bf912c2259c0a88bcd1912253c4a884dd15e2255c5e181a500c6055c211802b175a1eec2b7832b17da334449a8227018e210c2a680fa830f00944a9895504d20c920bec0490e4d030e3798857129e116c6038bfd0c2e2294453839b0c2a16d449085bb0d32) (q (ReplayFast.packedGroup 6 0x966b38039004a093a037c09512ae000c0b98a4d12b2253c27184df000e051422d8689060e1bcc2d084cb14f20b045878adf0b36099444389790dca240c139835f02f20e2c0174061800e025456d853b129e256426c8af306862d2463b8c7f1b0e2e64682809a80b722fc45885d10ef60efa014c95712b20254001817315b6253c61a8343013e2e1c5c48af3077200a4353862f004d015e4a7895912ae025400181730e0a050200dc01b12aa2a940038871191631dc04a89570c622b6c38a8bc1083e2dd405288530b2e25844b3894f12b22e64682800302e62fb46218bcd1912015c26c84df09c62bcc2d0814109962c3c56f859b0cba2e343728a79198e156c19b881516f6018202bc00710e2322c63b809512ae18c456d87151782107c4aa8b75014a214c2cb896112ce2fb46218bcd1912006c6aa8aa5129e25645cc8d050d7a05441808d8706ce331c6b38039066e1bcc2d0815f027a2b7c3d68861124e03a43728265004a2bcc481824f026a333c40a81ea8037255c4a7809512b21a742c3815d003619ac05d8b0e803725644a780950d3a1af44a88a290909001e00d800712a625644ae803512a9006e00d8057081e257202bc01b12ba203408089548037001c04a89590f26006c53b838e8037001c4ac825712a9001e4ae801b081e09a400d895b051e015c4ac805b1aaa253c0ec83df061e254c22d8095000605cc4aa83b1021e09b40788b8b08ce27546618a0906ee106c06e806f136e062406289c1075a08ec14f800701de1d02037c94f012a25544ac800302e607645c58a0912ae1a9c4a8405b812a253c07a895502362e2a02bc01b081e09a419289548037253c04a800302e601bc4a9801b14ee254402ac95909b203e200dc95b014202a44ac80b100de254c04a894f03b21a2413489550762330c2da80551ace361c001817301fe24b45ba8adb16be14ec5f68c770e2a029442984130be634146aa8cc712a22bc426e812101ae044c10d8bc307d21a7c04686c518fe2bac489824f199e2a14414801b004202cc5c0878b19b6015a02ac9551716046400180870916106c4a781d908b60ec41348095060e0c2c16a810f197a254402d86c705a607044248a0d0d422b340aa852100a901be05880a91a0a02846aa8cc7018601bc039895480df359c04a895512b21044001817304d2288447c89031212361c1118049154a04041338bed18ee2b6c38a8b75014a214c20985f30762253c344895115e20d0426e863b042a048426c80d7136a0b8410d850d16c2038c5e183e90a7231fc34f878b1052244c594806e818725541348324816325544a78959012a255c06b89508153253c5cc89588143255404a8959129e028420887648143254c4618164812b2554001803102e602544ac8b0902e22574518840f0ae202840808aba8143253c2728953118602a204ac95d000602540b88957014225542078a3112b205cc4a7895109b21a9c25b81fb04c61f8c0588101157502c6001809502e2255c4ac803112a603443ad8a9e814325541d580950636103c0018a3102e2255c0bf89590062253c1d3881d13aa2804000895303a61a34215857d161e217c3538950812b25744ac813312aa02540808aa510e2322c56d8715175a0f5c63b8bed0be6259c2038b75014a12a46218bcd19122ed4018869d0206253c058800302e62544578834109ba136435384b7108e0fec1318c7f00c6119415e80a1198e333c097832b04ee2d8422d868d118621dc07185ad1452166c4cc84fd0c0a1a4436e8c0b146606d413e80c281a3230c4a7868d08b6000c0b984d90d4e08ac06881fb14b902564ac894f006202544a841338206253c4ac8031000605cc099885702d229dc12888f910f221b443a85e102962b7c1a9416980622564081813312ba09a40b4832512a905a64a7818112a504ce4ae894f006225640818955026609a411641338d3a254c34681d902d1040e08189570ade2f0c5f68bad00622bc44a7895109ba31dc4aa8adb0e2a2dd40528bb517962ebc63f834113fe2fbc54281330656101c2e48c43122607bc1eb85f30d3e2ca44ac800302e62d94097cd051b0e04bc04a80731acd025634e895308b61a344618ac90129040e63b8bed12ae15bc5e18bad12aa2b6c38a8b75014a2ed45e58baf18fe101c2e48c4312262bc44a7895109ba0d044ff8bef03de2a144ac84d907ae17cc34f8b291a0a00c400181730d3a25740b68a771b0e01f40818955129e25444ac800302e600c44ae816d14ee1a7426c88570315040e6b3885701f6331c0be8ccf12a62d840638102831705f4039895282db00c434e800312ae05b40b78a0b12aa253c4a8895907622e2c080811b0232233c4a984d7037a116c346809482d721b409441038206311c0754003800625720abc3b902a9040e1818102825f331c075812e8007253c4ac8003173101860398cc71b0e01820a7c8831072086209ec6bd0282041c0af40e98de6253c34480e9016f048c05b4085929e2e1c5c485d7010a177454381e0826b00cc2ad88c90d29027e56d894f068630d457981210109014634485af144e01ec2da402b8242211c0c180e900a100964a7845b0d1235dc6bc8383055a22f445d87eb0992121c1af400392b20094001894f12a20484015895500b31a244a884d90d4e09ec2f78a0904c612dc26a822b0072) (ReplayFast.packedGroup 6 0x47c3d68a290b6a148401980250de61b9c464896b0ff21f72019c5370066013408c823e823f0c544ad80030486032400488470bde1bcc4ae888711ea1d0428088c90fca080c381411793aa2552074c95312aa000c4ae839f004a254442382610de6253c01c810101d202ec068c03309921db2064c95512ba103c00182610ce102ee4a8884701a1018e4ac894f17310096012800312aa2574207825c804b256405d800305c6253c4a884d9048625741cb85ef0d1225541d8802512aa25740018a7702ea1ef4402804d078500964978765163a1e1c0128055022e255c03189530aba2dac133850d00fe0d7406d80c8804b257400180250c821ef2068c94f023e034208bc95d0006253c18a886310c210dc49d40bb800625744ad879313d605d44aa40a1813e02ec050411592b200144aa4113863a2724635410f92b200144aa40878f0a027c54e80871af61584086c44d14ee1102082c8210f4e2cfc3b540cd819a25a2081c547033103fe25b8a7281230e6406d8091151d03e637980cb08ca11e207ac12d099501665788b5f18de0c8c57889510f12056402c404190e2331c6178040807f1e9c096803e81e3253c01c826281df01f46718a6b16a62d6463a80eb89a203bc07586431acd03ae22980ea81df1e144c68095089a0fd406ec09f0142037454e40eb812a027c28140e992ba000c1cf81011471038e5ae8bf1013d035e4a7845501ad03761818d548017002c052886a81af14fc25240b394d6031c3f880b281a304543c640c59786255c4a98b61154a20a2046cbc3011a255a05bcc8b186202da03dcb4d00f5030e64583168177190c6b38a9c816f21c42c1406f90e201ba059ccc71859021666d808481630bc410483a48027003400940a58e2a02944aa40a992aa193c0bb40a19b02280a04fcd7f1405026e6408912812b361c1fc40879b0e206a042c91b084501f6362842280f732244b8406f987e3342036c20b0ce9018e53b84d9083619e2030c17b0e26101202dcb7f1569001e003821a80b327fc4aa405794ee0eea014c00716ea20543a6802912a9014623b82b080571a0c158402998a22aa4172402583b2253a00dc95d060e27e2003c06d12a9000e00d8003081e2572001c959003629dc04a892f198e001c4ae83b31aaa253c5cc8d05004a045c08f870717da21c46458c770e2a25545ba80a51b0e214c20985f312ce1b140148d67005608846218337021a333c0318051129e025400d800302e629dc02a895080a3254c5b08aa5052900ae4a78959012a2554012895d023e0162014c94f000605cc04a8955003629dc4ae89c7045a254c02a89508037000c00d8171129e01444a9845b0052253c04a89590d12000c0b989dd171a0dbc2654029998e0094028895301662d7c4a7895912ba0254344802b08b6049c6aa8d671b0e00a2028c9550006006c012895d07320404224803304e21afa019ca3904060e12015c94f0006025400d802512aa257418383ab00e6254c2c0802b04e209bc35f402b871a28041bb4029800e21c46458c7715b61c544aa8b75014a214c209853b186a2fe44b089670d8a009408f81170e0e253c4ac8b991a0a006c04a895115e2016426e8bc3045e069415a40258036000c0b8894f012a000c0b9895d004a29dc015895512b2000c0b9895d004a025453b894f005200e4019831511f2254404a890312b229dc00180070de605cc4a784d90012032c4da88c9150e055c2804033800e253c4ac809512aa00e44ae86f30466032c4a8402b92a601544a8402980e62552012c01b00060094138826f0d7d00964a78959012a25540148039005625444a980070de6253c04a89590d12136442384d50246002406580251592061c464870d15be132c08286f509fe055435088c50e3e220c5128aca8057253c0038959012a04944a8402992aa006c001802904e209bc35f402992a230044ac8007012a000c0b9894f09aa060a012c0070de6253c04a89590d12136405b401b92ba255400d8957129e02544ac800700060f0403380d3004a00e40af8953020228c455d402587560f141e0868902e61af41b38953145214cc03d81630dea28c40de401b92ae253c04a8959000605cc00d895b12de20c42518b8d13ba0a64487895d06fe0c5458381f503da0ddc0cb819306a1006e4a7801b12ae025453b831912a1006e4ae894f12b2006c26c89508037255c4ac894f012a255400d895306ce00e4131401b800e21c46458c77012a255c31887151782107c4aa8b75014a214c2cb896112ce25640018173129e257400d8b5f028a35545f68c43179a322401284df00ae24b4493866b0cba01bc6b380390de61684160806115be35e43e6876f029e1dca012c00710e2322c63b809512ae18c438a8bc1083e25545ba80a510a6165c4b0896717da310c5e68c89129e25644ae801b028a35545af853b1732341435e81510602361c663833700ae249c0148b4900c6333c012894f12b2001c5cc8d0515b61c544aa8b75014a214c2cb8bed188602544ab8151198e0cdc001817312ba006c5af853b060205146aa8871191631dc3188bc1083e25844b38bcd19121af43448d8700ae249c0148b4900c6333c0638b5d00fa2d4c32185a1005610c456f8af307f2014422684cb0696166c1fa82650dca1c844818d7f010a10b46ad80eb065632142ad805b0065))) (q (q (ReplayFast.packedGroup 6 0x3ec4ac407b96a6261c071805e807b00f4151405f80be003404a406f90c62192036c8610445002e005895c8087011c4aa80fd01ee041c4ae846506d2211c37980110f262b24388856712a6081c06d8233073216dc18a88cf008612bc1d080c1066608d2033cac901461bcc3c983db0012211c47b80bb120212cc539802f908e1bcc08e846308b200bc2b382df1192040a032c0350de61e4c4a883db0012211c1f98443095e0f2453b84e9124e2184431815b1592132c030c4b3147e29cc3f3852f0f7e1ee435180611192112a017c18f107200ba02fc01f0219014e5ba8955000a2eb421a4047821e001a01cc007175a1c54203401f87ea003200acb17080e172425480af01cd004607d8030801b25740088951001a255c4ac86a70bf612dc423826303ce119447680b9087900460338958801b25544a8884712a200e4006895900ce007c00888a512a600d40698793002900e64ac8011001a254c01a80d3003e242c42b89f7159215f423c401592b22544004895301be144c4e780a308950036023803912a2007c008830f0f26003420780150de6211c4aa81011516159c23182ea80732544008800b04de00e44c98a3b0de615cc25c899e808f033c0728954807309c418784bf0f4a255200ac30f081e09a405f881c8023103c005801512b60a3c007801f00222552019c6f30f910046005895b051e001401c83e502e20ba402a856d069a28ec1a482550362078a007c00f002209c43bf40158f4e2564498800b003e215c03380d1025a256c173807704721b642f48951002a002c4ad807707ca0b9c14782a7047202ac12386f302e2009c4a987950bfe28a40198c5d00da017c28e86a4807b022c04040338cde022c59b8952803f255401e801f002e2544018895900ce103c002803312a605c41f081c700a607341f18047000a0f841878269010a2e2c4ea895b17660cfc173807e808f034c37988471592037c06684790b6a01b404b841b01da23b40578ac0807b03a44a8803112b2019c2078955000a0ba402380d30066254c56480cd08f2042401e829d11da1e4c036872712b6015403282e700ee02b201ecbed12aa00145d68af10c9e101c0748b75015212a4621840f008e322c2b7800d12a202bc5e18a55175e31cc42386f31506288c30784b3082601440698cdb00620f8409f830f1aaa25646b3895316be2b240b08c6f019a11e426589f90abe317463b80b716aa0cac4e5807b00de29ac671846d041e261c0438b5908d6341449588b7198d00ce00283e102e20c3c0188207073200cc06d803d05dd011e002803107c204fc17481c902e20c3c134808512b61eac147807707ee0ff401c8055048228ec1ae82dd008e008c17c834903e6078c0b381b70372129a074c955023625441878959081e0f840488b8b01a6037a048c03112a6081c04840df8b5a16bc23c4015822a001a006c955081e00340088015064d0036190840f01be003419340df87860e7206bc9530d1a10aa066c0d30bd1032656383dd0fc9031e2458054804f25640138954818b24c427a812d01771e7c0c640ad9476013a052c0db13f9008e04e802280cb256c17387c0804f254403289570bf61a9c01389310f4e0314002820701b60e64221803d014a19f431f8a95033a1c3c1e381d7104e180a052c005040e0e6406d803d067213bc49880ad03ae09540ce8071091a0892032c0c5000a036c4fe895b014a05c4498817300ca13d427b89ac814b031410380a504e20b1c13782bf059e02ec0638005173218fc02780d10f81031e052827104de035c05dc0c5000a081c05d80db073208fc01e806b17e502960528a77081e1e9c06b80c7095e110c30480f4814b036c0628005019a029408080c881af1bcc58487a7025a181c3048b2c81a31e64498812d160103264fe8abb019102960628207020202ec06d8399134a04e44ea8037014903360628005034d032607d895a818f031400282070176036c1cc803d039903164ac8b99129d002e207800a817702ec1878959062a219405d80a512b224c41b480310672254447283cf12b502ee4ac80ad12621e6c30383ef12b61e7c08240ad8732036c4f88a8e814b00c44ac8315061e233c0b789310f4e1c6c577409b92b6000c11e83dd055502364ad807505760a9a040c2a7009e020457f4085861e09a4267895880c7253c4a8846512f50016002800680ab256c11d8360804709c408c80228073256c173832c8063001c018403397d202b45a14005800a2562012c0df01e60332005c95512ba000c1308670800f253c003895109b22562003c95912ba000c2f780070f26243c4f583c913f22552003c5ef129e1a244ae8003000e002c53b867512aa046c049400b800e25542f7895d0006098402586410e91001e003895701e22552003c03315b629dc4a786890192018c4ae8b75014a002c4aa80390bde0ecc6aa8bed1ace331c682802519161c544a88af101e20d0405d84dd001201544da8811018a001c046809b186202dc0618051010a031c5a98b5d17e213b404a810d07ea0fa404f403381d2000c4ae839704c2045c4ae831112b6000c1cb802512a2211c4a782610de6255401c80bb00660a441e18a3901a100ce4ad800305c600cc03c87ce8067000c4ae8261019217bc4a8894f00aa249c423845f06220e5c22d84d500121a2406b88890a86) (ReplayFast.packedGroup 6 0x1e3c9800680ab0014007404f82162dba022c001062a08d457788ce807f044c013403796220062013c01b016602fc03d400d80020fbc03b82e70baa1bcc3e4400b801a218c0058958801f00040528018801b011c0018019000225644ae802712b6003403087b100e229dc007807707de015405c86bf12a61ebc3d68a29000200641f7895512a202dc005400d80020064013803712a60fcc4ad82e712b217ec006803f12a1003601d808713b201242788045001a0532022c077134227d433b86530482082c09d80b5009e0364041403f91c202ba01cc119018e0f0a01bc01900020fcc4ad80471791002e005895080630fb404640278ffa2542010c019000200144a980c10121006e68280038006256200cc95112b2255c2fd854b0017211c25b80690cc2119400c400380062552003c00101b6081c0d3808102e623ca001c95d12a2009c4a9883f09de1e9c003800312ae001449880bd160a2b244ad82ed0a160fbc0338513001611e40328a6902e600a457d835c801700044ad82410f4e20f417386f30191001e000800312ae2574174870f012a019c096895b05ce01dc011848b12a211e436a87b6800724c42fd804510c200fa000c95112aa2574005895705d200c40038a7700ae256c1f780030486215c4a782e3009a256426c80490036046c0808119163a0f0c4a9848b0c0e000411b868d08b60a2c2bc834b00f2148c0a387250c8d006e00189550126253c4ae800712b213640188a7700ae01344ad82e304c2002c4ab82e907de090c1cb88570de6006c4ae800712b2002453b803110ae01244a784d90006015c4ad82e300420da44ac80310d3a17a2010c06500c6092439388ff120a21b43e78953180e01e401088c905a2044200dc23f119e122c59182370712273403f8079119a029c4508a9f115a22ac40386f90322023a003c9550016255c018885712ba000c00380570de625641308049072e0ba4402804d06920f0c1b48387003608a403181f100d900a64ad807513d1001e0038a0512b1006e018895d00060e5c0b54007806200dc663895b12aa001c5d680390806002c2e4802912ae15bc636847717862574001895917da09844988927125a2ebc682859900ba2d7400d8959000625545678953015a00c44a7895500062b3c4a9833b12b216b42be8a988037050c379807d05ee006c4aa8031006e1bcc001895b12ba09844a784d910ae0cec02d839f020204a41cd886d04860fbc030845b0f6215e202dc94f0676022200dc9530b120e7c08080b108021e445f78129075e030c452805b19b6338c0018b59003e006c6b340898062253c22d88c3011202b6018869d159211e202ecbed12b224b4493800312ba09844a78031015a254c19d88c30d3a2b2406f805d08f102b600589570ade00a45d78cc712b6255401c85c918da00c442b895d000602c4567840113c21e440a188cd075e301c452805b19b629aa021c00d008615cc25980ba80230034008409b801a034a04bc00d0199025600680c4811b00340774071801a2b4a01fc00d007d01be00680fa80930034024406d801a294a033c00d00dd0196006806c80c7003447c4061801a1b2202bc00d035901160068b84807700345b54037801a2d92005c4b70062215c4ae8003129e002c379884712b6131c17180450fba25642fd86a7006e29dc02b821711162c744aa808d013600ea01bc9590d4e12dc423803700062574018806312aa19841d5846115c901164a784d912b100ee1058131015a0d7201bc847129e02bc4ac84d90d4e00c44a7804500c617842cd402995e225440038bad15b6253c26e8028804300dc01d8002803f1e144c680dd00bd00766458c7710e22a9c04b401992a2056c131401181a60044035807100ee1e4c4ae831506260c444e888cf0d9217941e18369120e24043cf8993004617a43808489125a28e4101895d006a1bcc07d879312a20354578864f000a2eb42038413076a256c01a86f30f2625441ed87810012211c5f68c8b003a00644d98d550fe233144a68c77014622dc2f98b751a0a259c05484a918860cdc0e78b5300ce29dc01083070792359c4808987005e025407f810d1786007c52a809f175e0742010cd5512a2256c01a88b71a0a0ed4379879307b61e046458bed15e2193c0028bad080e104c63b85f312ce1fc46628b75015212a46218337039e2d4c2648ac901460194004884701b2253401080e10f3e1bcc3c9895107b6002442388630996056c03040e18d92240401784bb01fe0d7c4ab8bc30db607140708a55182e1c2c48a8baf06ae22bc55381d30256154c616818517362b745ae8469131203aa06ac3db005e2242069c01100d601e44ae839713621bcc069831506260c44467825f0786254442380d512ba254401a8a05019903563808a77070e09fc4cd40d389d2257400889b1006a01e44a880cd8f3e1e4c06680430bd22ada068c951019f1e4c2578315118e2334431879f12ba25541d880f8819b2b2427380ba818301c405c40a19aaa134427680a100bd02fe3f88c608173036c10389af035102060388080816f001456a86a716da318c0e583e281671fc40e740ad92a6035409b409192a6040404840ab8a3600c204bc583016501f66638cdb00f9022e4ab8bc3141d021e0028954810b256c1468054807b082c01e4081838e0672005c0310016)) (q (ReplayFast.packedGroup 5 0xe6408080d10042004405c400b95e2001c5f6801d0016211c4a8400b801a1e4c005401d81162dd40544013800e003400184a90056004a005c6f30015003e4a8804712b2003c4a98ac9001a256442387930a261e7c23c87c510c60182006c955000e00a45f6800d01162dd457880a8801b25445f68029003a310c006401d80a61722006c04712b6003c0028003001a001c00d8bed00522f0c20c8ba10b32331c18e807d18e6211c66d801d0002011c00c895d05d2256c1f780390de6009c03b82e704c20bcc0268397048618f43d883c3054200b401187e5019209fc15d88c7004a0d7411a8afa803b00745ae848315e200144ac801b00060034003800116ea2d7c637895315921bcc66d80291786331c63b8aa70082007c0508d670606230c42b869d08a611e42f480df00be145c2be8c5d013e225406b82c301962b7423188e7126e24ac195805917dd00a60148950801700640a9800a80532564353800a804f000400c809d013225744aa8039047d009600c8a770291004e6218337004d00362b78018800f011c5d640059916000e4aa800100060064002800712a625744ac8951006a256c17382e9039200e451d889d004a1ec414883c3048a00a41c8800d00322574003895312b200d44ad802504d20ba4245836912a20ec40b9801314ee019401d886308f1003600680190002256c4c183ef00ee0b9c2b1835d067e2b1c15b82af03e500a64ae800712a6256401a895b004a00e414883c3076209a40148173118e0c5401d8a77002500a600c8001000a2574003895312b200d401c895b004a0a441e182e9147609143d883ef00ee0b9c4a88983006e00342b1835d03420cd40148032806f2574003895312b200d401c895b004a0a441e183b1118d0096001800100322574003895312b200d44ad82e705d200e451d889d07de01dc4a883b104d20d843298a5f036629dc42482f9004a00dc01e800300020064003895312ba09a41d8895912a2001401a895b00ee0fbc01c836105d228ec52f8a7705ce227432981b305f2009401b824103920cd41948255009e158a01ec8c7078600f44cf84b913722b242f44037800200644ac817302de01941e18389062a0cd402486cf145221a2012c0010032212400283ef039201dc4ac8391067a0d144e88b6f006e1b3c19f820502e61afc012896900ca21a41b484090b5a13cc2cd815b0f4628fa01ec001000a256c03b82e712b212c458e803c8073021400040138032000c00082e912b6004c01c8708800f01544ad895912ba01bc00c800500aa256c13484111442001c000826912b201544ad803514421044135800512b21e4c25780450121) (ReplayFast.packedGroup 3 0x800d00de2562000c95d12aa2544003800d12b2001400d80030002359c0398b5f162e101c20986f30016003c6628bed0fe21e4c6aa8cdb002a010c621805114ee012c18e803080030074005800116be001c0018005001a2c5c20384130de6003c6628bed0f26355400a8c4300a231cc01f801112b200340018d771af222e445e80a3002e203c4a88009005d004651183db12a10006006895902020e6400080cf12a1000600c800312b20034023800101560e6406d8207003a0ba40078cc517da355405c808100f201ac04d801113662dd4029899313aa29dc04b8af30152004a00ec019008e0004006895912a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4804800080a000000040000000000000000020084000000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4804800080a000000040000000000000000020084000000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4804800080a000000040000000000000000020084000000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 86, 91, 101, 174, 205, 207, 215, 231, 234, 243, 246] 0x4804800080a000000040000000000000000020084000000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
