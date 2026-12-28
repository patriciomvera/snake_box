import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439865) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfcdf23e2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xe25bd24e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11361f26a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xda17426845) (leaf 0xd5da4346)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x108e0a264)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023f4768bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xee5d5254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1398c2)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x105177) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xced96242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1422741081d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x102dfe260)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdcdb224a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f44087d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10de14266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0x13e2744d893) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf5de4258)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xbfd782ee)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x128649276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a473869)) (.fork (leaf 0xf21d42a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xffdf825e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11018f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x115623444)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c678af)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1c22844e891) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10ae0e41a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x87)) (.fork (leaf 0x1422644b889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf1ddc256)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbbd702de)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x124e42274)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd259d338)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105603262)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea5cd252)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x138840)) (leaf 0x2023846f8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdfdb824c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x110619430)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x11620c05803)) (.fork (leaf 0x1b62744d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x120810)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfedf625e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf37c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x114621440)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd7da8248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844e899) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x109e0c416)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c470881)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12b8a6)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8d6a236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e434839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x103e00260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x129822)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x11ae2e26e)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12681c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15a29451825) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x134838)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d81b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf85e925a)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x12a64d276)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1308b0)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x11762726c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1922a444809) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee1cc33863)) (.fork (leaf 0x16629c51883) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5b036)) (.fork (leaf 0x1722844c889) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf3de0258)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbdd742e6)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126645274)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x104a07) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20230440841)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12a8a4)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe0dba24c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11161b434)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfbdf025c)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11f80e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13d84a)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc7d8830e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe37a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x113e2043e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x124818)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10960b414)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x121e3c272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43b875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x122814)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1035ff260)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738e3)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1378be)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19626c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x10e615266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf75e725a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12964b276)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xea1942a835) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1005f93f0)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1141f5)) (.fork (leaf 0x11518f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1288a0)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de39c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12589a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd219c32863)) (.fork (leaf 0x1822844e821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1338b6)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5602c)) (.fork (leaf 0x1b22644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12c828)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x10a16f) (leaf 0x125643484)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xf61cc3585b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x123816)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xeb5cf252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x11a804)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11de34270)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10f18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe05b924c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2b452825) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110e1a432)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2844e895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xff5f725e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe3dc037e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xba16c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x151872))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10a60d418)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xf0dda256)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13a844)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c17827)) (.fork (leaf 0x1be27c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x131832)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe95cb252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11be3026e)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10fe18268)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62744d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13c8c8)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1025fd260)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x117e2826c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023c4768d1)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10d613266)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x1b22e44c889) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf4de2258)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x11d88a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x13b846)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd55a3246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xed5d3254)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12781e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x111e1c436)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfc5f13e0)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xc658523e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f65727a)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc758730c)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12f82e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x109151) (leaf 0xe2dbe24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x113e2026a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x150870))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10960b264)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xee5d53a8)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12163b272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 17 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x106a0b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcf597242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4d897) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x102dfe3fa)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13783e)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19623c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1538f6))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x10de14426)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x79072)) (.fork (leaf 0x13e2744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12d8aa)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xc05792f0)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x128e4a276)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1541a815)) (.fork (leaf 0x17a2844e81d) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xffdf83ee)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x11318f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c678cb)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12581a)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4f01e)) (.fork (leaf 0x1722644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf25dd256)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xbc5712e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x10616f) (leaf 0x125643274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xeadce252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1388c0)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdfdb836e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x110e1a268)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x120890)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfedf63ea)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe3dc024e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x114e2226a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3ac678af)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148860))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf05d9256)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb956b236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12363f272)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e42c839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd159b244)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x103e003fe)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13625c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1298a2)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11b62f26e)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdedb624c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1348b8)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x640a813024043084)) (.fork (leaf 0x1762744d893) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf8dea25a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13c848)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 5 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce19431823) (leaf 0x101dfc260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16224447889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1da2c45688d) (leaf 0x63e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11762744c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023c4768e9)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239434865)) (.fork (leaf 0x1c62cc51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5d03a)) (.fork (leaf 0x1b22844c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf45e1258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x11d80a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba15426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xecdd2254)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11f637270)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x111e1c268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfbdf03de)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x11f88e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d8ca)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc8589310)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xda1341680d)) (.fork (leaf 0x17a2744d895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe35bf24e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11462126a)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4e821) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x109e0c264)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12b826)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb8569236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b869) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x122894)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xda19416825)) (.fork (leaf 0x1be27c4d897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1035ff3fc)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe7dc838e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10e615428)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf7de825a)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc157b2f4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x129e4c276)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x130830)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe5dc4250)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x116e2626c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10c611266)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5702e)) (.fork (leaf 0x1422644a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c8a8)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbd5732e4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x125e44274)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x10e1ed)) (.fork (leaf 0x102a03) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba14426845) (leaf 0x123896)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd219431845) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12a824)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11e635270)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11161b268)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xc4d82302)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xff5f73ec)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe45c124e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x11562326a)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd95ab248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844e891) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10ae0e264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba56d236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x13a8c4)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x620bc1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1318b2)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe9dcc252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11c63126e)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x143856))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x110619268)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d88b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x12be50278)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd613425843) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd3f8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239c728e3)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11862926c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023c4748b1)) (.fork (leaf 0x19623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdc5b1360)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023e440879)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x10d613424)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf55e3258)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xbf57723a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1328b4)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023f4768dd)) (.fork (leaf 0x13e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xeddd4254)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x139842)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13583a)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf225c)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12fe5827a)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aac3a444bd8ea226443a744b591421c0c3a4417782ee235a259c6ef131e1bca258c883110e0a6a257c7d30faa0b02256c8df0d9e210c37544ab9142238a254c75113221d3a253c8b111b1127e3ac849e894b0bbc16b84a385220a4c15f44a184f21ce424fc75d0589127610f82be8937160c3ea855c8933235c2e1897f0b79038e07080e30585125e38087050581124e37888de84f3238439a82790e71123e147848185120a1415f428f8442109a146c28f051a0afa23dc26d04e60b0a23acd8b1b3510062008bca88e710045e4446d88022f1a235c401178911a62008bc285fb0bf4570446785fa2b7a232c2fd15b9118e17e8ada88c30bf456c431186222b4a22fc31115a111761888ace88b70c44566445986222b2a1a7c34f1569115e1a78ab288ab0d3c5584453869e2aba228c34f1559113e0058aa4889b0ebc527444b875e2932224c3af1495111e1d78a48888b04d4516438187022872221c38114350e8e1d18a0e87b30e8c506430f93fe0f6418789f0887f0f644f6443d919a1a6221cc8d1091d02564678094811f232c047442b914210a635687f4884f0b9c16b442591ae170c4b585c0882315f42e040d981b2234a202cbdd0d5e2f7a200cbbf00022f020b9c17311ad0fc6422884311ae014c46f43e5810601ea1ebc7d70fb20b020a7c14f0b5d017e46e824900be09421d6c8d50b5a25942d54353944a289c046c4bd011a23821a7caa905962aaa188cac715920c362c488d886032adc4948ab885fb2b541678ad685f313d446d40d3952a2a4c4908a68819b29f40668a7e8017002c5478a7d14fe04dc0058313075e2a3c0698a3f149e298400583af026a2a3c0698a9114ea29dc5348a5d149a0f9451e413794a6247a069ca7f14fa28d448a8a3680170fc406983af14a20c4c52183ad14660e04511813705fa0c04186831105f2002c6cc8d971365002e00589c085f30be44e74311869e2762186c31113cd0c0618689f685fb0bf4503413786a62852069c3af062604d41c083a314ca299c5298a4f147e290451a8a37145e287450780d3061e0c044f789f113d6277c09b89dc81a727fc4fc89fb01a60f5a1f8c3af062604d453c8a7b14d20f745308a4f14820f965168a251222289a1eeca6914a6246a1ecc3d913b60b1c4ee43d98602277a1ebc52511a50ebe52282cd148d0c4e09a83ad146104d61d783d706260c3c1808a01140627ec4f789f113d6277c09a89dc87af0e8c50843af8702287a1d6c3ad07460d4c50943ad870228821d1ca090006282a1c0ca17059228621a9c2fd0626281217ec30d05fa27d2186c311061a2792188c34f0622275a1a7c34f06a6365c6ca89b086a7002c4df434f85f22732189c2fd061e27ca17ec30d05fa278a186c311061a2752188c311062636546c989ae8627002c4de431185f2272a187c2fd0602278217ec30d05fa274a186c30d061e364c6c889ac861f002c4dd430d85f22722180c2fd13a20c041868d8f1b1a26a2186c00b136d0c0617c89c485fb0bf41808d911b1e26aa180c00b13710bf64e382f9919e270a005c8cb13690026004896300150bce004896100150ba6004895f00150b4e004895d00150b4600489530015001e00489390015001600288ff000d0b3e00288fd000d0b3600288fb000d000e00288f9000d000600088f700050b2e00088f500050b2600088f300050b1e00088f100050b1646888cd11d50b0e46788cb11d10b0646688d111cd0afe46588cf11c90af6462800a8573216c00542af8d82001a154c6bf000d0a5e35e800684f31aec00342778d72001a12ec6b7000d084e358800684231a2c001420f8d12000a106c6870005082e342800284131a0c00142078d02000a102c67b001507f62cc800683f7165c00341f98b2a001a0f9c593000d07b62c8800683cb163c00341e38b1a001a0f0c58b000d077e2ad800283bb135400341db89a6001a0e7c4ad000507362558002839712a400341af894e001a0d0c4a3000d067e250800683171274003416f8936001a0b4c499000d058624b800682bf1194001415b88c6000a0a5c4610005052622f8002826f1174001413588b6000a099c00708b20012098c00708ae0012097c00708aa0012096c00708a60012095c00708a20012094c007089e0012093c003089a0002092c00308960002091c00308920002090c003088e0002084c003088a0002082c43f0011040e21e800881eb109c00440f3884a0022074c3d90011039e1eb800881cb0c3c00440d1861a0022063c2130009031610880048187083c00240c1841a001205fc209000902f610380048157081400240a983be0022053c1dd0011029609b8004814704d400240a18262001204fc12d0009027609580048137049400240998156001203cc0a9000901de053800480eb0294002407381460012038c0a1000901b604f800480d70274002406981360012033c09900090196036800480c701ac002406180d2001202fc06700090176032800480b7018c002405180c2001201bc05d000900ae02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xf6a0bac17511ad19f60aa88d480df000c037415182a2235233dc15711a905660ac88d48abb0b2c2ae426184c2237a128c25111b9093e12788dc8497092c46e46758b5a23522d3c5a711a919c617988c284d309a446f425f84be237a337c86d11c5193643888e280130024463463b90d2238a22ac63b11b5112643988e2888321bc47143f790d6238a06bc0d711a5035606a88d287470fdc47141378012110201fc03f11b902ce22a80b3153a034c5498a95153e151c53f8a8314da0e8c52982f8816719342248a7f14fa04dc2248a7d0c9a02cc1d18a6f14ae111c2f0835308860f64307843f13d224144f5413794d229b409b83a28167294c059466d99061554642415382a62352118c22b04620afa330c8e3114617c42cf4655817602e415f44b58d5a12d2047c08d011d194e58b85cf1631194619082be81b7036c469441191ae171c208460f8c1e27f2224c449150d10362068d5e8c9f10346ae464d88922a221a9c353145117862f08a388c8b20e4411406591ba00ec032824a8897088411282170896206a31fcd39108e34ea31ecc3304ea30d2310cb690c422daa31ccc830ebe321205fc8dd049202fc125463789020bac16e45d78bae06541628005058518d65d281d91745183630688d88c670b5448c82de849b093446e43c5878a214c46f462f83ea0a6a315c1f511c1122602a848911a5189e41785b282f705ec46b462383b2198c33288d711a60f2402981728c2f047c46c866311ad148e441888711c207d419f451985b6251416a450591be085c17f8046889f212c2c7881a8897212c46f444583ea105419f43dd8eb61d5c47743af83e20ddc1a1434f83ea102419f431390de1c0c4704311878604fc1d041d991b60c440ec866d11ad0c4633888d28603146447142fd91ae161c21e42ad8232122a132c2ad0ebe238209ac26511bd033618e83a5067d032e46c857f0c3a1842005c3010c2e0bf41888381158a0d3c2258445001604d418983af154a2a4c5538a5307ba032c54a8505144d032e5168a41019a294c54a8a93146a28dc065852311a503365278a3d149a298c53a80cd151511162228a5d089e034c538444b889e034c2258a75151a002c553461795c62bb2180cb0115fe185c577830115e1185e1c08ac108be119c22bcae315d50e0622b861708922a341c0844b14ed185e5518449150e29f453f8aa1152a248c5494449870229cc53883dd07470c3c52c4381861e111452f430f8892185c31183810746183c187462386a628aa30bc5e11475183e30b860f11a627e424489fa8c2f237c30b860f11a627ec24389f88c2f235c4fd805913f1183e4fc805513f518265d880071765180e5f5800517d917f646e8bf9044a2fea182c5fd11a632f41828cbe8bfb32f43d48cbe882f34bc1d98d30881b105c6ad840d1ab1105e20b88e28bef35ec1798d7c889b360c0048d8488971114531844d0bc20c4c51f4445889617dc1a984448bef178451e45eb91b2161c331861482ef235c0c2804502ed06fe5b481bf16d5178651a84cf146d174e5498a950aa6153416244db91b2161c33184da8b9b0b142e4c2cd0585171623785ae8b8715f42df45b5800208742da42af855e0b122dac1eb03cd16ce4118995103916c640987fe86ff343c1bf8d108b5720bc41045a98b2a169636486cf05ad168e39988e08b4309fc13d82c28b3f238c434899910e101ae164806700fa01ea033c06700d606a21fdc3fb11c5167646984fe808f237c23d82c3008e135a2cdc8e311421f2c43445998f8e1f2416045978b5223522cac2ef11b9164646e825100be0d1c19f80c50b21164e43f87bf10e5164605082c28b1f1b1c36682c080af02c4469405580ae015446b458d86ee0de4161458b86660cc415f458991c21ce44c5873a8adb1cd4470455b9a1e202c68845598ede1dc4162455788f6099a245c1a9121e06b21d9c3b311b910f62dd88d682270de4089834484f3237447082790e6a07dc21e405780ae122c46f44d98e46136220bcd591ab6105c44288e08aab1dac3b282c48aa3105414d402f805e23722a7c7cf0f9a0b02131c26311bd152e58e8b328a931aac2a2c75312e21d3206ec0dd11a5150e39e88e08a831d4c4b9875084131a9c10487508a7f235c0be892d02ed14f63fc898f0ff914ee2b3855c8a73160c3fa45379a860b4c6a24535863a0ffa299cd0f1a22204c40a82c481bf037c46945318c96236a297c2d9129a0b52296cc5718d50b4666582d11999146e6b2851a8a43185c46c451f863a0fda28ec7150e3e0b52174c2e91add146e1748d6c8a330ffc49b83f489fb13f446c45178bca1572289c40f07f513e645584f88a2316a4287c5c90b9a23ba286cd0f06f6344220bcd59082e356a174cd6905d235aa285c95105b913d627a88d28a0f17ec2fc82c089fb228c27cc5870c19138e38e84e289eb25d429944ed8bee17d416044e791b613920e7c1cf0581138e38d82c082fb05f446b44e18b4e2352264c4c911b1137e31d88da8943128447044dd895e10aa26dc8d90be2228c30644d98e420b0226bc8df04ce2504131426784ce237a26ac5f111c5133e26788d8899317c426444d387f2238a04ac8d9099e025210dc21b042a0afa268c33f068e02841bb82c2893b089c24e44c991b2229430644c7859617ac2b2855c89830b2c2b2855c897f) (ReplayFast.packedGroup 6 0xeac01e82488f1315fc30a478782820afa18cc31b06320afa3c1c10b023e1a0a3c0c10b02761a0a3bec84b10351dde125893d049d1dce3e087c305811dbe403880905891db641788268ca30c7c328476b822e0ec40fa844512aa0cf23b4c1e90d151d9e471840f03320fea3b2c8e30816065c1d1476391ba00d437c432d865e0cb415f418591aa0ec408b815182a224bc0a9418183020614161476181160a6a37cc8dd03ea0ec412446ed91aa071408581528dd700cc0a383da846708cc11a82be8dbb1a9c3594211841608443fa41f783ee237236dc8db0c8e1152367c8db0a05178668985e08d9733b468246c399da33fa235ccdf196611aa360cc8919391afe62f8c788d7b317c63946bb9872313a202c40518451ae66068c228c13303461445fd8c1217f235bcb6f17051ad65b78b888d47145c5ac469b96862d6231acb4316bd11862308b328437086c587460395ea2c3a2fbc21b1611175e57a8b0888e711cc3768d0088e711cc2eb86eb19c111ce2398cee8baf175c23586dd1969175e2eb86db193d175e2eb86cf1915175e23486cb18e911a623486c318c111a622d86c118a1116e22186351875110e202860318491016202844308b611a45ea4405880a303a221c5d708861afc5cd45d78b9a1af45c245cd8a6e1aec5b845378a2e1ae45ad45178a2e1adc5a2451788c21ad459a446188a21a8c58f44518436118458543e58592004c14683e48437105c2288af6805b003c00682c7009a086c016427b84fe1bec37e827b0b9912562ea81930bad12463e182cb0b0615ac28b44598f5e125221bc8bb0921108e45c869a861722e441b428386160a0a210c4230841074e21b81d2820310dc0804091886e0242187c30f0df10f661878a8307b217dc54d4417861e116429b8a84881b105c20646f5882e1bd2378c6f10de91d7e6868d1e8eab342c68f47519a1a34723a3cd0b1a391d0e6738cfa8e83339c67c473f995211b239ecc81192d1cee63f8c968e73320464a473798fe325239acc5718d91cce6178c448e5730c46224727985e311a392cc31188d1c8e2328c1888032e3c20047219722100238ccb6516f51c5e5b38b7c8e1b2cec5a7470b967a2d42005c00b16551c260058b288df32a0c22c430f8df20c3c52d46f994ae29ba226cd730899119e6b8844c88bf35cc6bb44579ae235da059c0b3162510fe0598b10801702cc0058b14870310fc57c40b38df2115c233845f01660e0456146f9887e2bf237bc43f15f511366ba844c85d3359c174440d9aae103237acd550819193e6a9864e8de7354432744179a5a105a378cd2b082d183e694860e8ddf349c30745e19a4a1782376cceb08e71bac66e446d997611ca182ccb908d90b4665b82d1060a3312168c2d119a51bae36e86eb19620c1466046eb85a2333a36ecc9b0db7321c367cc710d973174361cc4d0d8330dc31acc210c071014605446597b61192231cbd908c511765eb845c8bfb2f4c22d440588d217f43018bd1080a2f82301c60317dd17f62fe8bfc88032e842004453973e114a223cb9d088d18265cc844288d31afc2348609172e18d45d346098c122ed235fcb810d7b2db435dcb570d732d0435bcb310d6b2c6c351cb0708c31144579445995320f62228c5f70d46118422c8abb152e1142351cae315c917de540853794ae29aa1a9c9eb06a511d64f48352889b11d422685f71b0111362268d8888eb11d429b85f71afd14de2268d86882f14dc6a084171a6d14de29b8d4a8c1f183c69f84171a69183e29b8d488bc3178469e84171a65178629b8d4688e711cc1828cc888e70b4466b446d88da0c14663446d85a23352235c46b060a330a235c2d119a11196232846b080a2fa2235c60317ed11962fe8c0488c7118c232840517cd11963018bf488c717f4601445d88ba118c2028be488c7180c5f9445d8bfa300222dc45b08ba10145f1445d8c062fc222dc5fd17fd1006200845b0c6a2eba22dc6091779114e23984530c6a2eb2229c6091775111e23684470c6a2eaa223c6091771110e23584430c6a2ea2221c609176d10fe21f846501662afc22e443f95c62ba21ecc3d908c6116c2298abc87b32b8c5734353888e17841a9844307b210fc30743098f52234c18487a511bd0c4e2058419082a0c4a2d8c6a30b611a3600086c50d521a322e1c8d70b8e170a03dc2c9010201ea33bc8db09fd16b64408887110618ac1a3410785960c6c08681068b2723542e585c48aeb235441785750b59148e44085228a6b238c20485348a770b2c29d449b8b26238a0f3c00103d60c640f3443b8f2e1e943d1805705b9013e02588d7009a013c46f884b0b750ff621a881e8753076433b42f38596126a0abc2ed05e60ea4217843a82ab23540aa892502ad0fe647183fd12a20fe22dec5bd11ad19fe1fe88e287eb0fd447143ff87fe238a30ac61511b1184630888d88c27184c46c4007800e19fa2dfc5bf11ad17062e088d68b5f16bc46a429b85362382359c0010d191ac600286c28d3b1bac46f469985e610ea34bc73b11c11a4e39b88e08d1700040f344b38966237a344c6f511bd1a1e37688de8d0b1bbc46f46838596041a14cc29911c10a7614e88e0853f0a7c47042a385462382150c2a111c11a06164807a8493092446e43db858e00b20bcc17911ad091e12388dc82730b3c09c42d385a6))) (q (ReplayFast.packedGroup 6 0x258e2f785ed058103ae64182b1190901de54a8a9301d6151c469407180e201da4b0c88d0ce1252e2cc86910d651b06619894b186911ae360846a92bf176445f495d91b6198c22a49538ab6340c6748cf080ef01dc0d4494f8a0614042a744ad91be1ab4256494d85ce2382214c8db12ee1152112c843085103f611288dc81f30dcc07c80fd0b19251e06182c2928b069c03981ac928323645a9862116ba2dca3dac6ef11961ed249fcd190ddd24e60f881808af7235c2e3857b0b8113e627c88d89263185c311492d80660922494cb7916a62d72491c3d90c260b12473c4af11cd02b605680af057d23de1c382c3102623da032c0bf00ca0b0a490cca51a0e0c1448fc8cb19e90a7e49d829e923712dc16249198a0614041604917899e1d2248ac7970e9124462f8890f914a21d2482c6650c19240e3ff897f0ff123fe1318267078a1abc3fa48fd8bd2220c43a48fb8be2228c43a48f983ee033446e48f780060b1247ac8dd03ea16420bec6ab0d6505ee0ea817c82f3235c0bc890902f523ce0e281a691e3043c19f48eb90a210aa36dc6db11b505de0bb88d291d31efc473c8a110e91b6e33186da80d3036403480d4913310d414741cf82be083c0e7485b983a30fc60486b8909b0bac14587a6832b228c31d4193962e2c640c98195058519f60fa84b082a7054c04f867c818f031c161451f91aa15cc41785a68913238c204851e80b3016424488de8f570e94222437786ee1d9e0f8833c834b01dc03881a48ad3159c2b4840b01990ffe47183ff06661d9c2c543ff91c6103c33f83ff032e0a323b3c28d0ecd1a4e24087ba8c7f0b3c162404391c2010c34944758c7e216a1c0c84d160a235c46a8af103120e045868b2088e718fc3d54353913211d41a98375109a11ca39fc8990e7d11ae23a889908d5178631f85e085a3226416846f7909a1bda2fec3750bf911761ba845c8b9b21341a985cd1711118e1ba84628e470dd4391443f909a10fa472c84d0701086e1a9884d043502ce42680b288d30d4c1ba884d08d231ca221c84d06ea0d4c221440586a621341ba84048d4721341a986a28a6f21341a9853688b70d4c426837508b6313a2fbc353109a17da467c353109a17345c14461909a0d4c2304451909a0d4c2284417909a0d4c20b40d3909a0d4c0694517909a0d4c28b8b5e8e1b002c386470b80161c2a378c63f0de1103631f840c8deb18fc37a460f8c7e183a377c63f0ddd1d0e23a87428e8311d43a0430591320c12236c899195611b2466c47519c5232e23a8ce4919313ac27782c0918f13ac27783d680bb054c02e8158918723542c9846f0b96230a388c5ed0bde235c331858704220b040ad82fc8e1f1c3c38882c090bf21fc42f48c591aa16bc461c97b0b2d230646a803d038a061245fcc3304f630d245ecb69037a2daa26fc5f109bd22ee10e8223057d22e647185f1114a18ea45bc5f111b122d6262874c9167236445185870c29151e54a8547152513a652984e891630d4c42684510a9611843298b0484df09bc13888ec915311ec0ff826882bb045c0ae462d882a18b20aec03d07620572453c63d184e301c608489f987a30fc31e8c070d71227631f8d0910b21d7c37a86ef112f0ba4379851b112d22562f688da8e130c243cb852e80172134384889d1606226c44a800a913b10fc005489b83122bba23accd90fa2336a1a9c89b06a611c423a489b91aa237423a804106a5226665782f71959225e6bc844c912b0e040594893877a0e82018c8d500620e9c08b8152910f228c3e5887484bb09743fe47b78f6e235a260c2c10a9e16142604885809a21ee01883da90ef238c45284408a8723840fb84bb0ad9010e4b68542805f00bc02183da90e30efc1d0486f8d5a2002436c8df1096121434e478f84021a2a17bc78f05ee23723c7c78f11c121ae01a83da834306bc0d0851489eb234c26684f48b7716ec46b425d84ba1fd2434c0a30585219e46b85c70af6109242fc7bf0cdd0aa62e382c483bb1d24154875303ba0b1242ec4cd0e91216e684875f0f56216668c8d1b0a1a33f468148578d1e1aca13fc27f048d18b6045862c83232c5c0c88b1887b32da43148b6a861f194c58285d681a70c3c06983d890a730f4427cc11184d176658b85d91631062658b818916311ebe3d788de909b2ae408c8ab69093235c2be87fd03f61702423ccf11a0520e641c88d6906f235c17e8587106d148659f8b4683f3235c46c857b0b8207e4290484191ae23642bd861503f2170241fc1db058918b608b81a68c272da43168b6a8ab3320c2ac8c84845f045c1a241e38c26078c3064229845e08a415f468591be1a144c684928bab2c5c2ea8b1886eb2f340fb8bce86e70dd41b9483d8ea607743a4483b8abe157241cc587108a0bf441bc16f0b811e2646c861d0f11203e2ae82c0900f31ec648480585fe234a101c2030d150aa646f86a10ea60aa434448038fe6127c3a747f392e613143cf47bb85d60b5a0cfc5a7033e19d23dcc82b106223ba3dbc84505f91ed667a87b39a0e34623d8c2ff0c651ebe35688430d111eb613282c28f571bc437782e90de6115c28d846686e70dcc47647a98c3e0b123d3c2db128e0b5a3d2cb4716b91e7e24f82c50d421d4a0fec1fd03ca18523cec40f07451e6646c8587099a22ac3064795816a02dc15f479191ba) (q (ReplayFast.packedGroup 6 0x256c18841a18342127c16282770d2d013e471839107160f3408b840b143e0d244ad831111be28944718391072a0e5c1c983bf0696235c180867f0cc6065c25188f7006a0be446488d3009e0f6a512c8ab0f7a288e35687fe809f1604027431187220e2c1ca839707260f34188889311ae161c3de899092df22b44dd491d91a60bfc16a42df85ae247416f496d8afa20244c847a9919625b2353c38b0722238c35388df144625bc50f461d8c3a1ea2511c7cd04160e5c1c98391072a0e2c449831111ae2364510c8ab1361252e01a89e28d4f1b1c09088e307220e2c353894b143f045c205833e90db1e8c43647918caa0b5222dc8dd05de1e42221c5f31426240c22186bb142e116a44bca150dea225a50ecb75167e1a6a50dc82f10391ad635a84468a7f1f2c33040618bf21f644e54037806e018429f4a1991ba0ec41234a17983a1b0460f4a159ac222b46b14a139892284c62487071895284e470828b18951c2e2f98b390e1524a65b1892893df238c3e5864c837b0be427288050a5d06e60de81b9058517ce5968b2f0913236c2f988d887f7238c21a828709110fd647183fb07e924ae1a3892b068511b664689ee882f240c2368a1114d2105a508c2ef13fd283e12c8250941b32443da4a0b923e341a496c2f512591e1e0a187868d6f1adc2fe4a0983ea2822020c47100822352504c409068d281e0fa8250940b07d419e4a03863a102c117494985ba252416d4a0185fe02c416c49ff85fe02c416e498f931e1a124a6c71f0e2a1c0c4a682dc85a70b4c47649fd882e240e52982f88427084c14b890293f7196c61549f98cd623ba3dac3050f6908be1d3822e8bcf0bac05882da87f7255c1fd45478bca179c16041b388f606cc1374417882e034c2a38a7e93231fec4c887fc93ef05140a384a293eb050c0a084a28f332364339879880a3016c031824c80570144015824c91970b9446549f39866168461a49f1888e2dcc5c3463f986618fc61a49ef85a233c24f2c9e50c7527b618b834e93d7161c40049e9821a0cfa03ac29b00ea0a8a223c743088d17f63a185fc88a71d0c22947218e861c82200c7430801110e3a18442880b1d0c202445b8e86116a4f3c8a3136127964c284488ebf33f42318d0708ea1d7c678847319d2156c68c45a591ba0a1c17385a493c702ec02583da93c3238c44187030cdd277e47187150c7525ae3e4897a8a4304541bc834481eb2ddc49486210a4103ce07a80f306891f6e1d987db0fa20cfa23ec8d708fa25aa4b9c8ab099626ea2e8c8d70afa17442e041f991b207e44b988408d432c5c2ed8b188a831a843ac85408d3330cc37e8c34880f101c34c499f8fea267c3fb49dd8bba1b6a4e3cd0f1a2220544e349db90fe23a22dec47d0b9616f22bdc57b1005128625088e093b3021c06449d7893e244c26284bc923702841a344a1923612823a0c47f0e8126b64708759135927563b786a50ffd242e00b8011094504d646f8269121604d24e9c8df0792014c12f49d18b0a15724e7c3cd0716208a4e6c7cb1035272e471871f0c75272620c84090c991d0e5ca81c9172502ce3a180b3126a2c32059c0b3164924d658b8b19160a24d458149c79a1e1ddc68843cd879a210c46f49c5886a270e14387ba9383069c05381a8878b0f141de87fc8a3f2354323851e910b050c44249bf89ee13ec160418791be014c17f825e8307061c0c188ec937b1f14283887493771d244cb874a80bf237417381f500bd26e6578860311aa2c8459181891606175a4dbc8d7090a1d024dac71b097d26ce38f828e918b235423788c48ceb23542e3856f0ce901663cd830905b1015602c805511a526c62c388450fe926be1f88172935b1a540214913893e0b143528752918b05bc46248cb85da23b2387c70f12951d0646b867305f913d646987a309e91c5e5b481b916d50a8647082a112260a8a274c71716a62d82236c8d314fa13a4069446588da119222ec46d0e81111e223845c887f10fc592474381662c9a232c8cb0e85118e4658cf686eb118c1ba8465183526ae2318c168cb7118c60a414f88e2053a1e6c845079a235a0e4c1c90cb6235247fc4d711fd26262cc8988930f00544c3494b824a252a4d4c1270fae163c0fb86b292df04944b7490f8e06243a3b0c8e1082a1d8247cc69111f123de46d84e489bf137c46d415d838a0572442c0af11091e0e1d283b30b651bae09d878287cb089c3754329801a0f92115c22b0651130609384c0890f012c243463f8df6168437e863e8eef0e2447b46d38eee2372301c6f70c051b4636986d10581269e45084489337220c2204999914a11024cac68b057d217e471858b07451e3e47187031142217a194c3290f1d0c166528304931f163c46f498b8fa21f2c1d14989858216042ef897a930f0cb43c745e391c61c0c44185e310ed0f5e38183d6930711c4124497f8e06238a4bdc56b0ab925d63e588e292e30974162496f82421c04355894a92db09bc128496b8b9616fa338c88f0ce125a6352883905890f5e1eb890f9106178c487490989820b0243dc323064a0afa170c2ff05c1130609181090bbe130206dc8d301b6242406e473f8e7e1d02243c0af027a21ea228c45108c2152c0c48b0281d703ac31c88e080b3016424388d692cb1ef4421876c919b3234168c8cd19420b42154c5cb0551) (ReplayFast.packedGroup 6 0x235c3318866872b1f143b6438b8b7a235a1b2c58512f502be02580af07c90a062b085790ab9096e2bf88150fed084e26184bc8413102c47841e1911e222c477419d858213da0bdc40508861aec0abc63d180d053e3e588a111f9031635c86ba811b052c2a7404f9156235c4b489b0809b23741778248805f1a543f7402d8d4a0d92015c30913ad002610488e305f2013c46a839107160e541c988db09de13ac0048295092e247418088df00560efc1a588d711b224ac2c18a390b32159c2ae402b8412238c1c9839505f2236c1c88009052a0c04253891d11be13bc38084eb079a1ab447b88d880130e4c1ca82f90412238c46d84f309ca234c275804f11aa13bc1cb853107220e2c1e6800911ae21c41dc83c10786237c2a786ad005624dc0cb819911b229044558a2911ee0a0c2bf892b067e16c43ff830d00020b1408c819d070a0afc46e846f02ae012c52185af11da176c0bd402b91b613bc275838b07220e541cb83930012235c438854f0786237c17c820909ca234c02783cd0056290446c402b8786237c1c58391072a0e5c1c988710d5a0f0446a88e30a620f34495840b0cfe0e8c19f84a705260a4408c8115021e16c411287ff057e07941c3802b13c600bc40c814f05860b3434282c48013013c46a8531001212244ae88d88013031420c8393072a0be410488db09e61394469804f11aa0e5c298839107161e7433f8105094e00241de83b70502237c1ed88c311b2200c1e7808c801308244718393072a0be446d84f309ca0e4406284190cfe129c1d1879d09d6013c46a84ef0a620e2c1e6854f005a0be420c867f094e2354417825b1112223425b81e11466104c1848008805b0cfc08784a311ba084c4698395072e0e4c17f804d005a0b6411f8471044a161c46c447191fe161c46c421391be08942c388d8805723542d3802b08e2278a004c66b0011031602788d50a620314244895d11b103161c9820911b60e441c5879d018a137c14040c587260e4410488db0f3a0e5447184eb009e2354277853107160f342a780c504260e4c1ca804f11aa14c41c584dc8427102c33f833f094e04642c9849f0086084c25082c505ee0b342c844df809e23541e684ef09d616644178827072614c446183db072a0e2c26e8a2d077a142427044dd89de13ac2a788d505f20f34417876d09be142426e84e189c2237c2b3858e89bf230c51744dd85ee283c519441391aa1e2c28485108413013c46a8209077e235c46d864b0b1223620abc41302ae2372104c8d90b8e0f0c46f88db0e0613ac02788d50c9613bc3e583cd0be2137c45188fb0ad21974333887910fa209c41587b90d5a13741ee87930ade1acc30582088b8f236c02788d50c96235c46c858991b617c44ae45758a361784327456f914623da2b4c58f0b3e16142ae856911b9150608786828a1f1a7c42b40c5818a24ac1edc8d5105e19d21eac2e711e90f3e1848a3286cb204c3fb42b58d4a1512141c75d11690a06471840b142a19fa046c8d511c620bc33a88c3093e162404684bb096e0b1446e8541135a0c243c987a108322224446867f0746106c1b2829105061a0c4e082808507143c2ba42818caa232c16c425b91aa20bc33a88c30f7a0b14352856e818b15f440a89908057237407488d711aa169c1d6898308e2171c17282b5049a0f6c062825b0056237c1e7827b07aa0a0c14041e191aa20bc46181e08d0b072c0b786848adf0b143b789ad148a1ffa0f0c7bd0b12127c46a88090ade26440f083ac948b129c20c867e88ef11dc1624a4385f60b9416c4853983e237c46e8c090c7a214a520c7bd09de13ac4558a290d5a161447b858f092e1b720b1c2f70f0a0b5a01ac03510d6058c33d4a3f8d5a288251ec23f02a928ee24f84b70b11247627284f3123928e627785ed092e28d251bc6ff100528d62f685ef0b1e258c2cc86dc94670bdc3c282d88dbb1a4436e4a31832e042a4edc70313b520fe42085eb04ba20fc306489f983e237c6098c27113d28be4b68a2d935a1282387c6910ad91aa62fc85fb0b1e141c354870e94572da40dc8b6a8217042c3414a29915608923cec8e3050e1e72513c2cd0589204608b844882d305a428a480d901a204447748f791ee0b0250ac34b068d284e40982c492071bec162404f809e236a458c6ad0f461d7e26688ab13751bce379851a8893106443f833e809f013c38184488be728543af44518be6240c2284475942a11d244eca1511391d0e2f98903116111ce50a847286a717cc4818a130e860d4a35dca130d75173648185f30b991cd650987348a5b284c296421b9206086a234ca13120617cc3a18468880b240c2f984048d47240c2f986a28a6f240c2f985368bef240c2fb48cf920617cc4674461920617cc23040d39206034a2a5c5f30a95145e2f989030a2d1c362f9870c801717cc0058b3b16a10ba650a82e88a37285428d495b9426314a474c5f316711a9e2f98b368937284c62a4449809e045c1c8838b08920e2c0278391143e21fc35388e888931f2c45084490936106419f46a78be223621a4c5f90bf6163c4134277822e102c1a4404f91c6013c14a839107160e4c46c82770d4e237a47bc54f0b0a1fd2353c8e3079a045c2058a1f06020d241a5895b1449013e35388d9009e2372188c2cb094509de46c83910716045c2058a1f0692)))) (q (q (ReplayFast.packedGroup 6 0xacc1284987862e1ea4205834b07f11cd618b8404892b125458b47218b0210f22f2c4a30a3100d646a813d00690bc63c282f085031f3c2f2828086eb1c841ba440188020dd2391c7210e45117e200872285d30ba422f445785d2115a24dc49b0e69258624d8c6891d3126c633443f887e23a2059c0b311d1114e5c684528d4f2c8c35341a1834223824adc9bf11b520fe41f88da9297219c46d491d85f22472496c5e911b51b7638086dc837b13cc0de406180c2238a482c92d11b921b643688de91a3139446948cf8022261a36ac125135119c618a813f074e21c20e8c0fd0da907260e481d08caf195c33843b589ca236a1b2c7c306c9071e1da81c6911f0ecc4e7485393ba236a41ac5ed0f86161429d448d80aa2344246480d98f62832074c8d70906198c3db40e781ce03a41a147e9850e179a265c8d90bde132c33184f88ba3235c32f85d08f1b16142fe404f9156013a385c28705d61e9a36bc80d1a2117f646c84cd1209111e2bc899103e61572211c40b0745009646a88dd004a1f2c20988e2804b009446d88b911b101ae111806a804b0f3440d88db09d600942c788d90773161451443898e7a34621c3c8d502761bb213fc03b04fd0e0605c807d812601f2185c78d12c1091e09e813b057d06fe46785fc804b235446e8025007a237c17783b1048d05c610b82ef142225445004025879a009440d406b827a252a012c8dd11be085c3f488db11aa0f340b882f909e6139446982ff004a236446d83cd04f21f844114025880a23641d88117081606fc1f3827909860cf44a88025070e0e2403582c284f322ac4c887ff0b0a1aac46441bf864a0c8c32a82d50526128c09e83b8836b2da45b581bf036a101a0b8c8d911aa237c46e821711b61fa4486877f10a633a460f863d18122bc447280b30e1623a40b883810d4e2d342748a6913fa1e2c5a489290e421c8c39982f909ca234c17f87eb18b214b41788a7f19322c140c48639079a188421188df11ba085c17c84e511a60bfc3f582f10bba22ac27282f90976208c13c820704221a5c2bf849f0aa60c2c06c4423952a145c5b98b8d08a6196c6158c410936319c39c873f11aa33a462c84e51932053c6a784bb031218e45788d21104609e410386970eb22dfc223430b83b210a213cc8d511ba0ec40af84bb11921b542c286d713220c2c21182b9106a223c13c485391ba237c10b82f909ca234c17f82f10fd612ec448856d0d2223241b288d88e7b1cf4687444794fe22ac31082110afe174c28b8b73170e111c429895b18c631f46488305123e227467882d1191a31bc63b46718f1a19c2516c6c9103505c61e6817110351aa635888c882e305c446f8a3f11b1142e35489da82e305c451f88d882e31fa407e816702e205ac46e88db05f213cc27288d305fe142c50e82670d5e288446c450b8a160b6250ec23d14790bc6178850b1465142646b88d91156198c41c87110a111fa646d83cd0fd213b2483cb730d691fae14389368fd3241c46e40438fd61fa40214695893e1dbc34a82c4942b141c4ed4427850e109a347c68f0d2d17362e68446920f236c46a83cd0826235c46c8663107222ac48387111035283e3b787fe93cf23642c285df0c21273620589b990f60e8a0d5cc910355212605e8266809f212402743cf8e8e0f3a4d8c87b143d1d763ae86969343152c31a45f398ee32442f9497b90f61ea2480c3090a311ac645586ab0f9a26c234ac6a50d2a1ac233dc159120219ea4b8c9b90d4d25a622a897892bb30fc4ad495783b2115249bc2e705b9249e53f80d281e32a540788a92924b0d1c4938340920f236446b86630b0e1422481c62116a917266878d110a660e241c385c882f7174c0bd425784ae094247fc4631a0d10e602a843886cb177c1b243438686255c19e48f190f616d2477cc0911ba237c60f863d018922d66198c350d32240a44fc21711bd216e40a87768f172bc446a88d7160a06243c546c192b61b0442d488d984e0952445c7db103e0ecc3d940fb81f603e2444cb8b08a5071e21682ed038d219e4b186650851215e18b858d04ed20fe33189630851200e2cc88228fdf2c843534247848e09223edc81f1342206a3d9c317143d125624a8b188f530ec413b4255987a256a123c255048d1e2e2eb854a8edb065c0cc82be8e7b0edc68846bb8be210a22f9c305191a17ca359c73d19221cfc0d5c30507c906a60d4892503551a7e2a58b488d0b1f6c40f468381da23b2012c8d510f604f446a88dd07620c9443d88bb006a009415b82488be70b442f9464f8a961a6a2e3c663085217b42f7854f089d13b646b88d90cc6238c27689cc8a7f14fc471451b8c9e146a2dec6b90c7e1aea2d8cc13184d164e61e895b18c5162644f895a89db236447187cb11ae279c10588a30b0e13b42cf4471906e11c2276c4ed02b610f22b7ca2b000a248a27bcb4909ed15a624488d90ac3236c298c6630851144600285d28a1320fc46b44f796a625045ae8a1c89c331dc46644df970e111a26ec54b16922d7203ec07d0d01130e46e803b04e60932128c25111b9101e46e82170f51071e0e38406894f214c4ad425184a2241c12744738816045c1d8887b067d11c6424897088271f443de84058762287a1f2c747123e0f3e3d9847287830ecc50f43b9864a21ec45d894a876f0e1c1c482c2872f) (q (ReplayFast.packedGroup 6 0x6ec0d944b9897225023e0c7c112b121563b68422907722ac14147fb8d5e1ab40c342b5893e0ad416247b391b2258c2fe47b183fe0b0a1a4c84306911e46450859e8f1b238c2f88998831b063416140498092098a3c5c65505b91d1647185e913351c9e4ab80d48e230b0c23d804904d5173e2e7817e828b051c0a24705813a028c0bc46fb8aba14ec08c8344839316142ae41bb837606dc16141a7938207240d34699832e1baa342c30f11361fba302c65d08a901ee0cc807a893708b43d844178d9225920e1c1c30191104e08a82c2861f180c3f7830f0d4d0f4608a848b014a0d121ddc2ad13a10d8e2bc883a85fb0bfc3c84145828a0afa12cc7c51221079e2f4864701cf25e422a4035806a039c38188e2836b307446f87330e4e30cc61a869918561bec32d892302072dcc22940e791ba0f3446c82fd086a0d8c07381e7079200d41e88c1f0e06353c31c8c6f19fa0eec6908b7f085a0a543bd8c9915e22394059800b0c0a2cfc5a584e916a62d8407e810311aa062420b863d08260ec43018823036a1fbc604825916ee2d1c22f888916ba1ccc32d8b731856137c6208c110936113439b896118f6324418284650d0a156c3f0874713221bc42c382e90f161bcc34d86ef0d6e34644778d0718ca13842314685886a348464c8ce9123e227467882d1191a31dc6318c590d0909de2c289d10fbe20020f3c8d506c6237c46e80e711b21b3401a820f079a252c469806b052a03f41d8870307a2125c4c383170596066413b81e7057d181646c88d501ce0bf438288dd0e220f2412c890d006a0d8c1e688db0bba03f410783b109860ed446484290f9e0d940ec82f913a201a408c8343076e09e22b5c8910ad618144b547118e0a236446a88df079a236c01a83630bba237410788c907621f3c1b289d102320d0c1a883d08e0b00d438188e28d0b237417c87ea86c70f3417e839306c60ecc40f436385fa0e4c1b183cd11aa1f6c50f86738fa2206a20fc7ff13021fea1b1c0350e06238a01ac2fd006a107a17ec36305f9108646c88ab0f190d8e46a83b111b90bf621088db05fa0a541b1867301fa2472339c67300120f343ed43d18d9a0f421b1c2fd0e06235407388d908420f3446f86850d9a23741e8898706c601ac45888d28d0b0f3400487db0ce515c60958571128119ce46a88d908420bf414a83cd11b619cc07e87b3123a237c36683d08ce723540048421079a287c3e8881a89db195430584ec8a130c244dd44ed920226ea17ec42111aa0bf402187b28843238c381841f91b6238c46c85f111aa21dc45c87d110220ec446e43d391c617c445189ee87a31c0438288ab0d5a23da1e0cc4109350d3635b862113b90bf6004802483fb277435186210d6d079e1a681e681cf236446a88d70ce6240c42a81fd01ce0e4c46d866309da0bf41e887db1036207c3e883c087a3083c4ca41058d0a206a073c67303fa122446b890310aa23642c388d50012236c2f884ed052a039c46b890310aa236400488db0b0e1ef428487da81cf0fd408b840b115e0414073898b0e221ff41e8882107a60ecc2108343070a107a3a0c74111ad07f648188d710aa236446d86631166238c2c3883911aa1d1445581f909f213140fe82c50fa200b420589248e8b19cc48188db11ae215446c86630e8922ce3e584fc8e8b23642c388ab09f21d144cf41fd91ae23642c388370c1a07f430a44fd91b2228c46b858709fa22cc41b81fd83b607f2481c8d911aa236c4818a23091217c44c388dc9447235c46c853111b5125630988bd0929263617782de920719cc38188e2911b04a42ac4673911a235433983b111b9223600480248ce7236433987d1062e22e446d467391aa19cc4718043143d19ce46a86730086287a339c8d51022236443b85f111b5113646f8c1f0c7a223212ec4810ce507f63fe825d03fa0b12174c2e908991d3e3a7898d0e99010e00480428d6b1ad448185cc942311fc4b143d987b2174a4d4c0b105c1120e24188d688ff235c331847f05f91d7625b875c89070b04241866305f91dce281850112321dcc4acc69102f9116e46e822108b525062ee861d0c01222e2c3825c88cf2284511445788ae119a416c587142120a62be87f69007250426f45138f3a256428947c7842e0b8236ec7c70db91f2606985d68e433104474436383320cb40cc819711760afc25183628dcb0a1c339c2e705bd144e14385128aef235c2c786e50e410d8e34583630601158e12a86b70c11010e02187c511b621fc48888d88087236c02188d309c913d63e485ed0ac615dc2ae448591a6121433984f48087236446a8035004a236c51788df09e623741e684eb1352222c46b80fd0d9a163c0358803146a0b2c41688290852128c32e866705be0f741738042945f009446a83c911ae23742b48986806b0e4c01a4a1191561ab44cf4a0d98fa32424eecb3f16a606fa4e7c5dd0a6126f63568972932b056c4b144038836100c1fc4035806a0be20d9c1b3036209ba3d4c117067d00d601a88d8894304bc09484a0806b236c4a888dd079a009446a8735139e26a446b888b01fa1b3436389bd11aa0c5c1d887a9022e261c1a680350332065c4ca49cf91aa009446d88dd11be0f2446b86630ad210a42f889868c0b181430049bd90fe22944de49a98cc6222c21486cd1469096646e821704b2) (ReplayFast.packedGroup 6 0x26be1e689ae92db21144b64a638646166a513c58f14452516422881a8bb301dc0c6c5d90a220632438c3a510e121ae20c840907ed1be646e82f5007a1be2426c3a507860e82414c3a500120e8215ac131025a04cc45582b48c2b1c0c3838422890f0c9c243460d89e6236a2e5c8d3045a10d438f82df0e06238417388dc849f07bc1274523821e005c3b6840b128907fe29188d4826b008401188df043211ec0ff83bd0269050e0a1822710d5076e30a81db0c19126618b8373068911e646b84790b961262346c703109a23820ebc8151051028e46f88d703ae028a1e5c4cd11561a32183c5d9144e0632051c8d70796014c183826308f6028c04e817494c31f2c422882294bf0b6452ec3090ebd296e421858f1041024e3e2809294b3235c425838a929319b400187ac8d4b232446d44878756121a340c8d911ae13e426288ab0b0e07e441b82c50ede1a9440044878432224a049c88107ed01fe03f80930d010bee11a848685c70bec171894894af0f343fa4a55818208ba529c41907be1932528c28711c122a645482c2949f0ecc1d2829c949b210c2334a238f9627e6421881a934f085c25649858f96210c40d496f86c205ca499c8a1134e261431d4923886a08b43a146dd8d8e1b723e1c84311bd1d0e143896e8e0b2374110805e8c5b07143164613827e21c2228c74308a223522efc521127a248a211c42311c5174620885d113f110fe30988d88627102c18988e281371c1404d833c84af10fc58b80b311ca2bc457789331631085610a825684ef1f0c13b456b8bbe15aa35ac6b50a95059e08481668ee71bfc3b945c78b8e236a27bc0151445118623084f6920704244814193828a064a1a4c7cb0691215642a88e2939b232446d46e3939a238a2b8c1330ae115de371857694731e5c51c41918332064214fc843053d079e0f388da949713cc46d49cf89ca236a4cec4f311b5144e28988e28ebb1d744704873939e236a201c40311c5128609884a0829f1c0c0a743f791c619344ce83f68dcf21cc47146df81fa1b7a0cac1d90329196618486e68617196418547ad8f5a320a187c30f12e1269e4d388e2949310d411086e4803b007400c818c940b008c00f818c81cf236c2f4864901cd148e01e86ec82b31064441852311c22554502405d868a01740ac4a47822e29223b4c8dd0076291a12bc1e904ae1da2524c3b1088905460a888d482ef05dc470495992b2238a42ec8ab10b9291e13986d2948b0b3c336490d879a208a134c8df04ce2434134475391421d4a520c8e103ea154251ec8e30eda1e724e2c2331389176e11689c08b2f176c2cb4a3986121e8c02b89488f5b321407587ac93ab04c4096884513a921a646984fa8ec317a4440864c80bb017443442a184de098a061c0c3054114c647081f50ec105de0f4829a81f7237c1168a3881f3236c298842903b219940bb40f781f203ec07b858c8d771aec46d4a398786061a51ac8d305fe014c0344a2f91c20bac041829a9447195403e494f89ca236a3c5c2ff0f1522de3e588b6903f210c4a78a2c853b0a7440f4a07925e05d24ffc8ab098a26ea4edc2f909e60b724e0c2eb13fd26a641788d5007a2372130c8df0792014c13089d28d0b1a144b848c391aa192c461491791c61c543c689a3117119be2f488810cdd1b7e35786df04bd06ce46e83a5140d06a623d81b3011206a245bc8430d92206a3cac1d911b622dc214453983f607cc1d643d98f9e211429c41fd83fa0f6435b42f38bf20bca2f0c2c303e21342156c6c30bc109960f580cc8373099415681ed0f2a06e206fc91701bd266e64782d08f371ab446f479580061552346c79b097d01ce0448073035105e646b8181058604740bc44d98a06140425782c109b21a32118c2310f2919ae1d389e88b2301d42c8465f8cbe19ac1ee41ad838206b20b3c583101d05960b3816504bd0a7e46f83cd07e2097c130c94304c10a764d2881c8133238414f829c80e7238404c829f00e51a1637b88d7160a2c3434240f5968e23645b180f4905b2144416499991be1e5c36486ad0d3901ce04c80730539265617c82d493230c243cd82da854b07d41524987842e237227bc9fd0dee2c343f784f6912f1bbc44b496f85d626a24b5c8e308160c5c1d148f38596232235ac5370d6906fe5aa81be8daf1b5c687467b8cf62352294c08111e5064e15f823313c50646006828d010a1a020c6cb171632064c46a865311ae06440c64195899e14a406a409f91c617c40ca409b8136027c0bc49598be218ea4abc8b7120100c646a81c50061252e356896e90c7237c35687a30d39218614389ca8a7b2184431853c9283234c2c68373008a075407680d88d8b08b40de45cd8d8a24622a5c9fd0dee2c343f785d70a9613dc59f8b530b99249600c801b003a141248dc22d1235248e08a83790681246e48d88d911c61c0c2f8859a82ff04540bf833c91e7045c479479191c612bc3c8491b863a0f0c21a891b086a27dc48e491b87420e9446e449b886a126a488c91b067d02b605682be82ff028c04e817e920712bc4e840ad8eda02b403e490191a6014c4ab80d88157098c055825e8dcf1abc373825e9167128c17e48af8a5a1cda419c5f113b50c2e419830a910b0dac67e41b384da09cc0d9413783ae04da43bc1ff04da09aa3cac885057d06ee3ca82d68367))) (q (ReplayFast.packedGroup 6 0x29e2118c03304660c7404c88a109fe140428187971232173426c88d3095e00040fb8231091217a4316840b022e23e44704231891e239c3f682fb074e210c0fb86ad08321fb44f48aa704620e1a17dc66b11ae0bec15f43878afa0772119c033086a0b2c04c8233070e0be41c588dd094a02bc27288d287170e1c1658033013208cc2fc812302121ab421a88a109fe1c543cb877f11a6239c1c583d1108607760c581dc87a32a0448d88e0871717e42bc87d5063a10d41b1855d11aa07cc1d386130a790e1e45087d50bf2123c019812702460c7446b885102ce160c08c842b10de0dec3f28345074a23720dcc8d710a20e2c20882c481c71efc01984351086057c4138387006610d40af88430f7e228441380e311ba1ab4019843505f220641e888e10372234c27f870b10d90e1e46b8033086a057c4b283b3135223741c388e10a1604241e843878066026417c84f3070e27120afc2f902be169428588e087a320bc46a89a9006620641d9843505f2142c3b982c701f6050437641b989e62922019c2f90f9612f446f803311ae1b244a2859501fa0ca418481b902be1b1c2838a6107661ab4450840b07a21f2c46b8a610766251407e88430d5a190c31388310992146c43a8753107a21e43ab865f0ba229643cf43d191aa1be44708a151376073408b83bb144d038e2c182f3017f1f7c4374033897a237c42186ad09ca234c3e5809911420be431288b70c4e206c41188dd01fa057c36385950766102c194850703720c2426488750e92073451382cb0a36053c01982cb11ba234c1f683d1017e07ac0f882bf01c6012c29440bf8892236408c8902806716a425283f3009600cc1e880bf01c614a2312c8c111b914a63ca80de8a37237447081f5050e1642264c8dd0e3e1c0c315859081bf036418480de897b139446984f302e22372254c3250411123e20c89c914e623821a6c11913a223620dfc34d037d0f6646e81f512090eee2c1884507b2200418b8aa486530b741f582d883730fa41f782d681f70884252409981f60a4c04c88e10a360be403d84cf037212d446f87a705de23720dcc2f90612146446e40fb8ef20264470870311420be40dc88df01f6133c149807a83731a64267829300f503ee1648503095e0264470870311b223ec20c88a111fa149c46a887d0be20054006876d136a136c25e891911ae16141dd891b0992184431286430cce0f7204cc00d0026146c17c8099095206e428d80fb061213cc3f441b991a613fc24788dc81f70034009828d05f203ec267807a81f70264254851b0026003417c81b909b6235c450809909521c543a486990d5e03ea0dcc48f11b902663e58083001a004c146851b0592228417c80fd0b52270c46f87150eea1b4449388dd0bf20ca417a840910ea133c46c867d097a161448187310c2206e404c44a98a360be429487cb001a004c14688a105f223642f8862f0e0629cc398807b099e12a43a6830910361abc14f88dc8c5f020c0068013051a1024317452991a613fc385898511bd149e00a800d0eda14a228dc3ed07d60f7c32283eb09ca234c27984350f960f7c45082f90c8628bc381807b099e23642f886bb11f6149c333887d07ba1d3c28d4a2f91c2020c317464591aa19144708a2f03ea2372322c14f0a5118be47088dd05ea18ba321c82b0c89149e46c865d0c861152292c5270a4a1a7233dc10d0cf5122e052848a955301c403380da954f210c40087f506f60d1a552c37b06892a8e48c84d9000207dc10482be8a3723740b888de855b0ab428d49b7936e235a2a4c7010a91062e0c5869c9543236c2724a9f8312235a360c44d0d82095254ec30d023e28a446c495d8e3e238a35cc25512ba285c35c4a9b803a1a842b7453191c20bd4298417791c205dc3b64a9989ae0de423d4a97881a115a493c8db07da0fcc07e891c8cdf09041218150861f0054187455183321db4187c1eb08e50aae493830e854f2284337408591c202142a8418385560a9c0c14a91844210d41d048a9879a0f0c4544a8f8666042a4bec8db09e511f61c5897d08f91dee07e877b05b918a631488d88e8b238c3818744951b0a5438183a2940f281c0b94a8986ba2a220abcc1f11be1c9439981570cb52a2e0f882c295130d7c12f417785ea05da543c2ef042e28023e2c7c50b65186646f82ff0c31276607089d8950b235c581865314ed2a0e07a88888b7f07ec0f285be948b17b42ae49158832103c1e946e18dc2288a3d6ca450f591a663568914865f0cbc34c41bb85d606ea4fcc8e307461f4418e89f88e57102c18b867e8e4b1c943958a1718552a061148742936f21444db45d793fa175a53dc9f5093515c632484bb112215c22f2c06b0bc929e6119863294ef2c343f74a7591760bbc0dd4337866e343a263c21f0d150eee26383ba94e722843818874934b1fe44d287f694e32d845bb4a6f81e215ba3fec7bd108a1ff2183c6a1060d29b62f8864c92df0d744b749eb908a27aa535c76f083d24ce4178822915320bc4114277914609da109c49f04260b1230ec93311c5186646f820113a5062e0c58688898b0b1430e84c50c31078e46c8665099a078a024c8df08f60f2402488a894cf13ac47b477d84c60f343ff424f84da093a0bbc8e10116103c0bb46c98d921df22dcc055079a16e40b94a6583de0942049c09311c5) (q (ReplayFast.packedGroup 6 0xa42578a730e06102c35688d30e5a0264160805105960d8c46b84a301221e5402580d880531d3426780a9024e1b5451382091052128c0148195085102a646982c100a20b2c46b84a300961c9a053c9f710510266363817c811f238438188df0d5a1d4c42184af14e61cbc396808f06c60b042c7817c812f237c257878311c21c0c20586ad022e025c18e80cd0442099411786d50582141c02882cb11ae179403586130612128c2a882bf149a20f427b885a812f238438188fd038e045c46f87830816210c3568a23144e03f416585f90776290c53988d70bca01ac1848303094615443a982d702c61cbc047844706c612640d680a70cde1cd2047c8df0d5a20f4470891303421a1c0b0816880c70be445084f309ca13ac27789770066237c01b8843095e0a1c2d2881b1132237202dc2f9114213cc27284eb09de25dc01988df006e210c469850b02be23744708a490fb500de42186ad095e10d41f483df144616cc51380fd076617e446e8455012e07642578843086a237451385f90b660ecc51186c701fa10b421883df07d20fac1f686ad11a61c0c47e850b14e6014446b803705960114025808f08920d140f582bf09ee025201bc0df013203b402d80ef00c6111c1b18037093223540a6818480c7000c031805b093e1b4c3a682b303290266047834500e2025204bc8e105ce146c13b88d8812b16341db8a4c811f046448188d880a3059c08c83ba806700c427584ef09ca234c279897711420be417f8033086a0fa41ef805111ba045c27284f3006625dc27780a90a0e11540ec82f9114213ac1f483df0202235c51a88d305fe014c393842d086212bc10b83b10fd60ca44a688e105ee0b9443a8a1510220d140fb82371282052c3ae8777149a236413183cd04f1014646e82170fd60ca4028805311ae03fc46c4051839a12bc46e821711a60bfc4a688e105ee23544ab8795146a03542678051046e025c047405183a60f34454888f0792025402881f101321b8425a409984d21abc3a687ff0132216c24f83450006104a0e9c2ff0ff6098c3708748839b235c07f88d8834f0fc41e688d702ea24bc4d7410181fe2362054c4f300660be445084e509d625dc27784af07d20f7c05488d711b203fe33186ba8153234c17f89570152234c17f89870652237417388e110662362054c8d300a60bfc3ca806901fe1c6c0fb817d01fa0ca446e82f712760ec43ae8117015103fe46e83b10f51039610b87ea80671394469803300aa014c46b80e50cc62362072c7b711b102a646e86ab00a20d1411b86d51532216c3be409791c220cc46c4091893e1cbc2a9846f0a29014646e808f01220d1c02889110b1a216c1618a4d1091025647082cd09421d7425b854d10fe07dc28a88dd0082023c1268091911e1e0c131408f88f608f448840338066076446c85f1085100ce46c85f1006213cc0e6891d05260fcc1f182f909ca234c17f832905ee06f4470851d006625dc27784eb1142036406a806901ca133c04a84db012e235c048810103a6023c0a7888711ba0bb405484db11ae23642f8803109ca234c27584f305f20b2c48185e50232069a054c2c10d561d3424f872f0006154c28a80ff08de01040548184839b085c46e40338066085c46e4033914200cc20584f309ca234c17f84eb09de12bc17c8329123a0fbc04c81cd059e234c17f84af00a61e5403481ed024e1aac51388dd08f601243be41ed895e0b0428382cb06c6128c46a806b11b9073646b857d108a200435582c10a0e0bcc0f685ea8297133c25782c10a0e15e42ae81ed0c21026616784af11a607cc0f2809900a61e54034814b024e1aac51388dd08f60124071414b8582141c2ae409983ca07cc40a8809095e235c4a28a61108a0bcc2c788dd076616fc160834700aa026410840e394ae098a04cc23709ad00ce27984e511a60bfc27584ef095e25dc45082f90b961b14116831d11c20ca448e891b07c6242c14988d7013215f440483c50066235441786748133026440a81f305e60b0407183a7022e0d12071c6ab102a235c2be88d50a720ecc40b83470b861fd446e81f7046e01541de817d0d8e098a04cc31d045a246c46b857d026604bc25783c500662354154809911ae205c208866311b102661d6855f05821aac4228800806300c42f888d8806300c44bc842880670e9c3c383a0806313cc01888df11a605c446e4031908600cc01883a511b900c646e82fb04620be401984350d5a08cc0718031063a026445082ef04420e1c3a98749107a07343e5840b104e20c428d882b0716246c292869d11a6052c05782c11546129436a820887171d6446b865f03710e1e184877901810bee17c8033086a1ab411980e31142173446e80c106121d240e6858e846300cc21a815f072a00c2071c71f0e2a1a3438181cf09c623840a582eb14721a72060c2ef04420b62018c23300660bec01988d5074e0c7421a80990462030418487a311a61fa4470805d01c6102c0a7803114aa287a17dc7150e361c0c4df88e111a6292446e40c184661ab44508749039a163c35688a10e92073401988d50462210c11980990f96038c20582fb11aa0e9c18e843505f21c2c47088fd143e08bc36a80c1137e234c17f8a7b00610bee34e814b05821b5422d405d828227d453c403191aa071408b83a7063a00c402e85230946) (ReplayFast.packedGroup 6 0x1f340e6410b9822114a051c8dd0216237c31e8c1f11b219944698639008234846048c6f0b6e2c14005852b01be2c341f1823309d201540a78d4f09e60bfc0de80cd19fa1c8c39980a2821b085c48e410b91b2199446984eb028623742db805500d61ab418882950526128c41d887b021604340ec861700c605cc1f083510681042e08686ad108622ac2a8840b02160d041868a9d04b600b423b854e86231ab446c88ab09e6199446988dd06221f441918325062e13b4514431191b2053c0a1866511a6237403582ed8aa2108a15ec90f0fb21f5c352428183ee160a0e6c8430891050e46c81cd0285081634f85d90411073646e88df0c7a307c33288d30c7201046908c0918de16dc582800b0a56037c58683e3046613a402a814f1a9e13cc17f81bd19fa03343918733014506f646f866511a6188c1b78260828f13ac42184c10b1e206c3e688c88287235446c804109d6210c260858f10361f3446440d98f72195a051c8dd11be085c31e8c1f193233a460481d905f213940de88d3146a2dfc62c8a4305fe222429680d905b227ec39b82ed0e421cfc63d8c91060a247c1e78d0f1a220dfc39e80a3070a1a0a020c43511ba010409f8147073a183427281a111a627dc52488e109d6235446c83d71212000442a404191ba0104470899d1492234c4bc404191ba073402086dd028507360e688de828712ec32488c90ad62362020c16f11ba01040a1416f863a23741d2857c8287073446f88d5044219c418e882903ee160c27784eb1192153c1dc88d8808323740e688df063a0e9402a84f304422a4427b800903ee160c2d4814311ba0c740e688df04420e9454880090b520a4c14a81f70b0607ac1e688df0d5a08842db864905f2139427784eb1192234c48482cb050215940c9816f0082090c21c85af0b4e0b6422c820510320c2433c83a9057a07720a1c2f91192050c18845a983d6053c17c84e505ae234c12189e310a9160e38080988afb088427b418391c207d420482a300ea060a2bcc5550e9515b634f89a08abf20f4507452b94fe14ac53e455d908610d426088c90f9a1b1c40d454d91221ef42b9882f0c02187c017445385e6114a29ec4af0cc105be0b785c511a914e619289e882bf238c3df815e854723840fa840905450a6e47081f508120a6a1b4c36906de104a29bcd4f00523532294c0fd042e1f0c40d41e18cce19740f045258e0215b21c6c7d1071a0ecc2d94523874a0ecc40e42a5882a0a9228ec58d08a10f163df83c48a370a1c17387c68a2b238462c863918c617ca194c721114e0ca2287c8431331142e0668b3f01e90eee02a83ba8a07238c3b68512839b0c740e6450193a20b0227bc8dd11c21024173851a89c71e8c42e44df8afe205440044db85ee0b9c2b64227982618220dfc227028e06fa26cc3a7143d093e12788dc897b0f2402982ff10ed12de010802311be085c17f8048896b08844c644a187562a42247c8b511ba18f446f448393e6237223ec8e30e3622e2230c0b50d25116e0f98a8515e10fc617783f0870f2c0c1c34307860e193a229c7210652285c613424d91ba09bc1264125824604944e6422991be005c00a82290c31114618a892a8893163c40d4447842e23720ebc7f703ae284a21ec7d1062e0ee20f9c1f30fde1a9c49a85d688570c2421d895105b10eb626683ac8227044c2f04413940e235a0c1c183030110062ee86da87e710d4499402f858a1dbc01743f180721b4a1f5c9a1071609921f1c7ef1136034a1efc4e30c390f461e683c310450f1643f870311f50eee029843c875b1e8c4dd43a18bae193a1c5cb530c9d0d061a2893d0681031e5048911018d034e06987ef0d4e24d43e4438781be2c343538a8515e21f221b1c2090d3e2bc43298a9f15dd040638681008437037c10d4329988623a2187cc4112c10bee4d5872485e726ac61642b38cb61c9213bcb7508a509965ba84de84af095c5a5423384ae2d32005c257001502ce0598b4a846302cc5a6422f8166002a10ac4510c690846228869a841311445a441f393fa180a0f6c9fd0ded034e069860283a7085446e41cd843221320dfc31510e106e62f785ed0905069e23086b482cf049c0b341a189de236a018c7d5006102663e68098832321140d3417d88fa235a0a0c141151d05a627988da82c71cac4714161908a26ba0afc76111c5057617f88d0829b17d448140a7814e238a031c13b00c5052e4f288e2823f004418741078e021f02054cc09015104062748a830801037e06986f681ab2384240853081532dfc22f80d5001602a446c84e916962cfc4a78a7f01a625c4429868481ab236c05986f701a629fc27240cd91b22d4c3108a708153002c5a684e8814f1f2c04f409792720572048c8e1050e14c2047c6ad0ea5018e08f810680b714dc0df4051845a280201bc37b10dd00ce00981908063160c47540298066237c27584ef095e210c46e802901fa088440d402985f2228401884f309d613bc4bb84e511a600cc46f803700b6018c46e809711aa238438186ad095e00a417c88a1006213cc27584ef12ee1394469803311be00dc02d806311ba025c46a88e10e061ab425783090ea601442f888d880a329cc394808e805328cc16a83ef005217e431888650a0e289c2c784a10daa143c05381b880530fbc51984af0f061c0c20586ad11a6))))) (q (q (q (ReplayFast.packedGroup 6 0x235446f805111ba105c20e405191b223841298051129e234a028c22d05d601443a1891684a7238446c8253001610e446983e505f20f8446e443991ba236447088df04a60a1c005850f096910de45888d2883b237c35685dd0f1e002c05882ef044202bc252842b059625cc421858f0d390fc609884b887cb234c27f415f886a057a1f1c217126d0f861738287084e26444d343d791ba0b9c53243d1846e09aa19dc8df0d0e264c2494307860e1ada19cc33b06720fe2090c84511150426084812112b50f3e54a855315250efe3de8626828713040a143a990961f6a1cec48907f10dbe418829c8623102c18885e082e705cc281427f84fe23721a7c0fd0df10d362ca877a82a304440a843379826309c36043358816177a188c40b0a410c2e320860482572dac3148b688043008c0108482825304a4095848e826704c4099848e8033006400d8482854f238c3df82a6851b3024085409391c617a4049425391c6228c0af417791c2065c14681768197094c0ca80ca86070c146a783e485ef237401e82f503ea1be44a18a18827f0efc193813e840f081c5ae42ed90862892003c6410cba186c003413f827e128216dc31713ee0efc1d28a9085a301ac25142bd8ede27aa15cc8e3114227820dec30903790a6e0ed82c484f31ae4631425d961a0f8a129c8d911561e22119cd0f066e1cf419a8074835733f433685330355002e46c86490016177422a41e58d5a210c3ff81e5044908160a28204840f082444d869e840b0c7441441e191ba085c13983f083430684470400b8016177446c4183830623820e8c4ef09d616620c1c2e7030506464708409076207d417382a3027a085c488847b018e00ec129418d86da0d9c2094173802e005445d825c81470da44e9400b8016238c05188e111060fdc46340a380162364051817311c6229446e82e7012607d446383f70f06218425881a302b105ce46e88e305ce024c0fa88430b3622843e5814f13de119c38f878310d612c403a8173076e068c19e417391ba1c14294805e81cb088429440a38016237446c85e311c2028c00588e311b222944ef87d90fae1a92051c2e711be199446982ff042e238c45282f9129a0b7431d80610fae1a92020c2ff01c9002e00588d90082210c05183650fb61b1c46440a38146002c46c855d11aa010446e85b703b201540c688dd061a13ac42188ab09de153c40d82250b1e0d841ad834d02e5063620984eb0d5a210c45584ef0a9e206c363858f0a0223dc21e811906a205ce1898340820704644f6400b91ba236446f800b06ca199446982ff042e05cc25d889109e60be446487eb020505ce46c866511a6237405188df05fe085c4a888e105ce276a081c2f10d221492005c8d91156040c6748c1f11ba237c31e8c090b6e2c14005852b01be2c341f1823309d2028c5bf845f0e66199446982ff042e25440208d2118de076402a82f9133a28d40ca8c9905ba1fac27784eb0a6e0bdc4708c59091a153c25d86390a5a10dc39b86d90e7e05cc67488dd11be18f460f8c09061a033430888890c3e27ec4e3872118f63244182891f0ea2225c68c8d0719fa047402441738322104c411881b079207441038279041e136c34b82b90eae0782081cce9183e237446f863d181216dc582800b0a56037c58683e3046613a40518b7f08be1ccc46c8665042e01046908c6f03b2192446a8aef020625f43e482f905ce0bbc64c8a3511c231645348639031a14b40b98d4f0e6e24a439f888913f61c8463d8c91060a247c44e8cf105a2323463b8c631006129a0dec4cf1295068646e82e703ea04f4151805f128e0942081c95112d220144ed40a391b213ac051804106ca040c421858f0fb5040e05188d9037a2384102814f1a9e15c44488621133a010469088df0206199446982ff11561ef444884bb0cce197446e864900aa20bc2b98a1b0c860c2c0d083d10c021b7c1ee87070c0e1d32081c66511a6237446f8a8714d2085c0358c990a5616dc5828af1123a0a4c14884a30206091c498410398de238431c8c59183e237446f863d0016037c58683e3046613a460481890f921a7c49487230e6614b439b8707135a174c28b810313f61c8463d8c91060a119428a84a716a61a8c48342058ae212ec32488d5118a15320dec8dd133a236433288d30dca028c02087bd0a51068610b891c826f10741818136828f26941868190827b07d420480748147237405188e111b2199446984f30dca0b9c14380fd042e0874151814711ba028c47084f3050e0b9c14d88d90cca234c3728223043a03f409e8a3c828f237c14387d1064a0c5c51486550afe182c4c082db10861ab4184818b0af104f6463852303460d3a086c37b0681020e47082f501060a6a051c0a3028e068446f88dd027604f4251810c8343236433288d311ba051c46f863d183e18e467480411a42302463785b7160a002c29580df161a0f8c11984e911aa2bbc3e4814f09e6353c64c8a87042e29a43728c5916fe117c399852d0e6e1cfc1028929111227ec3908c7b19220c1448f847519e20b446468c7718c6200c25341478146237427988d90cca234c0a3813b03421f4419183171452195430589810bca1ab428441a18146051c46c813d11ba04ec25182bd05d9051e46a88d90082051a0c6c4eb03420f5a0b9c69f031a08220a1c9cd09d6) (q (ReplayFast.packedGroup 6 0x237c0ef84f311ae236424284eb094204f462c8b3f14d2116c5a38b5316ba238c20583170bbe31bc3318c991096348431c8ce9183a07b405980f503562c0c2c388ab0d5a26dc41b80e9084a29fc2a789eb06f607ec1a088bf022e235457786530bae302432782770e4606d44fd852d0e421cdc403873f060a0d3c4668c7718c6095461381a71821129660e88df111227ec146872113e204ac45f44a191ae28fc074854e892b03a42e34277871609da19bc33718c5123e46b809711b10ea6205831702190c461e78a6e83fb0e9403b80f115161472096c07701e20c4202dc1fd025a016a0efc1df11be235c24783a90d9a1b1c41f88d8827b238c09e86e4891f077c46f88d7091e20b446c448f91ae15a4470848f11c610d4289448f91ae025c46c409f8f7e027a0d3c1a714de241a246ccf3043511de07883cf0f591076417882287fb302422143538ba608420efc8e1091e238c0ef88dd03ea0ec425482e7010a11cc45d876283bf236c247847703be238423b8489091e0fea0efc8e111ae237c24488dd03ea238c1738085083a077c43d82c70b8e23620efc8e111be235446e81f511c60a1c173884b082a0d4c0ef83fd0b1e17bc46c441d91be123417c43fd91c207d41738085050e10541fe8105083a124e08788ba891f11dc46d85f111b1123647188e10b4a1054471828713f1109e110842688ef235c46d88d90cc610a2144c8cd133603ac2de86bc810b2384144808488eb0fac4f885f708db03c4515405b967e1adc537805a88c72d4c5ae88d913e212541f5445b83da116a225c8e3114a1c0c22043538b66112c20e4129983a31bc0944337866e2372151c8e30e2a1f2c30e412998220a3461381e705461cfc631874704aa067400c812905d21eb41a9446191c216cc435841c88b3060c17443df9a420f7a1bcc7cf07710dc608e837906e110de50686bf060a10da156c60f055a2a5a200c40103e5112669086ee888f001c46d443985de1e9a1e5c71307950f9620489b882cf183c0b3427d960a17da0b3c16707c901be13e806e886f11b4107441d905e0ecc2c8434f99d20d3a1b7cc6302e628341b7420f99d2083a003c00709e5044e1d8811283b3076422a433b8d5a138a107c20f10b21bbc0ac833b05d1100644d8a7687e305644e3893e87cb056422b43e198ee04a42c941e381a6226c0f1434f99e20d3a181c737100e1cfc18143df82e6346422b86ef02b10dbe17487b502b10d4e4068182869f33a410788590dde056422b833b881a0ce63aa82150a1a33f2185ccf1041d0bde60482b28547079c63b873f03961d1c182819d14160ba468c86ef0305094e1a98574849f1b0c68b422f88c61d4210dc4631a11085648f8750841f247c684420998fa324a0f3cc7b0e75072e63d8c92835f08bc38c41ab845e13a20cecd4d0de1060e6a686f282e7353c37841679a9e1bd20accd4f0de505362a78500829314f44714143802611820a0c3df11c504de2ee830a824710c409b4109842e12f207fc88102b1033e09181668153100446d409781fe236a040c081042902360cb81408107048c0a6408183e60822003c00711c61f2c2f4814f1142272c29888dc800f001c04182f911b222c446f88ab0bba1084266808d12a2042424b819d11ba12fc1778080811b236445888df0bba237446c842105de085c52f86ab137d020610b830905b901463c18a4f0d9a153a017c8df1086206c046869c800f234c46e817111be0bbc058802f11b2001c01e806b038a23044ec805100260a4c040807b0286032406785e480a3047c2398247012d001e46c88d311ba05c460e88df01520bbc6048a7f01be02c40418639193200bc67488d515de034c11880cd09d605cc6a788430d5a22ac2608149028601440058c59131e1a74637840b06121e843c982530a320304111821d0e0e0a4c690836f0eda128c141887b0cfe043c5bf834111120d5c15989fb19fa096c296848f0e6e1c8439f8c7b03561acc0d781cb000e1b5a0a1c435028505ce48788c6827b088c0b940cb91b222ac065408381222372028c8df050e0bac19d800b095a0b7a01fc12b129100be4ce88dd00a200bc46c82f9007e024c10b8182807f2364275836511be163c09e402f807e00bc17b88e0807f2384017834f11be210c01f800b10c500fe02888df012600bc46987bd0c4e23840418431085a00fa0c1c1710306234a0f1c21b0fdd0786422882283070bbc1b280930306254416e810906120674355875e8307297c35589be829303f435685950b1e094c4b9413d91be210c3ed408391be1ab4421809300160cec34e404d8a5a1ce201fc8dd11c20a1c37c83b10106060c10e88bb048e19ea017c05111aa20bc017829d0efd00be01f83e10f7a235441780930c8e15cc0cf88910ae6191c46c85dd11560fc401781e311ba05c4469403f80a20f8446a851f007e20bc3238573033e024c4708287053a111c0a489c111a625a40f384890a8e1aac10788e105d6093c46e828703c207d409e82a30586013416783390aaa22b42a243e191aa01441df88de86770c243cb87e884a71e5c215424b896616e4344405180a210d4049405180a2246c46c805104a6237c125843684a7238c45287448497014446c82530016237c35688ab11ba0bbc110813f0f7a00f41d5841d0496210c37f879706761bf42af425391b2) (ReplayFast.packedGroup 6 0xadc32a847310f6091c51881f107f2046c07987690586011c0ea816d054100765a988d911be237410b863d007e238c06b84351a422dfc46982ff14fe33f460f8ce914d207b459f80b311aa2bbc4be81f901a632645828b4701ea040417c8b5d11121ccc3f588e118b218e42968c0913f6016c390801d0d421ce42b785c90e7e27c43a384a706dd016e6748a6903da2cfc0b3845f016629fc06980f51112055c29688df168e2d4c5ae8c1f13f60ca439c873f11b2234c2eb805b02c60fac2c48c65086d035e46d88df11a60bfc01f88e30006014c46e821705f2035c57783b111b222ac4be84eb05b2179427782cb064a04ec51884a90a9e0b0418682370d56038a06bc00311be00fc47188dd11b6234c17c851b11c2246c690863912fa32646378b5311be00fc47188d30a3618f459f8a7f16fe316460f8c0914d207b40b380b301a603d439187330a5a33f4674888901ae27ec687844e81af316460f8c0914d207b40b380b301a603d439187330a5a33f4674888913f61c841818d11102603ac05ec0d3168e29a45ae89f104ca04ac1a9403f807e2362038c2c30ece237c23d82c3017a09a201fc8d311be228c46d85f111ba1f2c27984ef09d60be4014814913960bfc01f406785fe0f8a023c06700e2035a01fc3e311c1000e46c803f036a238c0018435041900fe46b81b511c607f42b4803f11ba0ec418b840b022e0d141ab83f8807f139c5a981a711ba18f460f8c09167e29a40f680b308b603d446b88d50ca62c0c57785d7168e268413b89fb0c9e076c253830f11b6234c0b387230e660f0400181b511c607f421a8d2108160c5c2ef803f11c6237410b895105fe0b9c4ed403f98b2318c5bf897d193231bc53f88d319d2079c63b873f04120c141078cf1119a00fc023420d91b6125446b41fd91b2235c0fcc8db0cc610a42f686a883b729fc4698a69120e0c442a541d791c207d41738a47010a19420dac8d7012e23620d5c3d511b905ee46c85f111ae236433184fc82cf02cc0d5416394fe05ec469413599d20a346088807184e0c141078a0b19e21d54466817318ee0ba4631815904aa1bbc00c8388818b0b9c042404794d223344cd847708d100b617f86550a5d000e0d381630006236c36240038006236c272402b891217f2001c8dd12fa069c46982ff193223841f2802d11b2235c46d84eb0cc62dfc31c816311c6102c18e85df03fa00ac10c8b530a1a0ef43298a7f19d2161c42288ab036a0eec09a825f06d60d641808a03052a2bbc001402d92fa237446c81a707ca235c01588db0cc6132c470863918de161c5a9802d15de234c17f8c9916fe33f43298a7f11c6102c62c8ce9108a20e425083bb08a23024062402d82c600ac46d88d707ca211446c86630b0e170446c85870cc6238c4228a03115600b435882a903b617b4464402b82c60f940d388d711aa00ac1d388e3063a08b4449856913ea25aa015c3e511c6058c18e88d509b207dc470802b0f0a1bfc3ae88db11ae280c42288d90cc6161c4558837005a11c40eb82c5041a07e44b184f080572dfc46e88d711aa0f9447181a7108a234c17f8c9918b229a40f68b3f0166116c07a888902022d1c5818af10bae118c17d852d19fa236c20588e119d22364331858710720eec637863909d61cdc250873f08a20a343a38807060a282c68c81671a2a340c67888cd18ee129c631400398de316453481ed167e02cc22d80f5111204045a38b030bae0fac17d852d13ba304c22987390e7e11346318a0d060a085460f81a70c7a238460488ef0d7e2334678821b1a321af423586cb1a2a183c206845704a604ac45e8a2b008e000c01540ef89320d14077858c818b29a40f68b3f0166116c07a81ab1606175c5a389a104ee0dd4159852d0e6e1cfc3a38c1f13f6069c1f5832900b6129c062880718c61afc35e8305119a11ac5058cf10d96093c68c82ac82f7016c062cb3f14d203141f88133059e1c5c0bd43e591ae025c46c416382c6236a075c4a701d5058e2588163034e237446b844311c60a1c28d80bb017215a41f241638966058c27944b391a613920b1cb7f11b2235c3318845034e161c1dd88390f6e22ac17f88dd042e23842758c5914d207b459f80b308b603d40d58c090e46110c471840b1a422224159852d09660c5c0b1856911ad058e0b1861506ae0d9c1b5834104be045c374857b11a912ce46b8663108a161c1dd883919320bfc46e86390c7a3024471840b19d233f42508c1f13f61c846378451060512c646984e488a3085c2c385330b9209cc13386af14421f4422843f1967e03140108019090628ac1f843298e420ca40108019145627c2247c0ef11d9110e46c809711ad0fc603b844283bf10543b540eb99d2238462c828d18c6079c63b873f04120c141a78a0b119a1d546418c8501d605cc3b883f108ad016e59f8a690bae193c02d41a7834e236a0dcca3b0589069e46b88df11b2069c0ef884b0dba235c33187bd03721a0214dc8410535069e0d388dc88a322ac471883b151a12240ed444f8e420c0a0d3c8df03be123c47181a711b213ac18e840b036b128446b884b074a161c45586ad01d2153c4f5837b08a20d040fb81190b0606e440741a791ba237c46b848f11c6102c46c84eb09420c5c0d389510ad2134c46b858701d20d5c2a78341089e046452241a7891e))) (q (ReplayFast.packedGroup 6 0xc469805b00062374013802d003a235446988db007e236202dc06d12d500fe471806b007e0a4c251887b0f0213ac54e854f09dd00fe371803f018900b646d84e5004e238c03088db11ba007446c802d086a0f9c27784eb00b6153c471840b0f0622ac03c405b8a9e0ee40e6402d91b6292c27784eb0a9e00b201bc06b0aa100b66748c99004e237446980a5027a238431c8003003a238c030831718de31645bf8b5300b6222453481ed167e059c1ba802d00da2bbc00282fb0a5a1cdc39f819709460b1c16d8d2111b2236c275840b0bbe29fc24486ad1156210c6048c110216201c182834f119a31dc6318037108622ac363858f029a161408c810d10dd00de41083b3025a084405e81f70b0600dc46440bd867e24ac0cd84df16d222fc2b1402d804e238c03088db11ba234c052813d11c213ac001801d062e06640cb88bb05be0c0418b88d90332065c244840b06ae0dac1a0802d0b6a04640c9876d13a2296c16383b305820a041a340a591a6009c471806111b6000c46e801d0332065c45d88d90d5a22ac4218a4b09de13ac372854f11ee23841dc80010b0607340fb8204810b236c272406191b2018446d84ef09d6153a030c02711c6018418b840b11ba00741fc88ad010a10d446d84eb0f0601e2042c01d11ba009c030800311c6102c18b83f9115a25ac16d88db09d61e0c03cc1cd0bda03b2036c32f05a1018646c802711c6236c00e8061086a13bc275854f07720732030c061004e000c46e88db003a22c4469806d0f9a1f3c464406d91c600fc27588ab0d5a0a4414984f3052a210c0728a290772079418681cd0b1e0c744fb804b0a8220a417c819304860b6201fc84311c6102c1d1898b007e0c74516404b86120bfc0ee403f91c6102c1d18323007e13ac45586ad1086238c1d1898b00961462030c027003a236c46c88e107f613bc275854f07720732025c7ff087a079418482ff0b1e27fc3d7818b055d009e01388d9017a236a016c245048624aa013c8d9009600b401388dd11b6077c47083170fa217c4452859e80972364001801d11ba234c46d8027005a012c38188a10d5a1f442f884eb10860794279853f0772298c1f483ef064a163c32a80710a320c240ee404b80d61f440eb80c510f6236445183b901ae289a016c8d9004e237452388db11c214fc46d8028804f236401388db00f1009e001801d11ba236c46a802d0c96234c470841503ea0314173879500c20c6c4aa8319071a22ec19e804b1306092408c85af004e03aa030c8d511b6000c46e802d003a018446c88e105ce03140fa85f1114a231c3c18861088a124c230406191c20b9c0fa841511a60e9418a80e3044206ac2c8810f0f2a0a142408655037e012c052402d91b600b403687d1003a04940e6802914461b1c46985f905f21b3446e80e50f0622dc64c8d2119fa302453481ed167e059c0598aef03e603d43918b7f11120acc67488a1077202142cd806116aa238462d894d000a0b9c02f852d05fe08cc094402d91b600b403c88d8805b2284036831d11b61f4406b801d0d5a0c84469831f0caa237411083a500062384062841503ea0b9c0d98651028a012c2798391073608940f2879502fe0a3c384802d061a09ec030858f049501b646d88dd003a01b43e5812501ca288c3c181cd0d9a1b1c2fc802911420214189859b11c20b9c264406d91ba000c46d801d00da236403cc8a1005217c42cf87d30faa2732036c221074a234c470841503ea0b9c22281ab0b2213240878089050a120414c8655009601e4158806d01ba023e184808e81db210c0e680378b0a00dc37d40eb92de0d841ae85ce818b23840fa80c481c70c543d540d78bf61c7431d40a580d20aec03a40858a0e1e4202dca7f11a629a40f68b3f016603d4538805b03c604ac288401d803a236c272401d803a237405288e308160c5c2ef88df0006234c04281170762047c19783af00d60bfc32a85050aa22aa2042c01d014a238c18b800311ba237c46d88d30816177c1e488d50c96085c49282ff030e0be4042836b073a0762052caa1014a1c0c00188dd003a1e5406b88df11a60bfc492840b062e177c04282f881af236446d88c71171029600e80a511ba249446989ce817b199435d40a5814a236c27240a591c2105446f800311a6014c46e81f505ce0bfc0528089053201e403680dd05f10296001801d11c2237446f88d3042e0f240c38109082a0b0c1af85de810b237c469805304c201a43d8401d803a236c2724071842e01ac459405b83da2cfc05980f514e211b40f140479a1e34441bf873d070a03b42474005967e29fc0698b4716ba234c53480bd13e209940028a2b01e2084201fc8e3017202ec3b686e2803b237c46e803f11c6035c46982ff0816000c00e811700d615440238aa90006237c46982ff007e238c06b88dd042e007403585510762045c218842d081601c4534800319fa234c53f803f11c6035c5bf84351a42237400e88df12a201ac02d8639042e0bfc46d84f31932236402387eb18b230240fc8b0516a62cfc0f6825d168e2d74674863d183e059c22f87330a5a02cc07a888913f61c8439c873f031207c423a8c6f026901c6261834300e202941be8383035a101a02dc8e1032207d4173808510f5011e47188d300d6154408f83b1022e237c10b8431085a0bfc20580530172) (q (ReplayFast.packedGroup 6 0x1f9c0e4409591be019c17c40938b0a02fa012c783004901fe46c800100061c0c43f825911b500de0f68b3f016602f407a8889193200dc4ee85b0806f0a34403830508ca164c63b88cd045e04d41748b53006e056203cc8db09c900660108019145501c6469808480d3234c272406391ae21143a0405f860a23fc0a44047860a064201fc001000629a40f9814515e2061c582403787fa058a000c8db000213ca012ca510341000646d88dd0002238c0a785e90f962284470886105f2009403380e711a5009646d800111c617a43e588a101ae23740a788e105ce024c4e4886103ea03941fb867d00ea237c028805f012a068c19e400191b6237401288d9129e234c27784eb05f2153c02088df00d2009446c894f11a6237446d82f90082237c106800b11b200944a788d311ba236c17c804111be083427584ef0a9e22ac42186ad07620b9c14381f5007e011c093806b081214e400082bf131e00dc13f8063083e01c41f3807f076e045c19e4071948e2372034c8d509820732031c1df11b9011e46e88f7020604aa01fc84311b613ac1b2858f0fb500de46e86e5023612b41848034804b236c01284ee806b004c05c85e4804b236c46c81ad129e234c47084eb0a9e0be401288d50982242424b86ab006a0bfc02988db129e234c45585dd0c9204a422a86430cce06543a6875b0eae03641ee403591b62364275802511aa13042a781cd11bd009646d82f911c2237401b821711b2253c46982ff05e206b402980f1076213ac2a788ab0bba12ec32480470982274408c845510e607640ca8069004a014c17f88dd042e0ee421e83c902120da40c683710e2100960518025132e279c30f85ff0b4607dc1a1803510b61fec03c402591a6014c05180690232238446e82f1004a00fc2a1402587620d0c01282630826027423d404791b60be447088dd006e085c46c894f11a60bfc17881ad00a618f40c480f119d229fc27585dd0c42053c31c84bb18b22dfc64c864914d207b424b82c1181206745a980cb035e174c22f80bd0462033444482b3008e236c275854f1086163c40d4047983e27ec390804d0e7e018c218842d10e607644808b05014601a402385f719fa1d1c26e813513e2051a031c8db11b206b40788ce919323164470863916fe29a40f68621129e234c01b88dd00d600045a981af08be29fc05e8231019a2224159863d13f61c84026873f029e01c46378807060a05fc4668c770b26213c3b689f100c60544358827c806f236c46c88df108623740d6894f11a601ac07888e109d6153c2ee814f0c9206d433181071036163c2608037077106d646d88d90bba192422a410791be0a4c14884a310f6091c54e8a3081e3253c46988e109d612ec46e8365020e125c07e858f01e2237c17f82f105f106b62ee856111ad06ae47084eb0a9e22ac2ee88dd044a21bc18b837b03f6131414b8583025604642058340833b23843ac868e83371b7424888c881e30d9407882c0820f0d9408382c0832311940a6401586d6005209ec13d061633f419c850d0321061e42287bd083905360a68186827b23fc3aa812d05d2060c09d8953027906661138278830f33a40b9418598b2066463b81cb060a05cc0c3812f030905ce1858339026a05cc1744199983a0cda0bfcce902fd0646096813b08b1061e62c88e1119a22340c241638d7a058a0c2cc1d0512237a0bfc30b067204d422b817382b204ec09e850d19fa211a0b6c5c312ce10420b1c46b091a04ea0a4c4650291054605e82068107258c04141498eaa0f7a09bc1370e42201c18284650b62164c63b88cd11fe1d5409a814908ad053647f8755026a0ba40a4c1590ab604ea0a3c84f05d2164c0ac8a0d124204ea00ac011002a23c20a1c00d028505160f6840108b5037e1c380df04b904f668d844882773464224413798260bca09acd2102e504b6690819c8257258c0a640d781ae238a094c13711b5048e1e38122810302f458285f706c6020446b41259112040417b40819342226c040411b91761b92089c787090d04360fa83b110ad03ce46d81d10c4d03c647088910e1d03be46f821705fe014c375822900d6135c15f878b04de0e0411f823d03820544024407d91be235c02982ff042e135c11484b707920cbc03586550f160afc3b6807d046e08fc11e840300920604126811d03aa05d2076c1b911c1020e04182c081d70bfc10b807105be0f2402988cf04020f4201bc8d511ae01ac1978037023e0c5c205811707f2195415f834100fa0d2c1aa858d008a076420940e391aa11bc2cb40dd8d8e1b3433189890aee069a05ec1e308b502962bf88ab1012210c3de886e813f235c58281890741020e2c0853a80b7238c02d863a80f3051c20f406f813e238a030c8e311421efc43f87030dcd016e4d18440807f17fc4f3403b8f7a0782016c86711b5009e2b380828007000c46d84e4803b0e0415f4003804e238c46e802d11aa000c46980370006237401388e3005a234c46a811f0762045c20581c700d600fc4a88431003a0c5c197837706820afc32a807d0226060401d8045030a07041b980ef00dd007600188dd004e238c01688d3003a00fc21a88d91086235446d806b00b613ac03087d1087a163c40d40619156210c35688d5080a07dc2c18a6709dd016e1d888e1018a07d44d8403f91ba009c471802d11aa) (ReplayFast.packedGroup 6 0x4001883518121ef44178a5b183e18e41e28c5911ba18f464c801d0ab629a40f68b3f0166059c637802319fa00b4582814501ea1c8c39988af006a07b459f80b3028a03d45bf8888806b27ec390880700be233463b8593109e2dfc53481450e2e2cfc4f88b530f4900b60008003105e1ef40f040238002000c3de8005105e236c47088d909d620d452d864b1156007c00d802700a60f1417f801d059e23741e480a304c2048c08e84d715121fec1ac836b04e209d4180829505061a5446180e3033e05d417c811903aa0b6409c81b71195001646d88e111b218e400f801b004e014c0008003078a0bfc62c88dd0c7a326400e8a0514d207b459f80b311aa2bc40f98b7f01ea04044448c6f00462544218807f183e055c457802d18b2238431c8c6f0002009c46e8b7f14d207b459f80b315e207cc07a88890202236c011807f02ae22bc60f843112a223540e388d9003e006c0298003078a0bfc31e8c990ad2302400288d511ba2a2420180ee800b33f45a98004805b2c1402485d719fa00941468807060a11940a688cd18ee164c604884e804731bc000802711ba00745bf8a6903da2cfc0598af103e603d44448101003e235447086390006236446d83c500360bfc62c863d19321c5c502802319fa00b460f8157008622bc58285d7004a04dc35b8b53013d00b600088d909d6000c3de83b905da1f8452d40278002000c46c88e111b61ef446b88450cc620dc3db88ab09d6009c41a85ab02b6020c24b820b0075009e46c88ab11c2007416788d7108a236c33188370ab2006c53481ed00022cfc059845b01ea2c0c00183c518b2237431e8717140a1ef42ad816715e2175c2b6827706ea31bc04e8c1f02ae22bc5bf8025004e000459f8a6908b600745028b0315e2175c00f809d16fe009462c88e1059e235c42288d911b6198c41b855918de07b405980f50ada09dc0b3837502ae22bc60f849f1156006c2c383bb00060f1417f88dd0c7a1c5c2ad84d704ea1a5409885d3006e29fc3a085490059009e4ea85d3006e29fc272401f91a6236c272401b803a236400080030f7a237446f81a71086236c01380350dca0fcc46a806b00fe006c176880b03ea03144bd401b91ba007c00d810c806b236c470807f11bd008e46e806d05be0b94197811d0246071c0358111003e008c0c082d5006a1954196830108360d5c1b3836b02721a2c0d88241046e0b4a013c8d300f1007600e897c804b15b4020401d80e2000400188dd004e238c00e802505ce0a1c46d80f311be0bfc4ed402598de2dfc00080030f7a007441788d900e2009c4718025009e236c41a88e109d6296c60f864b0c72014c17f88dd0c7a316464c8a6903da2cfc059803f030e24cc042890d01ea040414f82f914fe098c0558c0911121ccc139847b13f622bc5158077146a1c8404081d9100e27c42448305109e11942c98c77119a053467e88851512102c1fc404f91c2007446b88450002000c3de85ab11b222ac46d883509d6198c41c87b702b6020c24b86ab007720ec15e40258002000c00e882f11b21ef446f88db106a13ac52d401d80e2009c47188dd003a236c01282ff05ce0a1c4ed40258002009c47188dd11b6235400187bd11be01fc012401d94d207b40008b3f01662bc40f980f500e2235401388e3009e2dfc444810111c2236c0c4809500a631bc17f88dd0c7a18e462c8c9900fe307c0ab88af00e62384000807111aa009c471804f11b601fc04a82ff11ba236445580030b0e15a401d807d12a200743f087fc80fb23642c388e30002000c46e80a30fc21ff2039cb050bae15b4039828d100e0c14232807d12a210c40248cfd029a233463b85931812213a03ec63914d207b40008b3f016607cc07a88e316fe222446d807f183e0a34403810102ae22bc64c830508ca237431e80a319fa05344668c770b26302442740438002236400187bd11ba288435787fb04d205940b58a1d05be0a54021823b04720552024c8dd11c6071c544807c803b01ac1978229003a0122051c06d065e03aa03fc8d909d6000400186dd0125013e038809505fe236400080030f7a237446b88450b0e027446d86630776013c6378c5911c218e446e80950c7a01c4013809d183e29a457881f303da000459f80b316fe040439988af11b2235c46d8663107221142c383bb09d62c0c2eb82ff1156000c3de855b09ae249413a826d08f628ac16680770d2a1dbc27a85d513d615b402086ab006e0b0423f8a7e809f288403f804e813b236446b8587108a2384455800100061ef436e886f11b613ac07480dd02561f7c412409591c2000446c800311be1b7446d84eb0127210c45587bd1046206c366858f012604aa002c001167e29a457881f303da02cc07a888913f61c84403830508ca05344668c770b26213c00284e480ff1abc166855680e72dfc020c38b04c9009e46c800100061ef4020802711b61a94014847c8083236445180710002000c3de88dd00fe238446d85f110c2025403888dd00fe238417388db0002000c3de88d9114617c443082df012e235c48a88d5038e10c41f683e900e60274029804105fe06a405188dd05ce000400187bd04a207a432a8a9d0f01028e024826304d20f34357899f061a1e040e9878a813b000400188df11ba1ef403f802511a902561e980d7012a17c43de87c5144e)))) (q (q (ReplayFast.packedGroup 6 0x2144455802680af239405988d901ea0cec15540378f46015c01b4073890601c62c9806880df1cc4047863680db00a429f88d880c30184001406998de18e4270402180420cbc15f40298052236a032c00708162aa408780ac8067234c27f4013816a00ca007c00f002208d40dd400d8012003400980b501f5017e47188e102ee1e7202cc8db09e5015602a87fa801310d4004405587861e6a029c71511c5013e17787a3113e0162026c8d310d21eca024c91b11b5007e00f81150681011e47188a512b1010e02188e2808b03d40924043914a29b2003c0070015010627984e511a60bfc17c8041045a14bc21a80430be21394469804105fe0be4116852f086a176c38f859a80872374001894d00dd0106272800105f2234c46e82ff02e20f8c38f80a6807f222460e89fb094a1c844af856c804b23540e288dd007a0eac0ff8153004a0552010c40b0a4d007e050848a802b111c05488d68007002c0014007800e236a004c00911b600a2004c0010012237411088db0016000c00f8845002a2384010829505220a4c02281a7077a044c46a88c30c960f6c46c88ab0b0e198c4eb85bb00aa196441d803e80430054470801f11ba236c000822100120c9c005830106ce0db41b588d90cc6008409f808d034e1edc02a804111b613ca020c04105fe0b7c17e804304d5010646c800111ba0884242825f02b90086005800111b2198c42280030f7a235401088df123601044b5404591ba0b6c0004043846e08aa010c00b0006236441a86dd1191005646d8014803f002c00180010012237446b813f11aa236c46c8835002a238448d88df0dba2322004c00b000600243df88db003e235c422817a8013007c46b88db0012236433188388013002c00187bd003e235c4b68009050e238414a81a700860bfc00088dd04422364455812101da0bc417c40098016007c0d3804305fe008446b800111ba088446d8003008a23843de884511b222ac51085870cc61abc23888390776011c12f826705be08dc004404791c21bfc3c2800b000604bc09880ec808b002c00f81a700022374110804311ae000c17382e1017602e42c583ff147a22b40f4820311b2161c422899e8087007c46b88db11a6211446c87990d622842020c00b000612243404031863a108a010c00b003e000c46b882d11b1007e46d801f0042000446f891a8043007c46d88d90016000c3de86dd0772232200fc8db11c2005600088dd05f213cc213400b8062238401088db0016010446f803111c2235c0cd801f11b1002e01480010086002c19388dd05b606fc180801510a9010e01888e1000210d446d88e311421d12005c03111c2008402088df11b613ac00584a111b1002e46d84ef09d6010446f86ad0016153c421804306121a742c783b911b1010e000831d02d22374021803111c20be4110804111be265416c89f705220a4c41481f70486160c47981928087234c27288da80630be40b4800111ba0b9c02388e3114200c402488d3009a0e9418a81f5008610cc21788db09d613bc2f48745095e0504430864d14a601d417180ff0b5a134408c835b06a20dcc06788d7008a07540c781748087012446980470086236a024c4e511b500c646e80490002011c47188a105f2088402088df11b613ac27785e9095e0ae40278a530296272c0a0894d00620c2446b800b00a6010442188de80a7237402681f505ce01d400083a50442010446f86ad0d0e16440d98399071e026c2d0404f808e238c2f488dd02d2000417c828f0516166a026c8db008e238c45082f902d2000446e82a702be26ca024c8d309ca236a023c2f902d2000446e8435084d010e0b488dd05ce238c2f4800104420b7c145859a8083236c020887311b1010600088d7008613cc46e80010082292446983b48087238448d404191b6238c02080e711a5010602088e30bd2228446e87cb0546272c17c80668083238c0a788e0807f1ef415e403b91b6001c46b887311b100be46f858f005d00de1848797018100d620488f507b221ea016c797146d009e0be89d6804b1274032402398b2042c4278c5911c2201c0e583e10ab1008647187cb125a0ae200fc8d70b0e21140748663106e06ac212401d8b1e0e5200cc02102660064183401b93e22a6c0124005883e1fe418681608003000400188dd000a1ef4072400591b2000400180050036245c46d401b91b2001447188a30002000c3de88dd0036007446d80a708fa035c145809311be019c17c401d80d2236a00dc00511b2238429f88da800b001446d84f2800b237400d8005050e007403382f8803b236c46984e4800b237400d863d1932000400e8717059e236400187bd14d207b459f80b311c2316400f82ff11b60f1401380530c7213ac002882f106a296c60f8c09007e061c50d890d16fe021407a82630202222417c88c9039e29fc13a873313f60bc434887210eba013434a83cf010227c44278593141a00b4000801d0e2e008c5bf88d9000a236c0428a7f0006061c5348b3f11c20b3c00d88dd003e0bfc01380530f7a20bc275883514b6243413182751436073c17c82f111921a443ae8695079e02044f886390c7a307c01f81ed016604043998c59181203d444489fb0e420134582843112a20f14502855b009231bc5778036805b33f402388cd18de31da011c01b11c2236c46c84eb000a) (q (ReplayFast.packedGroup 6 0x237446d8435001e00a446c86630012005c01580bb05f20ad402780130ebe1fc4048401791ba0094469800902e225f2006c8d500b2121c00689f5002e0172015c8db004a10d4004802b004a002433b849a805700cc17c843911b9003e21a88e1050e003c456807c801f2384012822d00e2234c46c88db0b0e003c1e5804c80530094116843500520124012402991c201c4014400f850e10d446d8009001e023404088ad005500a646d80090b3a0be44e1402591be004447088db11b2198c21a8009014a214446e802509121ab446c88ab006e26ec45888d3106e21043f9802d017612d200cc8d70cd2236427c806312c5005e04184890061004e23c82128023005446d88dd00220874111876d002e25f402b8287001200642f3808f037a00a2008c8d9002a236c46e897d050e002400b80b100ce00fc46b8843000e015c17586e500221fac18486ad11560de44ff89731376163c267818b002600e4017803480731ef45354017802a234c02b88b111b1005646d88dd086a0a1c004822100b22924046800d001e18cc244858b00be0c2400a4011850e002400b897d086a0c9c007805f1236004404e4017807225f4143800905f200f43dd401183d6237c198821f002e0044177843512fa128c16f84c700fe234c35788ad075a236201cc97d000e015c004808b081e0a1c17781f5062e0be415287bb05ba0344218842d005e24ac06380f706e600e40e1403d886a002400c86f9077e2352017c8d9050e002417a8019087626f40284019886a03f400c83b30539006607e843511b20024005821d04461db431688d5081207d442183bf01ca041425487cd023222ec164812b09dd005646988d90ebe108435589be800f25f4042806d0002234c00388df02e22372003c8d9000e012c46b400780020214469806d007a235446c840b00ae210c1df86ad115623746048171000e0c5c00a801905de234c05883090856088c10e8064803325cc01780510f9e161444a880106f61bea003c00105de234c0b880b10d5a00fc46a800700ae0de40178309085603f4111821d003201963b68064805f015c4b9802e8053102c03d807500520c8c53a403d80ae00f420c88d9010e102c01e408792fe1e3201ec00111ba0bbc000800b038a021c46e803d022e069406482f880db01b402b403f91b2015c01f853f11b5020e17f879911a500fe46e8845010600fc3bf881b0a9e1b3a01fc03f11be00040b888d311b613ec01f88df000205c446982ef0106211402b854f10360264160820b05f2085c52f895114ba0b7204cc127107d020e26588da807f000401f808311822372041c8db0cc620e407488ab00ae00fc46a8587108a132c2a784a110de237404189630dba1c0404c81f70e69020e340829b10260c5c2058117068100fe01f88dd0d8e00042ca86cd01fa029c46d8587108a015c45888ab0d5a234c058842b12e6153c095808311ee21bc08c83a8807f00fc46d40a791b6207a02bc8db000202a446c805712ba029a054c53111b9001e00380a911ad015e02b88dc80a7237447081ef01860f5a023c97500a6011c46c408d886a00240a1808c80f701ec004408d886a0024143840f001e023203dc0b500f50296004897d086a237411082ef001a029446980ab05ae02dc2c5805f1162236200dc7c9003502ae4be80a511a602ec19d88d8814b10d400480af096a05c405e80248043000c003806b023e0082051c0b9015604b201ac03500050286051813c803f007c001409182da235a012c0250011004e009800880e3248c004405781220022014c32500521d92004c0090001012e01f86c70d9a20fa01fc03f09de20fa01fc84b0f9a206a00cc8b114fe2bbc58287c911ae31bc1438c590c722dfc05d8b3f00ae222447280b301a6040415988af1086000c46986ad107622ac46d895119d20be467e88d516a61e9400d810b100e117400c830509e6326200cc0a1141602fc6878533138e096c35080e1117a012c32780db0d6e133c0cc8699193201a200ac8d5000600545a9831711aa236c5bf80bb15de2cfc02b888911ca0cec53f80d3046204044698639050e31646378951000633a446e8c09066a0acc457881f19322a1c39f80190f922c1427785c6803330743d2863918b231bc674801b007e213c40380a5060a006403880a0817f1d1c055813b017302e417440bd832e128a05dc29512b900ee58288d7000e2cfc12b400b8076002a05cc18300520562018c02911c610d4018402580520092036c06d11c501be03788e280830104471405f8052017a056c8a511c502ae0148134814b00a40c240a3805205ca050c02902fd025e04b88e2813f1e54471409d805228f204dc70311c502561a488e28127119c471408f80520fd2046c02910bd020601483fe80ff00a4180407d805214d203cc5fb11c501de3df88e280eb00a41d140278bf2238a012c8d911c610d446d807509e600340e2803d11be0bbc03b88d30162292425a89d911c227d4013802480ef238c21a88b10676238414a879d001e162a03ac8d911aa237c47184350442009c470816f0f3a0a1c20b8331066606ea013c6ad11c610d401b88db04420bbc4be88b112e6003446980b1096a0b6414a8027052a22ac42186ad015e162c25182cb0b1e012c052840b074a0b6c087825b0689009e1cb8026806300c4471402791ae) (ReplayFast.packedGroup 4 0x12aa020c007008d00fe0038046807b001c030403b800e01ba01cc007008100de0038042806b001c056401d800e00744714033800e166a018c00700b500be003853e805b001c225402b800e11f2014c007012d009e0038916804b001c04f4023800e1b9a010c0070135007e00380948037001c0494019800e272a00bc00712b9005600384d48027001c03c4011800e25fa007c00700ed003600380268017236c272400985f214ba003c009000e23744be817111a60212003c009001a001c01f88d711822372003c8df001a0efc46f86ad001a015c31c88db0012002c46e82ef181200fc01d8b051086102c6748b5311b2004462c8b3f183a25f464c800716fe31bc45888d314fe02c406f850b008a1e9444488af0e7e003c097843f13fe20ec4f88309085602ec011884f069a087411183050ce61db4050801f00e5003e67488db001a25f464c88df00223164637803f0076002c59f8b7f160a236402b88b114fe037c02288af0e7e3074604850b111227ec5a987a511a6002446b88dd1182001c4e3863f0e42201c1828215014604ec505830b19fa01a4010859315de006c427400d801a235c00780a511bd003e00688d70092238400a400d804a016400688d3001205c446e400d91b6003401488d9099a1ac400c400d804a10d400488dd001a))) (q (ReplayFast.packedGroup 3 0x4004800b11a60e7c46d88d9002a000c0078043072603e446e8221007a2384173801900a605e40448a40800b1f8c002400d91b6000c007802b106a2322004c00911ba000400588d30052235c01e88e105ce088446a83ab00b201ac16f8481001a0cac309400d800223741108059004e237c421800b11a6236c001800f008600f447082e705be005c011801b0fba007c01940098002002c46988dd044200f447082e700820b7c00b80330012237c46d800d0026000c421801c8083010446d400980122362013c8d90013002c46982ff0002236c01e88e111ba08840018027001100a601488d8800f001c0364043800e) (q (ReplayFast.packedGroup 2 0x22c0088a408007000446c800511a6236c01f80b1002a23741108009015e002c00180d5004200ec016400b91be00e2004c8d911b6005446b86630851001646d84e48007043c19087aa8003000446a800d11b10006000800b11a600a446b88db00122364012839f0006003c021803711ba088402a80050052) (ReplayFast.packedGroup 1 0x8db0002238401788d88003236c00388dd0002236c46c8015006a000c018801705d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000801000000004002800000000000020084000000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000801000000004002800000000000020084000000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000801000000004002800000000000020084000000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 86, 91, 101, 155, 157, 170, 204, 215, 231, 235, 250] 0x400088000801000000004002800000000000020084000000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
