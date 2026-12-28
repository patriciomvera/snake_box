import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b7)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x104a07) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c632c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e634c59873)) (.fork (leaf 0x10f19b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x16224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be33c6584f)) (.fork (leaf 0x1021c437851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x16a2cc52835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b45588b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x16e2d459893)) (.fork (leaf 0xbe1642b847) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23746a8cd)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d44c839)) (.fork (leaf 0xba1542681d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21642a849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d2394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613425843) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1101ef)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2c45682d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021fc3d877) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x12e25449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1822844f89d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e851) (leaf 0x123896))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc33857) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a25449815) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee2dc53837)) (.fork (leaf 0xf617c2d84b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4780f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x72064)) (.fork (leaf 0x15629451883) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xde1a433863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x20238440861)) (.fork (leaf 0x1de2c45788f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bf)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1aa1642a845) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021f43d83d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x202384688a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f4768bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1111c7)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x109145) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x6604c)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22644a889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1da2b45282d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3603c0600b115c2b054030)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13625c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3446688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x1c22844f899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac678af)) (.fork (leaf 0x110197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1121ab) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x112a23)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0x108a0f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x2402803004003004)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a631461883)) (.fork (leaf 0xde1a433827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e440879)) (.fork (leaf 0x15e29c4782f) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2bb)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xea1642a845) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x14224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c434851) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xb215c2a849) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x116a2b)) (.fork (leaf 0x19626c45883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d6334658c3)) (.fork (leaf 0xe21b43582d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d42a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe1642b817) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746689d)) (.fork (leaf 0x18622c41803) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61b435863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d638c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1541a815)) (.fork (leaf 0x1131a7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf21642a819) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x5b036)) (.fork (leaf 0x1c22844f821) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1131ef)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21a433829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16625449883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1161a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722dc598a7)) (.fork (leaf 0x1b21642b849) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346584d)) (.fork (leaf 0x10716d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ee1dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1151dd)) (.fork (leaf 0x19226444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf617c2d81b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2102202402803004)) (.fork (leaf 0x15629c51883) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x18e31461883)) (.fork (leaf 0xd219c31847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744681d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6384f)) (.fork (leaf 0xee1d439863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15222414809)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d452835)) (.fork (leaf 0xc21642b849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744688b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21b42682d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e899) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0xbe15c23817) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13224444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0x128820))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2581b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x6a054)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x12581a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b22844c889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e42c839) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1b23542c855)) (.fork (leaf 0x1da2f45682d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a625c49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc39863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc21642a849) (leaf 0x11b806))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e63ac71863)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7a0d416825)) (.fork (leaf 0x1762b45588b) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x1021c43786d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa213425845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b9)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be35c63857)) (.fork (leaf 0x1021f43d875) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c634c61883)) (.fork (leaf 0xde19c23827) (leaf 0x12689c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239454869)) (.fork (leaf 0x1a224447889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1021c436869) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda13425845) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21642b855) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15626c45883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x129822))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xee17c2c857) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfa1742a81d) (leaf 0x120810))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x16e2cc53837)) (.fork (leaf 0x1b21642a849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x5702e)) (.fork (leaf 0x1822844f821) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1121ef)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2b45288d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a2544681d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1111a5) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d639471863)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a32c6284d)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842c851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4b817) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba35469855)) (.fork (leaf 0xee1cc33837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1762dc59893)) (.fork (leaf 0x1ae15c23817) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b232462889)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2581b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de344678c7)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x16629451883) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8a1)) (.fork (leaf 0xee1a433863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x63e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a81d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xf61dc3a873) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0x1b21642b855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d633c6588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10aa13) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(finish h)⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1762d459833)) (.fork (leaf 0x1ae1642b817) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3546685d)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61742d84b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x6704e)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722844c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e434839) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44682d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10e1b1)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16625c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x85)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5786f)) (.fork (leaf 0x114197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 23 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1141f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a472869)) (.fork (leaf 0x11318f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x10a16f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10114b) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0xde19c31847) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c69857)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bd)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xb215422815) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021f43d85d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1101e9)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c434831) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642b855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1962ac45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762d459893)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfa1742681d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ee2dc59837)) (.fork (leaf 0xbe1742d84b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x114a27)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2b45282d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b448831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d83f) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434867) (leaf 0x12781e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744681d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a625449883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1722dc59897)) (.fork (leaf 0xf21642b819) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e6394718a3)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc1c837)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b234464889)) (.fork (leaf 0xf61ac3182b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13e25c4781f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233464851)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf616c2581b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c688cf)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x610a212422843084)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19631461883)) (.fork (leaf 0xde1a433847) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c440871)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2844e81d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3ac658ab)) (.fork (leaf 0x340580a012223846010) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x19222424809)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2d44a835)) (.fork (leaf 0xc21642b819) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a2334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f821) (leaf 0x123816))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e62d459893)) (.fork (leaf 0x1ae17c2b847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1d232463889)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5589b)) (.fork (leaf 0xc217c2b84f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf61742d81b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de344678cb)) (.fork (leaf 0xde19c2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6d05a)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10a163) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x20220438841) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d88f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21642a819) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x11518d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613425843) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2d81f) (leaf 0x122814))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc2a835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x14224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021c437869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0xce18c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e638c59873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee35c69857)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88c5e1821c838b3ecc0e28fb4864b3c4c2258f1486470b940a44321974e050a18fceef1dfd0c767a581bf1e990c5e56c8ab486173f54185431388f22dba186c87f16c9071e0e38fde8617071c7ee43098b662f442d443078f7e2ac2182c4b116d50c0623d8b6e85ff16fc2d742fd848616d20e3cfd9038e3f6a17dc83f107a069217ccb2f16fd0bde41d883903490bd60b981a48447088c5b142f388f22dba178cb27165a2dfa177cb670f7e22e20cec19d16d90ba62858be10a190b5e1ea8b6a85ab2d8c0ca856303c50afe1b482be859b06bc41687830efd0b260ca8504858f112422281a6843b08745b142c58ba616a2160ca0d05810b0e5b7849308f506760ce89eb058328440d442bf86c2068a15ecb650ba602d414b42bb829a053c0d342b997aa214a15bc9c1138a069215acb6505422f1414e419d96da279c0ce89ea85670ac425081a3062a0e72158c4a1055f025c086429587b60f840d342939ff6402a0fac1f51cd10a460fa8e66851f07d4732428d83ea398a0e7c1cf1af50a2e0e78d788513073c6bb4287839e35d2142c1cf1ae506660cc8d6c850306646b5426d833235a2134c1991acd099e0cc8d6483af075c6a7426583ae353212ec1d71a95096e0eb8d4884af075c6a34255801634fa129c20519d109461028ce684930814672423d840a338a11cc169198d07c60f88cb6846f07c465a41f383e632a2103c1f3194d076e64c820703b6322a11ac207190d08c65ad878e84332d7c33b4217892a2dba10ac91916e1084658d86bb10a5083e5b784b508f1082e19f83cc83eb39740008e5e83c708645b141e1827e00b40a241dd812e02320ecca5914b6069201cc39d00720e920ebcd43035e35120cccd611ac6065e0cb879f03322d920cbc19716c5074e6a88bbf1aa5073e6b781bd1ae105ae6978d2d1772340a08dc11b1a31002e0058d291a32073c00581df040a34a40b58cd919d233ec005820502d234a40b58d2b1a1e34446818cf719ce082c66b41cf99da2edc677416b9a32333c5d58cd08017083c0b5820519d6077c66e81f5199a07c465e81d703a607640ee81e1039e002c80490071899002e0058c5a839f073c63441e183c231ca0eec1dd190107660ec8c9083a7074c65041d783c632ba0b5c20503be05a40f881f319fe34046768cef19d2336466d8ccf199232dc654821103b6075c6448c8b190a31e40b58c7684233264649812c841f08140ef81691a263454681820919f633a466d820b998e32fc5d18cc08413340c6768bb319dd081e1038c75035631da103c1d718f1081666f81b119c1077e0b481f5199505a6102820703be076c0eb8c9b193a32546448c8b190a31e40b48c76840f07cc655420583e232e20fac1f503e6078c65641f583e232ea0f9cca3000632920f8ccb1035a32ca0f1c1d303be327a0e9c1d903a6323a0ecc1dd03b231fa0eec1e103ba31c20f0c1e103c6401c8028c4a83c7002c62c41e1839e319a0efc1d303b632320e9c1d903a631f20ecc1dd03b231ba0eec1dd03be40148018c4883bf002c62b41dd839e31920edc1d303ae31ea0e9c1d903a631b20ecc1d903b6400c8008c4683b7002c62a41d9839e318a0ebc1d318d6075c0ec8fff1ffa310a0ecc00b18a1075e0e78c5e83a7074c0eb90011ffe31120ebc00b18a5074e63081cf96ba3172005cb59189d00260048bfd0015072e0048bfb0015071e0048bf9001507160048bf7001506fe0048bf10015001e0048bd9001500160028b8f000d06f60028b8d000d06c60028b8b000d000e0028b89000d00060008b87000506be0008b85000506b60008b83000506ae0008b81000506a65af8b5b16f5069e5ae8b5916f106965ad8b5f16ed068e5ac8b5d16e9068659e800a833f24ec003419d9266001a0cdc903000505fe480800282f323fc00141778f5e001a0bac7ab000d05ce350800282e31a4c001416f8c8a000a0b6c63f000505ae31d800282d318e40014167800618ac0004165800618a400041638006189c000415f80061894000415b8006188c00041598006188400041578c2e00220a5c613001104f630480088277181c00441338c060022097c5ed001104a62f480088247178c004411d8b020022084c57d0011041e26a80088207134400440ff899a002207bc355000903d61a9800481e70d4400240ed869e0012075c34d0009034e1a5800481a30d2400240cf868e0012066c3450009032e1a1800481930c3400040c786120002062c3070001030e182800081830bfc00440bf85fa0022053c1b1000902960d78004812706b4002408b83560012044c1a90009021e0d38004810b0694002408383460012040c1a1000901f60b9800080f705bc000407981a6001203bc0d1000901d6067800480e70334002407181960012037c0c9000901b6063800480d70314002406981860012033c0c100090196045800080c7021c0004061810a000202fc0810001013e03e8004809701ec002404780f2001201cc077000900c60388004805f01bc002402d80da0012015c02f000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xc747aa428d851a10247a3428d863a3d4a002c28d000a0fa47444005800a3a5a146c40b1d490a26144828d07d23a1a146c0051d290a262058ea2850f0a1c14483e91d090a260028e92850f102c750426d84da0a1c1f48e82850f0014748426d88163a7a0fac1f504da112c726426d881a396a134c29104d2112c7254269881a396212dc28f04b6112c724425b881a395a11ec28d047a112c723423d881a395211bc237051203746ac826c846f0fac6c24235846a0a1c134825b1aad08d61f58d82840f08f41f283ed046e081c11a840e8a77295c3c3882d060510ce79a82171e650dce0d680b506e50ebe7898f15075e10ca29ccb6d0d6e28544f5453796de12d41e9408d835a02540464535878e2ac42b88b6a8a5706b406b80b501190f060d683c084fb0a9c0c1827d06f114a60d6837286c32d940c483608a4b10ec5f0843c8a2710fc5d484388a2307a45de81ea89f316b45b943218642051a06ac1b101a913de4038b6289eb16cc5b944ef90ee2d9220ac41516d913b6000890489d729bc5b841cb8396183a241c48316dd13a62408b6e89c311fc5b744d9916e2d9a26bc8b316cd13564f48b6c861f000418744d393d62db2268c1bf1495133e4cb8b6a82f706bc0bd4417882e2db220cc41916d9107620e8b6c899b06fc26c441b88362db2265c1ad011900ce0d58032843f087c5b141b3837a06ca10dc21b16c501fe001807e898f065c5af87a0860706bc3bf429b85362d9214ec29d16c90a6614c8b64800f001c181429f853e2d921e7c3cf16d513165388b70898329d45b843d787ae2daa1e6c3cd16d512fe5848b7289772c0c5b944b791722d9a257ca6b16e1129e5858b72894b2c1c5b944a3960a2dca24fc5ab16e512660d686a4892f22ec5b3425d916a2d9a124c8b116cd0026004861a83e7144c28c8b7c81bb097406e8d371a5e34b40aa40e381c62dba06ec497049203740f98d0919e208f41f283ed046e081c207823519062e5464244978492340c68381f301bb33b406e8cee892b2d9c4598c1f116d12262ed8195033111f607380e5034511e61728053027d11ce6d888111b6511be06d8153021d11b602581a688cf2ac461a8aa8881f103c64b43f187e23f3a232c3f11f9909261248d2287db0fb466143e587ca334a231c041009e0e7a176c36306ce0d6c1768aa888c32d9405d82e5052d117e5b689151456279a22ecfa90ae23eaa1f1ced307c63b521e8c1ad07a1116670188891c0911467898a131e29034e1ce80d3073d112e72181df1c8111067088e131c0638146fb8bd71bdd10de76989a71da910ce50b8b7e886321d45b2442f96de11e45d88482885704345d7810a8853239c4584427832a1432212c3a517260e82210cb650bb602cc14b441f95820f1a209cb6d09161072110c22116c510460c9819116ca23845b143d388fe2f9423c430995b2017455442ed95b22daa162ca0f14162dfa12ac2c516e5094608a8b93022108e62ed829684132d94152829e840b1eec3e081a483bf2d9c17688e916c5075e1848b7283a70f4c5b541cf8fa21f4c0d241998ade0e420b4c7cd0f8a069208dc1431752052208cc44708862df2005c1d30822073c0cc81f11abe075c1288239001605a40ef82051a7e34b46a08ced041204646768d2d01d232fa08cccc719b6046c6768d2d199e046208dcce919ae339c67e8d0f0236349211cc23919ee09540b58d0a84a309540b582511a1e349c0058d4088230fac6c441d39b36366420881d31b1510460f88d5b05020a2c132c3eb1b0d07c613284110492349c0f882511a21104669e82491a42346469d8d2f177634b2124c1f11a1a342c10481f383b633ca0f8c1db047233e20edc2490822104c0f881f3081e076a209c3ed198910461f28cd4881f324c02d8c94881b393c0038e50800b3a2c0028e8c88173a6474d836716dd10267a084c91e7d0fce7cf85511f410fc65b88fcb07163f221f7cfeb03963fb2129cff300123fd2128c23919fa094c1f281df19b108e612883ef07da08e21f7c3e519ad0fb665f80a319810fae6be8b670faa35fa1f4ce7f068239f214bc29716c90f9e0c5822704410f9666780bd19a10f567668edf1dc23b4c76a8ec717d63af21e8c09901190f2e5b6831508390f260d481b1034d0f164d483c4878f2ac461b8aaa878b26b40d443c193921ab435243bf9f06145c7c243bd93ca2db21dcc40307f2069a01cc55100710ed65b285db076a020e5b280830166069a1dacb65031a0d821d7cf131e2a0c9450e8b6c875b2dcc5818c3b16110a861508b6487572aac6108ab2874f0e2c5b843998b5e2dca067c435019e10ea1c8c33f0a090e3e5278a5103490e365b7849287172c642e08b72871308fc12081a2870b0aec01f810e87032df417082a5053909f65d2827c86f7060c11381ec86f30a9c0c1827e86eb0aec0d3803f022d0dce120808c80bb25244a581a480b7017402d8b6286e32db44f58c2f13d90db64f38b6c86d329b45b84361854e0a7a041c297053a020c1aec2a9034d0d5e050810c86ab286450f81a886a72afc4a28aaa86a309e45cf827c869f20145b1434d8a1e2f0c284405d80ba19cc5b542fd8bae0bf21a5c94514b22aaa1a4cbc1043d0d1e1e88b6a868b36dc6e643439c060ab4702432d93de2db2195c79d10e90ca625a8b6e85f32ca417c432796c6)) (q (ReplayFast.packedGroup 6 0x119622e846487cb11741f245818cfe16022bfc67f0afd0a36219828c851f10cc798828e8d5719fc7ae46a98cfe3d7a353c6f70df20692352c6f70df20762351c19302f51a860d1869f867a10d2214c42916cd1a760ca829e8d372db40d2869912120db2089c3431c2104460898b9102211a664e389c90349115e06d814487933b4c1e48ed4889f113c22b8b7c8d2f0f8401f83a28d2b0d7c1b281a28d2720d45b2447f96de123c23f43d387a62dba348cd2f0eaa34b20edcb6d1de60c940ed468f96ca176c0ca82988d1b3e347b98f7687bf3e0c33d8f8487bb0f741ef8b7c8d17043c5cf81128d13026c154827e86af010c25083568d0f2dac76f83e28d0b2dbc247848089df071c207830b0cf910c62778c2308611a0e0e78aa88d032dbc1b1849308f50a2e55f8ab2801718e4145800b045e3672005c237001519fe7ab84e71eb118e66a881851aa5117622e8b6b1f5618e4339467d9fd2094a33dca83150206a22b9c5730ac62aca33cc337088a144a0aacd2f02aa34b233bc90b06d119d619f84b1087d015602a863d806e00ca252c63d16dd0cb65b98b3109490126604832c806b00d402480328ce72b645b1467186760c3a217c03b006502b60568640852712c421742358a0a143419b80a5034d02ae0558640840f380c4498e048367062c0d941db9dee3c1c78c416b83b605ac11a404585260114103466f9d623b1a334cf8315063e12117cdb1045e36ca22dcf1308b63c52333c50917be1432331cf671eed198605d813e8cbf17742e884a48cbb37646f0465b828e033c15d46599c06225c70243559e260d5478a4657958a2aaa32ac33d0a09194e48484ec8ca315cc5b1464f86de0dac0d1464d8576043a325c0bd0869192618181a48c8f0cf41a646458ada0022321cf0b1e39190604784ca8c7f39ac10a8e6c80af015c2fe463d891e0c02102c205155518ee7b58f7b1f1518e67d485731f5518de6f08df68c6b1abc24c46338d5612620bbc36902ee1302318c5bf093d18be5b68915164a0db2316cb650bb60654230462b936626bc5bf431b81be03840d14215842a0c6c5b6462995a22adc55946278a92010c1ce462585362f0414e462381be03842f346218682281c21a461f81a617840f4461d96ca0a9c0c483488c371f1c3e181a4890b12d406d84848c331ef43dc81a48c2f00dc1ab461583460e2430644e794ba139c5b94613949a17440eb46118302183e0c8817a8bdf037c2f7452981be14a2306c181036a05ea305c7c915b22aa2304cb65055202cc14d4607866e1782302c1df09b1180e11580410a2118065d2841a86932d9414f8bad054108765b1834904390e2e2df838b09450d5e16883568bff0c5418745fd806e03840db80328bf70cf418745f79196231c06f82b08be7093c12681a28bdf0b4404a810c8bdb077c12445eb844e08ac16345e98376092216ec2dd09b1179e27284e3034517960f28bc703cd178e0f785e1844e08ac0d345d98f7e2b141e3452981720254294438b87162dc220fc7bf083d1756168818103cd17365b98b15149a128a2e5c6fb0931170652a8a57034916ee52a85b3924213b22d8cf1d1e3e0c947838ef11ded16be5b387b5118a12da08ac1151742043a2d5cef51e1116a677a8f048b3f3b5c774426d9d5a3b0a11ec23d04d916767048e1e8b333824712459787de37ca2c9cddd1be516466ee8df887d70fac6e6425784ae36a22c6cd8f1b51162e12b8da2881b363c6d1440b87e6103470543f387de102c6fa43ef87de0fcc6ef43ef87d60fbc6e7438197a216f45b285b907010fae14283eb1b710a1612b82851b4907760d681dc84af099c12b8d90870b006c00c80db07090f2620189ab136a0fe41e443f196ce1f1c47386fd11610fb657387a487d32ce43c94281968e19e20edc1db050108d60ed8d1d046a0fb469a426783b6099c1f48d1e838b07141f84465838a1192204c40908c916267c08f908b0f3dfc7c845859f023e3a2c1cf7f1f1d16067b08f708aff3d847b7457d9e5e0a3a2bdcf111e4515e67878f228aef3c44790456b9e1e3c822b4ceef1e01159e7678ee28acb3b44771455f9d9e3b922acced11dc9155e0028eb883eb38ac0fa45559c5a07d22a9ce011c29152e6ff8e148a8f380470b45459baa37a22a0cdd71bd5002e0058dc48517002c6e142819a3a099a0edc28103b633d2140ccf11a11094e7f1825284cb3f8c7f340dd81ba36b211bc0dd1b55002e06e800b1b5d07c611b8d9281bb1504132828b050203740f88d5c8a8308dc6cb453d846e3652129cfe504a5071e7eb81c687e33f1c1f844659f8a0fc2225cfc308c9103e7e08464838b3e740e244099f3607121f2cf9707c90a467ca8290851f3cf4147428d9e760a3218ecf39063a10247a2431d863a3d42002ce7b00090a2673c8288850f39d4143426d9ce209b20face3f03e909a671e826884b738e412d423d9c6a08f2206cdf10817376c1f9cdcb07df36d41f5cda1050b095c6c642679a6608d212bc3ed07d60a141338d551a62095a1f5c3eb1b010fb668d83e999e23412103cc85040d0a4e641820684a70a4c12983ef1fe1094e1298ff885270a4c1f483ef1fdd0fa61298ff6838b07147d883f31f4d07160e28fba87cb0f947d783f31f490f960e28fb885230a447d683f31f450a460e28fb6851f0a3c2048f48851f) (q (ReplayFast.packedGroup 6 0x3b4c1dc8ed48f2302ec21a478f84b6383471140938126069a3c6c2c70cf210ec05881a68c7f2db435d878c84b718fc12d423d8c7e08f2134c63f04d1155631f855483eb18fc0fa464d810e19323c6cb6d16360db2267c3f9099d0cbe197830e8f1712845b6478981ce014c0194785807a0452394cad90e51018e0318065052d1e0e03184348f0310fc03684348eff17442ee84be87ab3b341ea477d8dea231c45e467d94a21d02046c24b016e0232228cef71e1a15ec21985830812071c33e830b081e0f947c58f7b0e261d1478e85b108a23c0a32ece11068e116432e451f8a3e14840d3477b9da626d476a45bd868638320e5c5bd039506760ce8b6c8d6f0214287419d8d6e06723a7cb6d141a1d3a387c1950e1d1de615582a516f91dde2b8875a8dcf0634373477596ca0a9c0c686e284a32dac2b78059079903c60a6825081df03c407783a28a4715c42918ab08ee7065c3ce8b630ade14123b8c56f16d51dbe2b7875a8edb02ec25a84348c7f38c416c8e2e81bb18fc06e876b1b4d037606e8dbe8ed736c46d98d9f179a36723b3c5c10c911d961d38b150831163e1d3858f097d1d8e5b387618f921caa3afc0a105a209dc5e7827487170e2c3aeca4d16e10abe0d1831b055d0cc6198830e8eb7174c16447598942010c21541dd8e3207723abc6fb0dfa06923aacb6b00b212e41e6473b845a08a45be4737949a0bec58644998d5a126206ac73700e61cec06a41e1896a07823a9cd8b028a36ec6de822f1b3a1032269c4d3042d16a678c8f1b08a23c0c2d44751814209da3a7c91300911d362488b7c8e631a64383441b96da106c5d2841c8e4b2c54253455391c60922102cac10409151e2a985471c0638146fd8def17ae37b2354c3a7162a1102253cb73094630a425345818df61bf40ec457f81c6135a147c28f0b010a1e147857e84b7096c1434237846e36fa31fc0dd1b811606354858085131aa47b64005851218fc0028eba8e3f0a2475b465185123ad2146cf2d051915c62b88b6b15ba1942383c1650e61184e0b1872489db059c52c805d042a13b221cc4e70c250ad65b285db01660ad403c84388de7270c38345df874e1bca22ecb6711ce117206ccb3116ca177c34e405581b20152310cb6f09620d6c27446118bba18822ddc9cb0b75172e41386af0b9516360da8610884f174c213440180a610021acc4e306b10efe7c18f85077e1c7a066c0cd01ea141a0a2c40b0b1902be0578144886310c45b2474b823a2df226fc4dd09be068a3a4c82909451d1e58a8b728e8b3cac14647438cda0d3a3a0c78706051c1e58d88230e0d1c9e3938b708c7b05145cc8146886710cc2bf440181b206dc31e43fd87fa10045be473f850a0fac1a2822f1b391cee033806b04f5094604d82508d573c6418ec6ab1e520c7239cc735049118963128b6480e701cc03c827a8e6f01bc03a827a8e6b20cc41881a48d1b3d8c7b38f7d0b1210240e3867d0616103c34683e48e67097461384d688033b4c2008ed48e630e3c48684ec87fb3b5476983fc8e5f3b4c5f58ed48e5b07bc5cb81ec8e572d9c1248c13096d18ce41086cf0c651ca60b48aa88e4f1e3456083688e4b0adc31a472381e6069a390cb651bda1164343cdf71c1915f6681857c8c770f94354863a87ab0f5434343e787ce2d8a338c6c90bc10d76153835c8b6b16fc2da46598a0a03442864617891e038430b444196e6174c12184f886b30c541ac867082a305440a981f305750d1e70984411bda37da0e9cb6b03a62f741a34207840e19640d4471f8a3a2df238ec3a117b60e7a38dc0b709951c6606b80d90345118e0698463034d1c5e02881a68e2b3e2c7958f7b051a1c4e3548f6a8e232f6c20c46678326199a35bc6b703511c3e2b185048e1b04fc5d78140895f0614257470b906a1c1e5988b0c8e0b1ab448681a48de72db425080a108311bae3758b708de302ec21d46ef8a92079a376c82916362c32375c4eb182e130222ac00308aa069a0f3c04303cd1ba60c885048dcf022c284442581d603cc21246e5962e2c32371cb65053e2e9c14d46e196c6087c5cc82208dbf060416882768db31b640d346dd924a141236dcb671052231424a46d987fe128401f839e8cef2dc40d285c10ced1b5636a8b668daf0b940f146d591c216ba369c18503d51b4646288cb03d11b260a18069027d1b0636081e1019e069a17ac16f02f20bd2363cebd16d63b6c76e84371d5209b2361c7c916c51b060a680b102891afe086806f021d08ee6d88db3046608ec0d346bd8986180605d843487970c5430083ca8d732c5c5b8408783ce021c0f446b584ee022413d46b382a2054c5be45ff867a17fa31cc0f7034d15f613381548a7b16fc20a449796c6062c113821e88ff2dbc3428be908fd01265b6804909a9117637a849683e318e46cf8b631b1608bc0f88da71b7510ce219857c85231174148431d88660c72205c6390a7908f631f823c850f18fc14340458c7201142058e24851318fc14445578c7e155a11bc639046d1ac631c81f084af011431c825681bb18e406e45978c7201142cb43f38c7201141f9458b808a18e42c5467f808a18e42058e1e87d718e402283ea850b18e4022828484cf18e4022826682d718e4022816a87df18e402283ef1bf1151600585448a83002c2a0440988ba10220e2c45d0389) (ReplayFast.packedGroup 6 0x38641b38fbf039a17442a78ea90d6203743f785411f262d8c6ce8da71b761fac6f3854703ea155c0848243088216b42dc8ef105c22d8c0fd8b6b0f350b866f781131c4e09a4328886112963c942498811076e3af47658559063e0b846f78e191d521a9c3fd86890d0e388c12d8eb107aa3b1c3f48efb08aa1fc476d8ed50eea0ee2170c57d081a0d142de8e2304b63ac41ea8ec70fd23bec22a87f11db63b541fe840307f20ed4170486196d61e6a084cb630f6e2dc442a836716ca07ec084485f96e617344258a4d107e20f43e48ab300ba1dc63b88b6290bb06b402e41fb89262172084cb6b0f6102062e88b71172e153c084855116ce15c40408b6f05a2124c33d8b650a52090c4308bc303f615b45e18b65048614a42e8836710c615b45e18b65048614a42e886230bce217c0194863908e17ec30a831b10be17f20fdcab309ce293442384410d2a17ec30a85fd042607ec14f826103dd2186121849316e215442b88b630f922154558836709ce17ec423831b09d212d242fc4e9042612a43a5467b89262dc42a8857110ba2d8c4318571092621745b18b710aa225244a583670d3e217c2fd8861048e19ea431cab3155a139c52787d3039e06b443182470d2a17ec33d48638b1a1a542fd88618aa22dc434f885f035a16340d1840090bf06b42f3840090bb2dc43e488e110aa25244a583670e6a09240718723896a13a234fc1cf071e2ac233dc1ad0cf6068a284c5d10d3e068a040c5d116e22e5c2a88b670ae22dac19f856f16c61f2442a8ab106ce139c1688b6f092612c44088781052a060c052872d01021422027c781009e1c8a42bcdbb0fd50ea61d4839c90ab2ab461f8aa882d30e3c0b48ab0909715443ae8ab090931a542fd472596e6293439246ab8aa22ac421c8b7088ab3d8c7818f0b0af610cc5b88ef70b623c1c3a28f6308a21c4c7c18f850cd21a3429084550d55211e0c086a28b5b16fc2d6484186ce2102422cedb0fe10ea61d4839a90870d9c2a88841900e2dba1fac3f50ef120ee206834490730d9c1494837848e092c0d1429385262dba1b3c36716dd127624e8810905f02dc21a482d979e0a62415c4b508fa0f4a413c8350e5509e613c8bbd04f5208e1a28de290431784111481b819e0d7240cc74d1021164e1a28592869f112c185429b869e0a6a3f1cde30fc5205e122824316ca20565b3876191c21d823f1cded0e4237dc3f14813962a2c3231cce2304b5024604884ca8b9310fc3c086388673091c12585a103460ce418741298b9204a421f405f80be193a169c7810529072e16981ca90230e945cb83a28a67039405b813e88f711ec5b744ef8a6613bc5b745a99f0606c47c2440f9df23c1c2d4840f1e31203e058863c901b091c306480b8eae167a404c1a50d9b1b342e5459f91ce10a4612825c84db09b42cf480789260e723a4cb7316361d22402cb670f7e20a426b48038c3a020a315ced30c563b52242c49309091ff63ce83028ff713543ca46cf90661b3a3fac6b302351fce3e2879d0cf91eee02e85b28d9f1b3c24c45b3921a293c2d9474f921a16ca317c6bb0c5d1d2e3bc829e88b7091c3a544559e263c5422d845506a906763a7819c8f6724341b645bb921a16ea3a5c18102f518c63188b72881f0c9477843a1881e0c2a081c39d0742040c3a547a585b2135a2bec7a50af911463dd84508e7f1ecc3d2873e8d1b1eec346459f9dce167a022c7a50f6601122b4cee70ad10c7e773831e84af1e9412b45978f4a1ecc2cb43f38f4a1ecc1f9467f8f4a1ecc33f43eb8f4a1ecc1f5416b8f4a05aa1a2c7b306890fbe3d987a507dd15163d9854480171ecc0058dd51bd5071e3dd81c686171eec18547f19dce3baa3f7c7b31ba51fae3d98dd08fd33b9c77643178f922afc526893f062d1f9e02e87068c5f28a431747e586022ed4241478981c6136233dc03b0f11189e01d878889df124c31344658f76119427744eb868637b20d8c51f036219ea257c18509d630fc25747e39c1e37642c947e195821efc55547df8aa207a20f3c5511582079a3edcb1501422db2387c5db0e1d162e3d987a50b1608bc1a244f796c619b456c84f68b33166412d434f832e0d3a3eacb6509122d8a3e7c55115551f365b98b170e911f2e55f8a4d1555011e0168047064d1f1e03b804b0e450d265b2819506910296052808b03dd061e0c3817d02f51f062e885db0d262dca3decebd0e5e3afa3ddcfd10bba3f4a2a0c7b31ba615021a3cdfd068d1ee60ef84d8860f2b1418347b78f9e06ec5b147b39b8e09146e4411396ca37bc6fd8112848b2d9c41b824516c91ec65b784930f5118ee78e863a84ff1c4c7bd427d84fa09fa3d7c59d047909fe1ae81a7013e09fa21ec43d175a10fa343cdd90686378434347ad813a1284088468985a21a223d5cb6f09d22fa427047a996de12e43d3c0db09d10a163d28d1902aa0a12230c5d708c10a861ae82a084cf1e94133857c8f4b33b40718cee8b7b378c6fb85bc8f47194476543bd96da28a435d83bc8c771d1431d47a181b61382382c945128e0692348cb71157e130226ac825104e0692133c26702d61a4468c40a38146028426a437196da012438283708dd3179c19f86e88f3f06141b4474d890e1d323c2c14f0f0918062ed86008f370cfc2ed86bc8f33112405885248f2b2d9c46384948f27)))) (q (q (ReplayFast.packedGroup 6 0x96419885e28703048424e877885970b2c5b780da859715c42be836716de124c39141c98b8e16e427c4007800e036c5b741218ef20fec1fa411d8fa21eec0e7403396ca0b9415e40078dd22d942e98b6f0be22d9c02a814b16e2090c1d8803316de2d9c5b885710f92001c5268866800f15c45b387c90afa0d9c5b786e9000e124c274403396c62f0c2ad811d01fe00cc3bc86e2823b2d942e98bc30486156c2f88571029615f41b380330ef21b8a07fc36706ca0d7c2d981cf035a179c30a4033890e13a407f8810800f2d9412185d30be2052c23484ad102204743bc86e30a0613f40c9830f088216e41c08b7d174e048409a80b50596001c0d1803b006607241ce43b196de2dac1ad83b1092613a2374cb6700aa2dbc2b88b710fd21ba41b384b5092613a23f4cb6b10c11cc642c88528d9f1bdc36746e98afa1f442d981cf0d4e1b3a346cb1516621cda1d8c35b076211a4408428985121a3210bc21716dd004e009800f0dd107ee0fd8b6e83bb004c00a81dc8aab057c0b38730800b155400241f583ea00122abc5550aad09960fa8556838f071c13245698fd215a2446c7e91df91fbe3f48efa846f08dc3f740dd81ba1fba134ce2904d11fae6de87ea911720ac5b7446188c22d923d3c7a716cd1fc63f88b669017202c5b34877848a135a391c72316dd21ce4398b6690bf217c5b7447988f22d9a423c23f108d210649f88408b5b16b45b943fd87fa2d9a2cfc59f16cd1d3e4e0874e8e0f057c383461382b2184a276c16509d90f2e1e58b6c90c321dc5b747f390c22d9a0e5c54f03951f9640f87f28c5f18bc5b647e38fca2dba257c4af16e11ee607187b8811b035c04645238aa2148a118c185046116f62de87e2881f103c0ed48898d2a13a2443c7c910e5220e3598456910316fc3af487f8496025413b41438576050a313c3650c4d0dce04c837290fb0934127869490f706d42ea40918152024243cc1b70cff06d40d1423d8cfe08f243bc35b0f61189e0db862690eb386431c4481852e01ac14f4217842e120239ac73516dd21ce470881d04911e8670685988b7b1e842de43f587ea0d7212dc18504ed0116022825a90db175c401486785da212c084430b8e263d9c7bd8f771f163e1c1f2830a90cb1aac42a41f183e21faa3a9c7530fd5218e25b8c1509ad1aae55f87d10fa61c1435548618dea238c1fe485f86b60a4a42ec1df096d11e637a859e88c317443b6833d096a02ec230824d049e11f423c86a08fcf1f4c3f381ce8f431e84706404f809e10fa421cb6f1077122c274480d9a32055439f444b866e144a169c33f05a504e625a813908690a2e526828a8617071414881c7089609941858252900f130c41747fb89522df23f8c81d0f4d1f6646386a709ad1e9e3ab85528d97053c115807e8b971b2c2e546538fa2073c382865283f724fc1b381fa87d30fa43ec47a188b237ba2c9c59304791dd60f7818506d11dc625a87a68de312d4378474d85ca04fa386c0bb05ca1c32030c06102191cd625a87a08e5f2ac442188548d8f0a247bd46bd81c612d41e9421980b608622cec05d10a9164e2c9859c8d130f2413646879b162d8c6cf822f107502063f8872f0d8d01560408b6700aa05bc5b843b99d8e211202ac3b9010201545b285db0ae215f449f8b6b067e1af21dcc08100aa2d9c5b78b7316ca090c2ed85710f921edc3e98b630ab615bc5e1856d04122dac49f82df080611041dc88470be216e45be8b7109520e3c0d686950e9a17ec18d84e885bf139c16f457d90aa2dc202ac08116ce01540b78b7088bf038c12443d58fc60d0c70643398b4a165413b417181c609220b7c571149a119c14587c9127e1dc202acb67010215f4201808100aa1edc2b88b7110aa24fc1b38b6b0f6101565b9808116ce15f42e8857116e22afc3448b6f00aa2d8c2b78bc316d6116c49f8ab310aa293c3e9869f035a12d40b7840106c905be0d185fb07a901565b987c90d0e119c42a816f127e0d9c1c78b6b02e212c434287a900aa117c19c83a709f11aae1c78ab28d1315c40718b6f08ee17ec3438b631786116c18d46878f9223842338855049205fc4a387348afb15c42738b71157e2acc49f8b6b0ade2d8c3e485348a8312d4417449982321492201cb730ba2075a1fcc119087d0ee61458b70876b139c16fc28b16e108265b282df04110c4e021849308060422182ce2704d107ee182831281032dc41da8b6f03f602042b8872510aa2d943db83b8876f3e0c28f8f84876b2dbc040836702110b860db861483f702042b88b71076e21543db8b6f09322dbc25a8b6f16ce15c45b883b710aa1f4c3db81fb1786174417080010e0e0d0441783d50c4e0ed440681a285c30fe43e887b71786073c35381ad07aa0b8224cc043092604242ea84038bde1a521dcc0430a520ee21fec81d118e13621fccb65048618b21eacbc306ca1a541da880c8773175434a8108876f02041b3810916dd072e2f8849103950ed62e884fb105e179a170c1ad0ba220cc24c8627017a179c40686a083f702045b88b670ae22d8c3e4885506ce2dbc084c043100d02065b385710aa22dc442f8b710aa215c404087b710aa2ac41b384e714a217ec084856f036a06dc5b5885d034504262b880810f6e362c5b3884b16e221540e48db10aa22ac42738a4f14a23dcc5b786ab0296) (ReplayFast.packedGroup 6 0x145c5be44d18196141a25ec47d09d112b618d84e884eb022c13a413f90ba04fa0e1c2b7101107060e181c0893f065c3fb81e2893b2d94172845a890b091c2c64477845e215a0a9c1530999035604d80d488cf03ac1ae445d860a07da22dcb650ba6065414b440f96ca174c34e430b90da2d92009c5d100250a36781840f0b620c74146830a83a7020c02883e103a507060e081a28857293438543d5905223140cd43c5964a1e1c3a086bb118e065c15c829e815f0534057426981b60b9405d8207896a1b020cdc4d7182a12da0bcc19b02f22aca003cb6f000d02b675e8b6b0ace157c7698ed50ef63b2c4d58651040e01567068268800f001c1b380db096a0e34274404f964a1e1c398867c800f01542b78007078a0f542b88b6700aa14c42158b7110aa2dbc0dd87d10fa60adc5e1804f0aa22acc273838f08b606b42208626809f01541ea85d10086124c168810910f614441cd837b08ee11c434a804f049602b430344419092068a215cb6b0ae22d9c1e283d50a6201545b8886510aa10ac0d681bb09ce2f0c22d8b6f096a036c2498888886f05ac1338d190fe6340a1e2c57116ce2dcc1ea8531000e27244e381cf10aa2dc2003c3d5000e0f120fbc65103ed10ae55f893f15650fee37a83fc87ab2dbc06d8536821f010c249810e877b27244e381cf07790ea64e489c7039e0ea2039c073034d0f165b2872516e10a166818284877b2bf455443a995fa119a1c0cc3907790a2e76f856882e724fc145414b8296165c0b9430d886e3aa20b9c4590f5d05a616886ee80ab2d8c5b2857116ce0c341c08055106220cc3e481690bf22dba0b4c57d06ce01745b587b080ab01545b18b6516ce23842b881690ac21f245b88173035e2944233852316de1d8418941738afa0bd41244169861a0e045b18b6516ce23842b8805516d62dbc2fc87c9049205cc2be8367127e25244a581090aa205a45b8438196de036c29b437186c61212196c6a707f90c365b18b6516ce238402a8b731392271c41a8b6f0c360c340b884930c410c3602a8b7313922d8c5b389c70c362d9441a857116d60c345b78b6311c205c424984b50f550c364258043108221545b842cb8926188202ac05516e60b2c5b8405580aa0b2c5b84055861a01545b2832d106a2d9a187cb6b1d7e0f8c1dc430d962a2dc217fc4b501b61eaa02acb6700aa0bfc5b98b630ac22dac277831716e1094e362830c838f071c12941478162051a12ac25516cd0bfe5b880498092158c165c0490a5e01242b08b6b000e2d8c1658b67062e100a178c71f1d95093e127852a85bf186c32442cb89de0122162c0d707a90af63908638855718c45fa82fe854b2fd424f425f949e1d3a12ac16b04ce346468188c708b9084e168825f085508260b5840c83ef3b2c0e4cedf0fdd040e24587e280932d9c2b8804902062dac49f82df02de001c201419d81b60c02081c56f000e2d9c2b88b630f9220e442a40ff8086124c08640498ae201540218b6716de124c0248b15149a084c3858b6b0e5e1f245b1855b0ada2f0c3e48b6316ca174c0e580ff03ed012602a857100862d9c0ce8b6b02062dbc0248007035a09543db87c916c6156c2b68bc30392188c22d831b0d2a082212ac4930ae2215406d836708f50826187850103ad07260e581c8833b2dbc2498b67008615c4003856f07522d8c2a887c91562139c201404996ce010c2b88055000e06740248b6f16d6124c104419d96ce010c02a8571000e2dbc0ce8b6f09262d9c02180070ade0ea45b185510f9214d42738402833b2dac08186cf0339084e2b882098ade0ea45b187c9109506760218571033a139c27184fd09ca1cbc1c086c2833b2d94121825482070474109404987f62c54526870b16ca174c5b781cb048601243e887d30f92073c35382fb16c60f042ad856d1786082407f80bd078a1892024cb15149a1c2c5b2824316de072c1fd85d30ae221544258ab106ce252c17d873708820fec17d8b650486072c2e9804909c613f4272847d0dc60f4c15582a5097a040c01d81a3057a077c3b1404987f62c5439b8b2d05f62adc55e8b650486174c52685b50e56236c17882c5144628dc29c804906e229a4181879705960672220cb630ab615b45e18209078a03640ef872a878b0aac090881885970f1416543fb929216ea1fac81d0ef9001e298800687ab02dc0a343b59bb237842c883d487633c3478e423d86820d320bfc8290d4a1e520a5cdd907e61ebc275823c800f2dc402a8b67000e2dbc0bf816f0be215c40a583b10d561f245b18bc30ab61edc3e48b630392036a1d8cabf0ae22ab41b3893f16d61ec21c0cb650c4e068c019c24f00650b2e3b484d084b320743b0417f945224540b7857102fe1aac3e486cf0d5a2d8c5b2856f16d624fc1da825882ff28a448a8abf08ce2ab4273817f128e1a7c36786ad05950db62df844085972d9412cc4410d5216fc1b6421390aa1cbc4a5838e83ef2d9412183810dc5001e5b3805502962dc416882cb0f6e1f245b18bc30ade156c5b5811d035a2dbc2f881f7000e01545b382cb0f922d8c2b78b6b16e204740b28b6f0be2156c5e187b70fa6052c34681c908ee19ec08441f796ca174c07f824307020a7c0fb82130e5a17f40c085e70bf6068a0e4c493035a0b4402186bf021a1a2c35986270bce116c0e486950346)) (q (ReplayFast.packedGroup 6 0x1bfa0e9c1d316d50f1641283c4880f16f45b3425b880e096a027c81f009d06760ce8b6e87d7238c275404587d601122c6c58d16cd14e629c8b6e8a07140c5b3432d865a2d9a367c82b16dd18c63188b6c8c0f181c5b743b5876a2d8a265c24b099506260c48b6287ab0f545b342ab85562dca366c10316dd05fe0bf8b6687eb238c1fa46c5910e2d9a12cc25916cd0db61b68b728d87152442546a389ca093435146c196e612fc61e84a28c9319245b340a981ae02a235bc73316cd015e1b780568337066c5b346ad938a1b3a1ffc9c50d990fe61ff813c83ab1fec1fc409f813e0752355cb671052231c0cd42a196ca0e2415045d5808617522f7c87b0bde068a354cb6d0632111420d42c98ae2176c164469f874e2c5c3ed86de8547206c151443d858e10f21ebca4d0b7100c61eb803107991a3652687cc880b1a345b642d396d60b4c19f83d6865f15c4558407180e22db216bc29505ad024e110802f01250b5e5b582d7173a0f5a12dc215080a096c1b4429986220cba038c5bf04862db4050841508321ad407580d480cf01c403382988d3b08543cf469390522c5c25f411580860452346c3150829154e5b381cf106a038c2a9467d904e2d9a33dc4b900b21b2204bcb6d091e025c20a466796da16fc20a43fb87f62d9a32ecb67118e13540cd44bd96de12e425e46578682141a017c221005e078a324c25d184a092224fc49f0c832f1c10d463981c613a2318c09f0c2b112420c4607891e1ea21bcc245106a20a41bc8b64879f2dac2b78059079e0942150c2a116c9093e04b824e8c03179c19ac3350edd178e3df86568b830e9c2df84be8b77077c1728b670d261caa2dccabf075516665b386f50f290ffe42b84730ea50fde35b85048663174c33342d58bf22dba11ac2d5044200bc11a42a986220cc2022c0450c710a362c1828c854f20a43724121854e0aa409083f707fe069a289c2d10ea1126e5b185e1034e062c3704477832a0b941514115810e0aec08a4189844e062411040a9815219020a3c14d028d11c632c81a688d717843684469844e08ac2f083370b31077605b81dc85bf20a40d285c10f0e0b7a227cb67117e236426c443196ca238c218442585a20d7406a818306a10f3e5f183ce8217027424d815d0215105e03b806908750c4e40f87fc83ab2db43888416827b102c5b18d9f1b4e11da09dcde1022637f432e408f81c60bca037cb6f011e270c5b7883516e2293461d877f00de12d42dc89c71392073c1e3841f157e154409d83c7157e107c2a88b6f0316089c37088e106120bb40b881af0ffa13a436983950e560c4a09dc13b00360cdc2a085130b92141c0c88695084904ee09d89c316de12d4058852500ee036c31e413b8c06069a047cb6b067e0d6c3aa406f96e229342dc89c71392073c5b7883511c605c40378337067e2dac1e3841f0aa204ec2a881d50b7901be5b8806f0316270c5b78835149a30ec3bf85b9027a2dc44e18b6f106a293461d877f138e27240e788e302e216e404783c7083e2afc2a8844f08d211c42dd444f96de270c21f80eb01e6109423580430735023e5b584b10cea0d6c047413d827a29344e389c9039e270c41a83c7083e2afc2a8844f106a271c4e481cf16de238c0b8846908e216ea227c781027504f65b584b106b6181c38b83cc827717842de408f81e60f5a037cb71149a16e44e389c9039e30ec41a877f0c2a270c5b7883516e2293461d877f138e27240e788e302e216e430083c7083e2afc2a885bd044e08ac037822b044e238c0b8813b027a16ec3d3872b08e206bc07f85c90d2a0cdc04785e080df113c25985c903361cac19b82d900de1782227cb6f16e216e45268601083e20d44e489c7039e0f1c2a885bd045608b411385e3138630ec3bf88e302e218c425484870b920cdc2f0844f087601a4033872b022118c65b78b710b722934300841f106a27244e381cf078e15442de85e311c605c40f985e103361cac16c806e8c2b18544e18b6f106a293461d877f0b72271c4e481cf0c0e2dac1e3841f0aa216f45b785b9149a270c41a8c3b0efe181c5b589c71392073c1e388e302e2075230ac507066e0cfc5b583c7083e15442f085bc83ab066c39582d903a9181e258833f0f0107560f381d509261afa037c0ff00de043a300cb6f106a271c4e481cf11c605c45b584b106b613a424945e3878e107c2a882290b7b066c16c804303d116ee0cd872b05b216ea2dccb6f0b7212d22ddc0430d7e187a2dccb6f01b61eac24945b58b921d743bf45b38162149403b81408b3317241a6404584ce102c6d388571bc60fbc2de804489bb0cf426e870e8b230cf4300446587ca11920f5c39503d516360e787328afb2d8c11086590bc11586115803d0ee914760a6880e816b02d43a644eb903a17a2265c09909950216053808505310fce28e8b6e876b08ac028821c868b02841688758808b099c2058da710ae10341a283b51bb20fcc02284eb0b31145e5b98b150ac1074e30e851703a508e65b28195047115862e084a2812302440d1455f84862d92048c8370e32024224fc1df093d14e6249831b0c4114c616880fe8a5f02e422d451787b6145a295c31f0ad50f6619a83db07b1147618d83008a2f0ccc1eb40d586ba03540d34503919a13f2280c2e516c913f635384d689a303b426844ef8a3a) (q (ReplayFast.packedGroup 6 0x1b9c216829a80532d9c4e389c9039e2bf4012805f05aa0f1c2a88b0116de168c37a808301c608145b88abf00861794249810f0d7e074c04581c3011e0d940db8029085d074e57e8b6716021bd44e389c9039e009402f82d5078e15445b7808301c6010c24986bf0b4617441028647069a0cdc2f08407036e17ba0e1c35f053211b41cf408f892617ba02fcb670dea038c0d78b6f00be0d7c2fc84fe81070b640cd406b86ca1eea02fc0e316de11ec249402596d6270c5b3820515fa2c044e489c7039e01ac0e189c316022bf41028b67138e27240e7806b16de2dac2588025035e056c4e18b0115fa08145b389c71392073c041806b0ba22dbc5b584b1067e10d42d285a30b2a0b5443183a905b215c4187850f07ee065c2e481630062017c13b4025811e136c5b887cb02de00920e1c69903860fc43d387d48387136c3b08b70804b00940fd408f96de12c41ad82f3011e154c3c187d481072d9c4e389c30ba22dbc5b584b1067e10d405e8af90106080c2d181d309122d8c0e182ca81072d9c4e389c9039e2c0434c80830b460fc43f887d484072dbc149835a83a72d943b9843081072dbc149835a80d72dbc0e58b6b09620d6c23a81df11c6239c5b28b630bae090c30e830b03a601ac16b85230aea0ccc04186030082080c1cf447596de1da43bd42038962121c0e9855d04061d2a1d2c1cb0bae17d423a8121073e0e9402080cb01051f962f385fa8faf21f43e24205840a2dbc06d81af09261c8c30cc08d0d2908165b780db0a6e2dbc25a89c713922d9c30c8afd05aa08143f68aab09261d9a102c2d5138e2c044e48b670c322bf426b82f5040a2dc23e2c52f0d291f0675e8ec701011eee247835f00860aba3d7c8c5100902d625c80b4893f2d8c0ef8197093d1c9e470867c8dbf02842df82468d3f1f6c34f878b0345091e12386de8bc71c142f146ed8b460c0205ac05901691ae61b3893f0c0e2daa325c51305a2060c0d382bb0c95173e5b684a10d72105410a872689c31a6437642cb85962dba004c2eb0b9e17d4004448d96de17c424684e08f530d9c3874323809a0c8a3bbc367071a1c8a339c7770ce519063df83d487232d8c2b781950f520b9402c8640861f17441c84081861e020442247ad8162105c31e430b87b60f8418546d78dae2db23d5cb6d0dae20da3c5c78b08091ea65b180590ade0dba3cbc56f04150e4e1c983950bc90cee19d876e8f2b0f1c5558367041517e604a85308a870d8c2fc85428f072d9c3e2883d08511df641a87c911c21da43bdc4930c411da60718248887f0b1c0d38337087d1d9e1b384e8855b224c1568b648ec715c42b188548eb72d942b88ad916c60b9424e8195026e1c8632081e28e2f060c38b46d789421d3a105cb6b0962082a34ec0a10ce3053c325c03d022d133626687788c6b29341e3447396c63674239859c887704ec182429d85ca10ea04fc2c7013e069a035cb65016601ac14e45658b92143a068cb63084e1d6c0688092890b139424243f3891e0fca2acc5590aca1ef476546258ba21e32206c26708190416082811a8c3717c42fa8b7c86df2d8c0ca86d682930d9c55f8ab315b22dbc1b78b6a80db01b40a441f983f219c2065c0cb01d610fa2cecda710ad13fe5b7869509ef124c1f944c5898a2dc221dc72110e91076327860681db2db40d382c7066e1074076834c8467154434e41e58bca079411984f688432d9c36287e515b21f2437d859c879b054431e429b8c4a0a6a17fc2ff16dd070e5b3882911ce038c23a817107e21f0c30d81c30d32192c31a40138ade004a15ac42109fe0ad203ccdfb1c2100965b5833f0ba21e0c012406b80d601e421d402589ca179c015802507991ace56c86b28ec3073c38287ca8ebb20d425f4759874e1f6c20a46eb8f821dfa049cb65032a00bc207845b00d6024a25dc041045607a214bcb65032a116c14b85dd097512be25786eb098215442f240d996c6177406c829700d615f2306c18f0c191d562a88ac10c0508d61ed82348ea31544021839c8e9f2db405085bf08091d3638283d68e8715c40f144c58982306426246ff863220422c7c6ff16e50b5e5b5835b05ad03262ee858e8057032401581a28d671d0c5b145158962120a144c745063a0a3c144415182a2145428d86b28c2b2db404e86148a5f14bc5b24029836e00a4369473985b2010c086418d831a143221bc4370d0d1cce1b18b6e846b0c641d141c196c606542b184dd0166070411a47318bb61a82369c03b0da6118c0f446918a3e1a42164cad916c60cf4164472f91c21ce238bc24306a11bfe52686fe8e2305343d6470f96de12d442144fd89fa2d9a049c0930316069a0b4c1b902d11c2e2e886788a2f2dcc4e3851683c302dc0f046ff962e1b02377c04d02350dde1bb840084a32dac261833f04a118ee3db857118420ed2034c0690c4915ee06d868a8abf20b414b4451863a0c9478c43558af610cc2c18ef116da11442048845038e1dec1d083550c750e66598855e84bf252412f42a596e60a941cc455f93862934409430b8abe0c2a201cb7309b617e4201422585ca0164112416382ce058c0c2876716e11ba625a86388dcb2dcc34c8748892b125426b84d916c6077c02c81bb03c51b4e01d8086846f08dc6d880dd0d62362c5e58db28da32d8c0dd87d68b7b177459b44eb81c6) (ReplayFast.packedGroup 6 0x22c6cf823700c603440028e190609076604581c2823f07c46cf82370226034408f86868257022c0e1808b1b3e08dc0958d0304ce04f403181d916ce022c6cf812b1a062d8c0aa858b0c8234620ecc0d1000a3864182412b825620a45b3412b811604ac0e141d38d2a1c3a0e1cd9f046e07c40318e1903ea0c14089843701a104ae09587bf16cd04ae0958b66838312d4386417f96d60d6c105412b813a3aa40958ac50696296c281412b8bb22dbc5b5849301b61882087c9cd0c65022e04e8ea916ce3864414810f0f6a231412a840b01ba05fc0e08b6f16ce043c3da882901b60d8c12a840b01ba38642d786d50db6022c37c86f703ea0c1408984730fee0764166812b05aa1b943878b6c82ff190417788e1011607d4182811307f211cc02f88011a0605fc18341c196ce20a408787b504aa102c06e8e191a060f5436a805f01160fe40e0412b96de0d8c06d84930601043e5b38829021e1d4c0b582671a321664681410f8386362c35880dd1c320274754806303ea0c1408980d1021e038c362410f83a60b440878b6710521662087c73316de124c087812b09d1074e5b388e11b1634640aa873f1a062dbc1b180db16ce231c41484d90e561c2437c86f70e061f0c5b88b170e1e1a6a0e1cd8b0d6203745b388291c32027475487c904aa1d4c03181f5060a044c068881511c221cc68184b701c62144427884d06ae20345b387c910e620a41f885810df60c4c382869b12ba0eaa094c547025107060fa81130609062e49f860a828703440318141860a07d2094c43b03e9044e6f38112813b02746c586b101ba05040948e1904c905060458e1904c904a604e8d8b0d620374031875302d634641338d0303e223bc00585471bca0fec6ec409d813a037411b840b1b3e05ac1338d191a062d9c3da86f511ce233412e409d801602746f285471c320992092c16b0815047e0b582671a320fd468140d19bce378c1a340b1949a107a04ecdd916ce38641328063011602740b582671a32340c47183fa813b2d9c6ec881d0daa04f203ccb651bda116403c4093829a027408b408b9bde2d9400583430a95018e0058de70a8d017e68c815504ad009615d81168047238c1fd400980120b545b7837080132d9c02f89c316de12d457c8afd160230ec4e489c7039e1bac05889c7139230ec4e18b0115fa017c37581cf16de12d457c80090e520c241b38093067a018c24984e88013270c5b78023096a00243d68781067a018a004c05f138e27240e78b71004a023c00485a309c6222a004c9c9004a017c4e381cf16e2023c01189c316de189c25a808b001215b42ad820d0a6611040d180c30c8e04a40e580db0fe900265b784b50012006400d804d01b6050a004cb6f0c4e12d4004818b0402069c29980cb088100265b784b50012189c32a850d00c61b3c0d185f1016e0f32045c9c316de12d423489c9004a017c4e381cf16e2023c5808c3b064e0134068804d13862dbc25a846915fa017c4e389c9039e0f1c3138551040a2c0461d876306ce047c00a833d0c8e17ec28485b5025a022c0f58766823f270c5b78bc30ec6189c01284b5040a018c36781a30ece169405b8511072a0a8c00340d187ce126c19b85b5069902c65b1872906120d9c0d78093067a11f424984e8812712d43b6843516ca02f4470832a811f06bc0c881b509ca01743b1857c80c7121423e405f96de270c5b38b6b06b61e6c1288b650efa2d8a01dc0b1082e0502012c9c316ce2c040ef89c7139200940e782490ba212dc16c80e30e562dbc01184b515fa00ec2d185f50be2124c08787230ece049408f815105da0ef432d8b630ae2062c174403b96ce2c040ef89c71392073c12480e30a6d00a60ff82e8804b077c58082d5004a09240718536804b2d9c4e489c7039d008e58089c9138e2d9c0e780230eae00940ef8248804f0334268839a804b008c34c81ab004a272402e8b67138e073c58083f10f4e2d8c5b28027005217cc26e82c9077900a6011869903562d9c4e389c9039e2c043d383f116c6009c5b2802500ba1744297845b03820ef42b882c90cfe0342013c5a70a5e179a011cb67138e27240e78025138617441028afd16022dbc0d780290046168c2d384db16e20f1c2a88abf004e2d9c4e389c9039e00a458081df0491009e3c1824903362d8c47182d916ca14bc1a487d7056a179c0db803b0da607a42438491045a1de4259864480472d9c4e389c9039e009457e80230aa20f1c2a4402380522d9c4e389c9039e2c04011842916c5008e5b784b5004e00a45b389c71392270c1028b01039e0f4c2a98b650bda06541e981af0ba22dbc03187d709061e9417e82430c120a7c23482610bca07b41c980230fca0b82013c029035e2d9c4e389c9039e00944e185d11602169416a82490f06077c4718b6316ca116c059802700522dbc3c18b6316ce2c044e389c9039e09244718b65032a16940ef845b069217c42fa85d1095210b4282855b0ef1009e234805f16c62d940ca852f0ba215c416486590436009c049405f87520e345b285a506922dbc0d785d10f8a13a41b083a4804f009c0d1402996ce271c4e481cf004a17441028afd16022dbc07186f5182a020c02f85a50b460b541e3855100522d8c359866d15b2182c3ce83a906ce0e343b38b650086043c35f839f01a6012c0d381e50112))))) (q (q (q (ReplayFast.packedGroup 6 0x51c23487c9064e0b8c17581df054e3e4c31481bf0926071419b80d9069907163e987c900b6051c4148b170cbe189c24984e906be0e4c27581cf0e021c1c1408341043220bc0018395034506fe79281110c5a2ca45978f7310523c0c16e844f09b2232417c862b075e06fc12b856b077e3c2c21985831e3a1d143898f7b1f160f940e281c7069e0a447c38f771ece0c7478c8f071dee3bc438587850d0a069c0c3806a87332dbc0fe8551008614421cac187034d0e4e0d681a30302183a1c0c7c110c10dce58b865f096a006c01083370b6a0d3403a437183761caa156ce05055a380a00cc01700321e4a199c4b501b6010c34a80b706650d8641489c713921a640e7874086ab072418680f88697386415e42df8ff219ac16f434996e620a42c742539d6201920cbc19716c904465b581110025065e2d483df0456065c442825281db1854076433d80d617f42ff81a2866717dc09f432b96de124c39a4329862a07aa191c6cb09350c3e5b684a1090a02843a7831b0a610a5e2b184db052d0b0e4c3899115650ae652686f2852f06e414b42ab8f2e2daa0cbc05b032e1fe410f4265896a08b20c6c24f031909460dd8648845b0b94330410f9e163b1c1aa406592f62644087405580ca116402a406590460192111c76303e507de23e80b50345074e37c86f7071d05b649f87ca829b2afc1c78aaa823b178423e867a820b25ec4c8810482372d943ec8a5103ed043e76a810e82030ae4121840e81f33ac413240e7833a0b0a047c1bb033500ee39e805b16e2023c2c7813d16e6293458b84bf0ffe2dbc25a81df0bba00ec29988c701ce2db433c85e1064e06ec0da857f03a5039e46386bb138e27240e7810316ca013c27e408f823a023c0dd80e716de016c0ef87ff064e016c2f885f5045a2db42f58b6d01f2036c3fa811b0b6e040420c411d811e05b40738b6f0bea17c402d81df16e21ffc0dd84b50a66004c2e8832701ee04742d9814c823b1f4435682b70239023e5b887ff03be231c02d857f09ae1bdc1118b71118e2dbc26b86f90dee0e3c02d810316ca077c25a857f0d9214cc3ff86bb164a013c3ec80010c4e068c00986eb011d088e5b68b6f096a1b2429980130ba2023c0e941d7832a15bc0f9410f9d7a0ee2081c0bb061e135a009c01316d5039e39e80e716da2dbc3ff81df00b612d4081853306be0d9434a81df096a2db424586bd118e10445b880f70d520aac08785b309ae17840dd8222821f231c58b810f0856272c2c6401384a2004c32740e796de077c463805b16e20ca447186bd096a14cc1e980e706462dcc2e885e703ad0ca60ef80f68647238c59287ff03be016c1cc8a4d09ae16cc3bf81bb02da1f4419386e50bce11a2132c23704c9040e0818b6e862f11a419341f784860f12082ced51d7a07da07cc0f902090c4e471848086232dac19f84c3079d0c3e0718329027d0c2e00d80190576036c1914309807a2dc418b8abf16c608ac2f281ef0a5a06ec1e3430789ce149c2a883c685fb0eb40048b0c85e72d946f783430b250bbe050853c85c3068c2f3817b041b083417440758a82189c2f3406980ea01a216bc7d1155501fe115805100fd0aae5b9883705550b3605b83d0856b141c5fa850a84eb029c13a429f8ade016425c83d88527185c14942978a92150a145c28b052e097214dcb6f0c461bb214cc33f0bb6130c3c842658392099414bc7bd1d8d0a4e29481a284ef15c456c8b6305ca065402681f284e71b0c38e426b829e1bba07bcb65017618b45e7868e81b303dc06c4145828a215c3f5876b081909365b387c90b3d04361358273021907ce3908b62833b14a434a4159845e215a0a9c4ad16dd05362f0844b0bc21134229873a8223174419f880681eb2dcc2e885ac81b307cc07a815280cb2d946f783431bee0152024cb6316ca272409e8049049a18b2024cb630c4e2d940d681a302222d8c4e4813d035a1a545b28829162e174c526815902ca1cdc357804913921bdc1e080bd13ee12742d287e30d9a134a024c06501b20122088c4b50b2103665b186270926036c5b2819505ca1a540d1819d09d20c442d28297090204d4410406783021a8a032c1ad16c62d945b786270bce0654172806510fa0362032cb65035a2d8c17281950802179c5b7857d0926036c0a6806702210186032806082d705ac42b87eb0ed60822133cb6d122a2c941c0862e8253151409441418016082c2a380790281036659880d884cb3b843f742619dc2223212ecee10ad1095e76f888c84ab1c7c2ac42378e3e3b3210dc6510ab1037606e8de4841703746f3400b81ba002a102c73f1bc5051613381448407099c205416b82d605120fec5350f29027e04f8b6c83f70fcc5b741f983fa07e20c6c41d16dd02165b280850319058e0ad816283eb1cbc5b341ed8f921c9a0f5cabf0ea10796463873883b31a4c5b941c3962a1d620a1c1650a2d04f63468b72825703941b94113847e1832068cd1902aa0fba045c7c908f1018e095808b16c6018c52d8aa514b2367c11b8b67105238640e185030c82340c68c826702aa04f42c5814280c7076403187bf16cd018e5b381d90116367c11b8b63105223140f2813d00c6379c0688e190f5e0bbc32081f51a320c140aa811300f2162c437886b1a060b3437c84e116da02842e085ce83cb05ac3208d1881a3) (ReplayFast.packedGroup 6 0x6440664013802629345b8401385a2010c5b88b6516d6001c5b7801316da01ec1f581b7037606d4071816d0c6a01ac2a882b280f7004c5b68b6516d6001c5b8842110522c5c3bf8b6f01b61ea438886790051004e00380130f7e0f5203ac9c90b95004e0038b6b16ca004c032c3eb0b0206ec1e3855110522dbc071808f05b2010c2f2826f01fd004e5b28b6b000e2dc4210801280b72dbc249882911c6066c041845f0c6a079413781e680771f7c3ba401396de036c25a882916362dc452682fd0efe2d94249803b0012172c009805f06821e0402d401380862dbc24980db010618d41c285510026193202fc7d10fcd016e25a83410c2204e403a8137062d01567598ec7010100ee5268749138e27243b3805507a5001e003834516d9001e5b8800716de036c25a849316d602c40218627037618d42a884e906be17ba003cb711636340c101805f1a32056410580791c320c145b780db096a124c03181551d7a2dac6f68b6510523c0c0588a4d1b161dfc1178205057a09541788f2507a613a41b3860b1b3e052c75987c105163b1c1308f0b0af216c43a2828f1ec6016c2d185a5000e006c009400786be036c25a851d1ee63e4c0038627096a01340a782c502f6068a003c3b709360a34003816f06fa00ea02dc749138e272402ac06f039e1d8a01dcea91da609b2009c4b50042032c19b80070b9201d428740059052004c002803b118e1bd426c4019896a1e32002c013000a1efc1ea400596de016c5b88a4d00320b44002401983fa1544021801316de20a404185e501b609bc07f400b89260c541574005800a2dbc5b88a4d10522c5c3bf805b00161f240dd836f09f61db2005c05b16e20cac5268829162e1dfc0dd87c901a22dbc5b6848f000a010c00c8571001604f402a80d116da016c5b78005037606b4423833c80ab073c0bc855103ce021c25d827101d900660ca8b6d043a125c0f182e90cb208ac07682e702461784099810b0e75002e5b780d1061d001668182031b160514105822f0f92367c2068823068e002c2a38ded1bee0154002801316ca238c0688b6d064a3bcc0dd8b71149a20a458b877f06563d8c7b98b6f00b63c0c1a580ad04aa199418f856b00322afc0b782c3032e3af417883551e163c741438583022216542d18497015a2db424780ed04560c2425d821f00f60e5c04b833c803303445b683251e063bcc6818d8b028a1f246cf840d045e080c1058823068e37b46fb80550016151c0028b6f0696095418f856b0026016c056866516ca238c0dd8b7106563d8c7b988291f263aa407c8f0b1e3a0a1c00c85a31f7a3c943a287131ef616242328f8b1f0613c40cb401981a22db41928f031de6340c6c581450f92367c206822f0406082c41183471bda37dc02a800b0a8e00145b7834b04aa0c7c2b58f631d5203e47858f1d050e3ac4009805b015a19940dd87d116e229347b98f9300ca2db41928f031de6340c0a28d9f081a08bc101820b10460d1c6f68df700aa002c2a380050696095418f856b1d5203e47858f1d050e3ac44148b170efe3dcc0d6833d0322066475e8ec71e4a1d143898f7b0b120c3c7de828908ca076c00c8f8a80cb017479287450e263dec2c4830f1f7a0a2423281db1f1601942d48105156504467c98fbd08ca3c9438a4019908a00642d440d18fa61f445b8832b149a034437285a50c5904162a884ba81a32dc419587d30fa2293437285a30d3220a458b81bb0efe2dbc00985cb039e0b445b8890d149a016c02184af015a034425d85510ac10346332805d036208f42aa40ad96d615bc0bf401380b62dbc00987bf16e22b0452681fc80272dbc25a805b10520444009879916e22c5c526877f0cf2178452684b51052036c34283330f520bb40c881b50ec61b82009c111045e362c5b78f730026016c4148b6d1de200244e389c91f7a2dc452681fd157e3aa418882df1b3e047c056803b0e5502b668c816b0412208c092800b0416151c2ab831116e23c9425a805b1f26340c0aa81c101b6124c16580d116ca37b43b38055015a11642cb8855020a0c7c3d0825308a904463e980130fa21a645b687c900b62dbc4148111118e00ec3c4826516ca06ec25a879916e22c5c526877f0cf20ff417a80d98bc21a1402180d90a2104463e4801316de12d43e987d10d322db43cc81bb1052036c247876716e22c5c526877f0cf20b44014ca4d0f0a126c2b985510229004e01487bf118a016c414857f16de12d409f80b716e202c452680130f9900a6414802900761cac02d8829005200ec1958b6f1052231c3c484b5045a1f243e88b65028e2dc441488c70f1212d41b88b17149a1f3432f85a302220dcc234832d1292124c02184e90a2203662a8837f0ae60c8a014c32b00b62dc452687cd0b4606fc06c81bb036a2dbc25a85f50be2124c27483670d2a1d8c05b8533079a00a206cc1bf01b212d45b741bf81b62dba06cc32b16e229343e685a50b4603645b681dd16de1a1434a817b832206040bd40d986562dc452687cd0b4620a458b865f00b6051c234839906562dc452687cd0b4620a458b865f00b6051c2348d19024a362c0b5820b02aa340c10283470016151c142822f0e1a37b46fb8055000a16943168f630f92367c193829d1c3209540a58eb3046e0a2c5b785f107021ddc52687cd0222016c4148b170cbe)) (q (ReplayFast.packedGroup 6 0x2e00388290d56002a00dc48b0086020c35f80da8017176c041800b178e17845b8831902da18d42a8806a8017020c021848b032a006c071845f01c2037c2f688e7004206d40058695004e2dc200dc01b0c6a2dc2013c1eb0c6900860f482210ae21b0a00dc0430562122c2a881e9036e06d4005869503d62dc2002c00700562dbc2ed8005002e007400c4005905200a401d86f5000e231c30287c9037600ac5b780050aa215342a78b71149a006c2b987a88037176c0ca8221005e0f9c11485e1066e141c022843c800b010c414802900761bd400388c70c0a06ec3e4802b16de122c2ed819516d600145b88b17149a009c2b8816f0092006c0108337063210f4420839b0992133a024c0430bc21442013cb710916088401785eb0bc20cdc18c80270a0e1a4448a841a80772dbc01d80da808b146425981d480770d5c0154029800e00a45b784b5017616443df8829118a040c2ed804d032a0b94029803a80532dc45268029118e00ac5b5882900921f24022860a80932dbc3138007017612d42c88029118e0b942ed819510520124313802b000e02ec25a85250bd616442ed82e5032a06ec193804d00750126081804d007501162bf87a880770e241514029800e02ec172802b0bb62dac33c8b6f091e12d406d876d04d21d9c29287ad0b22111c01d80db05ca1f240dd81890ada156c44182db00522dc201dc03b09ce13ec30583e7036a0a4a01dc0bb05ca176c4148b71149a1d8c305804307ce021443c824f0bee076443784b680572dac01580b116e100ae5b6800716d620a45b8802b118e2dbc02f803b00ce1bd426b403b96da2dbc4148b1b149a0bf409e86ab032a1184437867c80572db44148b1b16e2293417e8b6b000e00ec5b78045138e27240e7808302da18d42a88043092600ac5b88b6b16da01144e489c7039e18d402188290076020c2a885e516de038c13780fe805700ac05c80b300920d9c02e88410c3e14ec10a83eb0bd212bc12688eb034205d403284c68093124c02185510106176c0ca8763004e17840f4808f036a21e402d8695009100ae5b88635105205b452685db032a17b4015805d0a7621c42af402b8bda124c02185510106176c0ca8763004e00ac1f581b7036a08e403086950346018c0f5402b8ec6010c2a885e503d201d403e85e10d7e037c18d802b009101d630585db032a15f435f80da80cf231c17288291636293417e85db032a040c05d84b50c4e0134067859109ae1be41b088710541017e5b68b6f10522c6c5b88a4d05fa001c3e887d303761a643728067017612d431386110e6206b402f406587da2cec2de4063818e1952024c0c703d5011600380bb16d600ec5b78b7110520124041819b0c6a154402184930bca0114071826f03c901160038045009220a42ed81950bda157a02dc5db032a1d8c03c865910f211aa024cb7116d601245b6805f06822dbc00385db0ed901265b6804516e206ec3e48b6f009101165b5803b16e2019402d8b6d16e2001c01d807516d62dbc2ed805f06821db201dcd8b0d62340c0a2820b16e229347b1822f1de22db400385db1ee63af45b58f931e06346417280bb02aa08141a3803b0012271c4e48b6f1e4a3ef40e784b501b60c2c134816d00f602bc0de8ea90c160edc0318d9f1c320114182825505e20d54758831f021d00ee5b68b6b16e204f400380bb05ca20a458d8a4d05fa176c0ca8b6f038212d406d82690b22014c3088457044e17cc23b80a701120b840d6871b00be00ea03dc38d0ecd01e600082c90d0500ee07e80fb0bca07bc183820c802712c4342400796de001c06d82ca800f2dac00380b116e1001e0038a4d16e1001e5b280070026238c1fd40139b161ac468c816b041601e40098b6d064a3bcc1178007118e3dcc75e8b6b16ca20a47c98f031c3209640a083051b3e082441182bd04aa0bc418f83550ad63c2c78e8b6f091612d43cc8f63050e3c943a287131ef6162401d8371037606d40ef84d701c61ba434a80b703c20edc7c5846509963ef201dc01316da0c947818ef31b161ac468c816b041601e470c8305028208bc0038b6504b2367c1048823057a095418f856b16d63af417883551e163c747b1828716e23c943a287131ee63dec2c48b6f096a1e644148b170efe19e42f088c71f2602040098b6d000e2d9412c8b7116de20a458b877f0cf2189c463803b00f62db425a87990cf2178400388c7105203943dc8327025a1214350407b96da12d43cc8b6504b2123438783d30b4616942fa807b0c4a126c0c3855b0d2a02dc31e80bf093102067de84651f160edc02683270f7201ee5b687a916ca096402680d880772db425a87990cf21784313872d007612d43cc86790bc203943dc8327009a04b4312817d0d4100ee39684b516da123438783d30b2a17d401d8b6d097601342a68383064e104c17181188077060c3124013800e2d9400988e307f5004e0038b6516d600ec1688b6f1052036c58d877f096a2dc4021851d002618d42dd855104d601ec21f403b96ca001c5b784b501b62dc4021851d00760b44009403b8d76231c41484b709ae013c37c87090d4e1a6401d407b8306179201dc90d0c7d004e58d882905fa231c3e887d303761b9434c83730bc21cb401d8185121a084442d832c800f001c00987bf07a901ae02184a10c3e0d9c035839b0ec6) (q (ReplayFast.packedGroup 6 0x2aac2a8808d10f61a52043c1b9010d02fe2a880430bc902be5b182d10936079c2b9406f96de2d9c03780b116e101be25a80db08fe02d45b18563015e14fc0058b6716da2dc40378724815f0d8c06d820e810f0b4402185490baa021c0578510816b2d9c3e48b6f092602d45b7802316ce30a447087c90492038c29887db16e102d605a8af505da006205ac00b094e29345b8400b80160d9c013408d8aa2010c069841f0d160e7c06585e4801702d45b58af7017e002c3058b6680172d8c2428b6f011a124c34a800a819b2df439d854d0a21032e0c1846c817f2dbc06d82d50d0102f63db87ca817719c424d40b996da123c01940b596de0b2c06d4005800a2d9a033c52b00cd02ce5b3800516c602cc4308b6b016a0d9c0148b70816b2dbc249801881672dbc24982fe815b036c103406187760c82027c04f015a0182057c2bf08c502b67b18662815721e439640a58f6e1d52033c64308661d1402cc27f00b2019a02acebd00a9019e02980a500cd029e5b7835b0a29027e192809e80c33e3403040a59f160182029cf9300a5027e12e8576803f007c5b6405f860a04a402f407d96ce01f40e9841e812f0fdc169408f8d52027a00fc0990482007a045cf831f0a13cc29085c88113294416b40858fa6251c555408389ce293407a40818b56114203fc3250761007e13c841908ce105200bc01716ca007c3048bc1100501061f0804100fd01f646687bf0d6d01165b784b9008901ee49f802880f33af45b583050f460d540e4878f055a0f2202ac0551ded01ae25a851c80cf013c0e34065814a11c2030cf9307c9017e75e8b6b0ace0c3410d40598e261612029cfbd0811013e7de83a0809b0e9c58a869e809313dc5b7404580c22dba013c02716dd00ce1778b6c804707b45b3402182be050a002c00516e1006e04a8374800b0014010801b009a00cc1ff80230dea01140428b6b01020b2a022c00506922dbc026801b0042020c019808b0dea17d42f881950ba62c940248b6b00ae15bc03c808100b217cc0278b6f00922dac02b800500ca0d2402680790be600cc040856f003600841ff8195164a099c432848f008a019a027c49300860d6c27484ab009e293c48689c10e0e0d0436e82b50bce02ac28f807b059e12ba027c6f5004600141ff81cf00fa056c0354049803600cc37a8065000a0d24011802107fe231c12f8053039e21dc3ad403396de00141a4804d032a174c010801b00920b945b5825f009e00cc4a584d50236073c02f80bd0abd00ce00283490042006c5b7804d00922dac027825f05ca06542e980330fa6073c26a805f017a157a019c0650042006c026800506922dbc2e9819500920b945b58029009e097c08d8033048a1202027c81d009d0216002825f129601f2041c005009a0d245b780db090a039a03ec6bb118e2c94002834909aa069426c878703be0402026c01b004200141a48b6f16ca20743f9804f16d60132022c7d10fa60adc2e987d3039e18ec54b807d0089019e55f800506920534555815f0dfa139c03384e90c921dbc0ef83bb03ae056c405407d80fa1b7405585e6809301e402b804903ed0206002802107fe2dbc02b834900f217cc0ca85d3164a037c07186230636180443c824d00b21dbc0d786a3030e0d040c281a7010219243e981cf071e0adc4868707151e0da2040c1df062501f60e7890d0fa60e3c32986910cad01ee0ca85d30ade141c27784c10aa20e7c14a851b07b901ae0338195000a0d242e9856f0eae202c324805903be075c24083b307860e7c40885070aa201aa033c0050692139c5278a510ede1d5c40583c30c92077c0eb404981b6012200dc00506922dbc03d801b0ba6065406d807c8067189c01985e709260b9406d81950ba61d8c42a81f30cb215f413b81a7036a02140ce806680fb090c29882630dc5006e0108b6f0c4e00141a4807b0ba60ae400d407b96de189c021849301b600840028b6505720d2403d85f10bea1214168853101e217e400d857b03460e14237826f04c6179c34a85c702a20aa439d81b3034d01ee5b784930e690126272804880f3138c19d40758f6e0f1a035c2150a3e1312010cb6f01b600141a4862716da12140104067826a13a2031c05700c501965b78005052e0d22019cb65032a00ca031c5e70676068a030c35b1075017e37b861280b7122c37f40598ade01441da81d703be0942029c3ff04be073c32e894b10a9013e46386bb0d5a097c0e784d70e56013c353404d8ade016412c800500a60d6c25c8b6d053e1aec59286ad009a038c37c8217071e016c3c387d10606127c395405b8d4e0adc3d940538916231c1ad8359097215bc31c8495032212f2026c2590ade016446383fd0d6e12540ef81bb039e06441938001023901262b784b9066a0cec0ca80b5072207e443c8224808b1f4415b86528077069c19b8564800b2dbc0028363004d00be28080f68057293c1a940298f922b6442a402789260062010c70f06be1a5441b82cc800b2dbc24980db000a2dcc39184850c31006e06d804309262dcc10985f9021a179c27c40078aa2187a002c005000e0a6200cc77116dd002e5b780db0e45001601480050f7e0f52002c02900562dac4148b6f00162dbc01580070bb600141158227003100160028829005200ec37a88c70c0a1f240dd83270261002e00586ab0035) (ReplayFast.packedGroup 6 0xb442508015062a0d7c051841b0212204404681cd0f8e2dac020827c81532d9c1688b6d0142128402383a70159029e5b682d109421b5c04d801a814b2dbc5b88b6d0942001c36b809b0035028e0da84a110f21a54194409b96da02842df848f00bd0266202838880d7092c05480d7013216fc02f864a80371c6400d403f807e01ac5b940958872001a048c36902ee08c2005c00b16e5023e05e8b72811b18d45b9408781622dca026c04d16e501be0e18b7280d31d345b940038006100a033c003054901961bc8b7280c70f5c5b9405d82e62dca024c00306d900fe3ed8b7280731d945b9403381922dca011c67716e5005e17b8b728013000c27a4007949a2dca001cb710046000c5b78b67011a002457f883d107e01743058b63106a2d9412284930162010c0338017011a2dbc5b382d1001220d45b28aff000602c40338043004620f441f805d0c162d8c12284930f6e073c00085d3090a0a6c18d8033007205bc0038572802f1f2c555806f0aa2060c06985d3002e069a01cc1950ba601942134033813601a408b402380062dbc5b3808d00122bfc41e883f00ba182c5b1883516ca124c2428b71033a0a6c01183410ce60292011cb6f00062d9c004883d107e01742498b711602008c5b381cf09da1c1c019402396de2d9c004883516ca02340018aff107a20fc02e860b16c612140ce849316e20a6c0118aab0eaa14a443c4023811a01745b38001039e1d8455588550072030c339400396de2d9c004883516ca2bfc5798b0109262dac1ad8049014202545b680630046000c01f869707c208541cf80a30aa213040bb819f058206a450f85d70ce9008e5b7849300122dac1ad8049012a018c5b3883516ca20a412280430396217c25886210b2a17d4074802280c72dc45b78b67106a2d9441e883f011a1d345b1829b00c5008e047808700460e7c07780eb06a21534266404996d62dbc5b3800910520b4424980490672029a024c04300122dac5b7835b16ce20d45b28829048a0b44249802307c20f6c1ae827b0b2a029a011c18500462bfc579839f04660e8a011cb7116ce20f441f8aff15e6023455f80850ced002600480b28037068c048801a80130b445b7808d09262d9c5b88a4d00120e9c58a87db16da1d3c05b8b6b0086072c123831b06ae008c0468b7100122c545b78b6d0bbe124c3ed8b67016e2dac058804305a21d3c1d382470636045c03b866706321784024818310fe02aa024cb6f09262dc40048b150fb6199c5b683190bbe010c168874f074e091c18d811700ee0dd2011cb630f920bb40c58ad90046205c024827316ca09ec2fa8120816f2dc40048b1516de124c3ed874f074e2dbc1ad8493048e12c40a9400980122dc40468b6f149a2c340058b6500ce124c00c40638226018a033c19d09ca2d9c1b3835b033a2dac089802916c500261688b6f092600245b6874f017216fc05083190832010c36f831b022e01dc03383650f56192a033c00916da02845b784930b7e10641688af115fa02e4021874f0dbe0c6c08b8077020e0c645b883010b4a09e4033825b0d6a030430d8551157e1b6205acab315521edc0f340af8d2e2daa056c78b00860272039c6b500e5029655980a51551027638c8024812f00dc41b405f80be1062047c24307c20f6c043408d96de036c16a868081170bec5b9408786ba0b4438b80d480e3036c1688b6d00e2123c34e407196da123c038407595820232037cb71011a18d2035c76501d6070a009c01316d5019e5b685c304f604bc20c405f81d600ca029cb730eca011e0238b72809f04ec02f404780161d7201ecb6f01b6004c1ad400b80162dba018c6b101ba0c947818b6b07c60cfc75f8f7309861e0404b80310476022c2ce80670276117201dcea907c602742b3400b80162dac1ad87b08027004c5b740218d8e161c029804f038d002e5b8802116ce2dbc05a8b6300de002c5988c290bba011c01e803b0fa61f440438b6d091e0bfa01dcb630372158c5b380db0492077c47183e7015a01ac1358ba9016e0ddc26f803a808f2dbc5b38b31001630a42ee85510086023443d81830926011c249808d0306010c2a8887b05a21edc3e987d10eaa1444043808f16da1aa42e28ba50b860b1c2f083cb0636045c20b815d09661cea023c24903be238c05680b70d2a006201ecb6f16ce293405a8b6300de002c61483c70f6e1f4c3e8808716da01d4050848f0306060401e818316de30a40058b670fa61f440438b6d091e028452682d115d61e7c10a841b058e036c338403d8716105420c8447088617ac163803d0a22036c037803d16de123c05a8b6301420b4408b804702c20c541c1854f03f6055c066407596de2db42478a4d078e1edc59880b50bba036c25a879900e9021e34c85cc80eb028416886790ce21ea4057402196ce2dbc05a8b6300de0b4459885dd01c6021c37a86a500d612d45b88075001602d45b1806f16ce021c5b886f70d4a30a401086a7039e1cac4348163011a0f1c0b4407596da028424787a908fe19e433881a70306023403a80ae811b0b4405f408796e22d9c0718b6f016a2d8c03782d1001630a45268493008614c42fc83570d7e1f6c5b684a3004227240e780cb06ce24fc043808d078d032e1ab8b6d0a621f6c24982d100861afc2fc8a4d0196293455f89150f961e7c0b440cb810e)))) (q (q (ReplayFast.packedGroup 5 0xd434a401b96da123c01c805300461f7436883e90121005e5b185b906ce24fc27484b116d5002e005801500ae2dac02e8571127e018c0038011001a21e45b680a101c20b4424781ab002e170425f8631007e02ea00acb6f16ce00b45b88b6d000e012c70c802d16e22db400380150f920bb400d4015845e01040598dd9005a00945b58b71010e362c35880dd16da3c9400a803d00760d0c0038ebd00620b4405084a100863aa47798d9f03e204ec02783050f4601541b3836500422dc45b684a1074e01bc026801f0706180a010c0471bde18dc03c878f0cde027c01082091a3204ac06d82e50346045c0c0818f024e1d0c05a405596da006a025cb630f920bb400d40219ec610cc5b880071d7a2dac7798b6d008e0bcc02a807f0e8a3dcc02c80210cd21a24040404196da0d7c00d403d96da00ec5b7823f04821a5400d403b85a22db405084a1008600ec08b8b6f01b500ee0168b6516e2001c0188b6d09422d9c023803f0575009601882d116da010c5b780a109420d6c06d8235004900c65b6803d002a00b45b5818305a200c4113872d16e2021c5b34031802a00b45b5818305a22d8c5b881e716ce1f24046402d802a02cc1688b6d005a2d8c0188183044e02ac440872d16e22d9401d805716dd00ee5b5807d068900c65b680b301420b4436b86df008612842df805f013900b60598b6d0b7e0b44050802d0d6a02cc5b682d10dbe1b5c05084a100862dbc04d809c805b205c1a2401596ce00545b1802d06ce2dc40148b6b06b62dba016cb6f01662db401686df0dae16fc00a8b6305a202842508043063610641ab8117102e1ad428987c7039a1c72016cb6d16de00545b187b716e2001c176801b96de036c3874015802a2db425080b3005a1aa40da81b71ec62dc47928e1916ce1edc16880a11bb2010c7548ef3030602ac03a800700ca023400d832f15562dac75f83670a720b2c01d83150f1605c41ce8033100207446cf8d8b0061006e5b98a4d156100565b684a10d5206d40db82d1002a1b5c00d401596da128435481b505a202840218041002a0272020c1b516de2dc43db8b6d094221e434a80a307960c5404680af058d00b60db80b316e21edc1688b6d005a060c03a80ab011a2dac01e402d836a06dc5b78b6d0f6e0b442508043014a00b418c841b01e6016c1cd83670f9d00b602182d1036a06dc0528b6f014e2db43db80a1094202a45b2802d074e1b041228041013900b60ca81b5036e02cc5b88b6d05a2028425080430f161d7c04c81a30636073413c842507a2045c141804b005a1c741b382ed044502ae5b680a10b7e1eac35a404181662dbc5b88b6d0f6e) (ReplayFast.packedGroup 4 0x26005800116da16fc0338b6d001600545b8800901c2129404a8148801300045b685bf091e028420c80b9001620dc06280c70012108c241400b80022db4006800b00022db45b38b71002a01ec5b5860706d620da006cb6d16ce00345b28b710f9200540158abf001e038c0fa80830109003e5b6800f01420b4400085bf091e106404d80730ce1003e5b68b67001a2d944708b71002a01ec5b587c9103a05c4022400d801e036c0008b7116da2d9c00a8abf0ba601ec5b587c9005617d42f8800d09ce294440586b90972181c0c68aad0662064c2b8815100c21412006cb7116da005400685b8801f0004038400b902e185a000cb7116de005455f8b67000e02145b680a1091e003c01c8419008e2d94000808b0d8200cc378400196ce001c5b6848f0142003c01c804716ca005455f841b042a1e7c00582d102ce0594000894500d2178c1c4808f16c61584002827d0631003e5b3801516da1124222848f000e0b4405086b901b60064031808f0fc20dd41c3837b16c500361b3893f0025002e5b88b6f000e2db400a848f01c2005c017801500ae2dac49f8063000e2afc1e38005006e2db405080e105a2123c08b81ab0016059c0b2890b003601dc5b684450bd6015c5b58011001a21e4070800f003e185c01b82d1030601f40f7401f834e)) (q (ReplayFast.packedGroup 3 0x465b58b6300a20aaa007c00516da16fc05080730b360d3413a82c6801b00045b68009001a2d9c5b8809b001e1efc2478b6305a2036c05086710ec6126c0498042801f00040048b63000a026c5b6848f05a2036c0508671001616fc20c80730b36168400680b9001e00045b6800916c6001404d848f05a202842df86df003a02b2007c5e1034e09d40c1834d03de030c04b400d80022db45b38b710016005455f80890bea17c40048b63000a16fc24780a10832026c05c82d10f6e2aac556802b09ce15c40248b6501b601ac338887900e6030c122859b069a1e9c28283f702a207fc100806d034d002e5b6848f0e69) (q (ReplayFast.packedGroup 2 0x1e5b7849305fd000e5b582cb16de036a000c00300010016003800396de2184001848501b6124c30c872280072dc45b5800316ce2d8c01480db0eed000600080070e8e011a000cb6f000200545b6848f00122d8c00280a105a216fc05c809b0832002c0068367127e2dac02b801100e6168441b80c3001d) (ReplayFast.packedGroup 1 0x100060d9c013400196c600040174003800e00145b3860b000500060038b6700022dc2002c00516e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000000000000000000000900084200004202000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000000000000000000000900084200004202000a0000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000000000000000000000900084200004202000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 45, 53, 58, 77, 82, 87, 100, 103, 218, 230, 235, 250] 0x4000840040000000000000000000000000000900084200004202000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
