import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x121812))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a25449815) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xce19431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac658ab)) (.fork (leaf 0x11218d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214426811) (leaf 0x6704e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x108133) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c63857)) (.fork (leaf 0x1da1b42682d) (leaf 0x12a824))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844e899) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0x123896))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xea1942a845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16224447889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc31833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10317b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x122894))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x620bc1682b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10b13d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10d18f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c436851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d452825) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1021842e851) (leaf 0xb8569236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239454869)) (.fork (leaf 0x15a2744680d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7)) (.fork (leaf 0x10e1a1) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433865) (leaf 0x124898))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722844c889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1722c454889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xba1542681d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x18628c41803) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba35462895)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1121ef)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda19416825)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1d632c5586b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021c43786d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e434859) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e470881)) (.fork (leaf 0x14227448821) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1622b448831) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224446889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021f43d85d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43282d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1181df)) (.fork (leaf 0x1ea1d439855) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x11518f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1d439863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234466891)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10e1f5)) (.fork (leaf 0x1422744d895) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc3585b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722d452895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xde19c2782f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a433865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x20238440861)) (.fork (leaf 0x1762d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742681d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de39c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0xca15424845) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108a0f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d21e434867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f23a473869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x111197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a631461883)) (.fork (leaf 0xea1b432863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14224446889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10817b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xe21b43282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xd219c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1141df)) (.fork (leaf 0xea1cc32855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11218f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c434831) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11620c05803)) (.fork (leaf 0x10f1a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842c821) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2d459833) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219422825) (leaf 0x120890))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22e454889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x63e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15224444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43584d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1161ef)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x10613d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021c437831) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e42c839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(finish h)⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1be17c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2b44888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x107147) (leaf 0x1e638c59873)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xca18c22825) (leaf 0xc758730c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61dc39853) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1d61bc35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1021f43a86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xbe16c2781f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728a9)) (.fork (leaf 0x13623c45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1da1b43284d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d232463889)) (.fork (leaf 0xee19c23827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d432855) (leaf 0x105603262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xba15426845)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023045f8b9)) (.fork (leaf 0x1c61cc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12223c46889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61d439863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233448851)) (.fork (leaf 0xf61bc3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744a88d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39462865)) (.fork (leaf 0x10117b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x10e18d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x5d03a)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1762d459833) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x128820))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x20220438841) (leaf 0x115623444))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x18622c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1111d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1d432825) (leaf 0x121892))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11518d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x72064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc598a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec598ab)) (.fork (leaf 0xbe15c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a473869)) (.fork (leaf 0x1962ac45883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10d197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21dc39857) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x18e31461883)) (.fork (leaf 0xd219431845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a224447889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61d439863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x104a07) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19226444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b43584d) (leaf 0x129822))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae31c61847)) (.fork (leaf 0xee1a433827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619c31843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11018f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021c436831) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1d21e434865) (leaf 0x12681c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134838))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1021842c851) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x87)) (.fork (leaf 0x1141a1) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0x120810))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3946686d)) (.fork (leaf 0x1a626c49883) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2bf)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x114a27)) (.fork (leaf 0x16a2744a815) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021c437869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a432829) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434839) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x104147) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c456831) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c634c61883)) (.fork (leaf 0xea19431825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a228448889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1622a452889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635469893)) (.fork (leaf 0x1d61b43582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021f43d83d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1722d44c839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623445883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1942682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f899) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd259d338))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x11718f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e234466851)) (.fork (leaf 0x107169) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1111f5)) (.fork (leaf 0x13a26c4681d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da394628a5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x5a034)) (.fork (leaf 0x15629c51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd219c32863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa334648c5)) (.fork (leaf 0xda19422825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1161ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a473867)) (.fork (leaf 0x2022043c841) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x18624c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1101ef)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d638c5586b)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be3746d89b)) (.fork (leaf 0x10c16f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239c64869)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x1c22844e891) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x107607262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b454831) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c631461883)) (.fork (leaf 0xda19431845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16224446889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba15429845) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021f43d875) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c63897)) (.fork (leaf 0xe21b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023fc778df)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1111c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x11318f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10218428821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0xd219c32829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1b23542c855)) (.fork (leaf 0x1762d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe618c29833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea15422815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a473867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122814))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x2023c4778ed)) (.fork (leaf 0x10e195) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac5282d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x10813d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021c436869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239471865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1021842f859) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3582f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1722644a889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1dc39837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22a452889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021f43a85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d89b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c72869)) (.fork (leaf 0x15623c45883) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be35c4b857)) (.fork (leaf 0xfa1b42682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844e899) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x123816))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14224447889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1322240c809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x102a03) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xce19431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x10f18d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xc214426849) (leaf 0x6604c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12589a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62744d893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32462845)) (.fork (leaf 0xea19422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x112a23)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12e47c0430d9f96167c7e6430b9fb6063c7ee43098a562d12169c8fb061108d60c9823505a50c2647c815c83fb07f459c4307891a2e842474305967a1dfc41742ff89522e9c25542ef91fa0572176cb4105d62e9418d42eb863e2d02169c7c705a50b9e2c18b4685cb2cd436242cb85960b140ad42e38912124404984b502bd0b8659c81910a5a087a169caf30ffd0b460b387bf0e861cf2160c19109450afe5628ab2857b059c3a1877b0e790aee1dc83b502bd0ae60fb8b38856f2b14563837c856b2adc5a342b3938a271c0ae42b1930e262c5a942af86c60d940ad42ad827604f40af42ab91c223940ae42a986c20d7c0ad42a7967e2cd414b840902b609ec17a4297966a10240468102852b0d541a9815a85230c94195815e851f3ff48064225844a38da144c2251c6909de1128e3284e708947184271844a38ba0ccc1991a9509be0cc8d4884db06646a3426b83323512134c1991a8506760ce8d3c84cf067469d4265833a34e2131c19d1a6d09860ce8d348343068468f425f8342347212cc1a11a35094e0d08d1884a3068468b424d8016343a124c1cf197109060e78cb6847f073c65a423d839e32ca11dc11d192d06a60d48c86847306a464241c9839231e20e9c1c918ed067e63481d3033e316a11bc1d318ad08ce597868c84632cbc31c417d965a05f2117c0ab045b108c096422b968214ac152831680ff01fc0ad42299c92392c113c2a71681089671580011c59088e690874f1a450886406880f1022204c0b088d511b22d4a10fc1f3167107c659c8061168107a6046808683cf27244e5815c83cb2cdc3d187a1117e0bcc318804b1669072e59f82f5005a0bf20d3cc8f192206963458b3a8343344c0b38d14833b34c469981939672064c3ae8b44833734845c58d22833334fc0b98d40832f1b1c59e411f99fe33f46698b8519a904460888ce88017002c67c8ce90242002c0d181cf19f2047c6548cb91996002c0e7811d19f2047c67d8ce119c6334c66a8cc7196e07946534121997a2e0a08fcce9193e2dec650400b83ce047c0e78cbb034632b40e58c9d035232340908199033606740d081970016402c8048c1c8017002c6154197832e30e20d0c1a5188506760d08c50833706746304199833231c2090c1a718fd047e0e781a3023a06a40e48ccf19a232f465c8ca91956327c64c8c8718f204840cf819b18b2316c62a8c49023e311a090cc690242318a0f3c1cf034604746728ce719a633540f08ccb197232ac0f2cc97191e2dd464841e199aa334c65e8b8083a7074c6228163188d074e0cd8c48839f32bc0b48cb0834704740e58c9a823b073c0e981a3033e066c6358c6d18ca316462d8c551892047462341d3839231ea0e7c1a91911072e0e581c9034e31f20e5c1a919150726639800318e906a664081651905069e0cc81a318dd06660ce819918bd06760d0819d189d06860d281a1188106960d281a72012401c60d41a7801630a20d2c197186d068e0cc819f18b906660ce8199189906760d0819d187d06860d081a3200e401460c41a38016309a0d0c1971869067e0cc819b189506660ce8199187906760ce819f200a400c60b419f801630920cec1971865066e0cc8c3b033606748008fff182506760058c208337065c61741998332066c80190011829066e0058c22833330c40cbcb311859002e5968c1e801300245e4800a832b00245e3800a831f00245e2800a830700245e1800a82f700245dc800a800f00245cd800a800b00145b1800682e700145b0800682d300145af8006800700145ae8006800300045ad800282cf00045ac800282cb00045ab800282c700045aa800282c32ccc5978b4e82bf2cc45968b4c82bb2cbc5998b4a82b72cb45988b4882b3002c592800882a72a54005415190ce000a0a7c865000505363ba800682971db400341498ece001a0a3c763000d051639c800282571abc00341298ce6000a093c669000d048e3338006823f1864001411d8c2e000a08cc0070c2a0012089c0070c260012087c0070c1a001207fc0070c16001207ec0030c12000207dc0030c0e000207cc0030c0a000207ac0030c060002079c0030c020002077c0030bfe0002075c0090bfa002a072c0090bf6002a071c0090bf2002a070c5cb0011037e2e4800881bb171400440db8aaa002206cc5510011035e219800881a710bc00440c18582001205fc2bf000902f615e800481770ae400240b9856e001205bc2b5000902d6159800481670ac400240b1855e0012057c273000102a61378000814709b4000409d84ce002204cc2650011025e1308008812b069c002409383460012045c1a1000902160cf80048107067400240818336001203fc167000101f60b1800080f70584000407782ba000203ac15b000101ce0ac800080e30304002406f817e0012036c0bd000901ae05d800480d302e40024067816e0012032c0b50009015e059800480a702c40024045815e001201ec081000100de03b8004806b01d4002403380e60012016c071000900ae0378004805301a4002402780ca0012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x39c2131c26304ca08a4729426588723982131c4371cdd094e129826304523942131c4391cbd094e21b8e6c847b08f412982291c9d094e21c8e5c847b10dc7354225844a08f42378e1a847b001c7144239851208e42378e188473001c713423784ee08dc2378e16846f001c71241f784e607dc2378e1483ef001c71141d383a609b40908d2904c9074e2178d54834f069c135826304a6349a0d3c42f1aa5018e11e81f7034e08e40e9823700c5148e3188049166914864dd87470f7e131a1e7c69f015a1a5c1e7416b82ce06e40c5816a88cb2d142d8846488430004210408782ca0314052808689771b4459e431d95860c721bccb470b2a0de21cbc167072d0f6e25b83da866314940c184bb0662155a28fc3ab174e0eb228ec3af16f20ea228bcbdf12c902fe05c80bf091906ae0b984b7030e08040bb81aa8a272d1c2c38bb50b05030e0b480c28a1b161c5a345058afe2d1a281c589168d128e2518b4489eb1f9c59d44f38fca2cea277c7eb167513b63d18b3689d7000443644e1941e2d120c7c18f160d06560ca85f0820f041c59a4275800209d226fc0ad16661a820bdc17b1349136e4658b3e89b3232459f44d382ce05aa266c165010d042e0858b348207040c59a4105820a2cd2084c10916690bd617a8b3e8993058c01741f983f22ce2179c2f3167d0b0e00282c2894b12945a244ad895a2d12255c4ab168907d60fa8b3883bf077c59b41d983b22cda03cc00300f107560ea8b3683b7076c59b41dd83ba2cda263c1670e790c6618c8b4085fb0bf459f42fb85f62cfa17bc2f7167d13163d08b3689831e7459b44bf91862cfa257c195161d12a64638b3e86430c845a04317862e2d02253cab7168d127e5588b46893b20bc59e449b8fc62cea241cab9168d096655a8b46847f2acc5a341c98b022d1a004c0090bed012e25d84c116a101260258049167e18d459b412184b204846838cff19fa08fc0908d07023e33f467f8d090e3233a46768cd9039232f40cb423f82862cd2090c483047e33a4090849d0906126c0e48cdb198208f40fb81a70472074c031823718a62da462a449d89062cd466a8cd909360722090ccd319b204840e4449b997a032a1e3ceed078e3bba0ebc1d7166d125e16c82df02b5125659c81b90316087a224c44902b50c6e5a0831706360a6401a815e892729445ff8a4a80c7018c633423f847e33c2186c30d1fa112161868fce890708fc67941a7834e324a0fbc1f71945120659d88110fcd11fe7d58a811f5911f674f832d1d4111ee6e988151ba911e659f82f501720bda237ce110476383a235cde11ba62e646ea42f985f22cfa080cb3502062dfc080446992ea25bc59f82c905e9119615284ac88c32cfc17e845f96ce0be20fdc1fb1671115e11d8b390a72018410f444b831a2ce2221cabf157a2d4a18ecac7050e122212ec92d12522d4a126c2870b2a1222120c531036213fa11dc25d1671078618e8b40839f1e143c3815c8347111428484888343129c5a2419d8a7210020cdc4b3060d06663ac880f1005047647588e702b904460988b79026d04361db83b316a1035674f833d1d41002e0cd8443033206740d48d2f0342090411d800b023a068c0e78d0f19fa344465e81e1021a32f467f8cfd191e324406a86d91669043664b8cab022232f467e810d193d044665c8ca7196e3334670811119e908ee11d8cc7049a047c66e4241849a047c1208ce119ee002c6884443885e35620cdcd6d1ad6110c6ad819b1ab9110e0d48d2b04ce09bc12fc42f1aad06a612f8443047e33dc0d4824119c5110e686823f19e233a46858cff170e33f211fc1a919be33740f081c9833e330a0d4c19f047633220cfc23f0886112c0d481c900c6067a225c1a71929110e0fb8ca480c72d0459c8c6500c6318a003ce1d000e387a21cce57000a396221bce65116a399a21acf27065e3ca2219cfa107ba3e8a218cfed032a3fba124cff500123fda120c23b199a09240fb81a3195108ee1208431034e08ea218c1f7194d069e6478c91034e024459a442f9a9a2cf43c48d4e885b2cec561874d0fc510a61778ab083ef327c0568ca083e72ce40f9808303ed10965a38ac30f662ada210c29f05b209d2209c7e9167505267bf84cd1f01051e59d8149028e1f92208c585168d101e5a38aef137a2ac2202c3a5016a0eaa200c2a509450fee4d989b502b90fde5a0842300ba0c5a1fac7811679072e59f82fd0396124424480bf0126057a1f9c839106e20f459a8b37008e04121f8c50b088e12221f7c4b5096e057a1f5c46108be056a1f4c5050a1e2d421f2c8d311ba05821f1cf7f143e3e021f0ca5f115229321eec51d14d22cfa1edc177060d0f665a2829d096a0f4e2568b8f094d0f3e09b8161000a0ab21e6cb3916820d342988313062e07cc059808302bd0bbe47f82ee8797229c0ae43c7927224d40b043c19152272452643bf971a07e21ddc9c1137e05721cfc31b16810e766c48d9e863f10f418f439b89a62d421cbc7450e790e0e7da81831f6d0de6222858886ef3bb41dd8eee86e7095c09b436b9d863b521b1cf3502f63cda19fcfd7067d00c659e8031166a1b121adcbb10b0d0d5e222858086a32cf4362434d968214c418d430b86163f8219fc30b1fbd0cbe2128b40863f16542c4431587022e841c14313967214c415c430f9efe)) (q (ReplayFast.packedGroup 6 0x92232dc1a9024119665a38af1137a0ad2295c52b09fd0bb61f282ec8caf2d14152852b094506760ce8b44863f2d1c2d8831e8a7b14f42968a4e8cab188c2f4815e8ca72bc44de8aba8ca30a741da851c8c9f21bc44684ea8c9b33fc0a18cfc8c970a9420c83ae8c9305741dd875b057903a607880e906f9017602e86448c8f26c455d464580721322321cb4715e60962320c63d179e13ca028c03100a21322279cb3b101e13ca31ecb3b101e1d2c20944f584fe17d20a5c49b029613d22fac2a104e9102e4c2840b167d051e59d81470be9136626c84da8c770ccc0af46398a022d421c4c38b07120f4a31bcf8b1f1a0c3c7b48f728c6b3dcc7c346319b0608546c2462f968a061c25b82fe8c5b35c421c459d8b3a06520d3c4b307a5067e7668ee11ded047e0cf811f034d18ae147804900c5189e7548e7d1d2518966c187a71b09188e04783b9062908266c182091b090f2677683c91ddd188659b815f0b8e00fc0ef41a1968a06845d284aa8c3f2cdc3a487a70989187605687fe8c37097c13746198b7a16c412c46179b5a36d2180cb451d3e035418083ef0959185611383ae880b04d420282ac8c272724306461194ce2932307c2a30945183643a84ea8c1714f459c42d785ba0b5c0ad460980aa07d2303ce39051a38ea2fecf17081e3c62259c4b30bf9173640685cc8c07180c5a244d9979a13622f6c80f0bd91816263815c8c070a8c1e945cd90262d4a02fc05f0b99048e260812309890f461e8815e8c033eac29e8fac8bff012c0af45fd89622d422fdc81102c117e6343890c8bef204434b88048beb203c40345f3967e297c44184bf024e136a095c50b0481033e24d812b0825033606680cf02b517c659f8511008e0bd22f7c5b10b7a127a2f6c759100d17ae52c8a5283bf2cdc0ec8b8903bd17a614283b5070911e659b84790b8e07622f3c77d0ef2057221fc441087e056a22ec9cd168e11744e18b4485f7063426942f785ee2e7c17d43978ef20e5a279c74b09e508ce2ef82328bcb21dc27545e390122f9c40242118b3e165412c4033805600cc084420b8416084415d45e1943628740b045df812206960d28b34877f2ce41df82b88893111c22445dd95e22d122edc5c90b8e023c18a45cf84f609d22e6c039019e06bc264431f863e2d1a2e5c27f04e9172610082050575062e0c584d288b7116c22c815a83ab07545c881d68b8f0804102815e8b8b2cfc143851b05e90f4e1e98b4480872cdc021820503b5170e01d81bb099117064dc89bb02b916fe205897b167d0a2e1458885167d16ee1bb8efa865b234c1968b3e8b732d1425985a7095916be59a810b16e604122d4c08f020d16967ac8f6e84d73d2478e826a8b373bcc78345519d923b8a2a3cec91db915167528eba8a87001c747453b9cf23a3a21bce791d2909c613884368a6f37646f745359bb237d2299c2691b8514a66d88dc28a4f36c46e4425184a2367a0b1c1631af514966b08d7a88df058c6ba44399ac235d2219c23d0a8e3b7a11ec23d0a863b2a11ec2290a763af2114c1f708de3a9a0fbc00708723a42003c22903ee08f40038e40845308a473d41f7885e07dc29b8e06885f10bc29a8df0885f10bc2998dda885f09a42948dc484d309a42938db284d309442928da084a307a42178d8a83d3058c1348d7682cb0594009829503d1058e13082511ac500be007800d02c60174165802e846b02b411d823488632c2c543438396121a3a0bfc54502fd067e0cf8550834f067c67681a708663412130c19f04c210c4677430d87060c322a6c3830a9915262a4854c8b333df47c845979ef63e422c4cf7d1f1d161e7bd8f8e8b0b3d447b345839ea23d922c0cf1304e515fe7758f008afb3ba478045779dd63bfa2b5cee91dfd15a67618ed68ac73a6c75845619d3a3aca2aec2651d0908966fd82248ab737f411245599ba237922abcdcf1bc915566e88de68017002c6cb4553801636522a8cced04c1067e2a8819f198915466608cda84933f94124426f9fc60922133cfe51fd1097e7f18fe8824304846bf41d3824235f2005c121001636020d4c1d31ac904862a8825f04de099c09081a91a5915460e98d688a9f074c6b342499fce0922185cfd906150c367e4830c8a9b3f1c18644859f8a12122a5cfc309090e0e7cf83828a933e741c142899f360a2221acf99051109de7ca827684e73c94139426d9e4609b21b1cf2106c610d4797436386c63cf22a3cec70a873ae429dcea308df3a3421cc2291ced0996723826484c7391413142539c86094a21bce3f047908a60038437087238f41148e4c887310e472d4437886e39a2112ce0d044908e67058238846f382411b42719c0a07da003c53704e2001c701846f1c25001e0038e208a6f37b429acdd70a673704294cdaf0a4f3674292cd87085f35cc134c2511abd098668181a684a310cc217826904c234946808250885f10bc6a8443399d610c66608cd680c73154031428f98a6018a124c28f049210c47f9424984923fea147c28f086610c47f8443384923fe21c1c3831f6610cc7d4438387063ef2144c2891f6210cc7d3428987063eea13bc2771f5e10cc7d2427787063ee2139c273086a3cca139c3631e8109b613684351e6109b61b18f3e84d709ac21a8f2c84d70d8c79d426584ca09ac1148e5484d710e47314265886e) (ReplayFast.packedGroup 6 0x2d0406d861508962d12363c7bb16751b0e56086a68d832e741c046bf967a2cd436246af968a14b4255430986121aba35ec6d50da6057235dc2850d511ade2b885750d621adc59e86d28d6f0acc5a282fb16711ad60968b7f025d0bee0dc82fa8d6716fc4b783808d632cf436a46af967a1b5436981e689c32cec0b88175166e20dc24d430980f6059c59e855f0ae2159c2ba85730d0a1b5436981cb16820c242b9856700f62cf40b386850daa1b4c0ae85710abe072c5a086ad116213aa184c51d08be0a945a28af1167213840dc83090326134a356c0db1122112c5a246ab95e62aea184c16702ba2d0403980db116213aa06dc45f01b62244184445f844e14720e5c6d502ce1b4c0ae86c5166a0a34354887910ea0a2c0b78b41167e1424164829108be072a1d4c3ab17460ea2354c38516e60dfa30ac8910c291a9e143840907091a962118b40869b01841a645dd967217740d2cb4116720164298839f006e0c4a048c09103491a6e59b85110d351a863dd8ac515751a7e3e38af115751a6e02381d6851721d414581a3167d1a4e0c684a28d23000c0b0407b80f62ce42988b408d1f2cfc14381ca8d172244275409d95862aea04cc531168101ee04c809d0ba217542b8857500f5086636286d70d2a0862344c9b909cd036e44880da8ce7193c0b045e5967207e45b681fa8bbb01841e644e7914e179210ccb350082102408440db9126128a041c4090cf901ee59e80db00f61eec59d407b80e601ec59e86c5166a1a3c2738083167a1b443628b350dae0ed42ee8305055a08ec0f8811081072cdc5b2824303b6043404182190575139e59e86c5166a1a3c36886d7076a19cc2ee830505760ab411d869109cd036e06d81b91671036e2698693167a036c34d86890d16022c08682bb04262ce234dcb3d0efe12743dd8b3a8d272cdc0b84691804e0442339c07b00e619ca347c07b00e62cf459d8837107a19ce33981dd01060aea06dc8371675026659e85d10baa15c42ba84e509ba036c26983b70d1e03ac36286d70da22cd42e786910116026415d802902211a460fd825516711a3e08685008d171a241058b388d1308ec0fd40d981ae03645a840db8bba0aec34480db0a011a2659e8b350d89177e0ae82b31122229c27545dd83022ce2273c6c50dae1a540854217831a177204ec4e7013905b641c86d70d2a1a420aac689167503de12b821e81b704340aa8b3d0dae1b4408680db00aa2ce206dc11104aa2ce204ec36f0bbe2cf42af85710aea1a3c0b68b3d0ba217542af8571013a148c59b81b5167620e459a803f0d16085c10c810c813b2cf4347836f0bbe02740da8171091210b433980db01ee0b9206dc1db040a2ce204ecb3d0d1e1a541b78b370d26177c216848900e601d459e86d70d36177c1b78b37085a122403980750922027406d81f88d371b142d7802b004e036c0fc416d82da2cdc291842d091212440b7867a82db06d40b684d30576060459c416d82da0aea34cc9a915de2aea34ac6c5027a2cd2349c0551671036e59c85311681027606d809d02191a4659a8837107a2cdc01f81048d1f1eec59d468d966e05e40ed468b906e20f40ec46898f7610b2029c13100a604b2343c90501220e02342c6d505dd1a0e578849e8d0304ec050813280cf040c03381048cff108c05583a4856f0adc143467d967e0a1c28482f485fb2cfc14082fc8b9f04fc0a08b5085470d1415185ce8cf703040af4679966e1d3453084c086af2d1c2ca83568cbb3dac2c3854906163ddc7c584350a960cfc32e45ff8c9a09822c0c37b175e0df21eac5bf065e0f544b24097813a025c15c454f9672061c10081f8881705cc0b04363968a128c25680830bfd0a3e2e085e484ef102c2c0426b851e102c135406380c609da138c40b06c5088e111854e809b181c13840078446181c02680071d29094e303825284c7181c131455d8c0e15720e9c22303a506a611181a882c7013411181628243088c090423d809a181c111823d1db907de1118607009a07da2a1c04d0446181c2a14533844601342994433809a181c111843284530134111860704523aea237c04d044611ba217c223009a10ba128c223009a09420f4c223009a07a2130c223009a098208fc223009a047a134c223009a09a46e4454980c61522186c06306191536031854c8513018c144443580c610d22c2c28f0b09160e147858284db102c136427388163c541394677851e3d3233ac28f1e9d19ce0eb802b03b9041e0848b65020d19c6296818d043d19be0fa8b9303f919b63e383048cd72d1c3e38af3093d0c561fc83148cd333fc38c8cfc833f3b141bb819e8ccf01341118d7104a11996193832916a1198e23e8e931ce639f2330c28f08163d547458b411cfe3a4c7578ec11da23b9477d8f0f04da3d3c7b086371eba3d341b18f0b1dee3b847668ebf0cbf3aa4755847d1ce614ea31bc0631ef218dc2cc854d086a196e185854b067e1972315c80117da1ffa300c7b5167517f629885411156154e52f8a528a4720dc59d400b8446154c2918d6f08fe196c005452383a6002a23fc2091ab50a3e7a1845d1e89088e6908d23051e088c59d428f82f22cda031c47f168a180459c404d809a018c291828e809b2cdc02680630c562cd4319828e809b2cfc147804d00c5102e78c8f170bfa102c59a465d9fd6))) (q (q (ReplayFast.packedGroup 6 0x8a232dc7390a9a196a379c3470de5009e01383228e9329843bf8a4c8e832b0c59d460b8c1614b452542518e6a1c94237839d08fe094229ac535046d1cfe5a38ac30dbd075e28d81d68e7b297c4d88a4c8e772cfc28d82f28dcb2d1c47486e48e731ce45a28fd315fa3f5239ccfd30b7a3f520bccdcd02f10d361a68b40841b2d1c4de84a68417082c106810c8e6f06cc59c418b82e2062a39acd990c02366a196ce9f065a3a82399c5e11eed0c2620483088e630a1c0d145378a6e0132397c2870b2a1242396c5c70e5705dc0ed47298e4a33a432681e88ae32d0421180610ae11c9e0ae844b09d515c65a0853105920c5a130c72504c215c2392ccbd01951c8e2a08e9686af16542228357172e140a351c8a9115e05721c1c3830d4519a63db87b902b90986130811f0cd233a2349cb4508b60a94349440b8f0a131a1e2c3c5127a102a171c15f050a0b8a390cb35027a1c5a01ac0350e2d1c7e1dc80a10a3d0d161a2815a874f0e945d783a6829712040a5471d82e21222035c37d00d60e1211bc6ed046d0136376804c84731bb411c455b8dda156a112c6ed044907de37681f68a871bb42a142298dda08a2205c40b02bd1c6e5a282a508ca021425147198b26065238bcb35007e16ba355c8f50d551c561d7806507491c4e2d885bd094d0afe5a388e9057d1c465a388f5093d1c3e4da86488c2f37840bc847b0c2d1c3603081108e17360c3d48d848b4b3e1c7c483e31eaa169222acf7f1f0228a422a40d59d3e3a8406a863a89db13b45e684c482df05bc59d45f18b7e25bc2f84709810a12b20bdc25d02f51c1e0d185090127024c2484705848e126a04fc09f0d8d07865a0832116de07821f2ce9f07ca3a82380cb410a721bfe03083168dfb1d6c26346f987ba146c3648a4c8def1b4c0e746f58f66194a0dbcb450a7206da379c34b093d1bc62cf8595094d1bbe40988028ddb38041238dfe824304846b88d788d9f3adc1a58eb488ab3dfc22a8f80879b0f345a046cb96762b0c24d46058b821812356c333168102ee4b785bf0d6602ec1be46a7966e20dc33c42c1967e142413e82f4836f2d142d982c080bb06dc02e416581b60592348c0ad044e248c21183a48d0f1b2c367815c8ceb2d04030841d062d181e103820316a116165298beb149506765a2819d0a720a945dd84a48ab335742928b371b1a363c1048d6f0871052e0a5816084273e1c144420d841a084c15d45558ab215546e98dd51b962e646df4483968e08fc5fa84828b073a7c750847d11b62cfa13bc2770b0909ce139858484a709cc2c14237846e094a0e9c1d31b2104860908d928b0b19d42c242718cea3d8a132c2711de63c32131c2630c0e0994743467784c63a0a2a0c2631d0109c6138867684db3c4413643cd8a822ce2123c3cd167621341238b34879b2cdc4248b3a834b06941e6444981f61ab2084cb35027a036c084428f81f60a3a0bac49702b611240ba467191d21a82336c59f0d4d0a2e43c828a8c8b167c34346418cda2cf202ec0c700b9184e0dc86708b87190459d44539152184a16ac2d50b850596006816481e703f407942cf80b61912162c45905890a8e167845305451a2647e868888ab135c3484447888e0d1413f842085f7115417d466f8cde2ce2375c7b70e861de426342f785ee2cfa292c2230a4916a62d48b348dd322cc458815c8dcf2bbc24146e5958a0962371caf304b11b86229845502b51b7e3dd823e8dbb09d40ad46d991062cfa36bcf0f04d9190e5a388e3158a1ecc32143ed91c60fb2324c747098d0fb60f38ac50f661aaa0cbc44d089e056a07cc41d07d903ce07c80f30f5e1922065c0cb032e2cd2099c13316da04d2366c2770b051b264558b3e8c8b031c0d786448d8f04cc5b781368d873bdc35fc6771e1609c2257cacd095d1ade74f833b1d411ab61fd887909d5166e7508e9f066e2d0219dc33b168109ae2cd826a8d37108c03081348c733d7c31b43cb915a0f2a286cb4703922ecc28645ff8daa1b4c1dd4189968a12dc0c481a0820f041c59a45f5817a057a2e5cdbf08f6371c6ee4571966a33542ff44cd92de2cfa235c96517b5115e0f388b109d5112e47988f702b90e6e2258456858b0d4c13d82c50be90c2601d82f4809704fc0a0804b055906d6283863882f3378c2358dbf1b8d05d614f83450b9505267bf8f8102920e6a0b7c1790e9e2cda0a6c0a70999036e06280c702b501ee59e855f0ae215cc03d83090d7e036c0da85090d361ab40b7817102ea2cec59b8687106e033c209814d0d220a1c24846ad8ae2036c0da850904991a4625c84d5168a057c51386908d371eec59d4687958a1a9a0dac5730ace15c42af807b06121afc06d81b50d0e01cc32b8b408d0f1b0c59e8c090d3e059c59e86848bc319d47b041b58ae6157c03d86bf01b60c2459e85750ae22ce436181b905f6134c5a281810f8e302434f88e90d521024140868702be000c59d85e1036a1202270c2a50a3906d641b883d166e06d434d40db967e036a0e5c83b14de12ba06dc07b02ce2cf42af85710ace15cc34286d50da6072c0ae88a70d5a15cc2af807b01b61acc0488b3d0d8e2a7435b84e08d5b13ac5a086ad08bd036e2ec8b3d0da6059c36a815d114e15cc2b385710abe01ec0e586850612259406d89c5168a12e435b80730d5e2ce206dc32f09d6) (ReplayFast.packedGroup 6 0x1eb4405842300c22cec41b85310d8a12740658b3504761a0435a80a70fb9202e59d88370f5a1dfc3eb42e184ae0b82404c65b051218d65a28f6b061e18d23efc1bb0fbd021604280950bc9136626c8b3e9003064c10f47fd906e2cea3fdc837093918b611d85ec867718b423f877a866f018419d833704351c6e5a285b10e35047636a86d30d7a047437484ea8157018412b80aa8fbb1f740dc81a48ff3213c24e47f5830e1aba3f9c1870fdf083c33747ed90022fcc40147eb8b5a2d420abc15700f11fa628882408c5b149431687508fcf0acc34547a183e61e822adc96f07960f7a058c0b10f4102e65a285b10ab502c605880b90645027e09d809e8fc71f8c5a247e5816202e418c47e3830e12dc0d047e1816202e40f047dd8fba0c5a055c42301551e6e76c87610b761afc136879a8fbf06e40ad47dd8146056c0dd81a48fb31eec41b87d68a4f36ac6da85271675096612c8c11047d1f5e5ee849c8473377411c4783839e1e0a0d5c1ab02bd1e8e08f826119d21e8c66a47d591e223bc0e787d4841b2d1c3e38af104191ca659a8cd50e511f565558a4a8fa3006c00c801d0c411c1675685688c3708f430d46d9967614cc23d853683bf077c346870484cf1b6425f424984ce09223e7c0a102691f36159869e8f973bdc13640f9819203e210ec6771d2d021e10e80868f93151c1324719848a1c623dcc3eb084117e649785f88f1f2f5440445278a4e1e3a279c63d09e6091c048810084df03143dc425f84be09ba3e2c2430b5d172e2e582368f87222c0b0477d823e10e23b5cead0ea50c363be8f8a80c73d7c7b98f8d086a0c3413382490ed6018c7c3830e8f8339cc32347bf868e04341d547bd93521a7a3dcc0a702691d8e7738efa8e9f01541f746dd859e1b72323c4370eaa3a2c29d42c595e6191a14bc2c5052e056a349c2711eee0c3c7c585990ec5156e009800f0d250596009801502c9115e07a80fb08ad098e2ad8262844b0894131455d8ab61572185c2250ab9099e185826684bf0c2c12f45698e9e15a23dbc74f1da51d4e3a78ed083a7074c3a9412182421d4a11ccdf904711d466c787508f6b16f457e8b448f631a1c59e47af8d8a2cf23d3c6d116790c261848b3e86af0d5c5a347a596820cbc030839e889303d4224428f81ea0a3a125c24704951e8e35c8b3c8317113c0c541958ba60652246c9ad091900be063802e85ff0bfc5a246138c262ce2229c8ef08a50e5e3e189ad0eb60e5a0bec16f02f9133e01f813d040a015403c4293899e1344156421b8b9e086c5a84275852609d23d0c2ad02611e7e0d781ad02b5135626a8f7e8a6b377429a450d8b2a14323cec96f115625923cdc5e11eba3ddc7b98f8b1f0e0cfe21a833e8e431c8415d41dd83ba2d940ed45598ab21d423aaceab0ea90fce1f9849c8f3308ec24e4797855a04ca3c9c091020d1b7e22e843d0dbd1e4636986e88f1f11ec6ee43af967235c41048228806f00dc1d74789853a147226bc2a509ad12162fd8804867f0c34031830b090a099c19f82488b23108c1b043ff89222e2424541958a3216441ff8245032918363c281cf0d4618323c1c3bb09250536046814c831706b40c5476584ae04b23afcf770c6e16647ae8f5507c61d920ecc20303b112363d7875e890f12345de84868f0339d459f8b411d1611f439c477d9eee09b42f0439d9aba2cdc59c8d7104120e723b8c41b0ee1075e59b804703ad17d66fb8238806f1c5401b85f48ef736343a842fd864a0bf21b0c3610ee11dde7548754845f095c11747758c420ab43ae439d88720e721efc32f07be25923b9c049008e12fa161c32505851dc605383a489ab13547c0476f873a36da3b6c39d0a51160e74f8ea10b06235c5a943c59dda3bbc1e483c48ed7121419f43c592860f12199ce9f06663a8232fc65f0ea91d9e2f08fc10ecd08de6f982368ed30ebc38a867a8ecf3ddc3b2cf8b0ec710d432d4627853e09d22a9c9a70aa5135e38a8290885f189c3aa404d885e0132068c0d1014e04b226ac4d509ae057a3b0cecf1dc20ddc77b41d9848607623afc75b0c911d76050813285ab016c06382d484370954098418b8436062a210c42102b500ee56286f4805f00ec01740ab81561ad23accad115962d4a2a1c543045215143abc47d1ce51ce629d85448e6b21d434542f5967e0ff417a46df968e2b1436f454b9ed23d7c2d28f731f1a152a392c5cf0221189e7458b41167e39d423e86268427161c2f082128ddb0a2432d46338c66260444184be8cbf3a2c5a08e7f1d26197a109cf771eba3e2c7b982130cb505a60b481608c370ddc135454b851215342a5830b067e186a210c2a9084116965a28f691ee61692367c54b067d16362c6859116a118e639c86388cbb1ce432e46378e7218da330c7390d9e1982333c7350e4a199a2a2c6cf0a89001e39a87250dda001a2b4c6cf0ad10dae367836a82c71c940b1423d8d9e1c9439a86ed047907de392873503ed150e39287350a8514ce39287350a6510ce36787350e4a1bb4219446f8e4a11ba217c7250e6a10ba0f4c72503d1047e392811e873b1cd41ce42698e6a1c94134400b8e6a002c6d38dbc86171ce4185433f8e720cfa3aac6cf1d7d1d4e39a8da48ea31cd46d1474f8d9e3b022fdc80f0bf51d2e0b884d281bb122406e848c84531cd436787251d16)) (q (ReplayFast.packedGroup 6 0x1d0c37587f10825133647482850e55078606d815b00b6044201cc039167502f63f086a9017a02d40f0403980722d0218ecb390b8e057c0c385e4851f2cd410085c7055a08ae0478106807300e459c411791ea177a051c403096500e601c85f108461f1201ccbc10bb217542e885750abe028c14785f10456133401c8b450362147c1678826807323d41468b3d0da200e43dd850b11ea059c0b8811711ea22ac36a86d30fce1af208bcb3f063a194a01cc0db050e2cfc45589650b7e0a1401c8117104d00e606d806115de23d429889bd007202b43b488b10d1500e606d813302822cf43dd80a90a160ab40bb848f02ca132c2688038822f02340b28117020d00e601c815a845714c42f8828f051a028c2ba832f0f9e23d44c680610fca08ac57788590f9e08ac285828f051a2f040b38171137a23d459e869f063a2cfc455868b0d79216606d89bd050e2cfc455868b0ed202b40b28827892e209a3b4cb3d0ed208ec12b862b0eb61af23b4c1b10f4108ae2ba85f1168a0184197853101721da411547cf865e17c43e2c0a30ae6159c2ba83ab059e01ec24b814c8ed30b3c24b45f1967a2cd436244cd967a1b12147cb3d0be22d041478b390bb216fc2b9855f099a01ac03d87688be32cd436244cd91d217c44a384cc851f2ce414788e90ace23d42b98b4108460eac03d8769166a0d423b4c0a30ae6157c2ba86a9029a0b7c06343a9847602cc3d0428f9682028c2af8b3d17821b1459a828f00ba0ea40ad867f167a1b1459a8b41051e017405183a902b601ec0b386bd0da61b543dd86990ed215cc2b385d910f21ba422b896507be089c48a87148ed3028c2b9855f018e1aa233fc50b0e390ea61478b3d0d8a2cd45a0857502ca2cf43628b3500ba028c33f428f967a17643628b351682157c2ba8bc1116a138c1648965167e0ea41478b4105be028c33f428f8ed21b4c36a87bb02ce1af438e828f122a1a623b4c165092d1bfe15680788d332b0c2e08aba87532d0416f80a30cfe2d0459e82df0d8a2cd405185730ace031c1d4467f8142029c33f44df82761f3a216c7bb106e10b21dcc0a702c90e0e0468106818f15d416783b90cfd00e659a80c700722d442e787c4853b2d1410082050b8e0a743b442cf814e0592119c2330706137a0a6c0db059e05340ad467f80f6056a051cbc10146005c008801508422d02054cac30cfd028e05480a316722d042988b4108461bfa33fc8f50d310fce15683f2867f3da47af8f730b4a3e3419f4495967214c403084948b6b16d433f41f196820f340f8831710af2ea418c459d881a167240ccc0f149909ee13d885684432064467822090af0b2c31346c18d820dfa19dc223167235c46bc833a90a736d46e686168757007c00c80a105760eaa428c04500ca0dfa426c3b9014204ec0614387850e0e1a3a5cb41054a106438080a705ad147e0c6874a88f30a9438a4067966e2cd459f804700ce11e2097c0a10a3e01bc09747698ed20f4a0ecc1d9166d212e26a88499f16196e21a865a908f2d1c474823e90870fe407c475d82761d723b2c0a50ec907760ee8b3690830a142e3470399d21934237463196820c645d682ea841f360c6c28b390c62083a341c0ad0e0604b2045cb470f8e1a0a040c08101161792203cb4711ea101a405c7c70f3120265a38aef0e211cae1a583b50d511a4e15d86a88107020c59f4635966e0aec2e4872a8b7b2d1421f83d28b3b14642ce454d9ed63d7c7b98f8d1011145e7b58693168912be4b884ae85131a8c224815c84bf3dac7af8f731f1a153412f86cf051218d212cc25905922cec16d8b3f05ca22d44b788410a2e0b6441b84cd01961eb42de887509b21dfc3d68061065e14c43cc880b102e04ec08a81f30f420cf44214845958a1f3225fc78d0f1612fa421c2990631210612c88e7167620dc3d685bd88461b4403086d30196179c35e881702ce16f241fc5b1054a164424b48198b9a234411040b7816e0c622dec0a7092d0fd609d82ad067a0a6c18c425987ea2cec12c845d103109661fa8b47167616f44748258907b0fbc41cc29b095916f62de86c5166916f60658b4507ea2d1c59d87bb106e1b9436885bd0fc60f6421182ad0efe1e6241ac423045520c65a38ac10b8208fa1fac3f50f5a2cea31dc13101660ab219ec33d0c7520be4b783cb0a2d0fd641880cb0efe0fd459d88370da2018421188170f320454417883490632cd4362482f80c214c405943f587ea06ec0dc82a88fbb0ab40af809b0d8d0fd60658b3b106e1b4403084231062108c59d88370da211143ee83f5105d20c63bf88170f320454418483580c214c43d0483182760692417c0610c4e202a049c093091102ce059834c9003091c3cc461f8c3e0ae23ccc0610f3204c21cfc39f016702cc18b47ef84762002264c0c7099106160c287ee90470c9441142af87fa0abc07c482d84b60022415c29b064a0c8a414c1b10b8e07fa413c05d02b5131641b874d0989208e14c8320892b095c24a44cd916a0b242668964903b096c10d481b8eb61baa40ccb470f760afa12ccb470f762b1412c461d84761872371cb470f8e1b8a107c20f02bd205e3cc812c8fbb1dfc59d88370fba02a417287ad0a621b4403084231016108c3d68837093a032c11d87e50f41204e03e8496901712743ef823b014e1ad23eec77f1676) (q (ReplayFast.packedGroup 6 0x10ec259830681bf04ec2d440d987f202341be40d384fe122a063c6b9167902060408b44805307ec014821e8177206452740b58fde02ce5c881f481632d0429c806110ae1c0204ec9b10e91025e12c8b40812b2d1c47a86e3181a19aa043c08d010d01b622e89bd00d9020614d81b680f717343d685e280e31dfc308406f86ee3bea036c709094501a6499893716a5015e43b868a80a32d1c3d98af10569013e156804b107100e659f8b410fc20c942304033968a20f40af401180222ce2018c27d0345004601c8b370ae6157c59e8bc100222cfc0368a9d155a1b5436286d3166a170420480310e0e086415d838680630244291817f02de05543984011802215d459e86c5059e2cd2008cb3d002201ec018813b0daa032c36886d3167601a459e87bb03720bbc2ba8bc102d60bec2698b450326085c15987cd00661f6c4038803047602b43638b4080632cf4172401180722cdc59e817d002200cc59e8b41092e2d0403086d50da60acc41a8b44802300e459b80110e9a2cea008c04f02de00c401c8b370abe2f04028873102122ab402b80110129015e0ad805b01022cf45a084970a6202cc1728b3d0ffa01c40a28b3d047612744a389530d7a054425f404f82de00c41778039166e15cc2af8567167a17642e885d517821b5436280cb0da21b4c59a805700a21cc40848a9d155a2a940a282b30d7a0f2c5a2800102a22594296815b00b60b8404b809d0476013c0488523028e1274240878b0f1a12a417682df1681013e5a286b30176013c051806f00ca04ca051cb4502be0fbc3fa405780722cdc3a68b3a806300e459b803100ae272c018405780661d140284031967a0bbc3628b350da61b440658039166e15cc2af85670ba217545e086bd0796156c00083df02b61f7c16a805b00ae2a7455689c502a22d142968097013a08ec08d80a303c6061c01880d309660e22018cb3d0d661aec0488523011e05fc24e815f0f161e3400180310952052c469807881472d143578415096502763628b350da2032c15c81f30222050434a82ad02760d8c05a86ba812f03ac07282550e49015e0198039166e01443a68b3a80a300cc0b7855f167a2f040848b41092e025402887bb1675014659d8039166e020459e80570ae6157c41b805104760c12028cb41167a096404b8285013a2d04298806103e602840af81a5024a014204ec4230ca5025e5a0837f0846078204acb4102e901c606d815b00b61e8202bc039166e2cf404882e5167600cc047807b085a02340b7855f17822d0424b805708462d0202bcb3900c204240d2823b00ad01b6019816f00722cdc2af87310e9a2cea019cb3900e22cd40198b3d00722cdc59d8091085a023c03d808d00d2157c5e081091682018424b80570476108c0d24057967a2cec3dd8523060900ce01984dd09c6139459e86d3019600e459b82ef012e2cfc59d87bb0102157c0348071166a1ff402b8b390ae617442ea8bc116820964030806d012a1af41e58423062e1e841a6822704aa13ac14680a30916037c06c4095967a1de426387ef093900ce0658039166e2cf459d87bb0102157c0348071166a1ff402b8b3917821224247828504fe02742df8b410a6201840588779098e12740c9823b0fde07d43ef8095006502c659c8b410a62025c59f85730abe0274359894d167a00e459b806900e22cd43fe80571782122413f828d05de1af427582271682031c16f83f6806700cc3ee409d967a157c01c8b3700d201c459a87fd00ae2f04244828d091e032c177809716761eec0408b390ae6159c2e885d5168214c4030819b0ef2131c24e819304761fbc0fa84f9012a0274058419b96821b4c0658b3f0d7a0f2c27583df09b2089c31883370336037c30a8b4483c32ce45a0865300c201940d2417d84b22d02084c4e50a3e1f7a051c28d05161aa204ec4231681015e59e8039166e015c3bc8097167e29c459c82ef0ace2f0459d8ac30f7a2d1435e88770d1227ac11384b907a5020659e86d080af2cf402b87bb1675015e0388b35167a1f5c24e80cb0476020409d884d00ae1b1c5a04081893a08ec59e86d30fae025c59f8039166e29c42608629167201c459a82ef0ae6159c2ba8bc100f62cec561808107722bcc3fb87bd0c0a2d14000852d0ca218bc0f0404f966a056c018804f0212028c247404f8062013c27284e30991025e0388b3500722cdc2ba8b3d012e2a6c55483b902fe05f4426807b013905fe0488523093505f604b8aa9153600e459b8b3d167620dc40a8412813b2bc45a282a302b60b5459c40978abe01a439882ef167a2cec040c7bb013901c659e86c480d32cf40348b350d8901a659e86c5007215d42af8573084217c403480810ed201b40af82ad00f6036c0be817f049e17441678b3902b61f7c02d80310b5e025c125406d850a0ed435440698abe15cc17785f10e561f3c038805700da01a41c086c1167e2ce4065813311560f523e7cb3d0f9e023c42647cf966a1b123e2c257013d1da659c853116811cae59e86d0810315d459c842101022ce459e87df0d8a0b3c59a4081810214c45a04707850e1c1a329cb4100c204b406541e1855a07822f8c039166e2cf459c8259168110865e0827f1682005c00880150841177e0ad851f84fe1222177cb3d00722cdc47e88ff0bce2a7c5578aab16761ac441b82ef093a) (ReplayFast.packedGroup 6 0x2ce41a385dd0d520edc1d981170b1601dc03e84890916141c04c802904aa096c0da4099967202640424117871616b41ca8133027e0ab40da8092819f1b4c36a82b30da22cec10c8b3f02520d1c00887c715e2032c053808702ca02342bd85650ade02a41198837103613e435e83cb16721dfc24e823b022e0a342c0837f019e10341ea83b70a0204cc15185ce822f0f2c15981170a4e13aa119cb370a162ce406586d1014e059459b81b10ade0bbc5a08423056e1a6a067c5dd0b02024c1ea879681531b5436286d30da22cec3e380a90d322b0c342875b091a1d1c41088250d96033c11987fe856f1474156421982520d1c20486d30daa2ce416a8b3b04322ce416a81290da61b5415986d108120d1c00887c715e2032c40d86bd0d0a000434f86990b3e19b415b85e90e6202341b784450a12056c049807709820ab42c5805507160e5409a4219966e14bc0538165011a15ec2b282b704321b043e682bb0d0a15cc383452f80220fac1458b40854714bc004412996762b1415181290de90a8e1518b3a85c31b4c151c6d50c2908be030822e8527132c149417d848e05bc3ca817c842b2ce410a82e081ef1dfc15140b3967214e40c880f704ae018405942e19672095c30442d381fa0b4c17044c1868e1a4a200c049008e13021c4c5b108010e0e76285510711033659a80cd070514ee5a381e7057d12de59f81dd096e076a150c7551d1614ea07cc3fd01f103de59c80610a7203da0dbcb45054206da314c0610625189e0d88023003e006c296831c8c4b2cf4362461591d22112028c59f0b2a01441598b46869b2d14370865682fb05f459b40ef966e03d40778a710c520d32308ca7d14b22952307c9cb13921af22b3ce8b168215842b187570a81147600e8299097113962f084e484f32d0420e8278862f2d0414f8316875b0eb428e80ad0f6a1ffa18bc2d9062d127e3da8567093d12de3198b34882310445e082e6896b12d425b82ad08360444340874e88532bc43d989bd01e610a2302c8910e4d01a60348eec8be3146c3bf8b3688d70cbc1ea846b020d15862b08e8b1d2d15666d58852873b01842988316846f1ebc66a82610ab20e7411b443984c210e22f5c5d30bae2d422f3c061083a1ad209cc13b014204e207bcb39032203da2eec023003a1a4a2e2c75d0b8d149e1138591168114866f485f4846f149c6f4823688c73dfc23144c7821a1aa2168c16705a21484263815b166e05bc1f8416b96820084011816a8503008c00e828087030a645a042a78042008c00e85950701019e59b8067035a06bc15345c39db23b147668ee700de094c0cf826d0bc216243cd40b9968a14e405c45c1911621cc393431f9b96378215acb47068e0c7a0b4c70b02d107f620c82b482d710640b54181830207f22d4c8b50791169635281f0872f1d241cb86e8858722ac2a9428185760a041614217968e16c410b459d80b208140ff427996820a84380427584f209d229fc53f001115d64558a5f017515ce3c2848c83eb07d45a3406980d23bba0b5cb41058e05aa014cb39057600a402a852f041619ba286c50d168d126e533849a8abf2cfc20480470b89156e7aa85e089ff142429884fe82132ce4102810883370acc0cd45178dae1afc25ec2730a2d012e02584bd0986173a295c3610ade0b3a28fc5950ca91446455873c8a0b183c5a244f991fa2cf440d86bc89e720245a244e59eee162442442dd967206ec02d82dc89c72cf436844dd87b61054269c021045512fe0af83d889730d1c15d83b08953065c0ad82a904fa189a0ebc16f0e86075a17fc18d05fd129e2ee8b40894726fc125449b9156123a076c0ed01ce1602247c77f017512063d687fa82d318940b4820e85270a4c2e741f5936207d21e3c3c70006051222bc8df0f3910b628882c90a5510962d883470ca107d656181f488430fe4115441587b6051a051cb45087614b431783d901460ab4209c05502210fde3da82108483125c12043f58eb61bf43ed880687e309fc1f843d1968e23a441843c99682108c152870084cf2cfc4b7826683132d142d9843d03110ee612c828b166d066e577819b17e2127a1c4c3771ded0e1e5a389b108490e0621e814686c711ac4b280cb0b7e08aa0a3c15f07de051a1adc19303221ffa1a6cb370bce130219bc1e700e10c861a78842860b142c1ed422b966a0ab4115815e85f7168c3f542ef966e05dc10081dc85db1aa43628b3483a7074c6c18121035235746ad8b951b0908c659a804904610bae1fa8b40855f0b1c15742e58b8613ca170c0fb0fcd0b1647a82c485bb0b8459c40579356015a15ac82316810a8e3ec8b3c830b061459c429b8d8a2cf2145c2c90fd1093e206871880c7018c19f424b91c21cd211fc3cd1505085e5a3835b0a0907d65a384a7180e08fa043c355010d078e122859c83c31e3c40341d584761a0a02fc2dd00bd06963eb8b3c80bb0b7c02e41a391fa115a0a2c1451dd9066e3738b4682fb011c0be40af94fa17aa044c5c703b901fe59a813b0112041a012c0af004a01fa0bfc9b10e7d05f60ea8b3682d70a445a082eb16e20c820aacb41116a1fa43644151851a0ffa095c4450255052e7b48f5f0b4a3dcc7c686ec828f0a141ff41459dde0f241e8412583622cda08dc7bb1586129a084c0590571040e0c6815a81d707440e6810281cb))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce2246c805016a200a181c30309be0cf223cc5b108f10f961f28b3f08fa2d0206ac0d5168112065a082db07910dfe17c837e86e70ff4240432587160be67458e928507156c32e40c59eee018a052c0a500c20ab4062837282c72cfc1928162805b2cfc192828305f1009e0168026882b20143f787ec84f30a8c20a40159682005c00a82d704f1104e09e841289170f340f9831a84c309843a88d710871055e2e3815702bd1216143859501b1120602082f683fb07f435684da88c31dec23f811e882309c43af42e18eda11fc17041fd96820b1c0fe440b9682125c1e443c38b8e1e241dec5c7077a0f0c30341fb847607ea202cb39041617921f8c5b1054a16421f0c4c5166d0d860c684a106c2056a116c06104590ed6441896f09b507ee59c81fb0572061c02a82ba875b14b4414439d967a00321cac72f012619ea11ccdc70471047e08f87511ae21df2063c1c1044633a40638cd48467002c090855502ca08ca027c04f16890e2e757875287133abc3db437f9d5e15a20fbc1f70ea90dbe0fb8544867719dc2b0431f8cee3a6217ec5410ac10bb62a08e98824304846dd400b8242002a170c6670a510b563338db684c30984292422384c2088a08fc11f0a490b4e2e0815c819b0054066419b83362d1a13dc01504f50b4616484fe859f120459e42b3859612a2004c42700110a8e28586f885030e245a242518c522ce207cc2c701f1046e08d8b4684970bf459f40df81be2cd20e5cacf039505fe0bf8b46829b05345a340f781ee2cf2112c6271671074e2088b46836b0a64140414f9152128a094cde904c2088c090833b029e08942fa81290369015e45388f300ad04a66b88b3919d2193412841179bd235c40e98dbf022e1e8c112833b025108ce2fa82248433299c10c4129825217d210cc8ab1499070608f8222836b36ec6db8178834733a408f833a82cb36fc23d831e82c70a0c230414f801636ec2aa414d937a022a094cdbb1b96185a092cce90c9a058a08bcdbf0016155c2aa847b1b5a36e207ec259024903ee2768b3681eb07040df810a816b2ce411d8193016903b61f8882681d31b4c35e86e90d15035e1ce8b40819f19fc41340a984b610ac29f4071916a0b2c0388b3e80fb01843b2407b94fe0882012c84f00f50036362800d1669002612d85ad0bae0022006c3471682003459c8061004a108c4de87c715e2032c36886d30d7a08bc3ae81cf02ce1d6c205802902de01f44de8671167501f6054859500a2057c59d86eb166e1be403380a7025a205c11d807c81332cdc0b881ad0e3a21040ee407d8fa6201a033cb370b2a0bbc0d781970bbd00964de80fd004a1a143a0869e804b00943bf8b370e6e2ce403e83cd16820184578809900ce146428a80d701d2035c012877f166e019c28d8b3f0a2a146457880990e6e2ce403e8a37148220941e68b4100c203ec07e8423137a1f1c06588ef08a6092c43a8227019e0c642bc835907fe25bc41786c5010a136c59a875d067903a61a380e90d8a2cd2074c6a9001e172415c40d7804a1dfc59b80670a2a14645788b3900fa290441280f50f8e032c14682d303460d1c067c3cd168201842118227140a0c642da83ad0ffe035c05686fb0d2204b412a82fa80cf00943bf8b370e6e2ce4362806705de2cd204cc9bd0f8e1bc2033c0250efe2cdc39b8b3900fa29044128b4100c2108c06586d10d8a2cd404c875d167e169414880470532016c2e3807902bd009659c8b41000203ec07e800d137a019c35183c107c201c41ee80cf051a053c43a869f0b3e0d1c59b80cb0da21b1459a85dd0d5203a4177809301da0bbc049857b059e0092076c1ad0af60532074cb3508460ab439082471015033e00689bd00ce03ec07e86a300e22cdc1e083dd167201f41e68b4100c2000407a84230f8e2bc406582d3019e1b4436286850d3e068c1178b350b3e28143ae802901d2008c3f284c10d422cea074c15f05de06b40d7852b02b5033e11381a280cf2ce403e8b4100c203ec07e8423001a26f43e380cb167e169411386d10d8a1a14374869f03462cd4526859f051a27641ee8b3b05c20d1c20482ed0b020e441c78393011a04cc40b840501d203b429182ef01260094033407d81f603f4374800d137a292c2c28a53104a2cdc1ee8737019e00344de80fd1682108c57880cb0d8a2cd436886850d3e1d742cf8585166e011c525873714a60f74030807d05de2cec1488347081219142f486550b921bfa067cb3f0d8a02664de8af1013223bc3508b3a813303f45a089bd15e20264342864e81332cd41a3859505de1f1c06586d1166a014415684230eba08bc59d815f0266000c056848480fb1f543508b3a80b70bbc156400d801a1b1459a4051876a1aea014c6d101961a5402a81330c3a0442006cb3900521b4459d87c70196014441b800d168101460148b3700ba2d02007c25504b6131a006c05b0376003c0068423092e1d743bf84a70f32045440b40299676033c02880cf0da21b4c36a82b3167604a43e38af10196206c35e86850d320acc34f859f0002056c59d883707d6004459c87df00520a145a0842300c214c43d0823b0c81014659b8b3903620fac36a86d30da21f1c57880cb00a2142c03e86d50da6014415987c70eb61e14168407d8d7a1a14000869902b619fc0b88b41050a077421185c48053) (ReplayFast.packedGroup 6 0x22e07f89bd0da2018408c808b001903fe59a862480db01b45a24063906e0c5c07f806108461ad40508b450a72032c20983ef00f2018a07fc625166901b622082fe80c72b143dd86b1108e1b4c0f340278d8a009c031806d004e0032036c14d12b1018e6ae81a919aa098409081651bd217d41198f03004e00ec1bb8ec5166a2cdc1048b4108f636fc7c98ed91ae210e43b785cb06760dac2b586d119d2193413d86d904023b9477d86d704e601b43688de9004e00ec1bb8ed91d8a35740d48cd504c204840b285f504662cdc10489bd166a2d041998d7108721dbc2e5833b06d615ac745821d07163b9477d8f030dae09cc15285390f762bc437986f100a236fc67480610a3a108c326871f1ce61b6432f819f0d7e09c4086826b0a8e1ce41a4811301fe0c742fd81b3091a15d40318278821b3e4c31c850080db3da4745865f033e1afc1388f770b320cfc13585471b56150a031c0ad09320e92013c7a700da0ddc76c8d5d035233541308de9046604840b285f50ace3b141b5856b00c63a2c5a28b35166e08245a087290a4a0f2428e876f1ce6172c3918e7d07163a4c7728efb1f7e03240308419168a2cdc7c98ed9061e009c3da85b70b4e0e1c7aa82530cba1784136819f07ce1ddc0f1859b0d6e086a036cb4100c610645a282a50f762b14036810d03de1c4c1d28b450a4a120c3a588ef02ce1ec2036c063166a2d0403084190192137c5a2851d167e14940364079968a10f423240638da22d141878e8b1aba06a466a8261024205946f485f50a3a39cc3918b41054a018429c842306322cd432682330ace3c0c7b58b37041211ec6df8f931db233a439485450b9639f41bf8e9300c6108c0308b45054a14e459a8b370f762b1447480cb0dbe186403c84df0b7218bc25683d9097e12c43ba8413066a091440e40639d8a0ddc1c5856b1dca3bec36b82730b0e046c21e85b10e360d1c38a80d50eee067c35f82711eee018c13585470e7214dc6d5876c82372d141878f931f7e046c141410d93962724343402780c2106406484df06862cdc02f8b45054a14e40ce8771030e063416b85bd087e00cc01386dd08ea12d414e847103d6076a036cac5168a0a9429c8b370f7623a415f86df0c3207b4036810d006507be1ac835d090507b6064841b0eba2b145a287bb0c321b7c0f683d900aa07ba086c8e9166e03243dd87d10826091c121823b04b6127436a810c83df07bc317815e825b20cc3fc40c584e2161c0624119937a0d2c3dd88e911fe126c5a08b3f084602ac0878af101e61ad437485850de20a1c0f883910d51043e57888fd11fe073c4de87bb04760e7434283f50cb101e659a8b450f762b1430c86df09be01e411d8413025a0fbc053832480f32e440d98b450b521eec56286190dbe0f6459a849d0daa1b4c12381e70c1618bc156815f007e00d403c40238046008406a40ff81fe043c1f24113822604641f243498032006c06a4317847619020f6cb4501921eec56286df0c320f6418b879f0c0612d40f681eb0a090c5e20d80c9014e03441a481ed0c5d04365a287bb158a186436f86d30dee14ec229819506b2089c22f83d3096204320efcb37166a03241fe85f1008e077c02d879282ff2d1421e84e70ac1046e04a8b4702362d1428e8b3f054a108c56187bb02fe26c447e88ff0e26073c1d38511014e0174205818d069907d65a387bb03e9046e5a38af1023509ee13d8e7e843f0ed459f41d59ce61f0421b8388833315040ea8198822b108c29883170c021d743cc8817007a04543ef821f1026122a2b2c8ab0efe1b4c29545618efe032c31782ad022208ec24e41cb92ee072a0a5cf5f1ef23f040a582b48ab30d1c20480470a360e143e88634895f3a842c18221095d148609085590a4114965a08b4507e214922adcb41168a0fc405c840a895f2b9c2464103807a040a017c1af005d11be41d8a5d095d10563b78d7108dd0cce59f804708120a1c2af8ba90e7503e61a780f883ff14b40d881fe865b1eb434b881108290a866df876d1ae211ba0b4c77705420cb419981690db115163b78d7108dd136e16d884280f7294c03d84da8a832bec2f6453f8b9a0782291c7bb168d11fe16a847f0edd0dce59f82c706560dca168c0fd05a109ee2918536802f0d1c00b844d04f504ae16d85d902550ffe06083fe8a5f204434b87ec8a57297c1fd8a4c8a531f8c01942c595860b1220fc5ab083e20b211fc1d50919054e0a9823e80d70a1c2ca806a86fb1024046837c8a4f08741c543819cfa08020feca5f1682154c1e6810903e6057c1c081fd063113967458e7f0cbe0dfc74983891dca15fc2dd84e48a4b2d042928b4480872cdc0b8838500860aea01dc8e9007514961e480b905ad0c96301879e84030c7c192418184020602291cdab0ed9140e5a385b108a2140a08dcb471352046a1c2c2870b2a0e1228ecb41054a108c0584507935a19221bec2870b2a0df2280cfc1001a3efa27fc855109e1d6227cc5bf07f2259227bc45d0e6e13dc525438b8ed6198c1c544e58d9a1b5c27244f38b5616845a844bd9dfa3bdc132826d097913b622e843b09e513ae59b850b05dd139e5a2843d07b113163c28a4c8953081402c8078894f0574225889109cd0b4622282d0894705740e786fc8693106c3cb434586920d12250c53900c2107441541bd837a)) (q (ReplayFast.packedGroup 6 0x18426f80d51b7e11ec1048fc11db208a43b086bf0a963a2c30d40f1867a0c62071c595068e2cdc2ac8409050e090c28f84c70682133a00bcb370a1606c41a3859500a2016c2e885d500c20174211844704de056c0b881dd0bb6081c10185c708062d44050801681af035c2118b4081af032c004800709f613c43ae8b37036213ac2858b4101ae0a7c03082990636171c13781dd02e2209a063c007168e00242ec835909b62d02004cb350d89001e063800705362cd2003c0091682001c5a387ad168a16c429c88370f4e01840bf40c79682031c07186d10155038e59a8624818f002407980c70f5a36fc6f48d710efe20dc5a080071f823e4c76c849b0c4a1b4424e8117167e39d47458b3519aa33a406585ff0da61e4435e823b08fa068c209870300c2108c32681390a3a0e5c2c28001045a158c090847f1ed23d541e685a5014e05942e584d505320e442fa842f043a39f410787a11dda018c382879f0ad6356c12986d90b0e1e0432d87610619018e76c806281172cdc59f851b02c60bbc023808b0522188407882f6813b0cd40ab40098da22d04004822f0195002600486d0811311b4233808880c716ec0148ee480873b641bb856a805f07a4170402985f20e22013c021003e006459a80c90841005e07185a30f7d00260138007168e00241a38b371682146c00b829b166a00bc204837d05661e7c1778042804f00241bb8ed91d8a39cc6ae81a919d2047c09081651bd217d459b82090d8a1ca43b785cb07023b9477d8e8b1cfa3a4c119856706d615ac0038b47068e2d042118fc11f26009c3628b350012001c5a383470b2a01441bb8ed91d8a39cc6ae81a919d2047c09081651bd217d459b82090e521dbc2e583811dca3bec59f88ab0c9a335474587230466159c1b5856b1682108c3d6847b1b7e3f047c98d710db2197c0cf826d04e602744d385530aea17f40d980631e061afc2088f6908f20c745038a030051027632f8d71166a0ddc745842300c22cdc7e08b471db2198478180c900be065409784df013a3da2013cb450a4a0a942d883c9087a11e47818301004e145a03dc3490639018e6b88b350c9a33541bb8ec5084601846748b370412357476c80c900be065426f809d1b563da411487c9082100de0d6818080131b1459a8b4100c2108c08c80c909be2cdc0038b47032a017c6ae81a919d2047c6f48233024205942fa85671d160824394876f0b9608740318e731cfa0dfc01b864d19aa11ec6df8f931db235c436c865f03aa3b942be85bb02d22cdc1048d5d19d2047c394876f0b9636fc59a864d19aa35c436c865f1db23a2c0d4812102ca17d410e8e731cfa075477285bb0466159c1bf857d167e25bc4558b4100c2108c06484df0f5a11ec0038fc1168e3e4c2ba89a714be220c2fe846f0be606cc10f807b03fa002411d82550bc602b434d813d02820f1408d8f6901fe36fc66a847b1b56150a07fc76104da09cc20882651b5603fc11e41699eaa094c04e8f69025f3d5459a80610846032426f8b370c9a335467482091aba3f041bb8dab1db208a43b0826d082217841328f77047a16641a4884a813b0d6421185390b620fc4325801500120d841de809c81ff1adc07f411b8a9e0baa08ccd5d035233a408f8de9046604840b285f50ace3a2c59b82090e521dbc2e5821d00c639cc73e837f006e2cd43268cd5168211ec6df80071f823e4c76c8f031ae21b6432f81d51dca15f42dd86d704e604647aa85e10c6e3d7435f87611b56150a08ccb3f12de22ac3d685750586269c52f88830ae611bc412811d00f62814500880680c700dc7458d5d035233a408f812102ca37a42fa8b3704121ca43b785cb043a2cd43268cd50466159c5a0842300c21eb423d8dbf000e3f047c98ed908fa14743828f691b561db429b8e7f0cbe3a4c1c48ee50afa16ec1998d710a861d84136827308221afc78180c900c6137c2e38119166e15d456981b303bd04667aa85e11eee166432d8f8b09aa044e19584ce806f2d141e488b51682108c0308539054a0c640038b47166e2cd40898b3f0a4a3c0c2d880b91ed63a2c6ae81a919d2047c09081651bd217d410487290ede172c10e864d19aa08cc2b38dbf1f823e4c76c819d061e061c01b81af03d60aa46b8812f0db20cf427281191ea900de5a28b41000e2d1c2d8819d030e0c3c29c80790846018415283190a4a3c0c1e48b37166a044c05c8f6b1d1635740d48ce9023e04840b28de90bea0824394876f0b9608743268cd50466159c6df8fc11f263b6408d88b5167e108c52f847308ee087c25b8303006e0d7c06d411b9eaa13946b886d88233297c10f4113968a0fc42d882a50a7202e42118061059600bc191845b05521c6c26b410d8efe299405d40ff85f61efa036c2cd00d902763cf85e4800f1b145a08007166a1e9c055408b852212a40af406d808e146c13e82f480c70a640b540278eee067a003cb41004e022c36886c51682009c41b8317084601845a28539166a1ad400380c9096a01b43a54007804e2d142d4809d1eaa2d040308837062e108c59a86b50142032c20983ef1e0633a40e08cd5024a118409081650c9a018c762830f06ee3dac23d8dbf1f263b646f481170d6217d43698d71066e1c0c59f8e75066611fc23e81b505fa356c2e58dab041e0dac73e838106de001c2b581690b85) (q (ReplayFast.packedGroup 6 0x74422586bd052e16bc0008877104e0234075840f07aa046c26c40299aba013432f802900f6357466a8b45044a11440d88ec51d9a3b9c037857f0dae09dc0438e73051617542e880e2810f3b145a282251ed614c40d88e8b0c9a11ec6df8d710412021c1a48109040a1ce411d85e50706064c35f81e104e2203c7bb83c70b3215341358dab0865021e5a282250172108c1a385b108160a9415d80a7076101ee5a280610172108c017840b04de029c15b4049966e20dc3a6802d01de159459b8837014600b43a680ef000e01ec02b866904ae1dfc07d8b410cf201240fa8087092a025c1f5849702b60a5413a80b30d7901ee0518b41000e01ec0fa40a3966e20dc3a6802d01de001c2b280a30ae6015c35e40a3966e20dc3bf87ad093a2d045a28539166e018400388370efe1eb4065802d14e21d3409180fb115603bc0e5823b109e21543f980a30f5a001c1628b4509fa0ad2051c3130c3e1fbc3d583cf0e1e028c2258b53056225ac4b240d7865e18ea059c061030a032c2988507032608540d287c502bd02a60fc82b9032608ec31540a395ce1bba04bc06103760b7c264407b968a0b7424a808700f501363268ce91b56013203dcb4508b606dc0ad402d805a2d041994023804601ea016c02d166e1dfc53080970a3a2cfa04bcb450ae602ec3c84083966e020c36985ff072d020e59b883714c21d343bf812307c219e43d686b1093a08c436988550c7e0fec218815314a101de36a844b01d100b65a0802d167e011c16484090cf900b659f8b4105922cdc41b874d14c21dfc200808280132cfc59b851b005a0022031cdbf08f608e202dc0b31689010e3c282ab0c1900465a08011081500ee5a282e307ee00ca00bc42300c204e2008c0a704590026396815e800f1b44003800901562d02003c017002203dc00384231681001e03b8043000e14b421d803b0c5e005c00480110f761ac441b80cb0da61d7402d859f062e079c20985ef099a057a02dc1e70e25010e02184231681010e01d8007002e0024008883701961d7418b80a28077004400b86b10852005c006402f8f6a16c4372401180222cdc003803b00ee06c421d842d1681004636880971f7e00bc1bb8ed91bd22cdc1048d5d19d2047c02d80630ede172c0d4812102f217d47398ec507023b9477d847b1b7e002c2ab830b067639f4176837f00863c0c36b82730012193401d80111ed61b1466a8d710db21f040cf86bf04e23ddc2cc825f04d6151c6d583ae812f00442ad8006805f00bc0088007002e1eec36986d50ab60f42017ce731bd22cdc1048d5d19d2047c02d80630ede172c0d4812102f217d423d8dbf0016155c185833b1cfa0bb41bf80430012193478180111ed6001c03b8ed91eaa0c3c36680971d8a0ddc1c0829b1dca335477d86d70ab63efc10986bf033e191c29b8dab005d025e0038011002e1eec307855b057d016e003848100ed00ee003807709f60f22008c6d1002e1eec578803b137a1bcc02d80070012005c03b8b3700221eec57889bd0de6078c04b405b80b60532008c4bb000e005c008803b15e21eec4de814d0de6016a01dc03b002d01de25d8017168a01dc3588429002e2d140064077968a01dc1a3834b029901de03b8b450152005c5a2800c8153053402dc00700122cdc0d8850b002e0834087859f00a2016c065870d168101de00b803b1689005e5a38347000e01dc00b8503168e164c04bcb410b6214b406b83c909c2025c41f4017968e0d1c5a08b47000e005c03b85d10baa16c429684e104161dfc27e81fb059d025e29681b9031a101203bc077000e02a45a3800901e2005c04b800681e30d1c20480f1070a0e3c2b84077800e005c27180091682108c03b40a98da22d040048b47002e03fc00384450a1a2cfc5a2883700c21dfc53388ab015103fe5a08423000e005c004807789fa01da054c0cb0bfe045452a407796820184298877f09f6032c1d482ce80c733a46b8877c802f2d0400b800700c600245a38b37036211442d8806100ba108c05483f1042e0d1c06384250e3e140c27083c30b1e0ecc1b687b9031a01dc07f83ac802f2d045a38119000e002400b87a682332d045a380070baa018c00482a5168e0d1c22885b1166e06c4030805d0846164421284e10756171c1ba837107660edc17387b9031a01dc0ff80ff83ba09541f440d7884e20b2063c50f049d018e368806306ee3b645a3800701ae08dc7628d5d035211ec674811f0a42002459b81b109d6078c1a383790b5a038c73983811dca3bec6f4835704660cec1b5856b018e3c0c36b82731cfa36fc3268f69168a082414d8cd501fe0f8c2c38e8b1ae23a4c6d581f7075e067c2a386bf04d609c40a540ff800e00240318b47088a035c59b81b1068e142c2ca805100b6032c5a08b3700c2108c137875d01320902031c00701ae018c5a382d11681018e0318b4081e32d1c1a3837880c7001c59b80d7168e11140aa81b1001213ac7398b3f0c9a3574674811f0d8a335416a80cb08f62d141048de90a620184055842309be172c2ff8e7d1b560a8429b87c100c63d544418a5f0ae6047410f822701e1018e6b880090c9a3574674811f018e1b1466a82d51bd202ac2e58e7d035204840bc85f5063e018c09482fd06fe010c78186d704e617847b48f770b32035c0038b371b5606c427580cb0846) (ReplayFast.packedGroup 6 0xac032406b803e134a032c061168a14e42a78146805713745c481c3038a037c08083ef011a034c3cf4027803e00840138362802f00145a086c5168e00ac5a08b450a72005c5a3402b966e133c19c833500c22d1421182a5019604f45a287170262090c122825b09e6069a00bcb4500f216c438d8423054a12e405083ee80232d1429c807908461d741f740058da2001400880070f76101c0064011968a004428e8b3e8023001400880070d6223d43698072802300440028b41106e0c5c06580168023001441b8317000a01945a2800716820184008806b0f7602cc309831300e200ac04b834480e3001c57987bb010e15b4038871080d706ec0dc83448023001441b8317168a01945a08005000e1eec059806b00c2184c06d801080e700340cd40718d621b4c0f340658efe299c002821913960f0435e40058da22d1c0008005088a165441b8b4100c201c459f84090a120a1c38382c904961a3c156808f06f601943d6804080e301c4197807301961d72039cb47068e1eb441b807304761dfc24e407380022d0403080050a6201c403a832f168e11142ca80cb00e600743d04075865e1eb45a08061000a20dc0dd81b9037a032c40b80a702e901c600387ad168e20dc03880750476127435887790da60f2c22584f9068e188a03ac0711682032c00b4071968e0d1c3d6883700e208ec3bf849c80e301c4065805480e300145a38b4100c214c42ca8075168e16540028b4100c2001c0388005019606e40dd8b4102ea00f4116407180e2074a03ac1f300a2057a039c1f302be0a1435d80bd018213a4248407188460e8c35a406b85b213d2002c6d1168e165441b806b09362cfc2048287000a023c09d837b00ca2d0403087ad00831dfc06580f1026d0016000806b09361dfc5a380f301f20d545a0800507ba02ec3c8400580020ccc03088370f5a032c59f828708121dfc2ca80710d1e09340498ba9059605bc17981e500e601d4020839502be0dec002809101ce13bc3cc85fb06221ea40fc40f981e6126c59f828708121dfc2ca838506fa2d043c880bb07ba01c41ca804106560bca038cb3f050e1174227819700e20c22035cb47068e03e459f8b47081201ac1c2800701962d1421e85b107260e641c683d3026604f41f740f9968a1dfc53388ab1682018429e8b47106e1eb407bcb450b6205fa078c23b093903be7b487670bc21622005c00b0aad03ae005855481d33f042a440e39f821b3a012c15900490336302815c818f0eec25140a9877e02a2038c49700e102e63d6812c816b175c20f40b3888a13b2058c3650909004e00980cc81470224134409f8ba2031a04ac5271681022613082d480ab04f402a811080fb37a423d8dbf0a6e36ac03e406f80de1dba043cb450a7214a203ec76d00df35c43be405795f60662027c285011100be1ff86ba8053032409d808f0266019418a40018d8a1b4400080ab1681008e36986e8800300a400088b51156157a000c02916820ccc0378023134e001c000802900c200bc20e80c907f215cc57d8a5f0aa629341e681b30f0e0f9c253839f0d3a0a3c054402f83ea15cc07c8b3f00ae1af2011c00100462d145a08539054a19d2011c02f0052000445a8023167e297c0278b3f110625bc3b9404f87ae001c011802f009e1e143c382ab116a1eb459f888314be2b4c17282670da6087c4b781cf0512049c2fc87c2809f22d4037802f167e297c3698a4d07f61b52025cb45009614e402781870341016e4008104805f1b4401180070f5a00045a082c7168a00a40fa80c9083a044c250805b0ba6175c0308b450a720a94017875d0646057c1938329030e086c26184a480b7001c01181f50da6237c00082c7168a14e4014805f055e059c3748675044e112435e40238d8a1b4401189b513661af2011c0291682016c0008b45002a3a2c66a8223001600a410481250ef604842aa806f000e2d0402f87ad058a3f0423d802700c2193467485391d8a3e4c6df8165010e2cfc7398a5f1156157452687491ae206cc6ae85330046153c16a856300c6371c1b587230a6a1dac73e8e930eee3b34773857f00fa02542a88dab1bd20eba03ec02707f2171c156807d019a056a04ace8b0c9a3b14104801d028a12f46d58de90865021e28e8b4481072d1422c81b680fb06b40c685e4805301bc59b877f0d4e1b6c014808280df0004003806f0bb207d2037c001000e2d0416d8321012901363d6853e809312bc34b83e4800300045a086d10155010e298896501960cbc03e849701ad00b636880cb013d0006016800700020134003802d000222ac3d68b4500922b4c44188df12de115c36985f9065e1b5429583fb0f0a010c41082d3044e18f405885f302c101267628007005a00043628cd5044601241048d711af21dec09081650f5a0b147e08f931d1619345a0847b1b7e3c0c6f481170bea159c1b580291aba10e43b785cb0a4e1b4467486d90cbe3b34773806f0afe145c1c18dab0a8501362ba80570ded00a635885648003001c016800100ae15cc35e4001800e00b43628cd5044601241048d711af21dec09081651bd217d4745864d0f5a1b4467484150b96087408b85670e060b147e08b45044a2d0429881b100c2025423d8dbf1e0609ec1bf8029115601743d68095106e1ac43bf849d01961b4c11d80b507360fec12882bd039a)))) (q (q (ReplayFast.packedGroup 6 0x560658b410021004e5a28b410a72000c00386d30f5a237c36f8005032a032400a805f083a02d400982550daa0fb400b801b003a00fc267813d0672009c099858d096613cc28981030341005e5a080c90021004e5a28539016a107403081950bce04c4056813d027e050402587b50b4213cc24686070a2a205419881aa801f14745a2400b84761272002cb41015600145a08061166e1dfc41b8003000e1eb43698afb01e6032c011810d091e296c005800f065e261c4c588170b9a02b43f68805004a13fc158825d031e27d44f78584801f032c57d806111be259436a85ff0d7a03344488907124e108c056881680172cdc002800701e6008c3bf88370f5a032c5a08061083a205c24d8b3f074216942ff8584800b2d045a2853900c22cdc41b87ad01ed000e003800b000602cc222852280071b4400b8007001a002c0018b41089a113c06d806109be108c5a04003800602ac5a04003800e005c0068347000e005c006859500a2005c003800d000a2cdc0058b410666117400980290daa22ac0308afb0f5a165400f8785104a1bdc22585410bee193c0b0800302be0bbc1ee851514a60f3428c800f03e5007e36986d50026001459b80170016001c0068b41066622ac0308afb089a113c06d845d0546124c177801f079a0cb2009cec5000a35740d48ce9023e04840b2864d0026001c59b8001002e002c006843d16820ccc3628cd50112018c075826308ba35c410480a308f636fc299853506760dac39488ab015e3c0c57d8f69089e11347c98f55036606bc3cf802109ee02e405d8de900fa0a541be8a7f1d16298c13d87c1012a01a476685770ec61b3436b87330b2e03a412480e3086a3e2c7c0845513ea14ba009c00b000e005c0068595000a2cdc1a78013005203640cb805f168100a60278b368027001c00b800d069e0fe43d680051aba06a4674811f024205940058001087a3da422685951f26117459b82091d8a3d540d9879f053602e46f4806f016203640098b411d1608cc2e585f5167e39cc1428463055a01f4030833b1cfa0e044558021092605cc3e0836b017618441e68a7f1d9a298c03480490ec615dc39c82530aa2161c3e587668017002c368402782be016404e400b801602ac5a0400d968e1eec203400b8da2005c005800711ea05340064021800e23d40a6800c801700145a08b3700022d1c005850b00ba00a42ca8b370042009c04c829480532d1c0008005166e2d04005812b066606c4298850b1156001c362801715f60184196809f09d616543d682ad0daa1b4c06585ff003e00640358029166e0ccc0d8850b11561b1400c806b0806023c215846b11e6112c063816702de03b418381dd0912026c303836901c2030a014c1350056026c1a98367019d007e00b800715f61eb40028b3702be171c001803f0d1a031c479864f00aa18b40b0400b80022d1c2ca8005166e2d041998017000e22ac00586d3003e00a400e8285098100a65a38347000e00040028017168e165459b8b41066622ac00586d3003e0ab40308029084600aa014c0070002001400b8b470b2a2cdc5a083331156002c369801f055a17fc06586d500c22bec3d6815f0c42000c12384230262015c3cc823b0f0a1bdc2fb8028805717fc0658afb026204d411d80ad10a218ac146875b00ed00a62258672803f0bbc1ee80bb0f0e0eec017400b800a35740d48ce9023e04840b28dbf08f6002c3268b3700022d04199800700521b1466a808900c6098c78188ab1f262d1c2ca87ad002e08247628f55036606bc0d680bb017237a403e829507ba298c52c85cb1ae239fc013833b04020dac06585ff1d16197c5258ecd14fe01a42bb87630d9a1b5c00f82ad00560064047806b01ea1224146827f06d201dc3cf875b0fba026c11d80c3102a0782015c2ad166e37a40d98cd50c9a33a41048d5d02be03540898717099e39cc1238243048a06fc19a87391b561e641838551086610ac25986c304d605247b480c4803f3d5400d801f07b6135407740298d8a00040028b37168e16541a78027002e001c3d68b41083a0184064805700520fe419988ab15f600d40008005166e2d1c2ca834f004e065406483f916820ccc4558017036606b405d83dd005608ec12d849d02da08ac0bb8067060e0a4c009403592b21b5436985ff005e057c1568003007e04c402d823b0dee17dc339402f966e0bbc1ee8a53098a0f34066808502a100ae5a3834f019210742ca8061166e179c098813f02820ab40bb8067060e00f426884cb0bd60722013c285005d005e3688b45000e005c22e843d168e23d4335401786a2032c0028b371682009c2678b450a72005c01a8247084604f41028061000e04cc40580ad0e6e2bcc05440278d8a032c0028b37002e001c47a8001168a2d0429c80650a161eec182803b066622ac013832f02760184015805302661034201825504b608d404d860f01ca12cc357849f02e20902032c6c50196001459b8b41066622ac00b800711ea00ac206840309f20f5436a86d3130e262c0f3866b000e005c00087bb168201840028b3706662d1429c82a700e222ac3dd80070366293452c80b900c901c618e813b0f8a014c099825504b602b411a8af30d5612cc24684ab157e17340c184f280cb110c355402b9682005c3dd800711ea2d140028b37000201ac04387b50422) (ReplayFast.packedGroup 4 0x1eb446f896f1156053c22b83df0dee035c3d2839f04760bc41f9401384b22d02008c00f000e00340028011166e04ac5a04011800a000c12c8b40801f003c0028b370a1606c41778003000e1eb43218b41000a01ec001400f800a000c12c8b40800b1b440028b41001e1f14065400f801e2d0403080070006004c0088015066500460658003000e190c5a0800500320042009cb41166e20dc002813b0f5a01840508040801f00145a080c9083a1d72002c0070006190c00280ab1681001600280070006003c5a0806100260ccc00acafb0da61eb4455814f08ae073c19789871316032c2ff86bd0176292c308875b14c60f342e6823f0099004e4ad8005001e2d040098b3f06e6146c163816302be011c17a828d00da005420e805f00c200dc068815a802b001c36987ad0daa0eec06687850dfa13140be800a802725544558003000e1b4c0a781cf017629645318afb0f5a1b5435e8783018e1d6c1e68a7f002a08ec009800a802b000c4b7841d019201843d680070bce04c40568143091a2034110817b0b99004e3e981e0801f0014003800311be2d1436f800f04ae06442d98b410a72020c0c48081006602943cf859c801f000c00388df168a1b7c3d6800f167e2d0403085390026115c19780cb002a04f40988133047602b448e835b0501)) (q (ReplayFast.packedGroup 3 0xb2408980610a620bbc57d801500720024156801900020014001800f00262cdc28581b105de2d041648531002a00e41568007001a11141dc85d5008e076408986d30f5a22c44598a490dd2031c0b3816f03ae1a3412382070f32002c20b87dd0b1a00c441340198d8a006419787a50266199405680450152041c08581c705d2037200cc50b11be1b144b285ff12ea11a4160807f051a209c0b38076802f2cfc455814f08ae1af437b832f130e262c06585ff0eb61bf4308816f002e0ab43cc883b103e013200bc7e5017e02dc2434015968200141648003000e003c006844507720184298801100262cdc28581b105de) (q (ReplayFast.packedGroup 2 0x62c005806104ae237c4b788ab0085002e59f82c9011600b2004c005000e000c007800d001209645a04009966e04ac5a04001800a0004003800f001a111400187ad0022004c59b81b10a160bbc5a0853100c2005c0658005000e003c00680031682000422283b90baa17440088013166e142c0d8804703b2) (ReplayFast.packedGroup 1 0x2cec00180011671000e59e8b350d89000659e86d1000a000c003800f001a000412b8009168203f412c84eb166e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000804000080000000000002000a000000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000804000080000000000002000a000000410000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000804000080000000000002000a000000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 85, 87, 101, 155, 174, 183, 206, 219, 235, 250] 0x40008000800400000804000080000000000002000a000000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
