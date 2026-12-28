import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23346588d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x6704e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239471865)) (.fork (leaf 0x1922a444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba56d236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744a88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1422741081d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a473869)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xca58d240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233464851)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd1d9c336)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbf57723a)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219422825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1be36c6b8d3)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x118a2f)) (.fork (leaf 0xe61ac31843) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c578a7)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1a433827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x85)) (.fork (leaf 0x13e25c4781f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb6565234)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021c437869) (leaf 0x132834))) (.fork (.fork (leaf 0xb212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c6284d)) (.fork (leaf 0xd219c32829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3a472865)) (.fork (leaf 0x19623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xda1a432825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394668c5)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1da1b435865) (leaf 0x130830))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121812)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xd619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e234466851)) (.fork (leaf 0xf61b43584b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba1540e815)) (.fork (leaf 0x1c629451883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2fc5089f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023846f8d9)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4561234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c4b857)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b45588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x18620c21803)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19422825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10617b) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122894)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xd219431825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635469893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5602c)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb8569236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x20238440861)) (.fork (leaf 0x1622b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63cc69873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x124898)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45288d) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1da334658c5)) (.fork (leaf 0xf21a433865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x73066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13623445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbc5712e0)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x128820))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ba2844e895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c54869)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcb58f240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0xfe1dc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c234466851)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb355f2bc)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xba15426845)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe619c32863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc558a7) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f63cc6d8d3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1942682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcf597242)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023045e8b1)) (.fork (leaf 0xda1a432863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622bc568ab)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c72869)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d236464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x87)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11b806)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc5588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3346284d)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11d80a)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0xea1a432825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23746689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe619c31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb5563234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d89b)) (.fork (leaf 0xfe1dc39837) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021f43685d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1d432863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x120890)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x5b036)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb956b236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e638c69873)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd85a9248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da39471865)) (.fork (leaf 0x11e23445883) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbbd702de)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca19431825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1181f7)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c64869)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227448821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1be2844f897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd259d338)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbfd782ee)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1f61ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235462895)) (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xced96242)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d234464889)) (.fork (leaf 0xee19c23827) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722844c889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc32855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239462865)) (.fork (leaf 0x1962ac45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbdd742e6)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744681d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239454869)) (.fork (leaf 0x1a625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62ac51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f80e)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232462889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f478881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023846f8a1)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb4d62234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xde19c27847)) (.fork (leaf 0x15e2b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1dc39857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc5388f) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12222408809)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ce38c53867)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1b432845) (leaf 0x129822))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43d83d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd0d9a244)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744d895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc5a8b3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469853)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1e23a473869)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5a034)) (.fork (leaf 0x1be27c4781f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x19224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd219c32863)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc59873)) (.fork (leaf 0x117197) (leaf 0x141852))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe15c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a32c6288d)) (.fork (leaf 0xd219c32849) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613d) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbcd722e2)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1be36c4f89b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0xde1b43582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4581300)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232463889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1181df)) (.fork (leaf 0x2022043e841) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11a804)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce19431843) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc33857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c4578ab) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x122814)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e42c839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2ec568ab)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x4f01e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb7d68236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10960b264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc5582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x124818)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x105133) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11d88a)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c69853)) (.fork (leaf 0xe21b43282d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x106a0b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2dc578a7)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1dc34867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x5)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15222414809)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4d88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f42e83d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xca18c22825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc5a8b3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xe21b435865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da344668cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d2394718a5)) (.fork (leaf 0x19226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb9d6c236)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9a177ca790b3e1d1438842ed94fa28e43d742eb837a1dcc35886ac85d3286450142d9876a0ec40da42c1949e284c4e98a60857f283c51582bd94122d5450242bb92f625f40d742b98ee62cfc0d7897b14150ade53f854b041206c413442b5882a1412159c95712ba2a42154c8f905510ac64a1893b15210abe1b5836d03510ab65428a2f10be26f44d142ab8326237c154c8fd036d0a9e18081a8853b04a409581b485330da41b381a883272a0c46d819311bd0a461ad835703510a2e1af835d03510a0e1998339036909f678d8f2a83e307c46c0427b83e235fa13bc1f11af9097e0f88d7a84a307c46bc41cb8396324a127c1cb192109260e58c8e848f072c64642458396322a0e9c1d31909090e0e98c82847b074c640423983a631fa11bc1d318f9075e0eb8c668467075c632423183ae318a117c1d718c108ae0eb8c5e8453002c62b422583ce3002111c1e717fd08860f38bfc843f079c5fd421d820e2f7a0f0c1e1179d086e0f08bcc83c7078c5e041e983c62efa0eacbb103d207545d1421983d22e7a10bca190bbe1e8210aca77014e084e203811a84230d940d441fd9502137c173832483f71d0435b870e80db01b40d441f98376175c45c85cc83ef047c53b41f59b2636540f9c2e9150107c66ba80011aed07be63486bf18d507b63de87bf0f821f0c0db88a3114e2a42017ca77023600bc09041e5811a021a0efcbd717b207762f08a7a83af316c0de8c5c83a731e463d817b8da21b4c53e817b1509074664a8c97039b1bac53c41cb990e070464440e18c4a038453f4113988e31145608c1a8017002c6208c30801707b408981e71806076c5fa81e517ca07845ea81d1039a074c0eb81dd0396002c7948f2716c9002e0058b728397072c5c041dd83ba2e2a0ebc1d71731074e0e98ba8839b07345dc41d183be2f1a089c1e703b6041c0f081e3182e30646028c0718022fc45f98be717c22f3c5e0811303aa07445d08ba3173a2e440848b8e82272ec45d5811314ed07b60f381db020e30ac6168c1b03d6304c6008bf317be2f5c5558bd883d7306c6028ab9180d07a60f48b8d03722e3a0f4c1d11721079e5fb81bf17f1076e08381e517c5041e0f381e903b607540e88bb3176a2eb45d08ba3173a2e440838b8e83d3078c5e141e783c22f420f2c1e503c6077c5e241e583c22f4a0f1cbbb00062ef20f0cbc903762f2a0efc1cd03b62eda0e6c1d3039a2e9a0e9c1d703a62e5a0ebc1dd03ae2e220eec1dd03be3c9c7928b6283bf002c5b841dd83962dfa0edc1cd03aa2e920e6c1d3039a2e520e9c1d703a62e1a0ebc1d703b63c947918b6083b7002c5b741d783962df20eac1cd03a22e4a0e6c1d3039a2e120e9c1d303aa3c8c7908b5e83ab002c5b641d383962dea0e8c1cd170607440e98f1f1e3a2d6a0e9c00b16d107460e58b76839b07340e88f211e3e2d720e8c00b16d507365bc81cb94e62dd2005ca6f16cd00260048b09001507260048b070015071e0048b05001507160048b030015070e0048af90015001e0048ae3001500160028aa1000d07060028a9f000d06fe0028a9d000d000e0028a9b000d00060008a99000506f60008a97000506ee0008a95000506e60008a93000506de53a8a71151906d65398a6f151506be5388a75151106a65378a73150d069e0058a6d0011068e0058a6900110686532800a833f25b4005419d92d6002a0cdc875000d06664398006832f21c4003419590de001a0c9c86d000d06464358006831f21a4003418d90ce001a0c5c865000d06264318006830f21140014185907e000a0c1c83d0005060641c800282ff20cc005417d8dc2001a0b8c6df000d05b636e800682cf1b6c00341658db2001a0b1c6d7000d0586355800282bb1aa400141598c1a001a0abc60b000d0556304800682a7181c00341518c0a001a0a7c603000d05363008006829717fc00341498bfa001a0a3c5c3000d05162e08006828716fc003413b8b7a001a09cc5bb000d04662dc8006822f16dc00341158b6a001a088c5b3000d043e2d880068213161400141078b06000a081c0070b020012080c0070afe001207fc0070afa001207bc0070af60012076c0070af20012075c0070aee0012074c0030aea0002065c0030ae2000205fc0030ade000205ec0030ada000205dc0030ad6000205cc0090ace002a05bc55f001102d629a8008816714c400440b1881e0022057c2f5000902b6179800481570bc4002409985da001204bc2c10001022615f8000810b0af40004083856e0022040c2b3001101fe158800880fb0abc004407b855a002203cc2ab001101de0c5800480eb061c002407383060012038c181000901be0ac800080db055c000406b82aa0002034c1510001019e0a5800080cb02fc0024063817a001202ec0bb0009016605a8004809f02cc002404b81620012024c0af0009011e05680048087020c00040418102000201ec07f000100ee03d8000807301c4002403780da001201ac069000900c60338004805f018c002402d80620002015c02f000100a60168000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xe1e1c38a82870b0e1454145b583821b8a2d9c1bb010d13ce0dc803285ef001417b447788ee2a1223fc47f150911f623e8a8488f711ec54241c5838a13ca2d8c1bd0d5908b61168a7c864f0c9c54045af8e1a29e22d6c70714f116ae3878a788b4f1c2453c45a583922982197c32f15010c961928a808b231fbc53f458f8f2e29ea08ec11d14ed046e08d8a7684df09bc53f427184e229fa2c6c1bb0b99162e3f88a7e8b131fac53f45658fce29fa004c0090ac908c653c8747139a1c32110c5a514f1078e1188221189e044c6288a77186230d460f81e3180a03846034221844230c22c3c29504e9161653f87e916721fb22c1c309061e06a206cc0dd01b206a22c0c7f90bbe19522bfc92d169a24ca2beccc90e92332a2bdc41f035115e600485470ac904860908a7686532a04192832905b600e40da45398a722eba110c2211871009e0138eee8aef009c77641df83be2f6a275c4eb17d515d653e80a70546089a2b9ca7b0bba15c653d87c10f350cee6f2833b1bcd15be68e87c51a3d15b671988ff1c6915ae4a48037125e21ec0d745538aa612ea2b4c311061624ba2b3c0050369158e6ad82291ab1157e6958d2d1a3a347c6888adf1a1115764838a908ab71ebc53e44e989d22a022a1c2e708fd14ee1698a8288f3037c2a682748767284c5078a90875f286450e8a8305a611921a5c4b915de12c2195c8fb11ee2a42150c599112108a64118a7f054229da111c20b041206a210ec6cf0e6907ae1958a8083cf106c262846483b711e454241d78372163204bc06f012e06a20e9ca7d0d8e1efc3d941cb917222d40d7412594ee07dc5578124821b0ecc1d78a8e820f37941a58de6801714ec2a181cb03a6078463b81d704460874005810703b6079c62b8c5903d604346038c470c722f62086cbdf17e608a46028c4517ce043453b422998022fbc5ff8c15184e30c461e421d843a303c11481131845088e11481130446309c61f800b18b1150e0e88ca08a7732cc651423383a2327a0f0c2330a76088461f81e1044630a229dcc55044230e4618422183c2309461181eb03c7075460541e183aa087460841d5844214ec2a181e103c614e40ea454383be2f7229dc4eb17d914e653b8bab00c22eb229bcd67000e35a229acda1000a368a299cdaf062236c2298ce610812398a286cec109923b0a27dcf0b03923c32112cf1300123c52111c21d182a089427581db17e1087611184fb03be087227dc4eb17dd089e1138a7c89e329ec50b86bd0f2d13be53e86cf10361eda275cbe701522fa2272cc45188e1a8c34e81b6863329f4367881b0631136e0df81b489ab0b8418482c289a7166c38844cf8d8a1cea266c8931132167c0c481b6899717643d044c78f3a29ea260c8d9150512ae3ca8a7a895338cc71a83b7121e2a0a108c361042102661d08099074d12963858a788933016c1924497942a25c4505426994fe07fc0d88551052a09a2243c487091206d2067c0cd019e06a2249c8a1115606da188c3111501124646d8a82891f142c20d8504891b3a9c4da8ea888e7242c48881b688e312e457884b285bf2a1416f848708df11fc565847880c301845404469884212ca120cd1d0482347a1ccc6a50d4e2a4218bc8cd062d0c4e53f86ed0f021fa2180c879035d00de465803683073bc42968ef2823f060c01bc879125d00d630e88cd125d009e7748eeb0732286c54140258f961f1c5484023804a008c01a8469024629dc08f8aad14fa10ec0548037004e06e418983010d9e2a1222fc4df08bd11a653b84071501055e0ab836d0292052c327446386522a02230cccf19c9117e173833088bb21540db4123824629da22dca7f0dce1fc222cca8508af109c22ac4df0961114e4718a82830f276c22741838306061c448438b945a0e2a0abc15702a6193a135c26b14fd113e2588afd09690f3626f83cc889b3b540e28ed688872b6c13543b79c660edc71a44419d4e3aa44e189c5036d10fe0928a76887b06dc42a88e2887720a40fb443994ee2ab408f40a9815229da21bce091c39070e73681c31cdd103e77a840e886b29dc14d811e88671ee453e441985762a12208ca8109ce0ca20e3c1c71dfd103e0e38efc87930f24541440988122a021fac6e50d960baa1f5ca3114562a421f4ca790e361c9438843e5934e2a121e9ca790e361c9438543cf8ba60d0a1e6c4130961059653c870b02ca1c220b8c17114f10f2e54289a316b2269a1c8c39114f905c60b8816d0e0d0f261c18ae707090f1e53c87410d5e1c421e0c7430e790e763a1874715210e6e753848b1d510e6677485111dd5071e77c81c71df50e5e43c88cb109a212a1cac6cf13410e4e15d8a00872328dc36787ae871728cc54843758c3a19421b8c54b05ea29fa1b7ca7f04060cb21b6ca7d0f722d0c3d8436b93aa106c259435f82ae059c0db430194fa2a040fe830106522a140f989db146e26843d7877f05750d764038a7a868f05640db434394f20cf435886b7035e06dc43c884d11210cf653c8709166a1c1a17ac7fd05e90bce4ea82f284db09b453f42ab85562a0a196c26914fd0c76466877f0c3a173218dc47b15da11f218cca7d0ef628dc3d74317919606ba189ca8106022bac1944301865a2a02139c27314fd0bfe428889085eb2524311865085e7104c25b42f185fe0be40d442a7860a)) (q (ReplayFast.packedGroup 6 0x1ad62eb858c8d5b16744498685028a2c4c32b46ab8ba616320a3c59f1126051c25246a990a206ba2c9c59303ad1a5e53e86c30f7e17ba0b1c17d02c617ba21ec89102762262155ca8305560aa42ee843c8d2b0aa40db88550b811a4e26c84bc8d2325442d0868f8bbe201c328468d8356139c258468b94fe09e4144826e8d132a0c0db82a90bba17022bac7fd0d0105e653e852902f215d2343ca7701be0a5408d45119452144454146599506177432c4685828a04ec32941538b1e054c263445b8fee116a341c6c70bdd1a0637387f2896b13a425a46698a1619a233fca8305a20ec41c3467d836206cc10845c58aca2cdc2e2467b8b2e075a33cc6f50de606ba33bc3fd01920f5233ac6ef0dda06ba339c59903ad19c654185d7144e196654188590cb119be4b98975035d19b6290852d140119ae4d889b3036d19a62888a028af710742bd42c7858e0b0a333c2e5058510be16582c282e705cc2db442d885e10b40d4466581be0ff41ea446f88de2a12331c4c508d119864bb8979035d197e3b38a7a8cbb38f471f83b71c4e382c70a42cd85960b3432cca8312821242242ca7f0dce1fdc2c842c1950a121428b847e8393251c0e488090581193626282fd096d192e542852902ee11d2324ce871d39183e7438e9884bf39f472c825e8c1b38dc723460b9c2238a2304ce111c45181e6f58e0083eb07d46ea46059b82375229bcdc11bb514ce29b85328c07348c69c46019a4634fa2ffc2451a1917ee67b8d0c8ac733dc6894237846e339229acca9198107460e88cba84a332a465d42398472183c71242398472183470942398436182c701421b8436158c6f6421b83ea14d46eb41f583ea086c11c82511b1507d60fa8dc2843717ec10d86091aa117ee29786071a7514be28686051a49143612286031a1d0916122860119f1091611b85ff19cd08de115824519a108ae0e88237197907960dd8013051607920e8c22b03a232aa019c00f001a06e402d82f1006513ee2048964810f06ec066808d0402021a226c8090392253c4e98a2514c1093e41885fa841f14bc10740938a5e024a0eac1d5049d07a60ea8c3503d21434626422b83aa08ac27d8c36804f113401345398a72009a309c44d0c25191e29c86128c8b3a8c75a46439d4a3aca320cea31d6518fe7418e928c7b3a0c748463b9ca209ea31cce2f1c8518ce7188e408c6338bc720462f9c12387a316cde11bed18ae6f18df88c5309246e641f19a8a07c2313cd4703e1189668d8d2e8c37346469746199a3634c230bcced1a05002e0058cdc849f30d411541d5849e0754606424f98123082112cf030449090e780822484673c0c78342199e023c1a0f0c1e11989002e0f0800b198d078e10c8cac83c3185c119824f0486078c0f08c748c2f08646584615843232ba112cf050449071e77b81c6804f3b9c01346139dca009a2bbcee30aed18467708576889b3afc22645399d7a1132298cebb0a7113ae75c84ea84f7397c13d42779cba09da0e1ce5b038614c473341c3838639ca307ce0f0c1b37fc305cde90ac7374c29ac1f51b7d09266c88248848f363c123423d9b1a08f2299cd89047107d612885330a6a361c0fa8d968a6b14d46d245338a6636ca0f8cd5703e108be6aa822e843f354c10f45379a9e086a128c60904a214dc6a685631ab914de29b8d6a8c1334dc303cd210c0b342c301ccf50c03338c2ffcccd048b32e411bc1d1194d08ae62581e883a314340e88245046e31b4624822a83a3074464c450d986613ee6048c1c83bf2e740ef427d9736077a112c27d044a13ec7884225844a3c6213ec27d0a1a13ec787450d844a3c5a226c44d1da61434764444d889a3b7229cc5391da214347634539889a3b6a275c4eb1d9e143476244eb889a3b6213dc27b0a6239aa13dc1c31ced09de13b85311cd109de0e18e7484bf097c2988e6484bf070c73842498492097c0fa8d9e84bf14d46d642498a6636ea123c247049207d46ce42498a6a36aa123c5331b7108f611e824703ea366a123c5351b5108f62998db6847308e411e81f51b3108f629a8da6847314cc6da41f183e208e42b18d64847314dc6b9422f84f608bc2b18d62845f14dc6b8421f84ee087c2b18d60843f14dc6b7421b84be086c2b18d5e843714dc6b64219843209240f18c71047908660e88c9c83d307a41238239045e31ba0f4c1d11935077e10f84eb03be086c0f482190a7117f676584e91d9901b652c8a5b14fe12d425d81b300d915767198e3509521572267c741099d14ee50b8a1d143214ec23645f9950a147c2a144d580021352269ca790e8a134a2fbc1bb0186028404343af942e0eba13ac0df03fe0a542a881b104e917d60dd80a5010d06960dd808d06a6021a0adc1bd034a05d40ad439780020e5a18ec1bb063907ee0fd8a788be70e9c57683a8887310e409143f592fa0fd2060c1bf018111d623a8a848bdf1edc53e45ed8f6629f22f4c79b14f5179e3cc8a7a8bcb1e7c53d45e38f6a29f22f0c7b114f9176e3888a7886ff0dfc54145d18002212a2e7c9a3150917364d58a848b97269454245c993422a122e3c9a9150915860e485608b8b1fb453f45c38fd229fa2e0c8e1150516fe46e8a828587000416145bd815229d42fc45bb91be2a0a2dcc0030b8916de0de815a86fb0df4541438187022a0a1c1c3831505) (q (ReplayFast.packedGroup 6 0x195458586568eaf1d143ab485b988e311409b8a768b1316245a085c28db738ac36d82768c1b0e6c2208a84869337941a48de6868b379c6f2834515010d261a48a8084bf183412f484f94fe1b9c40d859090971ebc180c87b0601153e2a78a5d14fd212653f8565164216422f1c5e3165e17b2423c51114f5211653b82950241163630e85d30eca1632255cb3b0955210e53e8d070ade344469347a994f216843d44841926e2c8c496478594321e1241fc78515051dfe3a086c30e790bb653e85f10efe0bb241ec8c1118a06ba2c6c8c50be21632182c1b3001a0c1401f882c8eb3130c3ac455f9a5a157c6838d109077250445b87a7107300dc0d7483786a21484247427184e22adc19648358cd6171a231ca8103d62ba4231483385c20d3c2174831900e2092417ca35092d1e9606d84f28ccf22dc3d244298852199a416c1a9019e13ca415c6e9105316540eb482592921684329482381ae207a410cd1d0f96347a35fc6bf14f1207e05185b28187030c06281a88feb122c2508a85036a270c3fa481d8a8a3a321c1cae507052066273864c8c6f2a14270847488fb2a14270847c8c6b18dc31a81ae902f046c55a811c902728e4506481185fa2a021d2c3a715d20e92406c2db03690e1e541838715520e02208c05f0821172e54285cd1662172a405c0550871202635b81b6900b1fe42ef865090071dec51b8a0c9003000c1df81b48ff702a405383188feb000c0db47f190c217423d7c623129224ba2e2ca7f04520a8c3d785c48fdf06bc15d886110f217423f4c7e914fd1fb611485ee8e071c0c53d42f58b420bd23f5c971146a28323f4c81b09091c0e3b784f0809307dc024811a887b1f9c01780990369065e44c843d032e06da102c703040a29f23f3ca77025202740904693897e1a4a3cbc34d01a60fe43cb47e3880e029c1d047df825a04bc54747a382d616da3c3c0af0369069605281a48c7715542a58a02872728dc1c9437f95060df457a837e8c2b07040db45fd950628643c3453994fe188c52c85848a6717f429c427d8f4618ea12fc27d0f46097a275c5fd09d5070e3d181c283df07bc30a452f8e0214ca11ec7010479077e0f781df0a5e34fa123c701048d18a6380862883c707bc0f141e183de07820fac1df03de1c040fa45ff83de077c2ff450d83de077c286423983be1c040f782388437077c0f78701043638020e8c1df03de07423eec1df03de14bc69c423783de077c11b411383de077c089424583de077c1228d128c2f002c30b46478bfa191a013c5fd004d184e2fe86128a6317f4298463f84fa18fa31ec27d0c7909de3d1827684f71e8c729827a8fb309f473f454584fa3a0216ac85b05aa2a0a201c52509ba100c152854500111f5e0bb85b68fab2a0c16983db069a0dfa248ca83035e1edc42884908fa706c40d981a88fa312dc56a84ba8f9b157c6788cfa8f971f5c3ea81b68f8f29dc203812103ee028c02d81a88f7316fc5a385ba8f6f22f445f81ae8f6b28dc3b6ca150ed91ece53b80c9024106b627381ad09611e164a287848f631dec51c8a008f5f1dec53e47ad94fa28dc36785ee83d32a0c70683b703d11eae53f81ab052609c23d4c8070b4d0cde53f8295018e09ba115c1df03de08ac2be8460866b0cd419b8a8e8f4f21ec3d2c941125d1e7e19d8dd91b7a37123b4cdef1be20cec6de86048bc3178459d855a8e071da453d45a38fee29ea005c1ef19461e7c005427d9cf2108473d41ef94f207bc53d41df83be168c13e47018e021c0c54147a39cae255472a479f83c6078234ac69515051e7654282e70f37137c23a405180a2008c27943e787ce0fbc547467f8e5a19fc0da4799909a21742e8418f831e171a3cbc3df07a9035606a80d3125d1e5617383f907551bee37d8a828f2328e429583aa8f172c4c32947879506216c3c2c5df09211e0e53c89d10d7a0cf20c8c893032222420b3c58f02ce17a23c0c2e3058504ee0a2813b0c9d1de60528086831f063c2e445138a261dde28385048ed71dac53e476d92e228123b5ca370d051be637c889886830d040da475d94f21d0435b81fb161e176a3acc4bf151d1b5e53f82930dad1d5e3a081b68ea73abc758839b1d2a3a6a18dca8502de122418d474f94f61f042ee81d483d338547138e3883ab29ec2f38b2b0bd1044e0ea811303d11bc63788a7a8e7f37146ec473399921d7466542178d6e201c10b472d9506023c1da83c88e5738cc1e28e3483b72a140ed8aeb08f91c9e53c86b70eba16aa392ce891d351c8e53b80a70235087610c8242822b087436781148e4333243ab8cca8e3f33cc67d471b8b7a093c4b34717853609b2239ce3308e638d238ac14f029216ea388ca7b0d6e2004263415588a60554248470f83fe08040d4470d94f21c2e2cf89d50d891c2635881ae8dd729ec3df86ea8e0f33243a78cca8e07360c16a8d848e03360c42d8d848dff21644c646fd84fe09e454746af8d5e16c208ac1150e791b7e3de86de8df7215444c819708a51be658788968d0729f43df86828de31af453c46eb94f60a0426386b714f11b8e2d881ae82db05b426346e194ee0a6c08d46df8f862a4236ece2b1c791b6e71e8e4c8db329fc14d86d783560cb236ac4df09750dbe14a836e8da72cac25246d18f8206da365c6e50dd206ba363ccfb1a211b164498b471129) (ReplayFast.packedGroup 6 0x176a2dfc7710c9a16fc50540cf8352033c14c85f48c9b193453c49a18c42252443d89308c9b26541028653119629ec484876f14fe22dc4d081b91502193440384c505fa269427487d10ef215ea4d2c8cb14f6242454088b715060b2c0dc876f14fe08140c7817b134a232c53d89090d7e063c2ca88070c420fa443d882a934b26944ca82050ca622dc4d088cb14f61dbc53f890903722a0432688070ef126962bd81a90fa616da3bcc5950c4225243288a7703ba208a326ca830596131416982fd000a0fb43bc872d0af606a43e9864d09d2063c0bd85b702be06d41418045808a0c524d1c57b0fa612ca4d0c8cb03161dc44c2890914f5075e43d81d714ee2a040308295018e08521d5c3a915660eaa0c5c18b0332172a236c50b05a6106c236499f85b20d441c444c19506177c260499d9a3a08ec68f483d831a066c2e545d1835e20f42e8499786221a345404987930e03866028c0701c229da3f4ccfd1a221fa23b8c189032a172a102c2050ee229fa3cdc0a70f3516fe53d85bf0b96066c4ca8997133a2504541499d93fe114a4cdc7551bb9265e4cb854b0ede29fa4cbc76f106e081453f45bf94f606344ca89ff0ede29fc102854b106e25fa260ca8309822d3c2df499594fa1d9c53d4987822630c24c2c59710f6252444b497f950625042294887898a106c3e848839106221c3284615877e242c30a431d8152029c18e8a7c8cf7188433d497785ce14a43f14975876a02742f9458594fe1fe42c2496f94fe1dbc2c2496d814e25924b5c21f1a4e34f24b4c34f035125961d08af50745257e4af8a0092c707a44334961928a258201cc03911551e163c28a8282cf15c40b349618bbe239210fc63f043d14be31f852e845f18fc11746278c7e189a0f8c63f03e107d631f81f4843718fc10d495f967e282a167ca83036a0b6416783848c2b18540da413194ee031c0988120912b29ec2ef8894852729fc149832c88eb2a1417385f900e611d24adca771177029c422435586aa22ec54149598a3e14ac5044953899206442d08a78929b25442d08650929728644588a04928f0c2c4a1c4e7089d0ba645b82e88dc329dc02f86e0927f29644618a00927b15b4710471f9a56157c2b7871e927729dc02f8124926709b422187ec925b1cac2398003090d24863bd8a571466281a3e5c7cb14f51eae53f87ab156e1b5a48fccc90ebe332a3f4cd2919e217ea22dc76114fe206c3f48b2908b51d1e7558ead091a3a1430743419d4e3aa44e287f4820f37946f38107068116ae2ed8b0f0b551d0e35b8a7a8d7f1afc53d469581ee040434a42b38e861d1c159407194fa0a541168071044d1b8e54286e309be01cc23f491b89be120248bc0c714ed24560f384c500eb01d42364913839a11c22b2ca7f0ef615923cdc295044d1b8e3cd8a848d6702f406586e50d661b24371490f80ba08b2401ca591005243604d843e83d72a041978aa703d524263b98775035d24166f284931bcd240635b87bf0e8216d247fca8109da017c19246cd8d9a16c247bc653140123ce34c869f088123c653b840100b613cc07a81f68c7f352c4078d4883c318fc0f088ed197d07860f08cd691db33246658ad9196d23ae6fe8dfb06aa22ec54147f59d4e1fd475446e38cc21b8a473c143036d13d642384f51411238e27484df0b8d1bde1ea83e307b22a3a2b2ca7f10361bdc2b248e190f6164a36ac4270da9237e06181e48ee31dc453d48dd95221f0c51085e891b729ec50c876703a9225653d8a19100e1dcc44a444394fe110c136436f86de29fa0b3c167036d22a651f851f0b9121be42881cb0ba11a0e53e8a370ece1a0c36885ee8f0f38e471d856d1c421822030c06114ed194e1aa88b7150518960ac864e8c33189430c8d1d1a3e34546848adf1a0d054632981510ca11c0610183368c7b004400b821105c20fe41d0454594062d0c50545118aaa296413544519bca22a46f3437d943214441d7853b00ea11441be80630f0d09ee13d8544847b09ec31e421f843e08f231fc1e119b115162a2863e8493151474741c3838638dc7254247848e1c041248dce8fb3091c6e54755848e37220e1c1c30fb109de727827681c7038c4374751876e2a0c23987550ea2157246cc0e114ed234e0708a76901f203c53d483381c229da216c0150859204e2c181a90af620ca378c8b1102517164bd885f072d105e14d85c485030a0437885a685cb105c172842e8aa713a42a941e5801a07923fac4a30fe90b2e20e834f05961352138c27114fd1ee63dc8a8291a3080407183650be91f8610281cd0fc20cb2048c1dd14de024229ac1ef0a69233e2ea85f10639231e2aa8a06918b29dc04d81208bc3178453e48bf852a29f245eca35141522ae53b812315760472453ca790b420cf4264857b08e1228e50c8a0691371dbc50148958d62163a445c623110b206c3bd85749103109c542487f89c61bf2278ca7b0bbe201c278487d946a0af243bc4c5096521d67268276885b10b43c048738b422242438c229065921be07281a88d83016c09146af8d821aba409ca190ece204a212c423084a06a2255ca7b0956163a436c40107a921ae06b80db035109f613e863c869312345424345868a0d24547443f94ee0484553843e90d338e4433c7d91c92070a432c9410ad104de09b8a76886b29dc02f843490c7)))) (q (q (ReplayFast.packedGroup 6 0xe646224a6394fa14b453188a8911f124c4474a6383e6156c05483a8947f02a41c845638ac6087a121c6cf031d086610c82428a7329fc3b787f90a71162e53f87611036162a219c433163a1a5a3a6c84313fd1d2e3a5874d152120164a88597100926c6030873a932b044c128497f9be6269a478c0a10b65237e6de880a9097175442540af815e0b6c1d1473780c21cda437ce2d1c79202e29b89ab1ba21812207ceab081d1ace4a0897f0b832c5c2e0430d90163a22068c0d1061a23c2313c013002a237a074c87901d221ba182c0e90efa1aca007c011001e0c12123c627048d07c60f882468c53189c314423383e218a20c1c183046508660c182188c5f265431749a9932a386a4d3c9951c3107860f089a8845f350c117495399aa269a296c52b150a28fc2968a7c819f1c3c067414182822a0a353c6a7150522fe3b788be8d731ae453c47878f0e2a0a34ac1030d291c0626289528d5f1c0453f442d876a14a41a683f9013e0b9c1d64285802210b2106c80f05090316102820c80670314019467b90f619ea31fc6e50d5d116e22d8a7e85cb0d3c17241e98c7e07a2297c9b10a5d202e433860b1c711ece53b87df0f651f7653b812b1015164e2d4859285af1f7475442c385ae0b0a530c0a1023523162f886b48c2f185c297449d918a28ba24dc49d093606d2517ca2f1d4d231653b813711891fce40d87610fe5244669386008b6f16dc53b421f92221fa20efc1df043d11e6101829508f1291630e8621035d23d615488f488c311842b149b199e2185a10ec53109d60872489c531081d15764d889130ab926ae6f889aa9093206c4244911902e349a0bcc2050ece05e2485c31f062915de623813d1889103e01384eb030615dc119840f044923762038a448d4f2154485897e8283177448887b8827f311409f81408d4b29ec2ef86a50d4e237453d4a5f8286044439b4a5b8382041a51eca3d14ed205e2b78d0889b73a9c75484410946128426d4777902e29da11dc23b0eed06860ce81a109f508fe68e8d1f104208fc11d856694af347468f823f04760a0a529c2491d3d02b605681b4823304643284a3187fa28c2526ce331c6a0eee1dd83c3151d292e6a0822e9493334c4d34a47852a09ca522c3691461290e14c842d035129066f789aa947b0a8c10a4a3b84a21182199ce151c4d0bde19982f69463028c1d04a2f93be3aa22dac7bf0b6928ae06c881e9453118467e4a2588c217ea511cde51bce11444528a908c2b38cc71a872b0c2928862bb840e943b371c6ec46159222185250dce27141737bc4d58e148ed31da44d549ff9a7a087a4fbc46119fa34424f9c2e1074127c6053807093d72424174414182822a3a4f0c2e10585277e25084a303691e1e42c8a1502a91ae63a086b90b5d18fe70b8e270f0e18fc71c4033807e00ca40bc0a7102d277614e843e91c316a447041f583ea086c30389db867636f24ecc6050c0d063642887f0831306340c484528ec71d8c3b281ae91fb23f43dc49d5902e29da4e7c6fb036d1c2668e87091a3d01e6196807904d51ce65978738937b2a1442f89bc917f29fc1028767117e0cb2427c1430c9d1dee53f877b109d272e35f85da93930a5406f832c8f371e6c53e46038c061d5a4e0c36307c219da2d8c6c90b6126f64e185ce937729fc06f86d8936f29e43a086b70bb5200635e84aa8cab29e43a2859b0949046608c86548eef1c240da421d804e15dc10e47699ba22a046e38dd90ed114567198e350e56200423944978a5a148424b404d8a2a1dda011c023009926d6088873a936338cc1dd8e3491d7044432747dd9376270454847cd90aa1b423a3c6210b2e194231fc3b71c1508760c1840f043918465428e951d361d1a1afc611081d08ae2838509151d05160a2835e81c31f34070822a8c0f23ac30341df81c21f340ef462f91d618ba21bc8eb086d07d607087cd03e917fe07087cd0bfd143607087cd0a1908e647587cd01c218fc11c41d181c2074230bc0e10f9a1f7211bc0e10f9a08da089c0e1022511863e68460848b1f340708244838f1f3430b400b8f9a002c6768d048307060c0e3440f8306103a4d5c8eb1c0926a63e68cea934f1f34674499591d6381a026c04d09e524660c9835e8da31efc36848c5813604722dbc28f026623120b4c1690b6d086e3e688eb01c2374410d4913800e2a3a450c58307991806300821e9137285c44d438586aa22dc1c24897880a002242ec85912fd20f645b88a28307060c41e8a851de228fc7794183830629f241ecef10a563bca2afcd170abd19a62498a8109be0c2c17383f9065d10462088a8082fb142c423866916b2281a0b6c17d02d91c263e2823f14f9163e2ca870886bf163c1af85e88f9b337c1028ce08ef329f46848d150f991c6621089128c9b37944508de68c071c6438e818e8b7f207474f446d820203dc33589c3098a11b2158c2b108a5130653f829510d609ba022c3ed0089079e16981e683af075c53d43978c0614ba0ebca8503ae242442e839683af1dbc3ba864d031626543b88a810b7e296c26089a9037202fc53f82cb14f21b2c0eb82fd098a269a0ebc87b0b32075c48c8896898316fc52d818b150206e43b78a7f107a08143b884c1130a0bf453c8807098a0b2c4d183530ef126a641e877112fd269e4d18087814a0d4c04349a58566) (q (ReplayFast.packedGroup 6 0x2a122b0c20314f633c42f9447d84fe158216fca7b1432177c2f44095852a1dda045c08b012a16ca029ca850826138418d8a7705be11f414e8053024902662058578803b14b451b8099003a26da2e1c8b70b852abe540840705ce23fa4eeca77052a2772553c0df10d922f651a88bd167e28020d2c1a51025219e43383b71c711bbe377867292e723cc16b458194f219d42d341ad861e06b2215c42b096111765418453029e117208cca830c4625143fc85df02321602336c3170cd9192e54282e70c9523f60f982e7155e02fa0fecaa703f903860708a78918b0b9c55945cd90d61732381c7eb091d18060f081e31945155e53f8a590aad0ac61588a828b83180453d42878b822a0a0efc21f03bd08de1438a7e843f08dc10f451d817a147233cc67914fd051e0a38a788b47168c3814099946a0262429c85314f11fc64b987f08b9b173453f405780ae2a02457c8b31189217647e8a82831b22bc0c6484990ba2a0a2f1c5e314f91696047884888630d9c218452b845214aa2c4c9d30b490cfe19f8a8281d3162453f40bf817e03a2486c90d14f12ace29483a2839f05ec0e7873a9563233435546d794fe1c3c36b4aaf92f62a12556c30b150124660ee80ef05e9043608683bb0d671acc5414031865e00c4192411982322462555c4c50fa1280e26289a288ab20145018a8508421152554c80f0ffa09ba186ceab0c0a3a6c303830c88f72a1423f8acd08f51d7e3af84a4954f0c2c54045718ae229ea552ca790d621ea2551c2d50df115c62ec8570850f0a54387832c841b02344114093841a024c143470383ba1c0a54bca77080e04720feca8107f207f254ac4bb0fa2005e52e8a7e8023005c00882990a420e82535c0eb01da124a51dc4c90965285653d8a8314321a442ef88950c42187424849b780e206d24a6c1cd0965245665b8a79194615f451d4853900e26da3f8c8530fe1244e274888691f7081410182bc87ef1d9c51b82bc825f29dc09783f70241121653f876f090905b6510816d0c922a5c27548a383ba023c17a447d950a06d4243847c913f38ec433477b94fe1fdc3b7877b090a08a4116489d85a62452425c1510ead0c4e45b8a8305a20c4a3f5c7eb14f50d1e08c83468fdf230c3f747eb8a9614e23c2ca83116e1e1238fca77025229aa313c0a30c4d184650b84d591861faa158c32b056105b674a8e8b1d361844758891282a7054c0b681b683db14843f1407780ee22740f64431886213521c1ca8307060e02113ccfb0ef2345c38f404f82f61b3c113401d803a006404e82d9074d011e02388ab00c601641c04047808e013c1c0480194f6201c4004849876a027409480c087130b4c1c4483b8a96231a122c5770369087e4c381ef197e292467e8245043e29ea33cc67910911bb653c86e70eb91ad61ef8a68829f05240a787b88abb157471945dd8bba17a2300c50d0c01185e684861685af0b5c75346718842106c50246678826138425c465f950622e433845e78afa29e2295c0a90235026651b852d14fa029c04c4417946a24fa189c65307620e1a16ec2d9070d0a4e10282930cbe29f20edca7b142e179a024c0490616296418886230ccd01de36f889f03d9012603b8a7b0092108454e404980ee29ec52c8049116e2a6a024c623150a01dc53d876f0fee2964273869114ee017c20b840713aa02a445b88a30d6a14ac0ed8049018e0324189883a809329dc542804903ee04ac14e848705ba11fa366c9510b42193a2e1ca150b8517562ea894c8b871984501407780ee1dbc53d416582ca06da03bca5909ce01dc3fe86230b861bbc3768a950396152442545c3883623ec2e1407794f62a2453e841b11f6116a03ac07508c901ce03b807303b1147615d86cc87ff0ffc28e8578943f0b74240484b90960bd247dc54b0d190c1e1b0830690c710dc31847ff8baa218a3e7c7cf036d16963ff85a482e71afc0b9433f915a287c47d885c838b0cfc0e24aa18e8a16ba54fca190555239e0c888e6953b1dbc52c82e8912f149c44b4a9b8ede294650c8804911f05944474a11888e11fa4a7ca8b094916964a785a491471dbc451482f916220ba2d2ca5114221692150c87b05412a660548229087d2a5e1cd8eaa952b07342274a938bbe0bd2546c301032d2a2e26484ba8b830aac15485c088eb2a1428f8474951329dc02f82a308c52a1e75b853088fb05bc23e4a75950a147c3ce490d8a6a15f4524448994ee04a448641db950a05bc24481da88c729dc203877680af015c19c846294e70fe41ea456399e233ec2b18a7a900b281c5ac8a028b9b1fe431185c28937349c117413f988e311409e885b093604fa1f2c5cd16660f9230fc61f10090d164c3834494e3296441e4a6f9be618ba536c3970ade29ea2ffca7b0bfe15bc1cb43458a6a2922003ca23000e0d120b1ca7d150a1b3c08a855b02c617ba183c30713c1058e0a6816293830c0c4e0455d9c6a0f0c2ae4843820e06fc48245f399f6210a0b1c5c7031e058c0db4225814617ca0c1c183044929ae04e81228a0b148414c85048b1729fc3fc86230b15205e395825e827f04fc62346018c02205c0ef48fd8bba23f20aac155032e114a13bce3904ed07a60f4827694d303244364a678fb2377252dce3b04ed17de52d8904840f081c2fb443394fa1b0c3df8432903f0a6440f4a65988e) (ReplayFast.packedGroup 6 0x151444d820514fa0a54139880f1339048e52581f080eb01d467881c71862044c0f781e119fe1864651890d044e091c1178563122a06ac4108a8080eb33c403a8d351946078c0f08a2b19fe07c45258227121a261a056cac503e101d653c80ad0dce152c54e8a8307da297412a87f70ede1cb413280ad0246152c54e8a8305a6131452e82610ede29b4198807505fe250a198c7fb0a962a7454182d307da297412a876f018e0cc417f83870cfe0e34017433194ba152c2d98a6d04c2031c4d584071501099654282650a5213dc53e88cb05d618d43f9426599e2071c618811303de078467f8619018e014c5638227048e08bc2b189148247152c54e8a8304c20994106857b00662a02056c54b153a2a0c16983ed0aa2131452e826104ca1dbc063865311ee18ec27b8abb06a60d3c4518acf150a29b43fd8331128602b4256841f024502b61d7853b00ce06a4153803f004602b418a4acf898a104c55987ae959b101c4d54677822607ba1b0c3610ced29d66808cfd0abd29c653e8d070ade23fa536ca590ec31fdc3b086230d0129a60f08a3d8016340430c42c7869e0b1a515c00b0c3233c467f460789be2a2a302c0a90bc5159e30385ff0c09143628685669423252431184f48b5716ac53c48eb89922a92087c10f11d524063738a788c2f2a0c50c885d106d0c961928a808acf29b430b432990b615dc2b384e482db3a1474487530a62009c0b6818282472a0420381a90b06016c38f832902450f7e1ef890093e729dc02f8a3c81570b6c05583a28ef729f405388990ef5276e39e873b00c227824d5ca7d14ee029c14a89430879226653e82950ff608b2244ca77018e0a54244488394ee031c3ee483794f21d5c37387f70eba06dc2cf82ef0b4f129435f84c908c90b76541835105b9088611085a6906b132426288988f4b16840a846798fd620da2d8c8351509140e4698623065913fe0d786b10b6111663b388b70f69115e4d58dd10c090a161f08a6881f306cc22b407d89fa0814188807d08b229f414281bb0c3a233427f820914f6163435580a914ee101c4f9805b018e046c455824d01f21e9227fc53914f50a1622c8a7d040a0c4443c8301050a29fc52c8678850b29ec1428a7888b3080c29c8a7a80fb29ec22c8a7709fe140c27e8501040a0c4429c820b0412276c30e88cd0ba6163435580a9080e0e944f980db00b6048c08d807d049a0a7c2598a790d26130c40388830219276e29c831114f20c04142c20b09fe0a1222cca7d040614e453d4285850a0fd43e9845885c72a0c45885fc850b13fc28184fd0a020fd454282850daa0b8c26f8a10897b0bf40d584bc802b00540098a2a910305ec367888114e91e5e54e8b5914e11e2e2a887968caf1e2c32b4907901e1fdc13746c98802037c1ac83d48a4b08642aa818285d71b24175440d9c66241c71a42a5852a137c20685250af107b66e88a810c5618b44ed87548097031c53e8295040607b40538521080e0b6c038804b076206d2004c2a500110ec60958055024d0eae18b839286ab0d5445b83b107550ea61aa88b707520ed45414acb837a160a564c2bb07ed2b1e65b857d13e12b161138a4a909733c411344f78a5a13dc50048339096129201ac94900690ec61d88a82809729f404f804b04590cc62968832807300e419845d190c21742561c8c30ca625da560c3510352088c106462b8c5637446ee432580be139c19249f383520a644f94011880e029c170801084a3261c1284abf82520274093456194fe34d42b089fe93e332fc52447ff928a18743ff494393e229f2498c4e91579240655686768d03206c34047bb942e14a454289710f750a5e51a88b114190a261448297151d22ee3738a7887fb29dc1fe88ba88a72a0c456845282b71afc0ad48ff9a2a34aa1d3c6c312010196541869114f1012e0258065074d239e4a285df0cb50a0e1418330906728dc3cd42c785c20b1a3ddc52d0a4228223d1ca8105c623fa258c4df061612c2389c1b70da217ac3dd45ad94f216842d644f592622d4449743d18d7a1c4a1c1c421082e250a17fc52d09e9046653d8a83116e286408c426795060b641c1411f823e107420f886b14ed05964a882fe823f047c1e88164823f047c540426393a21af43d4411f82ca099c131883314ee031c08f46758fee29ea08fc2fd08e2132408f8a7a8b03142c15a415f82be1e8a25ec4c509ce12f20b2c16501be29da162c2bb1179059653d826304ce21dc51d8833023e031c53b411f929229e42d087f7104a0bd40a885d3058a21e408f81910d5a1f940b242c5929229e42d087f70b0219d435b86b1094a0c0447342c3858a0b0a0efccf103be179a0b4c15f02d11e0e53c87f70f052af60e684b08487090c54245b18d9616c255dca83108e0b4c1bf4ab98e120e5a4a1c4131509208617e89428e131c2441044d7950a135c241847a956f2a1426f84270bf12786114881b042a29f22adc42503520a64164c2c913c10ad628f82b4829b17bc0a6855a956b06ac4a34117836e1d5c08b873a95670c4425b84df1501039e06980e70d212a9e4b8889a933b29e42d08782904315bc4108a7d000626740da49b785220f6c55346ef81760c0437747778e8a16a439d45f381ee03ac53c87570b3e12921ffc29709c60ffa2f4c5830d1916d635b85b48b67230c45e43e587ca))) (q (ReplayFast.packedGroup 6 0x19f41c6889701620c2c04f838d12aa15441fc81b1039a29dc053868700b6018414a83fd14f2131426482cb0662204c38781bb11a2168455486550cf6077453d864f0d3a0d0a058ca83116e25541fc80a714f6285409686f701e2146446881a905c20c1c1d682d50219027e53b83f9014e1a1c02d806114f213142648551013e0b2c198823705ea188c4a486e70b420d7432a87a504ca02c204fc02914ee0fe4053868700b60ff453c830b0aa22a0c53d88bf1282285404f80fb08f21e5c221409f94e60d841b18797046d00e640787f704d500c61808165035d00a654282e709be104c23d8029090e00c404f8a77080e0154053803881630f3c53d40518366014204fc031150a104c173802909be11ec243864b0612160c052808594ee101c14a886b005d00c653f8a8505ce104c23d8029090e137c53b8407006229dc188830b14b22b0c3d74063861e03e2021c2030cf1010620984df05fa2aaa014c09f150a14a426f82e70826192c53b840700520c24020848910d621144a480630932285453c404194fe188c54280d9005229641888a77129218d2014ca8514ee00a4152853914f500a654284df0826010c04f8a77080e2a141738029037e137c20982c108f6192c26284c90eb229e409a8085091229fc53d87f7008229fc53b84071652234c0908229090901060208a7e810b29e4223844512921684042894914ee2a14422886b05ca2852042ca7f11760bd43fe81dd094a0cbc3ab80b1111e21541bf40438fa214e453d404194b225ba014ca77080e036404f8a850a520b9c209847b09be192c2db8133046a0a3c08e8029018229dc20385b70266027c147811d0052036446980b9150a14a4173841308f6137c32583b50082194c14c8043035202140618a83037e104c222844b14f229ec50c86910d4e122441b8a7e81872a5425d87d1096e155c2b285590c5e083c0624041876a2a0c4698a8505ce104c23d84df0c9601042238a790852030c3488a7a80830ed4541809f150a0b9c2038529074222b41e2864b0fa229fc45d8041150a1e0416a86b314f501060d480410c5e162c53d40c1918a0eb40608653053200ec0ee881303522a0c04280dd088a112c53c89410d2a28542448a7f0c2e29ea06ec8d301722a5425d87d1096e155c2b285590c5e083c06240d9813e2a1429484df05ce104c160864b09ae0c2c1fc842d150629dc20180d914ee0fe41dc8135075a037410840d9880a16dc06c863d060e25441718a7a880b1d64547853f0975037653b80dd0d810a2613f86fd051210142bc4499875a0d4c24c475f88120fe449b41e78d7e1af428581e68eab154455a43df87be29244a988ed04a114766788a7b12d614742b78d0914491cb62cf875e8dff328c08943eb87660fac504447b950a137c23d46ef93a21bfa364ca810b062aba355c05f0e6919fe1808a108cef147c17388dc8c6b24bc27a865312ed12665408583093206a2317c28f046a026c116462b900e2672205c2511449002620580088427017c109460194f6177c51388008bf716844a488928227044c524895311da26521a2c677197e254c5638ca51329071e53c8ca30afa0d1204ac1c70129048e25684f70c321de4091401d946a00722e0cdf5134d168e6fa89a88b0337d431745638fb218aa2adc7d91bbd15363aa862a8a6b1d546ef422f9a5208ba28ecd2913fd13fe3008d008017180400541e183c233fa27bc1e11a0112b60f0800a81c303842fd441981c233f21efc9870a6907be4c381ee8227044c29a43a9899213a425d438d8aa219f4539437d8ec613fa1b2c54d0d910bc6178855a843f087c2e0435594b2222a175c6e505d50d3e46183a886630c2c3c542fb91860d52142c2fb0509057e20f81b102bd0bfe1a683de859f286455d42c985f20b22136c3510b01026614f809884cb02f4377420d86a60832125c77d0a3900561b2801483e31d94457412b90f223043f8410b8a922702079c3f7150902b64b883f680eb14e403a40958c3202b203aca7714f201d409585510aaa2b54079826102160a6c2a584c5012903ce07981ef03c234d451581f1149607bc0f08cf119fe089c4868ca2821729e407981ef0c02092c095855514f230c4085424b9a6a28ac0f88a4b158e3404678822681e7044c61840958ede1b9c21080c70c4625244458a7d012a230c27a80f310f62acc0548a850d560aea04aca7d0842031c05380f30ca6233404a84071501025653e80c7012a26ac03085290cf61062079c6230ede1ebc2bf888915662a042048785150a220c21f83ed100a03cc1be410b8c02044c0f78ac7147a042a095c075025610840d5834b09ce2a02095ca790c02328c0f18ac7147a088452c8c310226042e48a8a75048e08bc3f4888b1a1101d653c8075021604ac110824b018e06ac14d826d101e2672125cac703c6328a110c6011a6a28f468081f1149633c4113412b94f201d42d08782821729e403a89d1142e1af4063855515aa152c1328653116e232c4668a830d960fb417f8a090a5a0cc43fb824b04c2168c110810b025204ac4458943059d0cc669a833114f233c469a80c71862044c0f781e1145633fc0f88a4b044e2b1c4f98a80866330c408981ef03c228ac0f88a4b14e233c467f42ff93a2031c10287670ede242453e8599052a0a0413942658a962b542aa80c70c76) (q (ReplayFast.packedGroup 6 0x10dc319426b92e61a6c135437f8b3a0dfa0efc3a103bd105626484b8880714e4201801d15010fbe261850f07de11f2206c4c90f51100e3118402880b29dc54082130d91100e52c8a790fee29f43b78680879f148c2bc43c9880e017c55f42138146084a1e2c22304d9020e0418396854b0a943a643bd986214ba11fc3a1047d0ee61098a76875b388432e805d1c550e8e71086390c6238ac1db8e0b00cd017602e85a2872b12a420683948743311c3518c4486d3271425189c309ca210c2b341379a0e29f43b48a41026e17fc07f8368872b1d2c3a8437f8d46195a010ca85082a17e200fc021003e02da081c0eb01da2412080c1010206241200dc019003602da1b4c85b0bed0b661a882d907490d7622b85e70bfd0d162eb88b30f71024e53c8ca30e66024a1a1ca3512950cbe50c88b111c90c5642b898c8627118428e430788ae3852172c9cd0949071668481c485c71b441714289851215bc24d428994520a22171c4cb036d046e52085a2807b00f408d4255950622c412a42d7899211c209bca410ed2193409b42899a123444144822e85a3299c13242cd8bce1472033cdc500cd0aae51485e6854b179c51441c59452071214bca2908c104de27285fe823b29dc04e81370239019e2ad8066851f1edc54d428999e2289213ac30307b61992139ca211d6e13aa0efcc31022633c467d8d1114f629dc0ef89110aee08fa137c8b7141909ae479860d0d420b5a132c97f0f3e17020e2cd110a39026e45682aa805b29dc53e809b038900ae0d98a7f005a00ac0e68a5904ca09ac2c889e1150109ae0d98a7f0ede29ea132c1b314fe29e43fb8a7a84ab2a7c541425394e233cc11342359b8a14d2107c0610d550716487843e837f29dc14d893a837b0d4438141a98c9e052c2f141a58d3a1764327417582ea18da0bec3c912aa21ca09aca790fee1bb2099c4c90ccd047e2f585e28233082c3e9410d9b8e14da083c1ab14fd03e611480c481cf073443840e3946e0e5206ec35312d1036653f80c70e2d031653f827315aa09ba060c0fb01ea0c5205cc30b09be2a5205bc107150102d602e858081630f7c5638ca4813f0b9c294840712d9024e4ca8a24812332dc1a240838bce2892033c5c100bb37446ec404994ee10043ee401d805201242aa854b003a2a0c45b8a9b14f500be53b80a7005d0076024826104aa047c025801d102606941a985f503ba0bd453c401d94f200740248ad504c229dc20380a704aa047c10a805d14f6107c0b481bd00c2155401486e70106277416d806705f605f2033c04915aa098420f8169023e29dc053801d0a96095410a8061037a017453d86e701062774168843f025a04bc0148a6d0cea15042a3855506262a9c04886bf00ce16ac3cd87490a321f7c3ac84d9092a0712048c0930a321eec0484093845a119423380b50eb102463ac8464810719ec049405d8ede29ea024c11f005229ec024820503fe2b6c10082030f2e2a0c409804b94ee016c10a40498c46012c2108049120202c454188b714f6047c0148a5910ca2a6c2908a19012206c40d982530a0a29e4283876f14da046453b805d014e1dec274843f025e225c3e880830eb1024653c804901622a0c45b8a5910ca00a40c38a7b1536148450c89010fee1fcc02ec7f7023e29dc20380a7052a01c408d802f087e013c116806100ba276c39a81b50e8a1f6c00287cb0bba1d5a024c0b11506012453c404b94f602c45418a9d083622dc2908a19023e00a452c876f1006027c14b811914ee02442448407014e0a54008804b00e206d4097836905b61f4c1d186930b0e0ef443f8288816300a400e8a7b0ede010c3cb8a590596047c53b8407014e0a5408d802f087e018402d80b7016210844be82bb14f20c5c0dd809302fa1f4c40984890b0e05a448c80fb036a0b441bf40b1823e29dc2038295014e046c030802914f6010c017843f016e1dbc20b80b114f600a43b78a590cda0fd453c40b1816229b453c40b78dea19ea058c407113201c44b2805d1019027e52c88b70c462192049c62314b20bd44a485d31071024653b84071105020627487d0803b29e404f8551012611c400e80811506039c53d40818366024c05880b9003a2a0c2a8830b116e25141c68a7b0bfa0c1c3e9870f11a2020414a8a76810309bc05b83fd00b3016404080908163154418580d30126027c259867d036606c43e884d909c603041f1801d14ee02c41fe40c3859a0c1a060c09f01260c2c2a880d3071a11c205cc09f01261544185811f01720e3423840b9817200745418a9314f502e653b80c1023e0ff400e830b0aa2027c04983e301f609d410887d109c613640584093883a107c071841b08420074541855107f20c2c53b83fd01820a54387857b042223441ea80f100b229ec54e826f010202dc048c093012102160db87570b3604ec35185b8803b29ec1988043069a0b2c2a883f9061600a4403801d0842107c07183d512aa168405c857b01810076198880700860d34165809f0aa20fe418580291292168425981b103661f4c38781bb014a23440ee86510e8e29dc042892b12460aec00e40c187f229dc053805b0d0d02e61a683f9014a080446881dd0ca229dc042892b1246007600e895e813f027c06f8a76813f29e426184bf15fa15441fc830b14ee0ff405382950d0e016c04f84a70362) (ReplayFast.packedGroup 6 0x201c50c8a7d12a2177c2ea87470fd6106c0be8a850cee09b426f8491159604ea145ca790b4200c42758aa482fb184c137416d90aa0cba0abcdd9026d04ee53c85a1157a2a2c5528030802b2a0c33c894914f6055c53f854b08360054188887906e50056541817d0a16106c53e8a7b0ece055c53f854b1a6a00544a4803506ca07340d581b1036629e465b828b100e1684247875d0a5a02cc0b686210276055c53f854b04da2a0a09dca850c260fd41be83170f3228340db875705de169c3c982d502761be21b9ca79100e16841ba83010d960fd45528607150905b67068dbd03de071c27b8253149629e42be8ca304a228a43a680671a0e29f42b784790466153421b87671292391449784f513ce27f47108eb712b22a1474a8c3102d90d9620d8a7d14f61d9c0ab8a7f0a96005453c88070b4207ec310850304520d94541815714fe152c1364365950a28dc30987ad07ea11c418b84c9141a0d663c6833c83f729e42d08035129200dc3658471099206a6380883282fb29ec207415794fa188c4428a7881cf0fcc43a4015950619e400a407989b212fc3e8401586162a0c1ac854914f629f43b38a770802252429c80df06ca00542a4830b15060d6453b8a7b14fa1d9c29c80df07ae252451c858d118629e420788070b420d540e489bb0836142c08f84e909be138c54286cf07ea0c0431a8939104a1e9432881dd00f20734253875d01ce29e44de82ad08d60acc4e540e7836e1d5c4da4015910229e420788070b420d541ba848f0836142c136852d150a0fd418080b3002a07741b983790ca21d1c4918613035e1e640ab875714c6039c2d340158a922a0c1ac848f0a360b2c18580df07ae00543e98078816729f42ec87c1035101e6541850b083615241ac848f061601e41b584710eb202cc0be411f94f216844038a7d0b1a2af454581fb154a195418081910da2047c0db462b8f4a06da207c62b14f10dd62e9837486d31ca451f86e082db3a1454183b70c6209f436e88750b7e19146de8dc51a0e29f47068c1b1ba2376409b8e1512c6389c0b6840f04be3a9c75483690c1118e62d088070f4a069446c81be84c7098c53c45318c16219a1f9c3b710dd0f561db863287030a441ed83d482fb05f41c040939946306c049853087af0fcc1eb46378826206205ec2d101790d7654080d710d6160c3d14239890e287c0da4107802e29640838820802f155400b421d9d0a07bc1d1823303c2328c1ef8227149607b421b863104fa19146e88cfb1a2225ac6e28dd914f20d7470a8e2710d23a2474d8753043a3aac25a844104be040c48f823882fb0b540be44bd8a9612f217dc2db05f5084e53b829b01ae084a25ec41b0979156606d804a8747078423043338ab221d209fc13f043502f66e286dd1bb221d45208333074502ee05e80bb0c4215aa317c7d30b06113a0abc3a91262129431781570ead18d654286210c3a184c071c0e3035d184e31086128b4f169c2d5462f8752186e38e84a4872724ac310839287af0f5c1ea46198fa6069a09eca7700aa04f454b461788160e5a309c61d0575183e54286cb083a038e43080e289d7168437484ea8bab18742ea44ad9c4238541d684ac85cb0e741728a90881732dc20543a38c6621a413e83a28bf3311c622885b0d3a17da205ca79194615f4205457583761f4a29bc26b188d135e3118a590ae912b671384d687f70fec1e7442b836210aa1d1ce89095907a670a860b092a3a1471083a30c1207a429b823d0682148c39581c28beb21d4742863310d208f429143938c3a0e4a2bbc5770a1913ae372803084eb0d342a88274895b12b412484ea8a631394070434987360d22291ce851d1212b43a9853106be148c292453f876e14fa058c1ef0161132e43a827b0492294c2228eaf099614922f4c8c31472231a2dbca390b6d17764b8826e8ba328e44a545c189fe1de22dbc8b1140d14be3e287ec867338841db852e84df28643b38a3704dd011619c80448b6b0d7c29245ad900e16b22c8c709010514be318852e89af09dc11e84d68b1701dc46d447d8a1211f2207c5bf1d5e14c4319886904fa3a241248e9b081d161e22382dc8af3328c1ef45678eb616d22b2c9090c21156630a86dc8aaf100c53b8a7f0536031c15b854b0db2082c28085e9150114be13e852e8713273419540c98a160e22024ca770192012217cc72705f1141e1db863310de08f428344eb888a13aa29fc63310de137229bc4850c1208f452d84d68a6b389c0818a0a8a5f1b74283452786be0862291c0270a1f1914254839b1d2912667448498854b099415242f985f206da283c64110ea11142df84eb83063abc26544dd84fa21d426bc6410b7e11147578219099714c41af44c391aa235c37c41c39c72070a25ac60f1d5909261248642895b092475044a9903a190a24cc81d1d4112567168e3e890b38ac31c447b9c5638fa23cc4ad0c35002e005861a88c312b430c444b80161862222cedf0c8d10b676f861286bf3b7c1af44298ba206ba006c00d103d0f3e26e83ce8557044c1554345868a2a0a1f7c61d15610be63968a78834f272453f405981de0162071c0e31509068e0d381a3114a1f240128492858f15041f74051861e0142004c5270011092e17c82c68197032c125441d839a12d2168c2d1150110661ef8418862b19ac18a81b6882f))))) (q (q (q (ReplayFast.packedGroup 6 0x1884309802f062e04ec4af852d146e00b208ec6910f4a194454181dd0596091401b856b0d9606bc329875d11c206e441181b7102615ec3e9870102d20472154c94914f2201c2d0837507ea0c040538407052a236431086130a061c8c21f81af039a01840d280010f321d743e9808503ba177c41183531505091653f88d10aa2186208ec9490b2e02ec32b82fb027a06d408e834f06420c8c25b402d880e250c016880d12c9067643a827b09961234291413b95061e1442889ea800b2a0400a8a7d02ba0edc0028a5516aa252453c88070b420dd40e487671c4204ec51b83f50602067409d801514f229f40ae83b7000a295400b8eb71a6a36f468381ef0ade11e411981c709ee29c4525854d081e3a140e4857d19461d9c7108a7f12561d5410e8691106232dc74a8e0d04d6094421b8a290c621d346e2855b095a202c1cb8cf1081506767228c3102960aec1fb8a191c1a05f20a5c8070b422524059837514fa18844188935029606744e686df09f61c6c2f1417d929229e440385a106ea0fd41808a7d0ece3adc69a8c1b03de071c27b8a7114960724651856f1a0e0aec0d782bf0f32057c122874d083213940be8a64848b34d46de81ef08f208cc2a68437081e29fc6e280670dba17d47138e15148237446ec417d93720e9a0afca7d0d9e040c51188150d0504ee00a8a7d02ba0b2c1db8005002e3adc69a8dbd1a0e07bc2b784790466071c27b8a71149615342078e850ece388453f8a851d2e0e6c209821d1c8a29dc0af840714f2137c4a488070b420dd42ef8747051604ec264830f08e206c43e980dd02fa0ddc411415f9c1a10dc31884dd0dba019c3a68cf119f505764a48a79100e16841ba876715061e142ef8a1910aa21443a384910d960df40ae875d05510016540801514fa0b8c1db8eb71a6a36f46838c1b03de15bc23c8233038e13dc5388a4b0a9a252453c88070b420dd42078e8519461d9c7108a7f034228dc1fa80b3107a383421b83ab03721884374874714ee30c46e8875d11c2077448281b70c1a00140af83b71c4234d46de8d0703de29f42b784790466071c27b8a711496153421b86311d6e103c7428a790afa328c3b38a7f0aa21d5410e8cb71d2a0944514874d1b8a156c6ec82e882bf02ec203899b1c8a194c4bf80bd10460ce43a688131d2a10640af897504890ba652084ac834329f41718eb71a6a36f468381ef0ade11e411981c709ee29c4525854d081e3a143b38a7f150a08747228a770342101c53e876714f20b8c542821d09be104c1738949100e16841ba81c90bbe22dc41e86910d9a1d1c2968a2d14662364145879d12ca11fc26489cd02f602a404e84870fa20e6402a8311087621041b6819d0dbd068670684370342019c3a68cf119f5087626f841305ce0b2c4a48a79100e16841ba85510616093c1a684b1157a12ec54587d3154a0c04380875714ee087405942e3929229e440385a106ea1d9c54187850bbe2864174885510a21d1c24886cb078e0574154c4d305c509b62d0880714fa28dc3b3894907ee257c50988cb119a0bac1be8747060218844d0878f1062052c3d6819d139a209c40a83ea84c70da4370867b01521cc41c8416d82da06da127c30b0aa212c426f81cd129d089653e87671bca379c2288905114a1a641c580b2843b14b451841a1950a3a5c1cd83388297195c53e81910d5a1b442f1814b0b7a06dc127869712ce06820ebc1d7057905f61a98224815b285c0564151950a0b9c276847680cb06440a8401580ca296400a406580ca29fc0218949094d058e204893480cb29e400a8a7b00ca29f43df89fb13c6201c35b84c680cb019400a8a790b4229ec4038a7d13ea0bac4a4837506010196540806514f629f453c8a77002a27bc4fa89fb14fe16340b181cd036206cc1b282eb14f6098c4a48a79100e106c00a89ef13ea29fc2a7829902fa051c17784a709921afc285881304da11944118a8505aa07743a387ee82fb05f40db826d091d058e00a8a55149e29ec53e894914f21684403841b13de27ec2a7847109921c042fd807702a2140c11488810bdd05460a883d680cb2a047108d3514f6306c0f78ca307be13dc5388a4b14f21684403841b14ee29f42b78d07002a27bc4fa89fb13f2278c53f854f1b7a252475b8065002a29fc2a78949083629ec0d586d90c7211c446c84c90e020f5a032ccb7081e22042be80b304a23a14514874d1b8a156c23581cd036206cc14c80651292168420d82a903220ea42c18677091d019627281b718620bbc0a385ff0d7e132446f83ad043a252420d80df061602e4495855302c601941bf822905961f1a10ece4510ea129c28583b704da204c2328a851d2a208c678837b0b7e383410e446b802a29545278a7b100e106c53e89ef13f6153c23884c90e0217ec0db80770d0a11ac2f744a7942a29e2247c18b0ee21be2235c2290a050f5e35681b68553090c1368a830bbe064a0b6c5df055205b200ac01515010de64fe80bb05750dce0d5813286cb29f42f587c10bc505f6541895104a900560be801514f629e440389510bbe14842ea8747005206f450c83f509210cbe46c89f282fb29f453d8767002a22dc4a885df14f2201c348844d065e1bc421088cf0e8e05f454284df0fd604ec188830b1082255c4ae828b139a1b7c16f432f802a29ec53c8a770d22) (q (ReplayFast.packedGroup 6 0x7bc27b8253149629ec53c857d196e328c1288a290e9a36f46e2855b1c1a019c54183b71c42341c53e856f08f208cc2a684370c623adc5428a371d2a15441a68e850616113c0c384e309b2090c53b8c310cca0f746788093072e202c25681e9027e3a9a05eca7f14f600141028a77013e087205cca7b081d005600a8a00800b001405c835514f102e6002862314b229ec3b7858514fa007454040a18e9a02f201bca5914f2187c01483f5051d00262718008804b37946f38451034600943e78a90805730c46848c1b04a233c45128a7d03be087a002c00514f500565ab8a06800b2a0401b8015000a230c4a48a7f01ba29e440385a10d2220c43d283750ca22a0c0ee818b146a0fd41808137002e00ac53c8831100e25243d285a106ea194409b801707ea0c0420788c30826137c05c893514ee102414a80a10dd220ac3ae88e100c206dc38087d109720c240d887d310d62982050ca7907ea28d446182bb035e1fbc2e282d50eae056c5028789067a176c26481cd097100ae53b8295005624d420480a10dd220ac470875d00c206dc3808173084211c40d882cb02fd0286461894914f2201c2d0837507ea0c042078691150619440ee8a3514fe20c43d28137002e00ac49a840914ee0aec0d787ef0002171416a87570142035c06d87d30af6229c0ad811e814329fc53b829514f2201c3d2832d039a1f4c3ae80a1036e0dfc090418b805200da0bfc86b0e4505ce3b8818b130900ae53b8a7f01be069c134802b052223c4409415b908e1e4c2d3833d039a0b5a09bca7907ea0c0451a81c90b42201c4618949058a04ec2d98569127206940ad86e910561544210840912ba1e2453b875d11c2018419e83e90462037c0db843907520ab41cc40b9882629e42d081370171056e26f841314f216844a48569125e1f4409bc24f0e021d5a06ec037000a230c53f8a7701ba005c1548029006d047e3c48a0481bb005400286210c3a00dc46182c5005102d653c831110f20c043e886cb11d500de5408a7d002a001451c87670b1a230c4a48a7f06ca02d453c88070b4207244188651006e0fd418081a514aa05d449a895702e6005400288c3016a252453e858d14f200dc1fa830114fe29dc40385a10ca205d449a84091ba239143b38a390392069400b8a550d22383469a8dbd1a0e306c0f7856f08f208cc0e384f714e2292c2a6843703ba103c742857d02ba328c75b83651862104c26f815b023e32dc187830904a20aac3a68dc500ce37641ea813704fa38541f988750a4614c40bf86e911c21d740db870108e206c43e980dd104505fe53c83f5039229f43b3856f1a0e36f415d81af057e17140af8cf1032905ce0bf86e911c21d740db8191139a05ca0bfca7d0ece0aec07183f7057e275c3c78a9102fe1eb20cac61713b105d653c83f514fa1b3c2d0880714721d9c1b2858d11861544185819d02ea29e453e8a390ece0d942108afd0ce2183c3c787930f5a180c2ed417582ea13a407186e911c21d740db885f0b9e06640ca898481c70aec07141a594f2230c50382c51272283c3c986e91349067620984df02e900de05a8a790d22383469a8dbd1a0e07bc53e856f08f208cc0e384f714e2292c2a684371292201c2d08651081e3a1400a815d1946001453b8eb714721d9c1b28a7f186216344618a851d2e0e6c20984df02ea39146e88037002e295408f8311126a10240ad8cb704a2017415586e90e9a1d746e28067120a067201bc949140e00dc2b487930d9610343e8419d9bb206720adc41314fe1b641b9835d02b60cf20ceca0b0a7d05ce36f88ef0bc502d600a800514fa28e43b3836514fe30c453b8d351b7a341c60d81ef0ade11e4119858d118623643108eb714f2328c0ae81c7039215f427b8a71149615340b98613072604ec1fa85d107ee0afc1be8e45002e29543f78e0d0b8a1b6416a84370eae057c65b825105561d346e2806707aa06742098e950c6a37444eb8dd914ca04dc2ff8e1513b202d20cec84714f21684403840f14fa1d9c2d381cd0a0611c411484c906b21eb20b9ca7d002a001431088d914721d9c53f8a77150a3a5c1cd841309be05d47228157002e295436c8cb700b902d61f985310339017669a8c3114f2328c60d825105561d340f781c709ee29c45258dbd1b8a156c6838a7d0ade11e4119854d016a103c742857d0392201c0ae858d1d6e1d9c6e88dd9026e017429f8e151c2e38342ef828b0d9a273467886a5188a07d20abca7f14fa1d9c51c8a850826137c0ba8e4507363a5c69a8dbd1a0e306c0f7856f08f208cc0e384f714e2292c2a6840f1d0a29e42be815d19463adc618883d1c1a10dc0ab81c719e233ea0abc74d1b8a019c0b98cb70a0e37440ab8e1482eb25242a8830b023d05ce5428413053605a654283b9080a0b9c1cf8174827702ec1624005800a2a0208ec1a512b500b66188a770bce15da002c0051c42252469a8a7f002a36f40f78a791946201c2d081c907be13dc2308233005229dc618802d002e2d5452a8eb7081e15f474282a90d2220c43288a831c1a09ac0ee83b7013e0b2c74a82451c8a04744f982130356036c435857b02e6229a08eccb704a20aac2af8a4b0a9a10dc31884dd0dba019c6788312805b00540028a79005229dc053840714fe0a544a488070b420dd41fa8301023a029c203829511b2) (ReplayFast.packedGroup 6 0xa5c28e4217902a0ac2087ce21076e2a0419d815081c3043c070873a842733c41d141fb852a0192050c621014102ce0958564805b143401680b283eb0b8438741e9821a0c1a0efc42306ce0b220adcdd1143904fe09f893d02b5076653b80a7077226c410a41a9950625142ef88b90b76064c0d441c7900e1adc3828625036d06a640385df0eca06a435b87bf0f4106a64a2861d068e1ffa0d2c20904160bc20d1c341102e12d20d0ceab04e5067600f8101157106661db813e832b04dc0c8c0b910e9009608181010049009e758802683173ac4543417f9d5e10b20beceaf150d05d6744864882e7371c2ad416d9d6e11120b0ceb70a650576537848482b716042424157886e12120a8ca6f0c61052e2c08630827f160431941399452157a09bc4570b4504ce22b8e168243290470b411f85ca29e2071c83314f1004e0718a84801b004c00640e98eea0fba072c6211051038609c884e81bb1d9c3df82168127201c04940db921218fa05dca190ece16da05aca45014102ce11f8396802b28e43b38014814316543474097812e14e453d4097950a00140208a8081271d142cd83d080d7101c02f82fd050501a627081ab08260d2a023c1510a2e0cd201bc8070b4225241ba4005800a2a02018c95102d9008e50b86610579001653d80230bbe29e42d0803106e2008c53d8a79152600c400b802314f6286453c8807000a081453f8259008e16dc4588a7d100a07fc1008a850aa202ec2ea828b0b0600da023c031000a005c0118a7b1432081445b88050052068201bc4df05e500c60118a7b14f22a4c018800514fe080c53d8a7d004629e4403820904161a442ea86210b060a2c1b581b3008e0572018c02314f600c401b8a7b004629e40188691000a29fc44a805d95b601943878001148900c60118a7b14f22a4c53e802314f6286453c8691000a081403585b70ba210840188cb700ba29ec002820514fa008c0358a190b6e29e4495869080bb3914310806914aa2a1474b839b00b900c653f802314f629e434888070b4206ac23888950baa1884264803080d729fc53e802314f6286453c869111b2201c2ef86cd000a08142ea86210392057414582cb099227340348a850342104c26f8a55097201ac12686a50f8d01a630983f680cb156453b404b8802037c295404786a2082c111842505c210ba01ec8150e79008e011853914f5008e01e80050412082c2c1820314fa2b745418a7b12920d4420d850b0596204c3e981b914f21684403836b06ea103c19e86bf0d6e1ac418081af112201940c2818105aa23642338a770046101c02d804713be121c1f28187150900f653d8539007a2a0c0258a76807b024c01e88c314f629f42c68097012629ec01e8a7d0b1a230c0028a7714f20d54034801704ba04ec0ab409794fe188c52c87f90f6219fc0b080e880d3024c7228a7b081e3a147068dbd1a0e306c0f78a7d0ade11e465183df09ee094c3148a7906aa34d4525854d086e2a0c6188069196e0944155874d00ce0f5413e8dc51d6e15f4678840b072e237c70a83f310ea148c298821b0bf237444ec406994f600f453e858d14f202841fa8301000a081451c836512922a0c27381ab089e0c3c53b829b00be29ec53c88070b42001410284070426025c40988a708e201a435b84c90e02076403282f911b20da2050ce0d1b7a341c60d81ef14f629f42b7847919460f7c27b82530c52024c53c83551a6a292c2a684371d6e103c7428005040a00f451c8365100e1684618858d129239145418a851d2e137c1cd8413016a33c467d874d1b8a019c29f8e1510160e5c20580e1035604cc1d0819110120cf201eca8314f629dc01e804b0a7100f653b840715060edc7108093129239147068a7b000a08146de81ef14fa341c2b784790a72036c0568a371d0a29e465181c70b420d540e4880707ea13dc1298eb71a6a0dd40598c31060218a4525854d086e00f400b825d04da0eac13186130dd232dc32b8dd10eba164c12882250c1a0aac050403d9c422a0c1db8e0d14f629f40498a7906aa16844a4880706ea036c1fa83011862072451b8a77080e0b2c7228005040a00f45aa8a55029605f201eca790b42252453d880706ea0fd4180853914fa0014102826d07561084309882b03f601843e9824d04ae00f2025c2cb000a2b6c0ff820110d6012a06dca7b0126341c0f78a7d0ade11e454183b71c4239147068dbd150a3a5c1cd8a79081e071c1aa8e8509ee094c75b8d35034218a452580170a9a10dc31884dd0172019c3a68cf119f502f64b8887c817338841db86dc812729ec04980b90a7229ec002820507062964461830b04c2096c4808455096629e4206879305e902e6541800514fe02e456d81ff040229dc06f804b8096204a05cca7f0126230c4a48a7b000a081453e8a3914f206742d08807150a0e4c0ba8650812729ec0498539003a29f41aa8a7881272a0c165800514fe024c3878adb01ca012a049ca83017202f474a8a8514fe154469a89490616383453d8005040a36f40f78a7d1a0e15bc51b847904663adc3aa8cb7016213dc1298a4b0a9a10dc53c8ca30b42201c2be83f504a20dd4059830114521d340498dc500ce29e42be81cd0eba33c44828a25072e202c0f48dd113b1024e049842112f6184c2348a3b0d9606a2049cd35183629fc05c87550162))) (q (ReplayFast.packedGroup 6 0x5c40db84070239041e7228a7b081e3a1403f8e0d000a2a0419d8cf11a1202c436381ef03c2089c205822f194632dc53c857d005629f4050802f012e16cc52c8d35005a05cc4bf8a4f14aa0e8c123856300823a5402b883104d6041a087c05b03ed041e0ad80d681c7001417e80df0802069c13481b30701038650e80d7833209f450580e702cd032e3ba88c91409028602b8a7b005e025c00284c5083628d40508a8105fa020436a894d0ece163453d800514f2079c40384d3012e1b3c01780cb002616542ed80d710be1b44071875681af025c00285c90b9e279423681528143015c0218a7c811726cc1d3407f805e025c53c889500fe184c5228861017d01fe53d869114f1015e5418945142a29e2017c057000a2a040178193076e38840f78a7b19e214e42b7840303c20e8c69a81070352383403f8d0714e2292c12381ed10c629e465183df0d8e25ac0ac407f94ee29ec053809700ae2a0453b802f0a721b3c203800505fa0c940f98aaf146e139c262818f0b92041c3b382e101021cbc20f85cd0dc1015e0028a77032629ec29c82751c8a3744540840705fa00bc2088a7d14ae100c69a8cf11a12328c1ef86c712d607bc0f088ff149629e471083b70426091c0f6833b14ce054403f808b020e071c70682d1017221d4742827d065e0a8c5578e9500be139c02b8831093a059a045ca7b081d00be017853914f500be017808b06aa29e2045ca7d005e0074540402f94f604f45408193000a0bf453f8d35196e089410f80b11ba201fc04b856f015a3a141658a790afa328c12881391496091c0f680e1196e328c1288a790afa34d4058802f19e2086a017c07f038a005c0c98a8114ee027c74a8a7f052a29e42be80b1196e087c65182510272089469a8a4b048e07b4203800505fa04f404b80ad05963a1413a8e45076e37447108a67021e09f40fd870f140606ec1a980d7005e022c517816710ea1b741688e0d1432028456440e19a0e27dc4b58a67021e056400b8a55149e30c40708e0d143202840e583f681c3001454080411d2a29dc0c982751c8a09f46e88a67067601fc04b8c1b05a2038405c8a1d10ea17fc29b816682b306a47068158838b064c53f8a790afa02c465b821f1946094409c82251a6a292c12381ed027a0edc71081a91c1a218c0ac8cf1043505665408a770326001404b807f015a3a1413a8e4504fa010474a83f5100e1d9c6e882d1017221d40b38949006e3a9c75483ab138a270c31086e911c218aa09eca7b03260edc7108dd1000a2a0419d8d35183602c40f781230c5a04f4706886314ee29fc13a8e45081e3a1413e8a790afa29f404f8e95196e087c3bc8a4b1a1201fc04b8ca304a2071453382d1017221d40708167143a3a9c75484a3138a0ca41de413d94f62a040c9800505fa29fc53e809714f202840e38017059604f453b8a810e1e07ea09ec1cb150229e40c98a7714fe101c03f88b7038e005c05088070bbe28644a28a7d013e0a540ac88070bbe286453b8a7d014e064c54084070a5a27b44b2822d03aa168416d823b027a193a0acc2bd03ae24242d0869110a21b34469896102b21f84391895b10a6018404241cb8cc615d415d41c7950229dc2038193014201fc50c88b714fa029c04b88050eea242415c852d11fa25920d4ca7b012e01fc51b87671079064e53c8a83128a28520c7c4210fa1059e2df84a902cd03861db8e21023602e443a827b14160382052c27d0149061671386dd04fa06064348277012505b60d588208127126404940a58c8202e40b68875014a1492070ce2710d20382050c945014103860708017016905fe124816782fa05fc2da409381c2024c1cd8e94805b30c46788a7b183600b205aca530c8a05b405a81828127092404940e194a619140b68219016b0d7c0be818b04621c92052c0a506bd024e0b6817d0a4d01fe002807f14f6100c53f84bd150101fe3f58a7b14f2001403f845b0836024c1058209054e2a040ef811910ed024e0028093098a106c53c8a7b00fe116c04b86cf100e0384296851f15020bf4489894d016a27a429d83af13ca1afc0c785c7138a134c0b340b5800a131420d8a8105fa253404b8a7b08b6244c28f8af70a5a201c05a81e70a162274255876703ba177c2ec85d3098e099c3ea87bf000606dc12189f506f1038600284c5083629e453d807f08b6025c3678807037a2a0c4a285df116e28640c98a8105fa244c4a680e10da2236a0b3c6d1036e038e2ec85e4816b025c53d845b000a0bf448986cf100e2a0c0d489450bbe038425586b1016a072c41f81930b7606140e38a450b1e038a05aca7b100e2a0c2ef84ab0d62251428f852d012e22a40c78167030202d43b141cb928a22d405a81ca83032a0c45a8181107d024e53d8a7900fe024c540845b000a082410582a70c022a0c280824b023221da049ca7b142e08fc28f807f14f229ec22d8a81000a0bf453d88070d7a12ac2ec852d012e1b3c4b884f9098a244c4a685b10b8e2624049423f80fe29e430081bd150501fe53d807f0a7102962df817c80ff29f42908a7b000a080c20d84c5037a2a0c4a285df143222dc2dd8a8105fa077c00e8471110e06cc0d887d309c613642828299014a29dc28483a5052a13041dd807f045908c61a48e84844b087c225422389fe112a10fc57909fd087637f84fe8437) (q (ReplayFast.packedGroup 6 0x2a0202fc421082603ca016ccf10aae1d9c0158a831432382c2018d35116e017c2aa85470a8217a431d883b00a63884210852d146628b45428e9709c22a046e882e700521e74160846f02f6120c245839b1c8a36f47428a79194607240f181e1074608cc5388007149618b4016815704fa059c43a86dd125a159c2ae405f80be031c53b405f8806017c0398a8080bf155c0158a8314321d9c53c874f00be2a141fb8421132e28dc4a088b70356100c540847109921bec53b829b01b21b3c1dc880f0dd602a40db85e10e52051a02fc4030056104c4cb8a83143206ac333876714f21d3c0428a8105ce00ac5418a19128222dc26486fb09c21d9c37581b70e1a124c53b840700bd021606c8a76810701dc386405f80be0c9a00ac8c3002901fe710886300ce0292039c4e703561eac227806f83fe08042c1402b805629da035c73f076e388416880b910ea024c4348e2701060c1a034c9410392166415086c511ae162a02bc0b509323a541cd817e80a722dc52840479d4e3aa425089c30b2100ae0158a78806b291401a856a807b230c2c6813a806f154417f402b95022a2414d80c700562a042ab840707ea00dc1dc80a914fa1d9c13180e9075500de0d58a81018e100c2aa80d901fa06fa017c3ed011e0ed41678385140d00ae54284130056031c14d8a8102d100ae5408a85035618dc20181ab005e0364542802b095e2aba015c40f1502031c14d83c9150a138418d80b70736155c201809f06623a5c0158e0d1a6a3a146788ca31b7a29f42b78e451a0e0edc71081e308f208cc0f08a71149615340168863014900be14d8a851502101c1e782e7018e0f2402f84e1035609fc13c802f05fa01ac22f816f00e6011a017ca81150a027c65181e319e2078453883a3080634d4525824706623914063829b0792155c1db8e2109c23a5c0158e0d1b7a1534431841307360c6c05b802d017221d413d8167081e3a12016c97f1ba2266a015c557116e2864015802d0aaa20143b38a8114fa2a22016c5570056286445b80c70356100c14980d9128a03f40168a35068619c43098997150210d44a38162805b328c0168113186100b62018d350356328c0f180c7053633c40f0884b1496088406c8557052609c40158a7914322a0402f83c9080e00bc210806f07ee0af453e852d014e021c4b281270b060224016402f8662391427383b71c4233c42ab840303560a4c50c8d350d1a11c40d6834b06220c246de86d71282153453e8d070ade02b4375874f0d8e25ac742890506823744533873f02a2046c13e80b910ea059c74a82e7064e124c26186f90e1a1f340ea402d81ea20b2015ca79150a00b42aa8551128a286445b80c7053605e441d852d155e0c44015402d900e25142ef8a19018e06ac2018293112a01a43338413132e132438085a102ca1b14522814511cd00ae49b805308121f9a002ce270301000604b80010a9615540178a7b0aa216cc30988c3027615fc47780e880030014540800103562082000c001000a2a0417e80a100ae29ec01780970d9e163446184c5008200ac210861312fa198c15d8719010229e40d981b10b2a29dc4298777100e26dc4a481c902760c043d28a55126a06dc4ab82ad073a00f408f402b9502001401780a1012e29ec000804100ae1314461858d0d9e1d9c17e8a3507ee0afc5098a77005629e440382eb0b420c04016800500820bf4017809707b6037c436835b06ae1f4c50181870372004a016c02d10a600dc3108635148a10a4426888d0c361c4a01bca790b42201c4a4802f126a194415987930b5500b6017841d0dd2004a015ca7b0142001454082fd0002025c05684c500ae00bc02083f70ece16cc52a8c311ba20cec60d80b103de33c40f08a35127e34d404a862d044e292c5098e951d0a32dc03f8e0d07421c840e882970a3a0b44533802b143a00b4591892b1c8a035c135859d14f2201c175864f0c6a1e4c20e82ee805b00bc00080970d9e2a0400280a114f602b40208dd119e20bf4262805707ee1d9c2d98a551862306c65b83a103a202c43908297146a24fc69a851d14ee00ac50e81ef03c2089c5258a6700fe3834168833b012a18b45098e951d0a25242ce837f0cae09ac08881430d3e1a8406b83b31c8a275c1ed80df0802297c39d886d087625341ad805b0af500ae39083a11a6a32dc60d850d19450006540800502da2a04002802f0142025c53d80411d2a230c6848a7d05fa0cec03f8e0d00ae07bc67883a303c232dc05882270d8e29e4651840b0afa08bc1238a770056158c00089710c26198c74281b3036226dc7228037039204ec4188a5914aa09ac6e88d3505a2299c01680e0800329dc53d809714f20fd44038a81000a00bc0208a7d146a252401b85a10602038c53d8a79006e025c05083f5060216844a4802f0b66296453e8a77052a201c54080050082230c26282fd146a03b407580f70002252452c8a7d14ee0a540028a8105fa015c53d80df080224ac134838106fe043a000c1070c42234c522842900022184446833d0caa073420e87e1046e1724502805b07a61e4c042812481c7047453d8a79006e025c05083f5060216844a4802f0b66296453b880714fa001454082fd146a015c06f84011256038c13483810ca223ec0dc87930852223419e411d820e18844698a4508522184426888d0b96) (ReplayFast.packedGroup 6 0xe653c857d1946341c65b8a25132a30c200cc55500d629645278a55007227d44f78018807300e4542839b1d2e01ac50c8a7d1b7a29e43b38e850e9e039203dca7d0ade341c00581e313e213dc1298629149615340a5827d0c8226545128397026e1b7443a85bf02fa058429282731d561c9443480e31c4d006674280f7150229f401186cf076e29e4175841b1b7a32dc2b78d070016328c0f1857d13e213dc12986291a6a292c2a687671432391403182cb1d2a29dc61880c7080e027c04a899508e201a44b584c9097e33c43a78905046a3744512873f072e046c4ec8199026609f41f988750b7e19140828a77018e142c7538ea90682111c24f84a30032023c2d287e7133e01ec14f83e6820b05f40b0852504e63aac39288691c4e03cc71040f7950a018c54040f38ece16342d0880705be0c0403b86c481d72a1453e8697074e14b4245847e81cb328c0f18023196e29e42be89f109ee094c52c8d35149637444cd83b714fa15bc683800b0c5215347228c31012a26544b5873f19e228941cb8137033200ac43a886f01c704cc4ec80dd120900e601c806b14fa29e450c87670aaa37443a78e851c8a0edc7108dbd004632dc53e856f1a0e002c65181e314f215f44f884f704a618a452c8d3514961534618809512d608d439f814b04fa295452780a1023602e443a809310d2389c090808513b101a63df86eb126500e60358a1914fa29545278a790aaa2a0451b876706ca00e4367805f16aa25041658069037607c42f887d3124a24742f681d308e201dc264870b099a23d2034ca7d14f228641fb897b14ee101c1fa830105761b2c03484c908e209343e980a313aa018407240399946078c0118cb714f215f44f884f704a6296469a8a4b1b7a29f42b78d07186202544b58235132a002c314854d007229e453e806b14320fdc02f8a8114fa29dc10683f50d9e295452c855505961f4c2388271099208a4176830100d20aea01cce21150201ac53e8a1914ee08341db80c714b234d43b3857d0aaa15bc6838e851b7a391416587d30a2200e4375857319e224146e88a2502a21cfc1cb827d0236276436e800582660012035ca8100d61554541801d01bd03864ca8c2f018e08dc221830f00b6041427940df8596021c3e980b481b3282c0ce81e8816b29dc06381fb046d01be1e6806f04e102c620982cb010e14a417387d3114211c40ff81770fae112448d40a59506142c7538ea90946161a035ca8100d627bc54189e314b215540528063150902966de8023196e29f42b78d07001634d41198ca303c629e42be89f109ee094c525854d08362a0c28587671c1a3a1472283b706a20b2c0318e9500e63884431827d14ee30c404f8095132a11c44b58cf100ce289405c839710ea07a42df8e270c8a21a4392818b004e14941398eab1d4e111c1c383b5100e15c41a040a194fa0404482815f137e0e9a039ca8300c63a5428582cb076e29f40118dbd196e15bc683800b1a6a08cc65181e314f215f44f884f704a6292c2a6841b0ece3834742836514ee30c46e88095132a266c4b582a5082e09f404f847119e228941cb81e907e621d42df864500e63a9c75483410946111c00c82dc813f06cc0d88ac080e734d453e856f0046341c04a896b196e328c4ca8a790afa38345418dbd08e213246788a25072e07a41f988750b7e05f40b0852504e63aac392853113b2040448287570e8616b2031c2cb00c60f12035ca811b7a008c65b8a7d0ade341c0058a591a6a08cc2aa806b1862087404882531496153453b8407150a28dc74a8a83076e1d9c7068e4514f2328c2be899513ee25ac0338417013e3a14011855500d62a0c1db8a8500e5027e1fb809f010a07a204fce8504fa29dc0638a7d00461b3c1db83f310ea024c01588691d52389c4c7808906ca388204bc191005502560488cb714f2328c2be899513ed02261a084410fce1c7c3a282290e6d02160118cb7132a15f469a8a7d0ade341c1cb8cf1144901ae6de8a591c8a29e4651857d010a36f40118cb714fa15bc683800b14b234d41198ca303c629e42be89f109ee094c525854d15060edc2aa8e0d1d0a3914618899513ee25ac033841704fa01cc1fb8991074e37440358dbd14fa15bc6838cb71946078c53c857d13e226544fb896b0e7e383427b82531496019c51b876715063a147228365120a282c1f98875012614c44ec839719e22892035ccf100d5021674b8023196e29f42b78d07001634d411981e313e213dc1298a4b0a9a0e6c54183b71c1a3a14042896b00ce105c015887507e607a41cb8c31132a33c4512408583c627c467886c680e739146de8cb714fa15bc683800b14b234d41198ca303c629e42be89f109ee094c525854d1c1a30c44ca89f712d6019c20b827d14aa293c5418a0f005a07a41f98875012614c46e889d90202057a016ccb71946265453c857d14fa15bc683839719e22892011ca81004629f4544402b84fa059a011c0730aae06ac0168023015a2a1431b8a80804700b42ab802b150622dc50c865f0cb221244a08859116e1d9c50c80230aaa18ec2e1898310f61e9c08488908047286402f894110b202b454284e10ece06ac3338997082a065c41a8a7905421efc35d8711033e072433080230dde271c1c5402d805a155c0158a83143206ac02f8819150100b601680738eaa)))) (q (q (ReplayFast.packedGroup 6 0x15b451a8dbd004604d469a8cb71946078c563822304661c1c27f8c31132a04e4525854d19e2086c11a81c11c8a2a046e884890e7e02dc08d813f04fa070424480b714ee024c14a80c7026a1d0407680ff0c1a391423180df00c201547058a0b10de21d40b38e95082601bc26f8529047207340e7875d133223ec4834093826a031c049407194f20064038801d150101c600b8005003201ac53b80c701261c1c07f80ed1a6a008c65b8c31043a024453b8cf1044e292c6de8ca3132a086c11a82210a9a38847428e45150237440388489080e1cfc70585f71106046c09f8a0b0c2a0612049c29504060dbc48381cd0eb9006e09f8e21004200ac00d833280e32a04083400594f20064002801d1501013e073802a800b01ac00c8005143222b44a08a81009e006454080de809f382c12a885d0052011e540856d1d0a391424487f51b7a34d4011857d196e2a0465181e3158e13fc61889950272292c53b8cf10436019c0818dd10e7e282c437887514d208cc3168235027e0a5406387450b3e07ec053840708c610fc09880610b7229ac0238a77018e0a54053843f03f6106c10186af06de0adc290890701de073414c804f094a081c0ec85830751011e0158e9505ce137c03781eb03620c2438780fd0981010e08d819d026d001600c855500d600146788019004601ac2aa8a810052007453c8cb71c8a36f4742857d1946078c5638107019e29dc14a846300c212243fa8c31132a031c4828e0b1a6a29a411984ff1ba238841138a4b0a9a266c4bf815d04fa086c39f8a0b1c4e11ec43a8043039a0dbc037810e8087008c06789050d9e286452a8a4f0aaa391402185550021010e1fb8093004221a474a839513321cea002ccf11ba236f4540801d1a6a008c53c8ca303c62b1c65b84ff0ef2292c4cd8a690466153468480291c8a3a142be83f51c4200147058a77186212240638295014e101c4ca83b10262086c5128a2f0e7e019c06c81571c4e09f423d88750022024c0b388691d2a11cc28a85290b3e01c4403805d11cd007e742889f0e4a062c013852504e6068c755400580462a0400e8a791946078c563857d1a6a00a46e88e211d0a32dc1db82cb010e010c05887d31d2a038410d8a250e7e052c13e8005003e006c08181010e12136c1cb819502cd001674283b71c42052c13e80210236011c05c89d90009043e74a80208213250443c885102a9033e3b38a190e9d004653b81fb018e0a543578011056e1f1c07780ce820f007406f4077902a0f02010ce21023605740158875017211ec7058a1a803301dc542839b1d2e3a147228dbd004632dc53e856f1a0e002c65181e314f215f44f884f704a618a452c8d351496153403581070ada00647058b55186202544b58067082e09f43208a1910ba2a046e884df0e7e0414183886f10ea16fc015817d004205842458525074e09cc482830c820f01dc52c806b16aa0064050ce21150a0e6c74b8dbd004632dc53e856f1a0e002c65181e314f215f44f884f704a618a469a8a4b0a9a28647058e851c8a2a046e880f302ae0284719872b028217dc0478ab7005621d423d8e2714161cfc4b580951861028671086db1b7a008c65b8a7d0ade341c0058ca303c629e42be89f109ee094c3148d35149615347108863150a2a0426f8dd10736104c74b8e85014200ac010847509160e9c42140f39946078c65b8a790afa27c427b8253149629f42b78d071b7a019c4b58c31012901de53e8a79003201ac5aa80771432293c52a83f50ece177c40382df01e61ee43de8388820b32dc651899514fa29e42be856f1a0e0e5c6788a2480ef3a147228dbd004632dc53e856f1a0e002c65181e314f215f44f884f704a618a452c8d351496153471080191c1601ac5aa80e312d6019c0ab827d149e295453b8c31143215544a08a811ba2041403b873f1416389c23d80e510ea33c407b4105804629e400c8b55149e29540358a1900ee37447108a7d14b234d4705856f1a0e36f40828e2714161cfc4b580951861041674a8e851c8a36f40118cb714fa15bc683800b1946078c53c857d13e213dc129862914b234d4525854d1c4200647058dd113362d545278a5500d6286403b897f02ae09f423d88750b7e19140828e330e5605041a0817d02c214946188273132a3aac392889f0c1227641cb8cf11449041674a8e851c8a36f40118cb714fa15bc683800b1946078c53c857d13e213dc129862914b234d4525854d1c4200647058dd113362d545278a5500d6286403b897f02ae09f423d88750b7e191443487250316009c2928c3104e6265475584b504be18244ec8cf1008d03de17384df1c42265453e8767143228dc3388e0b0ade341c512839713b2182444f80930a3e19dc06e85fd125a1454218848102d618ba072ce4510d20e6c7228dbd004632dc53e856f1a0e002c65181e314f215f44f884f704a618a469a8a4b0a9a3884705899b12fe055c13e86dd10ea12a424c817d02c214941398eab02ea097c30489d9072e33c401c40e39a0e025461840a19d0a0e6c13e84a91c4234d465b8ca303c629e42be89f10b7e05f40b0852504e63aac39288691c4e282c39f896b19e21b1a03bca7d146e1d9c6f380a100ee053c2f1409f9b7a328c0f18cb714f215f44f884f704a6292c53e856f1a0e019c4b580951861023e24583a71259) (q (ReplayFast.packedGroup 6 0x1e1c4c1897900d5009670580670e7e382c54186dd08f614d4239401f80062a0c45b8a1914fa00544a0801f14f20094050830513a21e1c035402594fa29e400f8a85074e122c55b8a80803f29f43b38003150628642a58015003e29f451b87671432152c0e0876b0dd601a40e98a77045206cc0d880a9018e031414c84fd087a101c540401f94f2010c4828a811ba233c472280031c1636f453e856f1a6a008c54188b701c625ac39f8a0b14f2328c0f18ac7196e0014618821d04a615f44ca828900ce00547108e27092a21d42ee8e851a0e002c119854d02ae09f453b894100720e5c4ec8609113e1264287801f1d2a03dc07240199506250432f8a2710b2274404581090542006200ac003150600144568015004a014c3ba813a804b00940018a83115a286442e854b002a00144a08e0b14f200ac53b8093008e0952012c003150600540028a7d0de216341bc4015800a000c5418015017629f40148a80802b00540148a80802b00140018a8314fa28e43b38a81150a137c213854b14323a5c69a89411c16008c04f839b002a3a14012831100fa2af4545802d04aa245c04e40258046000c0028a8314fa29e40e48a390ece15bc68388ad143221746e88a811a6a25046de80d5126e29dc618895712ba015439f8035004a24142fb85e3086604a454c40359c162a0c2b68a7d0ade341c005823314f2328c0f18ac709fe094c525854d082e391413e86411ba2282c43788750b7e05f40b0818304e63aac39288690c1604144ec402d94f2167c3a286d300a1005653e8a8314f211344568941144e216419f89d10542005454188591282289c22988f914f2274435e865f115a0c4443c8abd06fa01444c083a70d1100560aa893708660e9c4e3895d042d000e5408015003a000a00ac00314f20d5453e4003950200f400a8003000a00b453b8a79052a16cc02780150006001401685b312f625f44618034809f25f41808b4d14ee201c2d0861301d2174c32d8407015204c201ec01500060014016803d14f900b601682030cf100ae01580b2805b152c0018015146a00147228a7d0ece1844540858d06f209bc0394015802a00a454040159b7a34d40118cb714fa15bc683800b0466328c0f18a790afa27c427f825314961534542839b0006001474b8e45186202544b58235002a152c54280631501005600a80bb1d0a3834033802d009d01460388a788007000c028801d15010146540800314ee029c14a80c700ca10fc165870f01fa0312015c9d10dd2166453b82810d5d009e742839b0055001e53e85a50a5e1f9a001ca7d14f20d542078dbd004632dc53e856f1a0e002c65181e314f215f44f884ff04a618a469a8a4b0a9a000c2a085470fd61d9c0e483b7000a391474280071d0a36f40118cb714fa15bc683800b1946078c53c857d13e213fc12986291a6a292c2a680030fd61d9c1db8e21000a39140298c311c1a265404a886312d609f403380b910ea015c4348e2703d20e5c6788a24800f2a1474b839b082630c404a896b046a01fc5408e0d09be0b9c41e82c1146628b400380211ba21cfa001ca7d14f20d5420780031d2e2a146de8023196e29f42b78d070016328c0f18a790afa27c427f82530c5234d4525854d0ece07241db80051c8a3a14163839b0826009c0318a80804f009c65b8ca303c629e42be89f119e21b1a013c96b046a01fc7068a77107a14b45198a2d1502137c17382c10132001c0108dd10e7d000e53e876714f200141fa8a3700061af44e88a1712e2283446688cb062e02c436585990b5e1d1418a87c10bc605240ed400394fa28dc0118a791b7a32dc2b78d070016328c0f1857d13e213fc12986291a6a292c2a68767076e38840028e451d0a02947428a7d146e008c3678dbd196e15bc683800b1946078c53c857d13e213fc12986291a6a292c2a68767076e38840028e4506a2142c00182b51d2a29dc61880c70c4e265402a8027004629e453b80c714fa1b3c3b38005143209bc02180511d52263c04484071501014653c83510a16000c15a8c311d2a328c6de8a19004632dc0f1857d13e213fc1298d35149629f42b78d0700aa08d47428767076e38847228cf10e9e374439f807a804f3834431806704fa02e443a85bf0a1e33c4512839700a207a415b8e27045221a43b587ad029a1c943e2818b004e16940c187f50341029641e8c311c1a265404a886312d609f403380b910ea015c4348e2703d20e5c6788a24813b29f434b86eb01f1010e3a78a7c8007000c74a80631501000e7228dbd1a6a008c65b8ca303c629e42be89f109fe094c5258561046a341c678800514fa30c44ca8a250ade0e5c0868043017221d4742800b0c5215340cc827d14ee031c27e820b041216fc287805119e23a1453e87670afa0edc7108dbd1c8a32dc50c874f1ba201ec7538ea90c1a0d042518003013a0b64540405188363a141db8e211b7a38340f48e2710d21c940c58027030609cc7558a810596160c40980510fa60294259406994fa1b0c034891680ab34d402a40b78e8a1ddc2d48738809f04340f48199009d02c64e880b10d96166435c40b181b606ba002c005081d026e54284df0a8501c62cf8aa080df250404d406b9506197c424894110b22a3202ac96b01290066337837c800b29e40358071002e001400c8e8500aa00a454040559432) (ReplayFast.packedGroup 6 0x6cc33e8a8107f200341f183d914ee0ff400282950012029c09680f10a3223443ac87b30af6136425d4017836606ec2eb87d30af6030a00ac23d0c16182452d81668023004453e80030aa2034c53c88c3146a2a041858a7704d20a5400a844306de22fc00b8003006e29da00bca8314320d0c029867112f624ac51d80490912034401086cb068a23a40fc401594fa29dc14a8a810006100406982690616154453c81cd0366003c5418a19002a080c20d83ff01260abc026868b120e00ac37b85f309b22a2a00ac023003e004453e80030aa2034c53c81cd15020c2c53b82690366003c00b8e85150634d465b8ca303c615f44f885c11496048c6de854d186200cc11a80491a1233c44ca8a25002a382c033813f0ada12244618a1910ba17dc505886f047a28bc14a8401146a0fd400d842100422a2c26f84d909c63a546e8816704ee182c4ec83fd0cfa0e5c09682410ded00861858a7914fa1544016802b03821d740da89070e1e0844161401f9502000c53b80d314fa09a42a8803d04220a1200dca8314f222f447d80cb1256249c483818d0eba06bc2c9802a802f197c00d401194fa00a4540400f85221ad2006c30b0719001e2a8867d0cc9000e0018a59000e1d8453c400794fa2a0400e8002800b29f453b801f03f607d43f1400380060014540800706a2152c17e83ed098a106c0ef84b302321f4c0de80cd011a07941c780c8800f000c54082fd0676008c65b8ca303c629e42be89f109fe001469a80751c8a004400b856f0ece28dc36780ad1d0a0b4c2628041008a3a540138007000a2a040088017015a009c00180411d2a0bf426282d3008a3a140118a370ece328c53c8d3500ea39140078053005e38345178cf1001a32dc0f1857d13e213fc1138a4b076e388461789951ba207b410d82d110c6025a003cd0714e2292c53b80c7080e33c4363896b0ac630c40038995145e28941cb81730042374450e402780062a04002802314f2005c53b856f196e328c0f1857d13e213fc69a8c31001a341c5388095149625ac0138031006a26542b7839719e2289201acdd1143900c600180751a6a008c65b8ca303c629e42be89f109fe00145408011002e02b453b800d14e2292c2b78c311a0e02544b5856305fa13141698045146e1b3c3b380c7080e001c5178365059600f446180411d2a3a1419d8e450236035c7068a190ba219c441d80350e32268c0dd82bb016e037401840278ade02544b58dd114cd005e0018a81000a29f453b800c802b374439f400d852a031c2628407042a00344ad400f802e131416982fd07da021c165800f13450036043803d018e0bf416982cb0af61f4c3e8800d063e0302007c06d007e242c00740119502000c0208a84801b1c3c523400594f2004453b8015052a0014541800d00062a040638a1900822a1405e882f0eea005c3f0801b92e22a0c45b812b0162010a008c00314ee0054063854b052a080c34582b7150200f417e841b110e13642718010802b00145418003150222dc53e8767002a0034011800500062a0400d8a7d14722a0c45b8a190ece20ec17e897109aa1b3c5278a55098a19c44438913129a238c03b80268037010454240158f6a0104542400580062a040028041150a0fd400a401194ee029c282812f0455001669a80230afa30c40488cb7043a2a0c5408ca3132a04e4525800d00063a142b68e0b00ea391453e8d070ade02546e881ed12d6299c132841704fa00440018a81000a29f2008c023000613140208a85150622dc50c8a3514fa1d9c33880350ade30c4683809512d6382c2be8091196e087465189950272292c533826506ca1b3c74a856d067629dc0638e45080e02240b3887510de282c0828a1c801b29e40068a8114ee101c06380110036256c01c80170052029c2038003150622dc50c80ad092e014c1028943053a02bc05582db05ee0efc424403994ee2a0400680110036101c063895b150613c407e8205066d006e0018a7d150611640208a8480230044540800300822a141fa801594ee101c14a80a70262031c4ad8a83100e25142ef80fd0b42031402e865a8023000c54080411d2a2a147428023001a29dc203833b1862087469a8a7d1a0e29c42b78a4b194602544b5800300ea158c0118cb7186226542628a831432017c01a86cf0ece15bc2be8a77018e382c7228cf10e9e2894044839702e625fc00d8dd11439003654080030a96004453e80059102152c53b840705fa031c20d84c503be005401c888710ee25343e9800d09d2136427181b1014600ec0028513041e1f7c45540438d7a2a0c4e8894110b20144143403d80b6003a01cc3f109a214f423e403590220202019cd09196e328c04a8995059900ae0378a82804f26bc4c589ad056100560ef80150349001611487c7018a001453b4015823200ca005c6771485001602c800c8007000c002801d1501001653c800314fa206c3b784d68007000c5418015116e002c4a08005150200a402982050ee61dd41808a7701aa1d7c14a895b01fa031200fca77018e2b3453b4015802a002c2a58a810021006e00d81030041002e0018a83003e001453e876700a62a1445b8a190a8a108400a883d0a5a2a0404d848b05ce1b8c6e88e971b7a34d4011856f1a0e002c1198e211282382c7228a79011e0e9c421862d10c603cc36e8875004e))) (q (ReplayFast.packedGroup 5 0x29b40e4841b128218a474283e31a6a004400d80791496158c11a8067120a002c06983fd01f61aba005cd07003a008c0028a8100060cc45418a77000e15440858941061622dc53c80090036106c1fa8a190d9e07340d981b1002e0c0400580071502000c1988a770836003c009400b801a0c2c3348aa30015003600683a9002a06dc08b80b70d521be200ec44f030e0f342388a3b09c6022400a8e95021233c40db8dd1144a00b439f83970d9604fc50589d90bae182c3dc81d5092a08f4320801d05da07c4413892901050076710860914b616fc0be81610a4a09cc7558725038638cc52683c3051a0c743d940159506286442a818900521aca006c02d139d001e53c8a8100060cc45418a190616154445b8005001228dc3b38a7700461b3c00381871282003400a881b063200842c4892109de053439e81150f861d5c1ce890308b9005654080030662382c2a88005001228dc3b38a8314320c2c45b8a05000e198c6de8023196e29e465181e3158e13fc2be8c31132a04e42b78a77003e126c00880670446091c2a6801d1c42055c3b681870d9e034c1fc801b0112241400683cd1d2a3a140428dd103d227640128014803b000c540830b00120cc45418551116e00143b38a37000e29e450c8a05079a25ec2108a0700261b2c49581f0801b0c2c2a880d307fa007405a844301f60d82003c005001228dc3b38a8100060cc45418a190616154445b8a050842281c53b8a790d9e034c0e6800d000e2554493892b002e006c15d88e10ce606dc03088550df606240fe86b3075200a60cd83ca804f264c4c780bf06f9004e5418a190046002453c83f5000a1b3c0018a81061615444a08255005a274c4e683a900ee02dc08a8013104e0cac1a2400980062a0418580050aa2034c54284df00121efc1fc82e70ece00a42278413058201e453c800d074e03ac1f1848b0452026c1fd852d0c0a1eca004c0030aa22a041858a8509be10ac002833107f20b9c5418767116e286453b8009128200a42278413001e073433e8a8b005a009c0db86a70df61e543c889270a3e20f2013ca8314321d9c3e081410e2a1e442f1400f9502000c2a8830b09be10ac2278413039a06cc545802d001e09544a08a8280431f9437986f5051d007e6788296800f0f8418180068037033c5414011996e328c4ca8d3503c629e42be89f119e2086a002c0051502007453e400594fa000c2a88011155a0014540844f14ee138c26c83f901a615442218269052a029c00d821100b613cc07a81268037029c14a83f904f2034c33286f701f6146409383230fc500262a88285007a0842002c00314fa0044556855101a6) (q (ReplayFast.packedGroup 2 0x734499400b8016061c1d485af0b32005c013400b94f2001c0028009146e1d9c53b8a810006008c3bf84cf04520184231804b03a5001e53b8023196e29e465181e3158e088c27f857d1502000c1988e0b15060fe400280090d9e0c2c2b7855101a61d9c45b8a191862265409c800702160d8c6de801914e6) (ReplayFast.packedGroup 1 0xa7b0a72000c0008538800729e40028009000e1adc1d387410f7e2a04001833115061b3c185855101a61d9c51b88b714321bac338800b0dce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008006000000080006000000000000820008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008006000000080006000000000000820008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008006000000080006000000000000820008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 101, 107, 157, 158, 175, 205, 206, 219, 234, 243] 0x8040008006000000080006000000000000820008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
