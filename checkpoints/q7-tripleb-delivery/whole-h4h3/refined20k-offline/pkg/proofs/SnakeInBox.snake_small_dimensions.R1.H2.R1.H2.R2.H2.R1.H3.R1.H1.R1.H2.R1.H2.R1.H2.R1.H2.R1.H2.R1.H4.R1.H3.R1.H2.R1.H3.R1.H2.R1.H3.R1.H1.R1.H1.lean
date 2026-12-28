import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c4f85f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d22e454889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x120810)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfedf625e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8d6a236)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224446889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12b8a6)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd7da8248)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb0d5a2b2)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x19a2744680d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x129822)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba13425845) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x103e00260)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5a034)) (.fork (leaf 0x10e195) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf7de825a)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc69873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12681c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e440879)) (.fork (leaf 0x15629c51883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21a433829) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe65c5250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac718ab)) (.fork (leaf 0xe618c29833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1308b0)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1da1b42682d) (leaf 0x126645274))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a25449815) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf3de0258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422744c821) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12266)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61bc3584b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a8a4)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd45a1246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x107607262)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c434831) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021fc3785f) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe05b9370)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11161b434)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c1380)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1181e9)) (.fork (leaf 0x1e61dc39853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbbd702de)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1aa2644a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf1ddc256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd9dac248)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x10f18d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea5cd252)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1d439855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd259d338)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04262)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x16e27c4c897) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12e8ac)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f43d875) (leaf 0x145683286))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdf5b736c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x110619430)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d21e434867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2744688b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe75c7250)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213425845) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe260)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x128649276))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf5de4258)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb224a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x20238440861)) (.fork (leaf 0x10e1a1) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10de14266)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb6d66234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee5d5254)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1622b41882d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x108e0a264)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e23a4728c9)) (.fork (leaf 0xf61d439863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11620c05803)) (.fork (leaf 0x1422644b889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe25bd24e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11361f26a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be35c6789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x17627c4e89b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xff5f725e)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d2394628a5)) (.fork (leaf 0xe21b43582d) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd8daa248)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61b43584b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xd1d9c244)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1318b2)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x5d03a)) (.fork (leaf 0x16e2644b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf8dea25a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdedb624c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a433849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239c728e3)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd260)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5)) (.fork (leaf 0x1aa2744c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf4de2258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e434859) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x11018f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xed5d3254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x132834)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728a9)) (.fork (leaf 0xee1d439833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x160eba572))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe0dba372)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x111e1c436)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1288a0)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1e61ec39853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1005f93f0)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xe21b42682d) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12c828)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1338b6)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d61b43582b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11a804)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xeb5cf252)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc39867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x123816)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021c437851) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc4581300)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfb5ef25c)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdfdb836e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a432)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a433829) (leaf 0x1378be))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1822c448831))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19a2744888d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe7dc8250)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c63867)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4e01c)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12d8aa)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc35863)) (.fork (leaf 0x14e29451883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [96, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb7d68236)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x141852))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124818)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b414)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc7d8830e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12f8ae)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1722a452889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x113e2043e)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x120890)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfedf63ea)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12363f272))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb956b236)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1a224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd85a9248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10a60d264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1298a2)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x103e003fe)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xde19c2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x5b036)) (.fork (leaf 0x13e2644b893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf85e925a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12689c)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21c434867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63cc6d8d3)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623c45883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe65c5388)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1e61cc31853) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d81b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf45e1258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x114a27)) (.fork (leaf 0x1021e43a839) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ce12422)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb5563234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d18f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xecdd2254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10760740c)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfbdf03de)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe0dba24c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x111e1c268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8dd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762b45582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1922a444809) (leaf 0x14585a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x128820)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1e61ec39863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xffdf83ee)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1da1b43584d) (leaf 0x125643274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf25dd256)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12581a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb355f2bc)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2444788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xeadce252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd2d9e33a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee39c53867)) (.fork (leaf 0x108a0f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc3d802fe)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfadee25c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdfdb824c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110e1a268)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe75c738c)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3a473867)) (.fork (leaf 0xde1ac3382f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x87)) (.fork (leaf 0x16a2744a815) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee1cc33863)) (.fork (leaf 0x1141a1) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10de14426)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ea394718c5)) (.fork (leaf 0xf61ac2582b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11b806)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2844f88f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b264)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf61d439833) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12620c09803)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12f82e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d22a453889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x113e2026a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762b45588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe45c124e)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xee1cc31833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da394628a5)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xba56d236)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x16a2644a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf15db256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd95ab248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x10e18d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe9dcc252)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xd1d9c336)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105603262)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc357f23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x6604c)) (.fork (leaf 0x1ae2644b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf95eb25a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x102a03) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdf5b724c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21a433829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac728e3)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xce595242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x420740c815)) (.fork (leaf 0x17627c4d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1bc35867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x85)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf55e3258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdc5b1360)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b23542c855)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10d613424)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x139842))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb6565234)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11318f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xeddd4254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1328b4)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13065927a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc6d8623e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x110197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13583a)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a433849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1e61ec39833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x130830)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b42682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbd5732e4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12c8a8)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a869) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x152874))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12a824)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123896)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c434851) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc4d82302)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfb5ef3dc)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe05b924c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11161b268)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639471863)) (.fork (leaf 0xf61bc3686b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758e3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1035ff3fc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c53867)) (.fork (leaf 0xde1ac2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5702e)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf75e725a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdd5b3364)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023c440871)) (.fork (leaf 0x15629451883) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8569236)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc758db)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12b826)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x124898)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x13e25c4781f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4728a9)) (.fork (leaf 0xea1cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc8589310)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfe5f525e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d22a452889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11462126a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x134e39e8a0b0e8113464b588ed142623a2267c82b105a0932263c74d0e8e094a262c8cd0e7513062da895c89770f74259c4bf093112c63f787f712ed12ae3ea87cd12ed0c2e184830b0479125e2db895c8923259c236846f09130a0c11e448792c612fc0468202890715742ac895d01ce11ee0908123049d11e64b184c30122080a23bc90d11f6128223ac4c3093111ce24c8471860a0c0c11e40418ab201041cf895c88df259c4ae846d075608f412282b088db25741d5846980f6037a230c95d0756020406f445785f20bdc11e433d8ec20cf222ac2c9059e093a226ce011c210ca61948c4288670ca4620442f865230fa216c32918790ff61948c3a85330a645ac43fb85322d5a1f9c29916a90fc614c8b5287df0a645a842a985522d2a1ecc2a916910f5e1548b4687ab0aa45a243d385522d0a15dc2bb16590f0615d8b2a876b0aec59443a985762c9a1d1c2bb16490e6e0058b1c872b0bc4563438b85e22b121c2c2f115850e061788ac086f70ab455242bf857e2a521b8c2bf15250b061608a8685eb0b0454242a394ee0bd41518a6886db0bd4532434592ae157a1a1c95b0a610d064ab8524829f25540a740418aba1564020433f8eee0cf63fa87c08083257402080de85ff0bfc11e433b84ca153c3b68544865330dc0008c38864f06fc4af43258226014c08c431380f601d2187c82f10620932186c93f113d01764b382b100ba0ae2161ca9d153e0af62ad896085772c841338b2285532cfc5a0816782ce257a150cb2f135e2cc214ccb4d04d62d3a13bc59312c906165868b0b15c226ac57140eb81d62bda005c00b160e2bdc13a800b05b20bc45838185156e2b1c56c800b05e20ab4583818516122bbc5788ae115c62b54562830d156909d656589a91599061657b8aad13422aba005c30f030a0bc456482d915760b0c55582bf15360a6413b82a105520aec13a800b1c1e3834515400b801628e213ac275148d0aee15d8a5085530aa452f42a1854229ba13bc27714fd0a6615e8a8c830b0bc416c82ad057e0b0456e8adf15962b345638ab715722ab45538a95150e0c4c151829914ce29a45318a57030a2952189ca7701f629c2187c2f105b20ab45798af515c22b8c1808ad9158e2ae4186caa5153a266c54f430195c62b8456589a715990bd617a8a5304c6295217ac29914ad0bc655e8269157d0b6615682c315510ab616c82f1055a0a8c14c8a7914f629cc5338a6914c6295c0be8a5485e30b0454442d9857e2a5a161c2c305820af454542c3857e2a62160ca8100062a0a15fca8f04ca2a4215ec277055a29f213bc2a104ee29b2150c2a905422972154c2bb0552293a15dc2bb057a38347058a28857b002c51b42bb84ea2912156c277054629aa13bc2a104ee296a150c2a905422932154c2a9055a382c7048a26855b002c51a42a984ea290a151c2770532296213bc2a104ee292a150c2a1054638247038a248547002c51942a184ea290214cc27714920a641508e051c062882150c00b145d0a6613a8a3c84ef09dc14c8e071c0a288a14cc00b146109de51f827592b228ea005c9551459002600489e5001509ce00489e3001509c600489e1001509be00489df001509b600489d90015001e00489bf001500160028987000d09ae0028985000d09a60028983000d000e0028981000d0006000897f0005099e000897d00050996000897b0005098e00089790005094e4ad895712e5093e4ac895512e109364ab895b12dd08f64aa895912d908ee0058953001108e6496800a846f1bd400342358de2001a119c6ef000d08c63008006842317fc00341f98bfa001a0f7c5dd000507b62bf8006837b15f400341b98af6001a0dbc543000d06d629f8006833b14f4003419b8a76001a0c8c539000d063e2898002830b143c001417d8a1a000a0bdc0070a1600120bcc0070a1200120bbc0070a0a00120bac0070a0600120b9c0070a0200120b8c00309fe00020b7c00309fa00020b6c00309f200020b5c00309ee00020b4c4eb001105462748008828f135c004414589aa00220a1c4d3001105062388008827f11bc004413d87b2002209dc3d7001104e61e98008826f09d4002413584e60012099c271000904c61378004825709b4002411184d60012084c2690009041e133800481f3099400240f784c6001207ac23d000103ce11d800081df08dc00040ed846a002206dc23300110366118800881af05ec00240d382f20012068c1770009033e0ba8004819b05cc00240c782e20012062c16f0009030e0b58004818305a400240bf828e000205cc145000102a60a08000814f04fc00040a5827a0002051c13b0001028609c8000813f02a4002409d814e001204dc0a5000902660518004812f02840024085813e001203ec09d000901ce04d800480e30264002406f812e0012036c073000101ae038800080d301bc000406580da0002031c06b00010186032800480bf0184002405d80be001202dc05d0009016602d800480af0164002405580ae0012029c055000900ae0298004805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25922c0c2690b01135e3fd84d6847f000411f426d84da203a362c71512cd1afe133814887b709b41ed460384d6180a35dc26500e9037606e895c81cf039c4ae46b981be257235bc0e112b90396072895c85630ac44b346b584c600b20e2c1c512bd1aa61578966838307044af40678006019a2f1c2670bc5081e1038962841308244b14205840a258a105c20b12c50ae615c8966856f0adc4b342b38566259a353c84f12d11a8e42889688d2f214c4b446918e1a259a347c273129d1a2e38889668d0f23b44b5400980122542342c8e512d51a0e34789648c5718ac4b04681909225a2336c8eb12d51516473896a8937126c4b544f384ca151220ac69112c9103e3438964876b00242794385881e10544ba42c192c619742844275876a09d458a8b0d16160e1413a8b15030a2c2c5868b170b9e2bdc57d8ae705822b2c13b8acc870b04a44ae42758cda0e1457b82750d0619b434082c115d22b3c1c085d705860dc417a860706da29844c68a628d0719b44ae8ae315ce1a04160427595c22b9c13a82c08d032b2c0598acc8adf33d42b78cf68cff0d3c274835b06ae07740ef89748cfb1f5c2c887c2851b0a34149823c8cf313240b282f08ceb257c0ac81cd039119ce11380490225140628089688c0f181c53a4385870a2bfa2fdc5fb1ba919c62fd8dd28cdb0e1458042c385862a822ebc5d7156119664b18093044e080a327c9610aae193a328c70f12cd193e4b0865f0c5d18ee45688b30a150b4665382d1195118e65f0866317c518a667a87a319ed189e3898521007e2572088c967056204441594625983a08bc60d462397de2fc45f08be317aa26f45e64621994e1d3c654461f8ca2258a15ac2b512cd18764ae80df134a037230cc59d0d0d185e12f840a8c270594204461181460284193460f916e2282306c7f10f81182e4b385570fd2172e26385cb04a5071e0e3895e8c1308bc4af8463009e0c9a2d2c16112bd145e47a88f112ed12ce3cf879d12ed0e6e259896a87172574073898b01c50dee26482028603117c0c18442845f08bc4af42f188c616da16cc2630a2d0aee4b388b50e290ab64b0863313f618ba154c96111f217ac31542a1817e03d411e42998eda1da412640eb822e267c08e40e986b60d5c4ba40bd8f8a28343e0400b8542182414c82a9057e2cf415d838b06f6002c15682d905e22c745858b1f15960c040748acd15962c345858a9d153e02f42d2895c81d32a9455c80eb15962c2c0748aac81d72b1c55a8ac515b62bbc0758b0286f70dec56a839b030a2baa1c5c39b030a0e2c5778b0500162c7a304cb5d16cd0a865bc8b770c120a845b44609857e2ce41ec83fb07832d745b242bf878218241c28b05057e0e2c578460996360e1457f8af716322c344d68b0a870b0afc5768aeb06020b061518ad0857f0a8c1bd8ad685470e14304860b057e0b0430382a28c170b0c55146098bae2aca303ca7100a229ca302cc29000e30aa300cc63000a31922ffcd31079e34ba2fec5fd12d2369c4618da48bfb259c6d284511b4d17ee4b48dd10b66373a2fccdf104e637ca1cacdf9001237ea1c5c37b15b60e542eb82d9156d0dee1c585f905860dea2fcc5d715690b0e54e8a9f058602044ae45e998ae098462a42038406258a2f0c96111f2177e2f7862a8bbb257c22d85d909d2176e0ad81cd038d17664af81d1008a139a2ebcaad012a2aba0e1c9670fba146438641bf92be06fc06181c28ba7094c134824e8b9b25ac47c88ec84b30964146823e8b971b3438a45c78c622582119c969046e08cc42642e385c61d3c4b344139b06104c6c245c392d2213c50388508b7f16f433985048b7b19d433c84c685ff0b9416d824e85f70bec17f420d841a258a24fc49f12d516e61a48107069d16de12f84008b6b206c40e824c8b67242c4b045af88f600dc07045ab8d361a7c4ae803d01c10146028895e8b530fb41f5823c8b4f111422389748b2b212c4b445939b0621dc6c2458b8f5e1ec412945898f8e27d43e44587913e207c4b44405881626cc202458392c6057410b82048aff1fc43fd89768afb001423d457b92861dfc2cf87c08af3030c12744f78efe13da2bbc92309e2258a2a8c4590aa115d635086888adf1eac3d382528ad320bc4504567936207122afc66d12ed157641488270499156e5ca8ba88aab1ff43e5455184be0b1a285c9130a1514de3ee85368a9b257c0e489b309cd152e2f485e284df36e41378dba86bf33d41af8cf68a93244c48e85048a87332c66e45419a7a09b469f45319bb614c229fc6d312d1149629289668a7b0f7424c44a193a2128229dc65912c514e64b2859112861a3229bc59112861f12288c5111bc914c62888de28a4f21c443789768a4b1c8c38745238daa25a228ac91712ed144e38689668a23377c1388de08a1f1f74283450d927e1f12285c91d12ed07260e4895e8a1319644b145078b0e07e63fe87c483db07b40fc82528a0b1d243a589768a07244448d89768a031b4c47b884a89ff25944a0868e89fb101c4e2840889f71ddc3fa87c889f3258c490865089ef1df4126449d893a25aa27ac95d0fba16442d8427f84fe09e411e44f192be059422d832689130a2424444ef82ca1002275c8fb11cd13a61ae8359049d12d61ad84b50699139e0e1895e89af002449b88d11232254226ac671098d) (ReplayFast.packedGroup 6 0xb621f4c83307d225aa45cc1610d7d22c60bf86be915f059426486790e821cf41308465080122764b486970d461b3c44dc5ed04a508d635182350b2922663e787db0a4d225e2f6862c868b22241a24891902a205c126488f8d8e1b32434c6990d25172e2e5896683bb205443441d783ae0774274488b90e621d412943e387c60f744b488f90a89222604082bd857a2572443c22f0d1908364b1820b134608322b3c95f0ace139a43cc8b7115521a636486c090ab088c114897490a7091411f4851805e02dc0c086b4909f097411f484d814e029424c484b8d3e1a6c4ae80b508d921264b584c30932211e0f481e704792116117840e8d5f1abc34a868c908707340e884e8907f0884346483d87ce0f9411e483b834a26d40d3482b839a07441274829917622822d9c5b312d1209e4b588f71032151240fc031031a1ad23ffc6e10dc6116c1f087fe901f165c279480d852a0a5c11e480b9042208c12646658a0a199426348099042201e36f86cc900b24fc3e047df875a1f7c4b3480386be340a400c95d01ce266435b47ff8992058c20047f780fe038a3f7cd870bad1fae6af8d788fd3357c6b9442d9aa2349421647e799f6343a39bc5e919d51c566688cea8e2733446724711995a330a387c371192d1c366418c968c0b320c64e46018c0a1802384cbe717f51c1e5f38c008df7174c5e846f797762f4237acbbb17ad16be2d78ba887470e8c5c346f396da2e1a378c3a317011bbe5b68b808ddb17fc6c487151ae117fe2ff87151ae917fe2ff86ed0e26354a2ffc5ff1ac11bb6375842d0e22349a375c6250e1e3442312c6070e1a33f2303c5e90e12339a2f4c5e90e0e334a2f4c3fd0df633121fec3d50dee32ba1eac3710c4a32621b8c5e906e20f541fe8c4c8bd317a464243718bfa0dc437a8c128bfb17ec3798bfc8bf717e43788be88bf3174c3778bd28ba7174c3768bbc8ba716bc3758baa8b5f0fbc3038b9687df0e8c1f78b8286270994009845706250e8e1e983a316dd158600e801b12ba02c42d7402d801e0034131804b04fe00b2172c2e50eaa1d7c16d85d28a6b253429a446b929615820a9c46b02a50a8e151873685eb0a8c57d82f50bfa2c4a1e9c2a307a617e457e426f84de17ea397c26f0e5d1c9e393872e8fcb36046ca47e39afe36523f0cd811b251f466bf8d928f8f35646b647b59ab235aa3d5cd1b08651e9e6798d088f4733c4684479f99e6341a3ceccf11a0d1e666658cde8f2f328c65c4795994a32e23c6cca319751e166528cba8ecf0fcc6474329980e0ca23adcc0906511d5e5ef8bf28ea72f745f9475197be2fd2005c00b17451d160058ba08e6f2bec1e942a38e6e0a8c5694737959e2ba21cacde907290fee6f3839487b337a46f643c19bce37b213ac27517150db613a8b88801709d40058b8c857f0db45b842758e6e0f041fd83d904ea0afc59d473786da2dd2398c36d16e50e566f583948a23377428845fb9b9a17ea397cdcb0bf519c66e486708e57371c338426f9b4609ba393cda104dd17c66cf85f08e3b36742f845d79b36175a38dcd990bad1c566ae85ff8e26353a219cd2d086510be695842e8a8334a42a085ff1a6d15062a08d448e271c443898d230bfe34ca389c5411a811c46686870f99f21c366718709999e1c1e66086fb99561bde64a86258bd232021f9cc5307e50fc662883f087af313c1eb460198960f522f4c3fd0c4a180462485e918b118063008c668c4b31c4639432998320ca21d4cc1707510e0660a83808c0b30441b843fd8dea0ff43028c0f0c4a307a302c60518591bd65fc86f397ca1bc65e786ef97721bb65d386eb9726181e5bf83ef87462daa1e9cb1105e90e8e2fe860707de0f4c5998b0f0745181e5ae8b5e8bfb2be42fccacf15c90b0e53182c2889b29841614395889a0e542fc8df6872b0e546ff444d889a17f42fc8df48bfb0e546fe426f84de36dc2fe8dac84df09bc6e045f18be236d42fe8daa8be309bc6df45d78bae36cc2fe8da88baf09bc6de4433886617fc69d44338a823522217c42f0bfe34e2217c5411a8d10b621685ff1a6910b62a08d4287e70fcc21685e918c110b63008c6e87e731c463d43f187e20fcc2f48c5e87e7180463643f198e231e21ebc3d707e217a462e43f18c0231aa1ebcc7118ed0f561ea83d70bd2316a1ebc60118d10f566388c7486530ca41ea8625184d0f563028c34875310cc1d4862518490ea63028c32870310bc1c0862518450e063028c3086e310b41b8862518410dc63028c2e86db0db41f98275166e0f5a1b6cb5d16c50bd617a83f107aa0ea459a42f596ba2d82161c3810bae0b0c1b882f506da181a157c5f112c1038641185eb0bc5037e4b3895d007a038406f82af132e0bfa239c96b097a11ca0a4c2670316057c0a446c180021b843604617897a185a12cc00104b101d613280ad011a01d2374c965128618622a5c2670a951b76132807b05da01d236cc285067d0c1e4b5830708e912ee25d896a8dab0d3c4e283508677167c19d463386a6267c1a6463192c218cc4f68630815709a40554499893225aa251c4a312d5195e32b89628ca7194c4b1462f8c5e2582316c62d12c11af631989608cab19544b14007800e1af2366c0010d811b2e426896889db09c4498427384e613b2071c0e312b916c62d8895c8d1b1a344b246898d12))) (q (q (ReplayFast.packedGroup 6 0x17215cc95d0d3e00d435b40d980aa071a02ec62b11f225a202bc4d909be122c247805d086210ec06c843b08620c5418d848b091e0ae44b3803912ca1aa403080570a721a943a281a8857328e427440d992ce0c5418d888912ca257415c84e9006e1aa4030805705c225944b0888901d203640d486990bc225a251eca33035528ee34c869f035114e629c822f09cd0ae64b0896914761a6434f82b89477258447c85e10c5628cc01e86bf018606aa15cc03d018d017618a831b05720174099824f1473061c0a586bf02aa257a51bc157030e1afa51ac245047928ce15789688f031e0404083329457003c0098a2b107a1afa518c5a109ed28a651483250b72093a517c65912bd28b66498cb11966188463f870c945705844af4a298242022408c40858d72021435b4a27879628960498348818f069c06381a894471f743e24a21824a049c4ba4a1f85d209744294a1b826e093a509c0910db9282e1ce83b10b11282636783d2856f259c35489cb056d0dde3fe859d0f8103b63ef83cf06ee1f2206cc0ed01b2139a503c95f02b607340e24a0384d6094a47ec4010816030c47e4a018d0627d420a49ff8496259a4fec5230d99242e4b482c31afa1f944d8890a922b0b0c1d68521196e33246588914857f11345be895f16d2254415f8b85173127de161890a8bff0eb42908043123611342ff47ab875a1eaa216c521075a10b23f7c2c30fdd1c6e161871a8a830eb42a04731889a1cc2300c91b0c010dc6226891b00860dc464e43d792360f5a2fdc44d008617ec60043f192360fc23b3c91b0ecd0db6226836c93df113415f43a3808611341d14275889a09d22f4c043123611342f48ce487ab113448d804307a91c3e021844d12361c3a37dc44d00861bea2fcc44d008617e2303c0431236113430343fd8086113448d83fd19851bc6021844d0de117f622680430bf927b6021844d0bf62fea2d7c44d008616ba1f7c44d00860fba1e9c44d00860f4a0c2c44d008606122e9c44d0086174c5eb4737889a246c02187368e4f0b0c393426f858609ba397c2c30e5d17c616185f08e3b0b0c38e47c78a421f1a3dac5210f6910be1d6842e88670eb468e843293d714846aa49e58a42355a4f1c95d024600d4073416382c61afa17dc23d05f6278612e834880b7069c02d81ac93bf059410549d98c462ed45df46778cf619dc12949d792c2197c156477381ca262407147718ee21dcc12649d588b6058419349d1816204624e2cca705ca32a24dfc36306d225d24dbc281050e08f2342c96b12461a122e7cb0d0b9e2c2a17acccd06be0bd24d9c9630992059410249b19b1e36442c98d6f1aed26be6c188851b0926b6021844d16fa16ba4d5c2cb059a25d24d4c7f50f9525563e987c2926f05940e349338a221cac2988598921b22d445447458d322582005c44d0e8a002c4a88b7a80170db400545219a960fa46a6444d965e25a41578b30858724344af404380860b0c4aa895d0a421132021c967089a010c161491b923624dc4b343ad9a42347c49983ad12b916666f783948adb16642b684f2934f116422149a184be11642004885910a220c129499d874a0ebc4ba48c7918e25a2232c46508b622a24cdc25706b218ca367cb0d02522c2a11bc96912ce1b3c36282370d01265e1ce839293271b1c2ca498d84be0efc1a9404b8096261a4c5c93f103223ba4c3c02f0d6926164b4896704a6227436782370d89260e4bf89eb112d260622d8442912f258432e889692ff258432e85ed0b8d25f6373886c9187230c4b447ed84b608fa123c969048e09142ca88b512cd0eb63f683ad12cd25ee01986b49233259c263891904a525e6200840904ae034c1274915998e336c676891492e7259c26382530d9e1b124b8cd771b1507865c781e1172119ae5f0866b17c525be5be86ee92db056c20442f599aa33a467f42a392c218b44fb862e830b0a8c0c282f492b723e44b0495980fe20aa4abc4e9049e01fc19a4955889a00fc16149539b0622146c24951971e07545c8436b99ea0dac67b494f87820fea4a6cbb7177d252e08d85b908f519be5f0866f17c5162e67a858b19ed251e12e8400927b11944af493b85220a2c11e4939810e02aa39ec73d14121cfa49bcc450a46311a499cd1f07623482280c969103222d42f68500922b1e9c40187ab1a2e1ed42178914924f196c49342bb92ce1b4c15d49318a9e0932497c0810ab21ae2496c5e30499084610885c6924f19844bb492580ee1aea48dcc450496311a026c04d10a11b6e36d874292331b3c34549158fa2355c4858d67122335ec6c7490f8dce23343a1437386e6093a486cdaf08ca36c2485c7270e3a144439583c10a620fea47ec385049d23d636f86c710361b32479c65f04a523c625384a291db259c26382530d9e0aea3c4c5570f1123ae4b388b511d31b4c0dbc691036e1b12472c969116a2044470475d92c613240b28658837b18ac0de85c68eb31d743ac897691c325a4445889c915f134c45748d781260d2246ac0b5016e08f2469c09b012e0392456c8c9115a22a2104c967089200f41584207840e26c410448d1816a02dc41e48cb83d2079c40648c78bda221434048c5919e0022284c4010692059c04a85088cd3044441581a88ccb131c33486648daf146416c46c38d861b5c3664833878602c41c9451b8a36) (ReplayFast.packedGroup 6 0x1664298872b13621c72481c9030d1d0b8e65382e3195125262da86c90d990b7e6548ca705be24e6310896691b3329c4e68ca88fcf1f9c216455d8b42167c2ae46db8fea1b6a410c94912c9131637384c48f0706bc4c781ac8ba304a42e8895c8f0316943e047738ee6257236cc5ef116e165234fc963179618e45ea8bea8cdf25745718a088bb7176c4af466b8f9227c43e0462388f624e2304c401021210222d2c7750ef209322b8c7790ae213ca17bc5a50c1109e617b824504f21fb2308c125024e0e1423d441997e2188c5e58bd4857b1dac4aa42b587be213a159c66b0cde094a157c41912e906665f0867717c5028e4b382b513820aca050c08f0d75016e05680af047900ae4b4805b14c21b64015826712ca252423e848b090a123c24682bd0142028c518861081472064246848f090a122c23e8965129200ac36c8a6100b60af4050861104ce16842cf8a430dc60932050ca1501461e0c050819912bd028e15780a30f0625943b58999075609243c0844912c218ac0a5803d049e28ec0e8895e8a7f27946b342bd891e122c45c895e81b3097c319405d8d321a7c0c389e280b7298436c802b12ca252423e848b090a123c2468967057a017406c80a3014214fc4b482af0296258447c8595118620844af876b13321ddc4b0863301ee093c415845b00b520864b088f912ca208447c841b12be298c52086589043093c001803512be20ac51d81bd110a222c53140fd8d3a22fc34740d98916123c45c895e80bb0af427289651292238c46c848d090a122c23e802b14c2017424787c314b202044b08821014602844b482af102618ac4ad869f067e266c127847b006a20043e083cf069e03f406c48218916123c52e42bd92ca167c13385a1049a1234242847d0056290c51886e3104225a20a6c24b13310176245848f00ba2934515405d8db200ac2728965129211f42458485091a259415e8591029605344b4896111f2295c30881bd00ba29244454a618db200ac2728965129211f42458485091e12345304a6593820cca530c969149a29842d286be94c3298447c896094c32574530805d14ca25944ae8591057a1a3411780a1149a0362532c14b049d03664af845b01b227524e1c45b080101764af80a10836298c5328965057a164407b89c30ed601741984a6594ca1ddc3194a6591de247c319405d81020172531c45b081129864b2895d0b22298452680a1057a1a344b4895f045e204c22d89d50812071c20d80cf00aa093a530ca4d0b4a1afa52fc5a10b3e093252ec8b912bd296e08989a5022922e60c588b894b31f7c3e98332948f25942d08a4694ab1a64315468192d20abc340453f849614fc4cc46d98db225944a4848b090a29544b28a570b42167c405896894af184440989688c23257c05080a308b6102420080cf0212093c207822f01b2184252aca550316257a52ac48b091e28aa36cc02b04ce259423e8485091a1b6451885a10b3e093452186e294a7248c4774a5184c218ca371c6cd0dbe1b8c3194a438b42099c2cf824d0b22257412589990d9225a24e1c7c30cfa1f7c19b4523869e270c1a6424b8496148c4b34999866e2664198495b82ae290c0ab86bf0316257a36cc6d912c223e44b4478392b625a236cc02b09ca25944a4847d09161214247848d12c2061c3c1869b12ba29440a5814d12d21b2c3518a0512ce1124125803d14a628ec3b587c30fbe082435486d900c229541274783830e295c0c3876b14a21f0c0a6878300b9295e528814d00ba25a436586a3010228144ff833094ab03e43194a5387560cda3c1c7830d95291e523896494a31afc0b0895e93f327e44b44a4f81260d3a526c18b12bd0af634d89608103020415e49e38892278a525c8851493000c1274a478d321a22522c8fb11dd035606a895e9487033c204845b12bd27e636589f90d2d290649088ee945f000c1b3824e9457169435f49e3807a069a4c2c161080100ee022824e805700ec01546e58dca1b32229c45301d1066647789210cb100ee22d895e8057066401d89651292136426f848b090a123c01545a38b22168c17080369113208444746a592be07144c881c6883f168c170877283cb16443ee87c283c728ec0de40a992ce0eac104403792ba00dc1d580e4805700ac0c5895e8057107c01586bf0d4a258402d81e303ca03a202dc96514821a3434d8889147500ae4b2896100561a64344402b92ca02a4050835900b61a7c346822f12be20ac0aa81ab0056139a20fc41f014202a4515441f883e062c4af441f92ca1684133859f049a16444ae85a306b21afc417814b029a1a9423d896112d2000c4f1877311f21a7c1d587df145e06f44bf841f12cd109e45d88aa80b702a4050805b035a030c274441f916a26120ccc48b091e109c20f8198805700ac2744a41845e071a51fc22f081d28e62d0859f132725a4126880b1325066651c819902c2257a0ccc6bf0332257c02281c494731a9435f84e902aa257a444c03512b900ee214803a89eb1a6c2d182e1057103560228057844e0c9a01dc48b091e28e44b2805709b2137c01d818712c21a6c4ae80351476078c0f280e880772594444818700ba25a42f0805b147e00ec06a84f4947f06ac0e8895e9473061c35286bf09d205544af46a5829613a218ac813123e23ba170c5910246257202ec961029a)) (q (ReplayFast.packedGroup 6 0xe8a2f4ca6d14062e9453785e887ab280c5d283d48e1f280c5d2870e8df7280c5d286fa8bf3280c5d285f88c0f29b45d28a0314de181a378ca030de117f65018ba50bf927b65018ba513d916be5018ba50b5d061650181848ab72e942ad45d3974a280c2e9400b974a002c5d88bc88e6f29b45d28a0314de1cda288c8610a2114c6430853095d729b46634ae9974a2eba573cba5175916fe5368cc889ab16fc26a850495cb25ac25189bb093523ce32e88f28faf1f5c4a285910f8500ce01980ba95c31f5c4a2859113512b7e4b3839f04110ff65d28a6d14060f54388886b07f924ce430872f12652b76548826911091a0651986cb142e1a0256dc8b71141209e4b5876b104d2b662648a7a95af17ac46b4ad5927a116c1864ad38ffa1f12568cba514061bc44a8855a8e0f1c1c1c04acf8ffa2a22566c96b11f215124e3c9c70d512b2e177876b06692b2645a881911412b1e5448966958b04dc06b824e90d31ac44344ac387920ed20abc15702961afa4f3c96b0ed62972435c8d9192521866eb84cb1bb110665ed841883db07b411844c190d621842684497845e1a320ecc96b1282209434341d783ae076407442318982279c24b42118462084210dc6630436258a560c8210d1107b631581ed0c5d27664b18bcd17b2276255fc039059e028a55ec96910e61a5a384c7090c01268e1a889a306a52aee27482eb06712ae65f0821717c52a364ae807f07561dca1f7ca0315ee1b3c1f746cd849a1694366466f898619621e9ca0307a619ba501cacb01662b324c2cbc117aa2a323d7c6ab193d173e4b488b50d2d0f4e1e981850b9e2bda16ec83d04be2612097c12f05ba0f6a1b3c3670f5e280a54fc95d02462a7a512c4c91449289e12f84c9144d2ade1ae80890da92ad665382ff19512ace04989ce95630e045f58bfe955f329c4448ca886fb02cc3ef837d0f852ab6174823c81a303441274aab85d62aa24e7c349139e0d2a554c4e913360d3c044824e870329bc1c043f394de0fca300ca6f0c010ea653783a88eb729bc3ad432994de0ca21eaca6f07a91c3e537870e87fb29bc1fe432587860b9c04986d5064a13a2553c24f09d2092419a4a039406093a461c8c308a2259a33bcaa70cee19741064aa784a619dc32f820c8a0f1f7c49f850707562572552c8cd115125661a7834d079e09843a146b5818603040d640bb8176012435a4337866e0ccc12489589547129c2548a369543097c30b80c5080109ce2548272953f257401a880094a71ddc5294a9d82ca103254dc35300fa0d2254cc4bd09961a1a1c9c39905ce0e4a275c96b0ed613aa54bc5850d361a4a54ac81d142925365f784190c722532549c81d0c1d2a4620d841d049d2a3e33b89608ebf329c3af8ca8951b2fb45da86f69517356c6b14a4b883a292a225c44b1186259a544c7d30b112a1e47b8314950b02043164a838fbe1f4c1044a819286168419f4a4b8836292a53fc0c5081529f64a183149483250c5204a7b82ca270a53cc93d119a0622496c167125925c638d8d6312e129de49f84fa94eb118c0c44a7381260f0c1a441df92d6206449f81de94e319843294a6f981a0884605427584ea2df45c24a6d997e0bbc65e492d901624b21d0c81912d10e5e1c983a1072e25d2083c0f7020e0cd246ac13702620cd2234c95d047a2354234425184a208fa535c26104b61cea0c4c4bf09dd012e0c4804a94d325741d5803d0c39003602d800c94cf25a43658a050d45166e4af8183064d165e2cb859b049928de0e981cf12e928064bb8661120218ba4ffc3c3064927ae5b486f317322e6c4a88b7b0ddd279605984f70f8126f667f8d010c52338438947718ee205ba47fcd8b0be1077e3b588fe83b307640ef84e891ff23dc2a247578d62103a276c8ff09d91d463ab875117c22f8c5ec8bcd137a2f2a46bc96911f216523e3c96111f206f222ec0b30d11114e22e84528f6b130c46b47ab8f561f1a219c4330f8d0f5e21987b487030e041eb436d86da2e7213ac275173d1f1e4f287c68dd727946b445418a8233ec68a43f3885a246c021844d0dd50fc61f8891b07e632424a4c3f119191aae1f88c8a8a8315044f5442f9a3210ba110c9610d5608844ae416f82de25224fec82f13fa27fc36646238042188a072c95d0246016c07249f18eca27c24eaca0112c90ae634d82b89307052c51b404b815e012a473c18b13a920264c189608d5f1abc4b2477b8ef6202240fc96b11ee204c47346278512207a309c4bf0c250c4e3138966801b003418949878092261a13cc3e504f122e614183df143d22263aa82ff0ebe280a2b2c77d11110abe6c18d8508260aba2a3c3e1117113ce2a3856509e503e607c81350805203e2f385e28ac7158c2a3880e83bb1da40ee46f38e621bca3fbc7f712b92986133823c94bb23ec3364a57924619b2526c3df07c208f2524c23f0479290e36989669457345c2174a158bd6178a504c9070d1d27c647d8a528db31b644b449cd8a9e15c213bc3c5072502ce059827712b9264608c8991023527063d587b4930f02bc0c0898685c70b7c17189749363204446688788b33356c4b487eb1b221cbc28885990a621cac2f88d8b1b1a164c6b787e8931f27ac68985408d431a84344487d90fa3612103c20712c504b6586812d1615256e4b48d5b1ac635f43f287270a22) (ReplayFast.packedGroup 6 0x188455e4ba7850a29b234fc64f098d0c265df869e85170a2c18443d9864218ca1cac3d907292e964a288a29747133c5204b9f85fa2e7a59cc70716720e025d0c69b05592e7e1e18a4e8aab16742aa4b9d917a21bc34b4277816209da139c949193d01d60f48074843f087c1394b9b88e20282018c5a900611e263d08788973316845cbc59f0b692e5647b8b72949f130c5274b938bd61652587c9630986079c5874b8d8dea17ea44bc97f112e088425dc0810c39046e0f384ba815b02b408d4adf818e093a448c5a10b3e297c44886c90dc918d64b3828515bd0fee479863487830f041fd4b8b8d3e2c1224dc9db09351d8e40d8762971304a42d54b87830a1bba5c1cc9f170332d45744b7f85fa2dfa5bbc7091af61c343f287110e261f9c2f9cd651aee364438e826f07822ddc1fd45e5903a17942f985e296ff12f424c4b7b96362bac3af870d03321c225bccd651aee364438e826f07b20e545bbc7b10e3636345bacd5b0fd124a663e892896072c0c3194b73902629025b8c7f51511046e047811a9493261c5244b6f81262642494c6050c422c6a243c1e9090d231649488c4890f258c11384869497360c5258d848fdb248c4c5479984f211b411e47718dd62452184c3090fd90cde1d5833685bb004c00782dc801b004c00a800c8eb705b40b8877087e31d6c1f8432986520fc23b3c75b0ecd1446194876687b314441ec43c18a220f022dfc5bf0f312d2e2df8cda95d316fc66c436d86da2ba213ac27515d10ea660283a895cf2e6c57341ed83da257253ec77714f9165e2cb89649677165c4b249598a462562591cb2312c9186630c8964900f2cec4b24427919a109a3b1c763100d163e2c7895c957f2afc4b3466f8cde258a0b7c16d02dd107e2c8841f12b9188e00f862295e32d2c4b2456d8eda15b240bc81715e100b6057802c8d031a044b442318462257224bc0b3092d260e1f0898291cf239c4af45f7902e17dc2a5414f9466053a562c09f15892db629f891496d700d45abc12303a20114033460196ae18025b3c7d3135114d6510853512e92d964a28b28822f11ec08b4b6384421a22019c28700652d860f381e9136d2d7e0c0817f047927b64f68600806706040194b5d928a227a5adcbf71609082e101807304152d0e5f587068bf72d0c4c243818bf60e025acc7f5121d24463e889108ab7156c37a4b57976a27b25aac93f0fa61f22298c53f1ac635ec6bb8d8f1b161c742984b53902225a25a8ca9f09d12d3e0d6898903550afe15f8ae693d727ac5734aeb99662baa5a6c8c7098d2d2e2c286b116452d262d58682968f08bc3414b4588f626425a1cb3917d52d064af8b7d12a20ff24bdc9b712f52cfe12b86329607095c127467184be2c0a298c26f0e36144433883d90a620e523f8c3cb06091d5e3e687f10f91165e2cb8756967b048c0e8806696771a6c20a4a019402258259cc639179927de03d80a091372f845f18217842e27da2e1c89b0b852cde1138112966b21240f482a09667024c1138a5a9663018c35c4b2f928a229a30cc6b10c312bce0e78af2868701441a14135826a093a430cca719521d7c4304b2d92be2df44a885f8962f2da44af8b7d12a22c5a516caeb11b228b2595cc9b16352ca63e987c296230f0c5884b2798060ea2592cd8315223612591c69b0d192c8637589149517259c01e8a8a93c312f411e847113c12c7e5cc8ae6914f228c50b889e8743230c1d088a6963b10744e24305860a2c422b6c54f0ad92c6e6588aea96331f4c52f87c2962f1bbc2ad4b15879e0e0c2c44b13807e00f43484b11811e0d22587c15f0cb12c262ad8bc0960f156c37b436799ea33dc1b583668f6319c429843678f620d9a582cbff0701286e1a98a9b143519ce0498672895f12bc0a28352921b20444864b03953611522fec5fd0c01244648885208a3b14743284b0188b6257a57fcd8315ba361257eca5f06792bee3ef8aec856b0c0c15a4af999ae33a41af8cfe95eb25142ce87fd120d2bce10e81a884e31a5434e8a3b12ee09c451b4af18bee2852472c0891321189e02480af0c4d16f62cb824d0a5e0b62213c8251282109a29ac225022d14a6294896889ab16f426a45299212239212cc5350a5100c612c823c805b00c40164aef8126296a576c7f50b112b8655e8712920f1f4c3e54901920e24044bb4abd8e1a1c42545c967073e0ac22efc9611212177a543cbe104362f8a537c96512821a223accca70eb232a2536c2fd073e20ca23ac2fd08e928be4b289450d11201e364880691ff1f4429f88fe940717c449949f78436093a312c26f0ce218924f4c8b5115526b63b28a8692b71d84570494f8afe1f2a48dc269105523fe6bd8d631b1e35dc47f89328e1f33d467b836b145e162a368c9690da22af22d8c70f0e21163e2c785190b61242e39f89e90e8521863aa82528e570d7c3f346258a2214c44a7425988e209622ccc72b0a61113643086eb1516242a216c8610b310fce5368a03174a0fca021ca6d14062e94537842d1236010c22686251a1d2456430895a8ddb218448545ff94da218448a45d7974a280c4d6452190c227da1d6cba5140629b453785fe858729b45d28a0314de0b0c2268521075a246c02186ed0bad1c46536871086e32e945018a6f06e117ee5018ba50bf51e6653687988a8729b42a143a39406)))) (q (q (ReplayFast.packedGroup 6 0x6b441089dd09ca137c26c848508fa123409d8961040e0a0c0798425086210ec4b3831b0802059c20580c5027e29ec4af413f92be25940a284e906ae075c09f877711be259419183cf0692025411f85d8864714dc4ae803514760c54341413f83ca257401a80450c22019c09f8975044a177218dc999159e257218ac22f0bb908fe117861e835b208427284df09b2121423e848d027625841038965047e03cc21284310876257c0d683cf0fea0d241a980950126075c4b186a51242059c30f822f0bb906b64af828312ce000429b895d13320d641ae81d70636238c46d81ad12be075c4ae8a5f0d4a059c4078b4f1466178a0d6c7c50fbe1f6c3e7832f010225a41888989006a093c0d6862b0d321a5435a8a67062a071a18dc53712ba26644af81d70af61f042d08a5f0d4a133c0b3880f169e28cc2f1423f93ba1234103823e862b149c11784d6835b28cc2f781ac862328ec31585e114790b86117883e847f097411f421d91f20c52103c961091a11f4242848f09ca136426f89dd1042081c4b0896911f209144b380ef04962594000848d090a13944ee882101020c6c1918acf12ba01fc3198a7d0fea2a0419f857b049a1b2c154882d09ea2a42103c24512ce25a447c824301de2594170831106ba081c3bf859f0af60cfc1e783490126258c5b9821d12bd081e1888245048603bc12589651632270c4b488f912ce25944098b9d040e22642e7420792be060c19f89630126273c1e7853712ba308c1038227049e176401a845301b618724e1c21d12bd0c563bb8314843b060c41589c3080a116c0ad824f008a14e44ae8611006a1874033821d027e03a229cc9650d3614e244cc87111f22594628868d11321f1407e857e8d1b259434a86ad0d19314635984d6963325a447c80010b42297c40585eb048d2b3e3ee84fb0c65213e4af818308be3072170c63314b213ea09dc2e1048a04ea365c9690b42297c2cf880b0bd61b2a416c40512bd0b86246813b01de0b84242831d0c650b864b284e5182a259a09dc4e50ed600042468485091e259426c84df13ba20844b0867d11f6257442787d3182a2b3c58c87c3162a02cc4168c51056a097401a82e10862102c31984af12be07440228067027604fc29a484f891a005c00a89dd12ce1224427482d905a29044af8c5392c6024c1138c2314513146246848513ba0ad412e84310802102c0628a1a842306f41088252982f305c4b54c4f84421a6c5344c4d8436188a532c95d0756021204ec09900de0d3a038c09d00e20d3a198ca650661312e04f8a6518853126398895f16fa2e145fc4bdb977e27645ed894c988f007c00c808909d20d3a622c7f50dce1cea621c09f012e0cc2620c2210d110ba6174825d0c6530fe1ae8089024202aa61ec4c906a930ee4ae8967007a021433446159466088401f8615034d2b6650d84048bf70f4c3988b85163e2f042e985fb12c10f7e12e83df15b130e612e8a24986f363c397c71d0e5d30d64a08688986725ac4a1876b0a8930c61ce8276985f257c0e38609105530b645b88a0926317ac498478d8f1a0ea259cc5f91671239609088e493db2f344f64b37811a2cda05dc23d101a02ea615caf70d9e1bc2614c9431631199e3338664926731f45d4472f8e5e24cc2cc88210781309e370888e83c30f744e141db971e2e444af81e103b5170604a85c10225309606b80c50409308e4b181590cb130862748998983f0d3c1e7873a983b074402385669837258447c862c9833359421649038faa240a5bacd6f1aca35dc6c8872f078216642f88b751b19305e25f849c86f7258c0b2837a982b1d845b84c01845e3002434c59d10d12e563b58b9486170e7c185827697fb239c02d496d97fa25b2609c22d0769304612a82c9058d303e0c18c0d9056072a2efc54f0bbd23a64748966981725ac4a184ea953b132412f8a9c9813248c2bb822712c5295e52b896a94c7059453141db83b6093a098c13101ee100a52eca5d12d5301e52f80bc980b056c23d4b47968e044a601c22709e127362cf89cc97bf06345ef40d3818a034c3524c0182ce0c9a5ffc69913a92ff620884170a692fee4b1822717cd2fe64a88b1e954312f45504aef809e089c5774bf5895a056c20b840c97e71ab434143db824e0f6a4d8c945136121f643e8d8297e3056c0e04beb928a1f2a5b6ccd71ab62be4674898f1a0a28ac1eb8b6c97d312f44d0486d8a4e21b2561c4b915852f9e4b184bf02ca080a4efc963097e277a5f2c6990d1125be2248300837f1bcc4b78ae6822f06fc08b42dd897a0b72577c3cb15dd14c66708af91006263c217853097bf062c11e4bdd8d3227ca5ebc8b5102222aa5c6cbb5177e2e344b04ad38b3a2b4a5e9c66d143a15125e8c0b1044e024c1e18a2893e71a244f98682930b1a6c2c886888f1b2c5c4c242b399261e5c3c68ca719521d7c64f87550d560acc5e7cbeb07512d4e4618b5311492f260c283d315ee2bc45714b838d562e0a5e3c8b51149201e2c288068d6f00f41cf86b6949309fc5244bbd8d5a195a5ddc7df0f9107664b5892103b1279e4b5894313cd0fbe4ae8ae307dd2ee651586291a052ece65a85be97631c2431c89608e5717a43954bab92c21bec5d54baf8c4231fa5d6c01900fe2aea5d5c6390e11290e52186908e2f1b4c38b47bd8f7e1ef42074ba99926) (q (ReplayFast.packedGroup 6 0x15644098a6710e6065c40988f904c221643da84d0832f233451988f90e861cec3a680510cee08440e48c1b04421a6c0cb84ba8ab3257c264845b185e022c342834e8a2f089c4af42a9919a2f5a118c7ff0ac907b61428967051e0dfc1bc8387071e2034509895f0a2e257c04886bb0102060c4ae85910fba264459b805300a2089c132894312c21a6c2c785590fea1fec3dd81ed04620aa44b44231849a08c439f893d02b20c922acc95d0fba163c3e584f7055225a228bc09112861674509895d12c21a6c44385170d620dea28bc96112862a5a118c2610dbe28920f6c95d0e9a1d2c3a38749012625840f680810aa61564263826b09d20d3c5278333099616cc33641ed92c2257411881ed0baa145a03bc95d024201dc3b9480796ba25923fbc09313fd1f8e40c8acc8f8f24a44b347a992ca2f923d2cbe512c91896135856e81a3071c02a80d086e717c4161862480df025c037820480fb027c03e820486d733dc1b583728e4f23e434346e39af61f8a36bc96111f203842f586cb8c6e171a2c6c04709cd14662c686d70a3214920cac197032a1ae228ec1210fed041e46a8107080d09464b384c70a3a23b2121c24304a11b0622480a28d6b201c4b24685813e01f41074453904a114a02ac1c700aa0c9a321c59d0ffa02f22aec8cd0aba2d72315cc010c1726d40e045e186ba0cca2e4c8b5007a259a094c1290b91177e40c8ada8b9f25944a18be48b3725ac4a1877714ae2864342459991ee30ca2bcc9610bde1a643e3453180f601d2293c0810bc113ee32185c684ab20f412a8a7489af33bc3d389c10fa21c9c1ca85990e3a12366c78d7b0a7e28ac242c35f1a0511f62ef896088a724fc466889e889729fc200443b92ba038c083847a88631e943d48976884b35bc3758d7b18310d4e13086e70699046609383bb02310cde27881c700aa25e2120c24104a1081e3648a5e838717ec582413b879e1fd41a741058fa214c2062c0810c5502864ae82450492016c127847b006d026610389608107016c11e804901d50036006896080c301842bc402b92be060c22d899b0bb20b02006c82109ca2594050824b00561124225808312ba00344af408392ce25a40f288e303850036015844912ce25a447c842508960034062848d091e25944c3813f04ce151c09d8a33147100ae00680a1091a12144b281050b2225744af818308b600ac0918121058204ac19b402b891e259427281050b3a257c3ae859112ba02cc062848d08fa1214410802b010623941e78353079e16444ae80b3010616843b58a8912ce189c11e826712d203b404c435386ba01fc61f83330cc6282c46d8a3104ce08f40178801044225a42f585c680572594082859112ba123c062802b06a62594082859112ba257c21e898686a706b411e42c192be20ac127815b0d4904f60b28227041d0416160895f03060034062848d08fa1214247896509ca208434d895d06a61a6c4ae822112be116c090813d0ed61f0c3ef87d312ce00f42d580dd00b602740b08101020a166a09ec69b12ba04f455b835d00fe259c1e78a590f890d4e01581ad133604fc11e882b004a28ea160c965186904f634d82c112b904ee09d848d08fa121424784e5104206b409e823d069e00ac1e7807f0f8a02f43ef83328673133c12684f70d810cde07b863286471f7c3b94311812e312a006c0a109ca2594410848f018a2a044af83110496060c0068968863725740e6882b08f60c5e03f8772801b16444ae859f12be1ddc11f877b1812003452f804914c10c463fa87770f810b060c18449007a28ec15ac843066d05660e681588387070c46b85eb09ed05660ac81c68107020c492423f91f2202c477413b8112023c09d409992ba04843b580b30b3e297c3b9880b0d92026437142078d321782006c08f0019051603d8772827b123c0d6835d02750286062848d090a123c4b284e513ba20844af8183028a1dac47d867d12ba04f454187c30b4202cc2ce859f130e08fc272882112ca05143b5867d12ba04f44af8a830f8616744c3859f0166168447d8183018a1234242848f13ba112401e8a77056a2e8c58a88e50056055411e820701410ad6272896512be05143b5813d104219f44ae8a830f8629dc2ce80b3091a12142478b1518a508fe4b38b71162a314c4728ba30056055411e845b011e1a944c885b91809081e040820682ab07340e882b5105504f641084e5028a1dac4b283770eae10c4212867d12ba23ec4af8183018a1234242848f09b2137c4ee81ad027a1f7c18b83ab074a282c1be80ed09f6259c3fd8c5311ca0d3c527802b012a08f4012802702aa07340e88aa882ab1a942738167045e14ec16084f912da2aa4103800312d208fc305413d891e13944108965028a1dac33e895d06ee06b44af848d08fa121409e81cd03a22aec03f802b105612244b38b71133504f6218895d12be060c23e86a5027a00ac0aa8bac827b123c4ae81ad0862109447d84e50ed6257c0c180c5091a11f4242896509b2137c4ee882100b608f42448025004e259c2b387d3057a258c58a82070102107c3b98abb067204f44b68b9512d10ad612b8ad8847f22f445f8926840f0c444b441ad811e00320a2c43d104205144ae8965130905164af80c5091a11f4247899906ba00ac09fc05b130e27dc11e413b805608f2062c207056a) (ReplayFast.packedGroup 6 0x25840c18c41052a25741d5803d13c630ec06380a5029e01a40a981f103d5201e64d8577963615dc65446f5976a25845ea86f5179a1ffe5e48b168e8b2a1c3a247f797ba2592247c96703ce07a42448495091e259c4af84490a051fb66bd87e1186d1eee4b3824901f20ada3dac76b103d0cde4af816508b60f7c0458bdf066d06364af818d00920e8232bc82112ca167420741c992be210c0e44617816202cc3e0445988b20f7430b435585d613a41aa461f92be097402f453d897a14f20dcc6570372187a3aac96b10262b323a2c6390332258c0018ab9049d07264af81c7132a0722366c965128a1862184c961176a0c2235bc24d0dbe1b321acc5b510f1069e40c81a682d325740908a8c828715bc00180b881b7036c0a1816912e90d361ac834c8cef03440ad824e8ceb112413e89a68afb15f4075466b897a0bac4cd466785d615120d3c8f9034d19662da89e88c7f0e7418b45fb9192233c49345df808a03aa14bc297130d17562d988db0945154e4b088f90bd6154c07045cd8892122428145538c7e171a180c9610aa6275a146c28d060117062d98a668b5f020c11e852108f516ae4b387d3148514864af8181044e012433a40a7814e2712246ccd519de1e9c4e087d1091a14822c7c825119a227a2bbcb1b16f61d54653455986be33fa2aac22f081d14c64b588190b99126e4b5849b093d149e3e0866b0f9202cc3ef8316822b130c04982270b720454038824e8a330bcc618431792ba11ec18b824e8a2f257c22d8936883f020420f450383062602277c01f00320bbc274852289a3016c14a895c87270f0c1c9436d86da2e3c13a89ef16d226e45c8434192ba00fc1a044cd8a32259a25dc6b1081d128659c8960861709ec185445d9012225a228c76111210e061c084358b5e17ea05dcbdf0175070e2d781c2884330d44b244018eee1fb21f6c7450a4d0ebe3bb82ef188d08ee11d86668743300c4af438f983a257a0acc15912bd0dee40a8c2686f3118c54e436b97ba2592192c76116cd0be635b895c852b26144b2429384fa25ba148c44916a5087e1d7821e8237046c4b5428b96fe25aa118c6b1152d080622483a082c70f9c0f3816283e725ac2508498834f25ac3438a110a89069617c8530832f01fc61f4137845e1702026c291009903d6410845c81e727cc4b2404b8526012a078c3e5051502e61b58cf4814f008c00f81da80a7259434d89f2805308bc3588202804b014c1c68387004a25ac261849f0b6600a44b38287050221241c7883d01221aec509808112ba25944af8961128a164434d80a680a71324029802512be24fc30c81650cb1029e4b08165110e18bc1bd8663041d014e4b2838f06fe00a44b38281050e0094029838712d2132440c895f01e2201c49f85df1032257c0498b6f127a23340b2813d0136029c127882b058203344b0817f047a261445086bb12ba230c2e480cb0349029e12b8403026e0d52014c4c9004a014c1c6838712ca2514053805312ca00a2053c49907d225a445a88a080b303cc07a8400805325145648968804f22d4450402580a6257c1bf8379070e0e3c02c8029004a009c3398965128a1674053895f0ce625942ce894512be05944b08843032e0c9c49e80b8814f1534117840e80b3014c02c80f301ea257c4b280a6832f07dc4438c3d04421a6c12b80851055044e14c8af4817325144b488a6814f251402f8969114d017e49e88cd099213ba02cc05312be0dfc1bc838d070e0e3c4b08059014e0e1c1c6805900a625944a28379071e017c031823d0226258405280b912ca16744a28c4113e626145ee85ab12ba03240d3896908a22064450411392ce2b244b440a78126089c089899100a2029c02c896100c608f405c80a512ca25144c2895d019603240cb85df12d1065e0d388c3114220644b440a783e625944a2898512ba09940f480a7105e20c41878a5f05b231040cb41f3847a079c053881912d1065e01f86b8814f25944a2898512ba22844b485c9159a18743df8b6280bf25942ce8387071a0164029894512c20de41c78c41130a1ae44ae803d12ce2b244b44059966a25aa029c965052e0a541c6838700b2257c0b2805280b325ac1ee884880a725844a1895f06f20e3c05380f10b3a060c0cb88870572017c02c8053147610842b3419792be029c0c1843500a903c611387f6814f029c4b088cb06fe0e3c07883250992250c2ce828512ce0a3c053895f070e0dfc465896101e21abc0cb84e9030625a447c8231040207cc14b80a712d20a144b380f11286065c102809101160a841278435103207b43044325864a23e44b4432592be024c4c882270306250c1f682270eee0c921f6cbd30a8a19b41f484cd08b60c946178923013626ca118c7fd12860d541a782610eee155433687cf0fb615dc28180510e961d020f6c8cd13d1065e4a1859d108903c64af8183039a257c22d86a4814f25a41c7895f050a259c0f6818b02be099c4a183790462297c05387770fea1f2c3ee8961043a13241f1854708b6260c30480f1185e093c41588870ace014c15c40f192ba01fc0ca8773038e03c42b340a792c20e1c1bf828f050a259c0f683790a2e0f844af8149032e1eec053419792be057c0c5819711f2257c0c5815f12862b341f6866f148215620cbc3e910261562053c8f912be062c0af8a33014e))) (q (q (ReplayFast.packedGroup 6 0x10622aec9411032183a290c3dd0a05133e4b18bcb0c7221fa25cc94510d112c60058bc50ea1124e5e28bd912990e8e57b86cf0745120635886b488f32f2c4b1800b0ea61d4431c8bb71785110e0b0817f07ce27e4617413181f204c435443b1844203ca143c287076108fe2fc823e87a324cc4b343b59926326c4c843b1873a0a0401e846886f71a6453740e392ba0ec4071433992be08bc0b3862a864f1b9452f4247845a0f44424423f976227b211dc4ab096216220f8c969116a235a0f7c22d097213841da401d80920c9a000c59f0b42250c0008961003a25a411f8817146105c6359823a81c31c544de40018002257a017c39d131100063ae8963005e000452f85a10b3e133c4b0859112ba250c46688ab02e203840f7896911f2091c45f4171805e250c46685a10b3e133c4b1859112ba211c313896711c625a2000c59112ba05c4000877d0672211a017c9410b1d007600e859112b90076221892112c6007449081f112bd00760d288df003a297c000802f047a257c313896706f625a2221c92112c600bc00e88df14be0004423895f0673297c313896706f625a2017c01d1242258c2ce88df11ba2874059844303ce07a452f85a10002211c4af867315de089c04183cf078603b446681210f920ce43708aa513fa1c143a188c312ce148401783ea888724843ae895e87d70bfc35440f785fa2f4200ec55d12d200742f58960803b24844b18a1d12be089c00e81e908f2059c2f1401d923e1674490895f0166060c006896904ce237c46e84cb003a0aa44b3844909122c04221401d92c6257c1138093092a0fac24084930b5228e42d78a4101ee0072520c6730c4e2902282c5050afe1d0a520c3cf158d28e61e18c528d73257401e83ab0d710c1e3b58306945b29e44af433f92860cfa508c94106d5182e4af846302ca2844113804f0c1518d612586d30c69289667082f494431bac6b78d7b084a20845ba493f8492112456f45b7897a16da20ac68313ea10522accccd0e2a15620f1c961147a078a45ec695127d1e8645e873a8b03155c32f87a10b0126465168b1a80e3022403889909433257c51b81830d4911f623e85b48e1b127c00683dd0949119e58d8aeb10d61c3213bc39f04ed08a611484669423257c027846300ad096e12d8a74922b23e424d423b92c608ec5de85048ddb356c6b1891510421bb2507c28509ca110a505c1830046007c00d845b05811a864b285910d4128161ee8be8934325942e7880f1461174652689a0825b2c34585812d0ba22aba4ffc3c3016223924fdc17b151d27e649e845b114d1d964b5876514b927de30583268fdb14fc3f6411f808a047a115c22b076927ce40c896893d72064450411192ce00f4224839f050a04424efc02514d9127e24f89dd09392616423839a918b249c4c288c493af0f3c3fe8a5a881b116c526825d0819271e5da85f888cf119c5614795802e00444b583e508e51e1656b89688c4b189405c410992be184c0c481090d2d10c62188cf48e971e143ca886b193d1d2625e8aaa8ddf2ed45ed466587a61bba2afc4db09c225d211dc74b0e9208ec2af86649387251414a49b9809e0f1452d49b385fa29ca1d2c59116450dbe03f836f074a0cd24d3c5910fea288a4ccc47b0c22095c202440992be15340aa81210112047a02bc95f02ca015a00ec023003a3082189c40906250c265ad8847061116164b28999030a2bdc1e98ae312c21a6c2c289450d1126664f58b171331268e14c8a88869b2fdc59340f781ee0d32353c6a712d126665c68bf7160926566e284951b8526260128832930b1acc49340e181c225a24b7c05512f2071a4b6c611132111be61d817f030211ba0dfc1bf190d031615c80c50ee511d64b584e5108e11d219fca5f067d0b7623182dc901309e411e409f8c0a027a2eac96b0baa202243fcbd917dd21ee43d887f12ed221e2da8c2c869f22d4443415399261884595409f82a62dea039c073013e0d3a1dcc3b906ae268a49fc6ad0d2524de2d48292925309141044925928a288a47bcba112c113be04584ee91db0eec09748e3916a22aa29ec53d12d5236e4b584bd03e5080e4b1808b0406258426584c30e4d232e519883a867315ec19c48878b92230c4438966917f22d44b388b510220eac158828304191a5e4b1816500aa277c5f380730ced00e601c81d103511a0634089f90d2e230c41d48919122257a45ec1b50e850c0634d83009133257c027889792be0584448c463064d221e4e382b08d7b020435e487392822b2242cc96b097e07ca424c46707690ac646185c9056120be028893d064d1a9e34b89fb0d4d1c1e3e28a0f0f85186e2f7861a834f069c4b54431886233da106c8cd16b90346068820c8b1b13a4198438192be07442c641bf8bae2ed437b83d3037e2e344b0870707022a1c0cc800503b520b64a28642903f0f7433a447d92c21a6423e48159456263c36ac4330ee118463088411082e288216dc74f05b6259a2f0ca99155115d64b3844904fa2afa248c9650ae9123e03f85e08813281432842b5856a06a20f8c96302be19ba07dc8e70bba03ec08086d483d72574110803d0d7105760ae840882a721ac58d414f92be25844b2859d1286259c0c1836b0892053c1448c41052a257401e89e3014a12240348490829f25944a1896106d6167424789670892) (ReplayFast.packedGroup 6 0xf3c3fa80930b71011e0e8804700cd0d465af895e86030c044b0434b8696274c1a840e3810216b4071461d834a2c3c11e45498d3a1a542a445ff80c620322f3c3c31689135e4af8963031a287224cc665160e1c246498abd025a0ff2007c00f108e0522241c7dd1351101e3b7876b09310386070855885db100c4ed8406818705841768aac8183030c06081aa83b733841af8ab7133615040ed85e888ef16cc48a444188c6013c1e28c1088131b1c3bd43a78caa0ce4329437d9b0622046c243478892283a183cce115f10c0e55a893885132ecc0b785be84e3097c26483cb1565095e6b784d683672e0446f816f90d6326a035c9c10bfe24446708bb90a7d017e02f806b12c9017e4b1805f12c901ae035896081cf09840b7406b80d62254142843d036219f44ae81b30d32039a0d9c895050a10f40358893181606c43ab8439097a11dc4af88c9119e11044e5893d007a0a5407382210d3a20ec51989270c5a020430e83b301da304c1d3827083631dac177853c81cf10f44498285181610e403584bd08ee2254446895f1192233c3448683016616840738a330a8e122404786dc81cf1ab42e386610c6e12ac2f1868f053215fc3e4406b912a0a14321889312be23342208439127a25846058295097a257403587690ec20bbc0d8895d119a257c220843913960a0c21e893d04421a644f18039007a12c40528af31476173402d80630dc2252407383b3074e0f3423d812104ae23f20d8c6890d0602cc52f822f0bbe04640b482c080d70a1444a889305060a2446788c912be258414a895d119a302c25e84410872272c49e875700d6088434c86950d3a278c4808927007a12c451980a5147618b4238805b090624bc30487d901da06cc0d88aed081101ae44a888d12c201ac4498895050a233c464888d12c21d5c34186ad0d12168460588cd097a10e449e892712ee2804318896912621b240b786a704c22204205414192c2179c365880e823318240b38a1512d101ae3ea8a0880bf0a0c144889300be211c605896080bf23342648893112a0a144af843914c624f4321844102ca1a940a0822712de10f4115809300be0c1c09e86850cfa026c04b895d12c2302c08c88931816024c264889512be185c09d80b305fa2ca44b3806b06062f7c1ee84c902ca0df433e895d0126089c02d8627134a28740f386bf041e28cc3318631044225a401e8909150a037208cc8e5071604641a380db0e19296649e895f044e059402289f694af1954600865294ab17bc4b445df8246177a527c7250d89290e117840e87a70f4c5738b7d0cc927de4fb895e86db2ed41b689608b0325843278b890b010db6558836d0c722f3458348cb8442232a520c9610ec609342f586309473254458f436592a22c1a1b0c82b167e20ac1b08365146d139e11784e686c71a941b18369105519de4238676943b258c4238bfa9423257c0eb86a4941712f412f87f093fb12f41e5825f139d27ee25189610b6617bc52a447584ba11d24f6c73113b1270e6ad8ccd17022af43cf8559138233bc242898f14562c824dec48f10551bb651585590dd908ae1e6822a8cef089c06a867687ff2af45b6430582c20ffc182823c86c7257c3528a1906c20d8c4154677897a257c0b28093149e083c2dc86850ced26262728821017926161e787f50e91253636987d30d8925264af806500d216e403882c089cf139c4af401d803a075c273c1c709ce056c02284e8803b257c1748633047a0ffc00e49338fea1de43e046ed8a7e263c376492588b6303a48fc9650002103a482cbd5179d1b860348b30892325142484185830a2b9c5be8b86830f1bdc3988751099e1b82062c0c512c103ee0c380fa8b5f16bc4af48df996e2ba246eccb7169516fe65b85be91af32d45a543d587aa2baa388c3d50e211d2e4a4874a917f252465046ab8d561d2a434c6ab19410ea65f683a886db2fb4582400b86da002a13ac27517851cc613a8bc48def09d400545d78bae1bda379c5d717810f4e1e986f2881b0f4c3984185830a1bca00ac0150819042608489628d2f1a5c4af4849928a2f5a19bc091066d19de33b895e8fff26144b5415d92c630940ae44a197fe259221ac435094107be1e681ee84ef09ec13b43138626259a3bbc9c312c90e961d28964805f0b9c01742b1916a0ac22ccc59912d513be3bb84ee83d71a6c0f547278e4e25aa28ec51d12b91f8e2c8892481fb241407e41ed902207b23dac7b512d51d0e3a1896a86f70dec4b2458f942225922c0c56b0b0112c6505895e893f127c4b5449382ea27ea248c49115c60ca4382869901e50ca65fb83d30e6209d462484b106522c9c249858e8ba72bdc36785d28923164424887048d6b13945d3449396fa257c57b86cf15a111e65fb8b7d06da258c5e5847917920ca4624849284630afc5be836d0d6a163c1188b168c47188c4b289410e091e365be836d057e2f1425889631796133c118878d07e11d0e4a087e28e0b2df41b682bf09622fdc1948b270d6a1ffc2c746238c462592372c3c31665188e5088b7d06da2bdc0c28c490962188c5be836d15ee06146248bc5176a2f6a311c3f117ee2c9a03ec07d0c451b8659383288927124c59346b5978a2762339c67316fa0db2339c00b176a2f0c3a88bf70a2118ae0c28730846306141e98af704622b8a2c7cbc51782)) (q (ReplayFast.packedGroup 6 0xf9441e8d970c1e2d7c0198b69005a342c6498546894b33344ae8967092231fc571840d07462bdc51c8731176a2f6c5fb8b270d56150c670835f0f3a2efc5c58c870eba18e43678951038a1c243028467120233b440183d7144a10bc29f8d6f1af61f945e583ab007a0bac23b845d035a12f433581f3094a01c4685898f1ac635dc6c8860d19261a146b78183089217344c189c5157a1c4c3f387e91b1a17c413783c10f621fbc57f89af03a215e40f146859b2e15745b485468cb7229c0e5c45b0306072a306c2eb097a036412f82dd06322922038c4bd12ba02c41e18a6d00e20a044db8b5f02c222c40ab8a33049e11ec062457b897e22940b28967007a0eac0f989f104162d742b5c45b0f76303a2a3c35f19c2333463f8ae312ba201c512898f16f21f9c38986cf168114ee4228a0d113d143622d834689e7014427981650b3a25144fc89f7108913ce4b186cc868f0f741a343ad8e722cba1b9c665161108d646688488423251440888cd11c507c64b1856b0cbe295a0e2cbcb160e2df437840438eba071402181f1116a251425e82110da622943b688a90e662a22108c18f12aa22841f4840683e3010c0e287d3116a06c454487210e661c5c0be894516ca167c32c4043897a010c45a8945114a2282021c18305d614f422d80511292010c02b8bca8087208c175853d16fa071429d88851286188466686391a1625746b781f1146617bc2f5854716d2010c342837683e3060c45a82eb0a7a250c25e870d094e12a423b81f1046a092c108818f0a56196c47987330c5a20142868081081e1f7c18a8aca842307c4363824b0306014422d8a0712860f7417584bd0422000c33582c10bc226141b783cd0af624b450c421183e21b1c351823504221a5434e84f30bca2a5408c82531236276a021cd5b19c20d7c6498ae3081a2ed413a8951170a2c7c5ed86f70ea22efc5ea8bcf07e21e5c2a1879d138219945838b4304e62e046768d03145614fc6bd87e507ba257457b86cf035a17f45fb85cd191216c41da8c7d060e010c1d6898f1aca1fac6c68d9106e513ce4a18a5f132613dc30687c109e61fec43d8252910b12f4452453b85d614f44a184bd0e72196a27cc53b09f2197c550845909d2000c442465b914a238a003c6950d5a196c0034693831e1a4a204c9451266245219fc409067e27c2411c8e10802251445a88a107d2236a19fc823067d294e3f38713142b2ed42d849338b3e24ca30dc6990c3527d64a288e30e5a014420a86890672063c2cf8a950b4a223c12649f191f2250c52948e187ba100446d48d19022238244ecb0916fa1bc20e2c1c512c612fc4528165113a0f745e382271419227625f88a502ca22d402881f31282119411389f6910b221444e48a587d220640f94341928220644f84325928a0a2e52f8324838b25140e28401116a0a2c1f482fd0a7a22820e2c95d016207141a0421194ce08d4108434783060d1a0e2c95d073a206445a894108ca0bf40288833035a19ac18d8ac9030620340b081c4868322d414583e905fa14f4452893d12ba23443ca8051068225741ce82fd097a0f0c0d6866b188e25145af831b05820b842a646918a5e044a170c2e1153d0d0614583e905fa14f445a89f5114109664748691068609641a0497b92f620f2507cc0f07ba1822506c051127a27da504c20b181928064a2840e813f1c2404f49078532241a4edc05102ce07124e9c55b06d9069e4a081a68dbb2f3436e49cb92a22c224e4c8df0e1123be391873911dd26a627b88f916e526964a1821c87530ea431c8bce87532c241d44949928207b249ccaa315c924be0598688922b22d42da88a08f931c8c39c87c890a70a0442948ef995223ba1d4cbcd17aa237c1d4440191f2100225bc4b7078e304a480cc870365029e63f89671936201c58d80a7160d1b7658486dc8b8b171457b48fd82ca118c4fb48ef99262caa376cae10fcd12666ad8b87192633345da855b06da321c0d9879f13821264583880719aa33bc24286ec836722fc0d948df976a2c1a246cccd0919232e4a28294912b12f4015476d92d224243b682990b6a2e4a446cbf7164d21ae47384888faf023c2e647c99952324c5c146bb92d612f41ee84a28b1b25ac409872680f300344da81cd03a208bc473845b09e20f744b185cd080219ac160874900f20eec1e6858c8d0b14bc27b466d92d61c9c336877f101504560e681d1022a0f34319c3bb15451636551858c8b5f233444f41bf95ee31fc4b38b81036604b40df411d810e048408e440b897a20f420543238fbe0e743e442ad92c202cc05e80b112ba0a52076c0870d0a083c0ef809b012e03b4175813a81db25940ef8087004203b43b082ef0ed228345cf86330f8a02cc2c88a5f0d762574133825d0b5d03b61568b9f12b6257430b89d101da1dca156c7d7017a162405983228547258448482ad0546232c31647d993922bea128c9670fba22d412846c18d82259a3bdc3e90846230c450476f8bae1c2463f8967157a029c1fe46f58ed623ba36ecbd506d91b566b788d719da0d7c3cf8d03138228ac3f644ad896e12b44ba46cb944a2052364c2f510291afe38a80e11a0a10bc1eb87ec8d1f341467f8541085e1b5233ecbf712be254415f8b090dea0db208fc4e908f6047a2dcc23d107a1afc0ddc1bb09f916b64668c4480cf) (ReplayFast.packedGroup 6 0x189c25e803d13c6031c05285cd08e2019403186e112960e2c1d983cd13310a6e523847c80d72424653806b0536117214cc94509361a54356841483632574484894503c207ec5e581b10ec21fd4499833d0ec62bb43ec87570c2e063c57e8b2f0faa07fa0d8c0ed1b8a18e46858d97128a2df40d841ff8bd6232446281eb948218b404081ea83f725140ff81fb141a229a0f0c94515b62a4c597881b0e66301a0d8c95d09222b8c2068af7074628e439886ef069a1aac2c28c87117e0a245b48ce10d9e25445da85fd0c0a119c46e8ced0f4e200c40a830717ee0ff2076c909128a1dac40c898b123a1d5c45680e71166126c49386950d5a1a4c2e3862f0c9e25fc49886c304a5039e40c8945114101c6110864e80d7271400f8ca7155e0a742ab865f0545010e2fa897c800b1c8c4534001800a14b44ae804300d6001400080e700e220444b381dd01d9039e0358811119a2d72038c967089200f440b819b033a001c40889450a5623340ee8299049a297c2a7833b0d6a1d5c3e180bd05461f5439487fb0c7a1904436406b8eba25740218967000a066c0ce8007000201ac29584490a420f742868627036212f402f80710a1a167c1ec40718b6a14f4239826702c2093407381e080d70004035876300e101ae0218c7f12ba2fdc57b8005033a2e440c883f716d22b8c0cd8b0d12ce2df40e18c87000213cc03c8c93193610341d18a390e6225140d68419164e22fc0b9817510c22c6c46e84910d560a24203852b07ca0f9c02d8d97007a35bc028824d165e2a544fc816706720d7c50686830f3e089c1108bcb17562af403883411b8a01ac1cf803308d101ae3b08d5b1636237466b8cef1a162bb403587df0a7514f64a28757093622aa29dc51d1495101e4ae804312ce00140ce819107ee00f40018001097a14ac20384f3019e1d8c03840cf8b6a25144ae8051049a2cbc54a89f904ce228439981670232251c19c805b118613f434182211076033c12789ff17760212279c001139a01c224dc63b148903b64b1894500a219bc59989df01d90fe64a28b2f13f2283a1ecc94500a202f420783cf0e6608bc59788e714b60f743eb41ad96122df437840798e722cba002c4f3000206b40218967128a000402883d9135a001403c896287b3010c4b389450fea257400087610c2e05a401e83ab00a200144b18227097e05942b58a0d165d06b603882eb0eba12f45ca88db09360fe41ec40ed82ce0f3c05e8a5f0bd6178a038c95d035a0d7c175804312ce124463f8bf715c610341d18af714721cc45da8bdb164e1aac5df803d12a21b3c1d58945000224240288d6f0cd61d7425e863908ba22946ad813f192601c468580ed097a0bac29e83dd0e1a1734190832d04ce2944627875b14be1082076cd970c1e2df45b4853b044e05940768a0d1056196a29dcce117ee2f2c0e28b8b0e12321c3028467117e16fc46e879d19da200c1eb8a2b0a7e35ec3f283fd15f204144c78d831b0a17cc20e89c50e5501c6019883d00e104fe0d682eb05ba09e409f4005928a1fd44ae87610c2e00f41d58909068211742c0825313f2001417581ad11b61e5424d8b5f07ce25ec1968a0701ca149a279c001105a16744a284f309862294021896702ca143429d44f392c616744a284ba88ef0914158413f84fe04fa1fbc8b70c3504561678b3c800325740218967022a20440d68001041901e6113816510b20fdc4fb4001919a0a441758477128a014422d81830a4214f4244800102c21a9403c840e83c70bcc13b4115999a25740218967092231fc0f18bf715c610341d18af714721cc45da8bdb164e1aac2a18bbf022a06745c8819b161a05d40b98861036a000c0bb8d6f00a225146ad84f312ba010c028858702ca089c506857b07ba2cba2c3c1e31ab62514666895d0086259c2488c7f17ee2b8c20683a315ee28e43988bb517b62c9c3558543177e00f408a819d1722066c586817502e621846b783ab12c62e2c0e286390802321c48087091b8a18142338cd519de12143d38587128a259c39c84a5114d161e6498abd0ab2161c1ee88da8b0f365c35f88151496342c0cb80b111a513ce670866b097a0bac1af8745114a1e742958b7d1856156c1b68c87120233b468183d709e625740d682eb0756116c22483470a4212c4244853d130a0c5c13389e489e7365c3078b6909e605941138093141a196c421895889e72df41af8ce117ee259c5da8ccd18fe2b8c4ae8bcb038a027c512842f0a7e35ec3f28b410e2615045bc87e707e6342c13b8c92894b0f7414941e38a5a04566ad84f312ba010c4b383ab00a2251408a894515c610344ae84f307462bdc51c87310086259c5da8bdb17ee2c9c5df8c7f00a2078c0b28227141a15ec1ee858683c733344ae84910d56150c5fb8bb512a21b3c57189631716071431c8401190e2404384860508ce078c4ae803311b606b441e41e39a160bac4b184011b8a25146ad803d1ade11dc46d83e907ba0f941f38d97091a2bfc4d781ad027e074459e8b5f15b60a740f141158cd612f417588a5094a05941138a0d0cb604544de44a592ce1d7431c8ccd12ba124463f8ae3081a0e8c57b8a390e622ed45ed8bf7164e1aac2a18ce106be1e740d68bbf12a21b3c6b78bcb1716071464389010e1233b43028467100628941eb842f0a7e35ec3f284a507ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8c4ae840d07462bdc51c8731000e2ed45ed834d199a251456d85851202321c5b48b7d1b2e124435585431a1618e4367895106be1e7c002889f148632a439c873311de283464987c119aa059c0b28cef152a2f2c27b85a50bfa371467083fe81cf02942e640cf80a228ec20a822f0a99027e5218c410dc221aa003c0cf000225740038963013e07a4028882d004a214441e8a1f108d027e4b18165044e28344dd805112c6027a067c967116a1f4c36985ab0d8a05f405f8113103a251439189e8817f259c45a85ab02fa1b4c3e986c5128a1c8c39080bf103a206c52f8906817f259c45a85ab02fa1b4c3e9894510f2096204fc94502ca089c59983cf055a04741fc403794be103a016c1810059001e00380370a5e15b42da4037800e206c40e8a5f07d2027c4a2800112ba014401b80b1033a064429583f70b6a0bf453684bd0786099419d89cd050226dc4728b5f026e02940aa883f0f05001e366809f12ba29b4000809f0a1a251456d8585036231fc643827b1926326c31c8ae3081a25445be8b85163e1cc4377834d117e25740198b690d9e2bdc01e8bb516c22f2c2fe83b511ba12443a58289006e1d7c55e8cd719de1e9c1c3837f03360674003852b036a000c0b980b11b2e014425e88e5149602fc25e894515b622b40fd8909092a1dac200898b123a244c28584ab0afe09b44a787ad0b3e29443ad80ce817f02fc3b08763139a09340678a9513f20a8419c884b082902fe2fe8abd06be078204fc82d0c722b8c2068af712ba0e8c51c87310dde0d342488037032206741fb85850e9606d40768c7f190e22fc1448b6916fa1d7c367895100a2027c252844903060f7464985030742326c5da8bcb163617f446e8bf7157a335c67787a7017e207440d8a5f07b102fe028818307422f2c2528c93176a342c0c8819d07ee2da45be875f0c72254439b8d05145610cc028818307422f2c2528c930962116c1ee8bb51a1606440ce83f716d22df4295875f000605d431c89451ade254425e805f0e1e33fc4c786eb1af61f940738dc516ea1cac67087610fea24cc3b185270232093204fcd0b0c722b8c206895d074628e439886ef069a124401b8191033a0fdc2c2874b036a03b463f8c87117e0a245b4875f02ee25146cb80bf103a206440d8dc515fa2ed404f40bf92ba00dc0cd819d000e2b8c20683a314721cc4377834d092206441fb85850e9606d40768c7f190e22fc1448b690a561d7c0bb8945115a02fc6e28d971a1618e4484894512ba2ed404f87610fea24cc3b18aed0eae185c1268b2f0fbe1f542f588cf124e07aa0fdc9450d3a22cc481409f92ba1b3c5718af7165a2df44a88bf7013d03b645a87d30e2d039e0cd819d000e1dac29e409f99c225743678af715c61c2404f860511ba33b43d38803102a0c1c1fe8abd17962bbc64940bf928a1dac0738757093500de000863915c6103457b895d074628e439886ef069a1b3c01e8491121225144a88051006e0e7c286803308ba365c5da858b16fa30ac17e86e514da09dc5e5828100d602fc6498b07061231fc3cb8bf704e60a7c3848bb3167a32241da8aff193623743cf81b1103a206440d832514be07843d481fa817f00dc2868945017e0a6c56d40bf8002257401e8037073e242422e858b04f6324c0198af715c610341d18a3905020c246438c9b0c721cc4377834d04e625444a2850d16fa30ac5da8b6117962c1c5fb880711ba01ac3848abd19ae33bc68184910d560a243cf8d970d9e2da405f8737103233fc6e2842f0d1e10cc2f480ed19c102fe000895d007a00dc1cf890908ba162c248863915c6103457b83a314721cc4377834d0d5609ec649803305020c241398c870512326c4a889450a1a2df46158bb516c22f2c5838bf7100e23743cf806b0e122af466b8cef1a061b3c5b4873719fe10bc2198d9701da338405f85e9132a1a3a05fc95d097a251428688ad16d22fdc13d8c93007a01ac5be8909073e11742c58bb51b2e1b3c57b863912a22b8c67085e90d1e37143b5898b123a244c453872d0e661d6c05f818f0b3e297c06784f50aa507ee5b485b083c337146b78cd719de340c183842f086624446ad853e836322d44a288a081db02c42868d9712120e7c6b784010b0237144d789111ab614fa05fc7cb0d1a12aa01bc94512ba00dc63f829d08920f74281805f11c62e641ec40379a16000431c8ae3081a2bdc4ae83a314721cc4377834d0d9e12444a289510d5603b41f480bf132a0f741f28adb00b6365c0fd81b11ab62da42c28b7d1796261c64386fb107a22fc144806317ee2ed43848b4106e2119c66b88dd04ae2bfc091803681db08cc07684490a4103b64ae8491000218e4571840d074628e439886ef069a1aac6858909128a365c07681e103f637145b4858517962ed464388bf0512094c3b087f512660cf43b18aed0eae185c597818f14be1f7c3ea81fe853b22d44a288a1103a206c52f80bd0e662cba129cce112ba1b3c57b895115c62df42fe860508ce237467687a7100620541838bf707f908ce4a280010362017c119829b10f108ce000895d0362017c252803d1212251414e87610fea24cc19e87630fb2185c0c78afd08ba16042da85eb04a608cc36d429d800206c42158051121200044ae83d901660a74110864f12fe10542588253045e15f214ec18312ba) (q (ReplayFast.packedGroup 6 0xeac335831b02fa060c313845b117206ac052818f058106764b382108337092418b419195ee26c45b483d3176a2efc6858d9716fa2fdc24c418f847a018c072417d9022083205fc96302ee001440b817d12ce1a4405f417d902214341064177800a205c466800112ba01444168945136202fc0ee8a5f017a0f3c5978a431882060c31389e3014a05dc0328a5a82ef29342e641258e621bbc1a6411d8e120f4208cc94113d5045e4ae86250ade048c2f6865d0ee60ae435e4113889e087a070cae312ba1b3c5a040bb88fa1b62002c0050b3a03844b18165128a290c05d40ed85d613a429140e79222356c29f40e1928a1864002c00512c6059411380bb928a01444fc89f6813f181c347400792ba045c1708316800b027c4b388b5128a00044ae805113f20014059818f0b3e16d448a865903060f74396800705e60e743df87b7111e149452f803f04ce2a5419c89db082a0c6c11080ba800f2b8c4ae840d07462bdc51c87310c721bbc1a6809f18fa001c6668005031e25144b3859f0cb21f2437b87510ece1aac2a189510d9e24540d6805103060e845fb8b8b190e23bc66a8cef0f4e121439c8c931796233c46487330e462df425885b513f218846b78d0b145610cc073840113ea371434c86950d3a2da42188bab175203844c786eb1af61f9451087e7176a181a073c0b312ba19ac075847b045e10541108a9f1002149c01f87b30625001600089451882290c4fc800712ba01444fb815b02c20014179839d01622a7c18b80ed03060f742a680bb0342039c2ff850281db001c4ae8005073a251462080b1153e290c04f896713f201444fb815b062e19ac2008dc501721474592816517962b8c20683a315ee28e44a88b7d18562c2466686f70e621d4463e86ef0ece0d3435585430d9e35bc6cb8b2f0e721f243cf8bf70f522e2c5b48c87175623bc5d48cd519de356c35f40eb8cd603ac090847b019f056c49240bb92ba0e7437080bb101a090a002c9451486027c4b389f900a227dc0b28167152a2b8c4ae840d074628e44a88b7d18562c240b0815b117a001c66686f70e621d4463e86ef0ece0d343558543116a342c17580cf0fea1c1c3e087db0f9e1e040be852b000a060c3c98791074e07c432e8918800b259c45a8051114e001445088c9119e1a2c4bb88c5106e245c276878b074d033e5be863912ba1b3c57b8c7d12ce33345718ce10cd612f41af847b0f3a03ac2688bf70d120ba45c5869906ba321c4808b69005633b46cb8ac91a06033a073c95d0ee6049c09281d3039a068418d843b043e03b2067cdc5138e205438487c71449027e028809f0b3a25144fc8a4313ee05943668962813f000406783e90232033c40e881b14be0fa44ae83ab007a2514000805101ce112404f850281cf033c40e881b14be0fa44ae83ab007a251402880e700660bcc05889f9148631044fb880102b6058423d8287022504664b181e903ce059411385cd141a2cba089c24108d103b625688d50809039e4a88ae312ba10341d18af71472001c5da8bbf128a2df4615855b1b2e18e4067881d1036297c40c83e900021cc45ed834d0d9e0eac01e8491199a014468589f9148631040028b2f13ee29a43708ca90e721ccc0b3816502b60584040807f19260bac3e08bcb0f2e2c1c2a18b4304e62e040738bcb0c7237146b784bd0f221e4c4fd8d5b0ca62da432f85fd14963224477848c81cf19ac25e847b0946020c18f82e8819f000408e800115c6257420683a314721cc40038bb517b60d342488ccd128a014431c80e70a1a078c56d8c9316d216143a582730a86044c0c7859f1142001448a88c3195231fc5c08c871936033c20080ec819f257405883ab007a0144335839307860c6c14080cf16be019408c411d92c607a40f3811d07ba173208ec96302ca089c5068b2e8233212c5a34113928a039c2868adb12ba02c41d5803d0002290c62088a1113e283437088c3116a05844db846e81db37145be895d03c6324c2868d97176a1b3c57b8d6f12a22b8c372835f17961e7c6ad85fd08ce2fdc66a8b4119de1c5435f868f1b0636144a98b1d0c0d039e31c800115c6257420683a315ee28e43988007176a2f6c1a68bbf0d9e0eac01e8491199a25146b7895100a2342c0738263031e14ac4fc8a4318822df44fb8a690dc230ac0b2815b02c201fc41e855b17960c0c11e85cd160e09e46cb8adb11422cbc5a18c9316d222d43a582730bfa06fc63f854319122af44778cd701c233bc242842f131e1e9c21986eb089a35ec6e287e508022fdc2a340e7800225741d5803d128a014407688b508ca044c0598169023211240c183dd0a060a7c59e82c10cd627d411086990dc2039c41d4119928a22d4450411392ba0eac01e894500020144089844907ba140c04f4113928a22d445040ed9a1631fc07680b302d2044c000895d000e0f74224845b03060eac01e84bd05d6033c0e681d112f22a9c0b080630b99044e4a28adb0b0a2b8c4ae840d07462bdc51c8731000e2ed45ed834d190e22fc66689010d9e25445b48b7d0bf2365c059816909221aac2a1863906be1e7c002889f19521ce44778c9319aa33bc2428a2b0866044c2008dc51ab6270c12b85fd164a29645e54113999a35bc6708a25131e1bac5fb8b7681db25741d5803d128a000402880ed08920f74281809e81db) (ReplayFast.packedGroup 6 0x2bdc51c8731099e258c31c8bcb0d9e2da43798bd5179e1ebc5c08ced1a061bdc3a987670f2e150c3ce8d6f17ee2e2c6438c9b16360bd421784331ab6068429f86e2834307641af8ce1015e259c3108ccd192631f4571840d12ba0e8c57b8a390e62133c4b1863917961b3c5b486f317aa2f3c3d78b8119da340c5c58c8719362c6c17a842f12a235bc4a08d9716fa2eac1e88713176a15041f981a083b325a447d8963015e259c4a08819116a1bd4280896711f61f4c05588e90b96152432741bf9912326c4c840af92d2257405780b1037e0d7c6668ae3081a0e8c57b8a390e62133c5fb8b27078623941cf86230d9e35bc64989630c722f2c4a08d9719c2157447c8b6912a200f41f78b7d17562ed422e867d19120ed43a5827303220a2417a8ced0f3a1214217843310e604143b78b250e261f442a086eb1af6363c38e826f072a1ec46ad8970837f25a447d8bf712c6250440c86f5122624740da811911660d7c3ac895d015e02c41e188e512820e7c2ae8105164a324c57b86cf15c610341d18a3916d21bcc5c5887318fe321c64d8b1b19c21cc42678b2704e6237467688030c461d2c5d9879d12a235bc4b186391796365c5be8bab157a2be421784331ab614fc6bd87e51b1e1c7413783950f621c6c6c58d771ac615045da85e8834335943758d7d16f104164ae85df02460682057c96906be2b8c206895d07462bdc51c8731099e2fdc5938d0b0c461b3c6b78c9312c618e45e589411b2e33842ae8b6916fa25441f786fb03862eac0be8bb50e9609cc1da828919361e7446e8ced1a0628ac21980af06be3384571840d12ba0e8c57b8a390e62133c5fb8b270c461b3c5be855d12a22da40e1874b192609cc4b1863917960fbc0be82890f3a2eac1da8c9b11ba33b46818d0b145610cc5da88f9075600f422e8941103222b46b78d970ed607ec37a87570a161a54346864f016621840b485b11496356c08240af999a0bd44c786eb1af61f945bc80af0a8d06d634a8bf283630b9c1e18aa8835b00f415a41ab92ba0e7c1228468815f1f9c31080ae834f08bc3de417b8f46340c364417597c6124c5f0402380460084181417382e605d4430417982f205ec430401b8032006c18141a1845e2d22076c007030600044b589411592001c00080ed02fe06044b589410342259c4ae803d073e0bbc41987bf05022d8c23440ed800204ac4b589411b862b8c206895d1a16209c5648c7f092203b42ce84bb16fa2f345c28bf913da2df41af8ccd19c2365c4a8840f17ee163c2e285bb164e2da458686ab038618042a18c87120218143ce8ced08ce340c512881481db2574000896b12822b242488c7f0256209c1af8ccd1a16338440c8ae3081a0e8c5fc89510e622fdc0768bb513962f6c2ad8b2706da1aac4808c870a8633b43cf8d0312d625046cb8dc3061a23bc36541a180021d0a0c8cb81175e2402003c051000e05940c8822709e102661a1853308d615e41a28098833b001c0b2819100a20e820c8cb2f044e20ba003c00712c600044b586b10dd1001e003800112c6118c39c859b079625ac4a188f90e8620641778a99061a311c4cd88e30aea0b02095c1a712d5001e09589630002166c173895d073a0f0c4b58943016201443a185310f7e132c4cd89f9140e001a095c0010255063e4b589210b1905f64e48c8882ef25ac40c85988257324c571840d12ba0e8c5fc8731099e2fdc59386cf15ee25ac4a1896312a222745c5827306521d2c076859b19c2342c47c8dc300a21d0c0ec81df103235bc66689f9140e0d7c2a18b7d0f3a03f43108b8119da340c51584331ab614fc6bd87e5022e2da434c84ff0672268208bc35f199a3384649895d0d9e2bdc4b1863917962b8c5d58c89076a28944c78a53084903f61af8ccd1ade2fdc6708c9312ba1b3c57b89630c722f2c571896718fe00f41d58c8712022ed422e8ced038a029c4e28d030e1228945158abd131e10cc38986eb0fce35ec3f28a20815725344b3409d92c618e45e58b0917aa2d0c5da8b0680e7027403980aa81db2b8c4ae8b7d185502be2d88712802717dc4d4400587a21c4a000c945015e03f422f81830002004c0f381e9137600144ae8051109e159c08b81cd01da0874095859d108a23f2095c2270096091c52d84570b520ef449c4125946e2a8c415807f06ea0cca08bc1f703fa27da07ec0af075903063ed80fc8027004c4b38005042101b66b28d7d00d335946e2842c802702bc4ae801304f629b2031ca3b0829004e000896312ba02bc016803d000a23344d8817705220eac08b8183126e0a4c22f801300da01a4031807708fe0cc4197812b01420c6c06086a4822f204410640af815e001408b8967128a2334486818300a20e8208bc005000202bc466829103ce07a408b84890a41045e0028811041902be0028945022e02bc00288110a1a083208bc96703d902be002819d128a258c057859d097502be000895d000a014408b80af128a01a44ae88cd0522204441e820d00d214842e6886b014a017424b4117817e05a44ae803d000a26c446683ab199a1614571840d12c618e45b483d3024a1bdc5e587530e621bbc1f8874b0a8625144a8805102fa1fd4373892b043a08445ac87a11b8a31fc08b81910306116c0f88889056e2cf4258819a82fb05a4000895d007a00144d888cd0522))) (q (q (ReplayFast.packedGroup 6 0x183a05ac0b5128a0a5205ac945016903e65be8664816b25a44ae86cf016a0f0c07c89670c42324c5e589630c722da44f786f70ea62b8c1e98731099e31f43b3879712a22df43328b0917aa2f3c3d78bb319c20d7c3ce88b51142207440d805312d60bf425e8dc51b2e2fdc2cb8af703b22eac46b83d119da2be4681842f08661dc45da81da81f3257405a839f12c602c4029896b097a05a45be8619020a06c4592826b06be3384649895d00a62fdc5e58b6915c60f4c5da8bbf171625444b186390cca05f464d89ef0e62133c5ea8bcf04e62c1c38481bf11ba33b468184910e960a243ce86cf1ade37146cb8af701f22be421784330fa21cbc6c78d7b1ab614fa038cb25149601c42b040f999261dbc31085b0816b1ddc4a2896904620afc3c68b7d165e356c685895116d2014c4b186391796324c6e28d9719c22b8c3328b0917aa2f3c1af80f900a6365c6e28963179618e44a2878d04620afc4a88b6916fa2b8c3328b0917aa2f3c68580b51b2e014c6e28963179618e44b489450f1a08c415f895116d22df4571866516122f545e7895d075600f41af8d5b1a1635bc6498ce1105a242457b86cf0df62ed422e8b430bfa1d2c1398c89037e326c14488dd0f3a33b44e08d0316da28ac29f8d7b0fca1cbc6c78d831b0a10744e28bf70b6102d630c80b481f3259c63e8621116a0acc3d78bb311421e7440d881d14be03e406488df168503e6055871f0179037e6498273032103264e08c930f5e33346b78ce10322321c6768c9b1a06205451582f50a7e2c6c05bcd7b003605cc3f28aff186d02d66668ae312ba0d7c6498ce115ee1b3c37d8bb5168617f43a58273032232240df8289011f33b40bd408b81160d74291404788aa011c127405380a609c4047405380a6114a042c353183d014e029896712822b244b44053819225041b580c91282037c05a8053010902d6047894100a602d2042c39912ba00f41d880b1010902d62648941076202d44da882b12d209244a088730232230c07c40b5928225741d8803d0732059408180b3016e02d4422813102fe06ac4db81a712d1040e081811912d1069e1588118826306a40e3893d0401040e4ae803d08da0e6446181a9030205fc0d589b7056225a206fc0c9011e13240b289410a0e089c4b48873023227e446189f701be250414a40df8206037a087c10f1551037e4ae803d07622994237813108da01644158351038d032e38080de819303242ae8968819303244a0829481932bdc3158b69030a1cc44a8808f044e0d7c2648c931282365c670895d15c60fbc3678b090832032c66681a705de032401783c3016229cc5e88c390382122c1fa8dc30bb62df45af8bf70652174c03d8b2706da2ed43a58273047e150c0c88c89076a1e746768cd519d21a3c38987bf07a22d8c35c41c18126089c264894112d22064439811913f2259c2e485db02ba2d7c0d2884b0e4e192c34140c9811e13240d382ef1336032c6668af70c562da40c2873112a20fbc584841912ba1b3c571822706be05946b789411b2e338468589691ab6206443988a713f2259c63f8a5913ee2df431180490ba62ed41d484350d5624042a18ced0f3a340c4e08a2b0a7e35ec3f281bb164a0b046c7872f1b86069441e80c916bd06ee0b48101075d06be113895d0bbe024c1278a2902c6065c1098219079a26720d3c941034e259c5648968834f257404781651282069c17383c3006630e44b4874313f206945af8676834f2574047822702ca25044b48743114e27e40d2866b14b227dc024883d0c3e2d7c2ed89850a4d058e4ae85df062d032e3b5895d011e25a43a181a512d21d0c40c808f0126089c264816515aa27dc024883d128e28745af89690e86023c049822712ba2504264816501960b9c37283c3016203dc61c804913a20734423813d01ae03342dc8163173602ba065c94111f625a440c86f5123a244c0fd88ad0eae25dc0da40c98c3e227a057c0cb019220ec0d7877b0375023e047855d12d1023e04789410529023e4a0808f12d22334453408f928225a440c88f9153202bc04782e7131a210c12f83bf0692118c4ae804f0162069c08681c102b603cc1108b50834f2574057804f1282206447c8a9905ce26340268463022a1d0c4ae80b1108625043df8b63034e2fc45a8411584be2c44058804f077e118c16e81ef107a102c49d844b095e286c16385df05a60b54112855f072d023e4a08969103223e454c8d5b16d227bc57183d30e62133c5fb8b27030e02bc12f8d6f12ba25445e589631b2e338468581a115ee2df402783cb0d9e2eac0e18c890e9622fc14481e1199a0d7c4e781b30f3a02240478ced1382340c515853f1af61f9408a895d05ba07ac4b38872822b370c40a872f05ea363c3e38b25007a04520f5c02d1011078e177866683c302bc1e58941103222b447c8a9904be118c4b181e1104e07ec37a876b12ce0b743f8891d0eae00b4493850b107a11c4356850883c31dac4a08b2916aa167c2d08735061e0c320eccae307a619945848b8b12ba258c31c8bcb15ee1b3c0be8bab076902be0578825041902be3bb80ae81f3257401e83ab0cd20a1c35489f902c203e2057c963015e06864a08618815f06840578967128222ec41485691062297c1bd41a183b20d7c67080af12ce18846668c9318fa2b8c206895d0746) (ReplayFast.packedGroup 6 0x2da44f78af7030a1cc42678b270f5e2e046768d031456356c29f86f71796258c31c87530a221e5c2a1879d086620844a88dc502da2e2c643815305ea263c6b18d7d0fca2df42168b870fce1c4c1e88709176a2c1a07fcb8b176a2efa067c96b01fe00844b1882115e205242ce81ab019d03fe4b5896302de356c66682eb06be2fdc63e8b6913de2f2c31c802109ca342c41084bd030625440a48ce115ee1b3c06c8185062a1cc41d284cf15c60fbc59386f3023e05f44808ced1a0628ac29f8d5b12d600842728d0b06be33840b78ccd17ee31f45b489ef0dee2f2c4b186390ea614440c28731099e2c9c35585430f3a270441083a515c6052436789511b8a2ed40e287090f8e0bd44c78d631afa1f9421687e716821c4a067c2eb097a013c1e5866b13fa036462380ff021a033c5a8416f86be33844b381cb0c422fdc63e8b6913de1bdc5e589630c721d4c2888c930f2e00844b5819d15ee061439884cf164e1ebc5d9879d02921b3c27287d31a1620844a88dc50eee2b8c1f786f3023e05f40a98115145610cc4b48d5b02de23ac15d8d6f0e9e2dac57f88ff131e2be41e88709176a07120e5c96b0042137c0a4825f12d60bac1ee84bd0306013c02583cb0fe219ac06c8c4710560c8418e835706b612740188161014a072c0e6cb4f044a169a0e3c3cd1825030649a80c08383111c10f40f997ee27bc37b82750ea214444b584e50b3a342c410835f199a371464987fd0c42288c3cb8ae30a860f4c3ce8bdb177e270459387af170233b46818a2b11fe263c17a8153190e03e408f41b79196001a0d5c6b1107d00163848004833b208427286428323232c0ce417b834a0eac2448929047905e64b4823482e7205c0ee8a5e82df25a436987d3085222d447585291626155c32f82a282db06145848b7d170d05ae4b489090da2222c2e1414b92860a520a4c94512ba0a520a3c9630126135a09ec22f05d612f408c8315133e021208fcbb513a504661758ab7112901d611e85a902960522010c0210d3225145178a470b3e221c4b440538fe61f3c3e2402180a625ac1758021144e01d208acce11006023c67640f799c20d7c3ce408f91ae05bc46e4021811e258c358859d1401007e0b5816d16750066010801f00322574058863e811f2514047401b80360b02066c2cf16d5023e0478294816f1104160408f811e233403a805312d60334175895d08c612f450581eb02c203640bf80b6819b259c4868968816f210c352408f811e1a6c2c88688811f01d446c8b6913de2bdc0c28bf7030e1cc42678b271796258c4a880531b8a25ac6cb8ce112ba2b8c1f786cf13962e2c3a580b518fa321c45f8bb3019a342c4b480b716fa33345d5835f03221f1c04740cd897a0bf40268114816f259c45a86d30fa6293c59740b5941612f412f846305ba0f2c027827f005a0b1c41e8471154219c2057c147042a0864581407592d2040c4a280750d361644344407592d201d440885ae80eb2da44f786f715c60f4c398875112ba02dc6ad895117ee02d464980531b8a25ac6cb8ce11ade02bc59383f106be03344b38c7d0c421aac3d78bb30f3a2df4332867d190e326c58d88dd19da340c1eb8119019a259c02980b5016e25ac4ae80f700e9046617a842f0a7e35ec3f2872f1b1e360c6c2841d0836089c049817a81ef25a436988b512d60bf42ce8af50ed22cbc3b6893d02d6098c450840f16760fa4117861f0ffe211c1c88a1316be0422066c05312d602d405b895d05fa130c113809307862e7c05881a50cd600cc61c82fb023e2d7c41e884702ad03266498abd01c205e43a240af93de0f4c398841916fa0dca03ac16505fa130c37280f7044e024c1e18049039a30e44e88847027a035c06685b900ea02ba05bc969016e233445340b7816e20b41af8ccd16d227bc4b482bf0e621c146858d5b17ee014c6e28d9719c20464287848118fe276459386ab0a861e7406485848233342c6ad80b7105a0d7c6708ccd192625a43828d9700a637145fb8b6913de0afc398895116fa2b8c3328b0908322c9c08c86210f2e150c3ce89c112d619ac6b7859d0cfa037c6768d0302e628ac58d853f193635ec3f2872f1b1e360c6c288830e8a05f45e684ba82332da45be8ae30cca0d7c6668ce118fe1aac33e85430f3a032205bc969023202dc34d85910d1102de6b78bf716d227bc57b81850e6225444b48b7d170e2c2420c8b270e0a342c6ad80b51926014c6e28d9719c2257457186cf03861d2c139835f016e188445a8bb30f3a06dc5fb8b6913de2bdc0c2873112a225a45be8b8716121064593870512ba1b3c57181c30e960d7c6708c9304e6365c0298dc51a1635bc05b862117661e74060896b0cd602d41138d5b07562ed411f8c89037e326c46e86d519da360c6c2887d10062db4441841d110220543a2816305ea16c40598bcd035602f20dbcc7d190e032464d86d30fa62c6c0db8ba50daa296457f41ab8d1a15fa05bc35f192627bc57b81850e622df45c38b0908322c9c4ae86cf15c6070c1398d5b12d2338463f8c87176a326c1448b2d047e1e7440389c111ba33b44018b6d14562af429f80b6834f02f42d089a282f70f0c5cf80b1023d05ce6708d0b105a1b22098c3cf13ae01244f0411d823a2be205ac969016a04664668b2e816b02d44b481038d3225145178a47172e)) (q (ReplayFast.packedGroup 6 0x3224302846719c20bd44c7835f199a27bc3988419164e22fc08a8a2b1ab612443a5828901ee27044b4859300ce232a05ac0d906b626aa036c53f1ade35ec3f28cff131e23fc60c82af0fce0b7c570400992d6001c0108183029200f42248af312c625a405a8c931212116c1a387771a162fdc4a88b6915ee06144a2803116122e2c31c8bcb07ba2ed45838709191227bc3988419164e22fc0568c7f0c0a119c08a8a2b1ab612443a5828901ee270421e84d909be1b3c6e282eb143e0eac054806d08ba0cac6b78c4f0c9e2184004898f11fe0abc52583bb156d02d6010843d09b2137c22d825f009e0f2c16382c9059e26ac258824f06d202241a540ad8042001c310896b16d22bdc4a8845b068e060c2248945006205246ad803d15e6342c3bb81791ade02d405640bd992618840a486cf12c618e45e5895117ee2df42d88ae3119502b65fb8b6913de06143988b0908322c9c2488b8b0e96324c1398bb312d6136426f86cf12c618e45e58dc519c20d7c1d5817d0f3a2ed40a989c1022a0024515898f11fe360c6c28413055e107407483bb025e1d22036c02109b2137c0c1845b0292189c25e817313120f3c18286a503a60d8404489bf0275019e37587e11042258c31c8bcb1b8a2fdc6b18d7d1b1e280c6c587eb0fce0384389403195ee2df45c3400995c6258c31c8bcb16d22fdc6708af916fa16c2003c02112d60f746e28ce112ce31f4004803100da356c0338d0b000e019c416806c800f33341af88db05d616140f381e90d762ed464384a7000e00840a481c105d60f7412f8229051a0ee422288550179001e0a982f5131e358c6ad8d0b19c22fdc63e8b6913de1bdc13a87510a22324c4b386210f2e150c3ce89c10ffa321c0a9802112d2060c4a889450fc60afc5be8ae3000e2f6c33288af164e1d343a388bf03320454515853f1afa1f9421687e70e260f443848b07179a1b32033c0210062019c0a4406d8062002463e8967004225ac1ee8b6913de1bdc0a48bf719c22bdc57786cf044e024c0c28c930e6218843a885110f2e25a46ad80671a1601b40108149006225ac4b38969116a0f7425e896712d202ac3a78b6b0fa623a4369890902ca116c0c1817914c61824463897304d20b02036cccd06be236c0d285430b0a079c5da81310f3a321c5ed89c102a62c9c17a87af131e04546b18a2b0a7e35f43f289450fc601b457180010fce22bc389874d0e8e0f440cc8b2d0e11019e4b583dd097a26cc14b8474806300c44b186cc8063356c033835f19c2259c018862118fa324c5fb8b6913de2bdc0c28731099e2c9c3d78ccd170233b4681802112d60f7407f8c8702a60bd4217853f0dee2f2c4b186390ea614443cb8bb30f3a0f5c25e800905d62ed40a486cf12d225446e280eb004200240a4896b097a116c25b81c105d60f0c05888e506c2265c0c1842b019e2d3c0918045109a02b440640eb9a16263c6b189451afa1f9421687e70e260f4438481c515c607942ea830104a1019e4a28967006225ac4b488b50fa623a436986c50182019c6b7862117ee31f45b489ef0dee2f2c4b186390ea61444649879715ee061439884cf164e1ebc5d98ce102921d3c5b583670f3a2bfc3678d5b1b8a16145da8c8702a604541eb80eb0292259c010818312d222d436987d30d8a1d3c5b5845b01620f0c47280ce81d7342c3bb8a2b15c623fc2eb811d131d033e33582c080cf25a43698963102205ac353885b10be21c40b881b880630024010814912d6060c1ee84bd009e012c1e582471416236c17581c10cd62adc35d80d906c2129c1ab83190062058405281cd1249005e02884f08013005c075896b104200844b387fd00ce033c5da8d5b12d2059426c84df18fa0f7425e818312a22da40a48ce1044e03e44b58149034a089c2ce82eb004212f422d81830012007207ccd6f14f6298c07c82611b0a020c485882f115d020e3a7874d16d62b7200bcd5b12d600842728d0b00ce0d7c6708ccd17ee31f45b489ef0dee033c5da82750ea214440758c9312ce18843cb85430f3a270441089511b8a052457b86cf044e19ac0c28bdb177e2c9c3d78b8119da340c515853f002e02cc2c885df15c60fbc44d811f190e054c17a898f1ac635f43f2842d0fce1c4c1e88b2d0e11005e4b582eb0042033c0a481a50126089c0b284d909be0f7425e845b0306005c4b5802112ce03ac17580cf0292069411384d909be208425e845b0306002400e401787be298c3088083001e079c5878a33182e083c2d984a70cc6171c316869b0102145c50c811901f604e40ca400992d22044060896b00422c3c00b868d10b62174437885710e215fc28286b3001103ae01080cf030603ac0e782230a2d03ae4b582eb0042033c1ee837904be0ee425e808b09b2137c22d8385021a2fd4075410d909e093a075c41112e902f64b4802107ba19e41bc887710220bac12f83b9029205940c188b50a2e07243538aa30299005e4b583dd002e003c0f38a330b82305a033c0cf12d6008427284d909be20844b38149033a019c11380b30bbe059401083dd097a116c0c181a50cd603ac02480bd04ce079c0ab8985034d02f611e836305d1019e0498165097a008422d818305d602f403383630275033e4b180cf10421862067c96b00421394685835f19c2259c067862102de333463e8c9317ee) (ReplayFast.packedGroup 6 0x11e17580050042060c45a83dd097a000c47c845b12c627f450280d9012a059c18a84f8803b25a4008896700061dac3e986d3057a16242cf85a1101622d43c280ab18521c642b240158cca259c3108c9318fa2c1c38483d10e261f9c3f48d8d0be209bc1e087b10d9e0b0a008c2e702920e740038005106625a400188f905ce0f0c55b8149016200841ce818308b610ac21c881909622a640d881550246011401a8a3d0a720312003c9630006001c35886e8800f000c4b488f91ab62fdc5b489ef15ee061439884cf164e061c4a8882100622c245c5874b002233342a18ce106be1e740a480070756008401e86cf001a370c0028d6f12c618e45e5874310320bbc54c899b052a2df4258847b15c605f45da845d03660dc44e28ced1636340c17a83d7085e14fc6bd87e5002a20841c8810503610056685811704be0f2c54d8046802320840018021001a209c4b44007800e0d7c6708bf712a22da457b81851042000c0188b09171627bc39884cf164e31f4666890119da340c0c386ab190e22fc14480f712ce00840068dc3000a35bc0c1845b029210f421484370c4200446858a2b086625a46ad88f9103214fc54c81e316fa12c46bd899b0fca0a5408b825f009e0f2c17880d9058e2a6c2f08061062a00d403140118042000c006882107060e2455b896911f220643a18a990f7e00ac2aa40078042000c00681df12d1001600189631286004400180210306001c0028943094a23344b481b7027a247a008c18f12d10016010800312c600144b44007800625a44b3894305510016410800d031d000e003869900061674517400392d60bac0108005097a001c34c8149044e024c0d2806d12d619ac0028093044e0bac010816507ba12f422d80070d32000c002814912d6024c1138165097a0084003869909be13644b48011000e17bc4b5800502920694049822705d600840b284bd08b61a640c6806905d2060c5084011840a051c00882e9002a2b142ef80f48007236c35d811b045625a42d984a90bde23042e381bd000625ac0028149034a089c175816500420f7425e845b03ea065c0c1801d12dd000e1028147042e0f7c00188d080db259c45c8a550c4e01a40354005804225ac00386990292258c00282eb14aa1aec2d985c70cc6065c4b582eb0d321054117889480131a644b485ef0c6224244a28a2f082a291c31b80bb152a081a002c96b05d62fdc010896b000e258c0048af70c5620845be8b8514721cc42678b27029211e42728d0b09b2137c31c8bcb08b61a646e28ce1000a189c6ad806d199a0d7c45c83ab0cd62ed45df8b8b0e96150c3ce89c100e6037c6768d031456028c00389b112d1028e6b786a115c6003c3848c89076a0bd44c788ff1b0610fc06984a101ea08bc0b14073897a282c06c8073047901b64b4800712c620845238699121228bc23e80bb094205041034005800a25ac010800709b2137c25e845b01b2075c21f84e7094100165da8d5b12d600842728d0b00da0d7c6708ccd12ce18845fb800712c6002457b862b10422df45c28a390e62133c5938c7d19261ebc5c08ced1a0628ac29f84790d56150c3ce89c10c722f2c6e28149177e2e2c643815305ea263c6b18d7d0d421f9460c8ae3000901ce22d818b02c22842036c967000e25a446085ef1042258c52386990fa6242436985950a26147c11b83fb0a9e16d2002c00f000a1f9a035c9630c4e1872034c96b108e08f424f815f0b66083c33185c6801f30ac1b240098d62195a003c00902ca001c010896b07ba12f40a482270126189c17588b9034a211c50e823d041e305c00786630b6628cc2e3862d0102313a004c96b0042001c22d84bd0292258c004806d09be071a004c9630c722f2c4b580210306001c224845b068e25140a4803d15e6342c24884bd16d227bc4a88dc517ee338457b8031030a356c584873108322e2c593874b176a2c1c3848c89117e0a24004881f0a42071c64983b5022a023c5158ced0a7e1e8c4e080691ab600844b5845b000e0d1c6858ce117ee2da44f78af7030a1cc44a88963030611244a2803116121064593814909222e2c3a58639179612f45da8b070e12322445f82890012207c1da808f19da1e8c4e08115145614fc0e38521007a2bcc6e2829f16d601ac0a48021000e11244b580090a420a9c4b18183103e25a401e87771212017c05f845d12d612f417586bb06420cb45288c4f0d3e1cfa035cccd05ea0d7c17581c1131e019c6b187e11afa10b43f380bd0e2501a663f8069176a356c4b481490d9e258c31c8bcb1a1600f44a88b6917ee33843bb806b15c62af457c898f1ac635f43f2842d16fa1caa034cccd05ea0d7c17581c1131e1aec6b184a71afa0b8c3f286ed00d101b601089450b3a06ac01e8449030606a4063803908b60d1c4a284bd06ee190c17781ad0c662aa2033cd8308260abc5928611077602244df8072801325ac01084d909be2fdc5b489ef15ee0614398895108b6001c1a38963030611244a2803116121064593814909222e2c3a58639179612f45da8b070e12322445f82891ab600f45798d0b1b8a338421e80ad18fe181407b8467138204545158009199a0d7c17580a319aa33a405a8c9300da25ac003802102920024056845b068e342c63f8bf712c618e45b4803112a22f2c5da8b070e122bdc0c28b091716)))) (q (q (ReplayFast.packedGroup 6 0x1fd40c884c48053116c122824917be1a5a010c963179618e4482401d92ce22d42c887dd09061de459784cd1229005e4b181e70416110a00acb7d168218045f08be302ea2af433d88608027324c57b8b1b0aee04b42fc400d8e7a1d041308a2c800b2c9447f40038042052400180050992003434c8943044e004c1f483dd07c626844b482ef0b9e23e42f787270fee02cc32683ed0bbe024c4cd80170b06171a009c003001a1a640028943044e291c010801307be0594264845b0292298c3048015012625a447c85ef07da00740c58bdf00b606942ef866d0b8e13ec2c18016803b182434c80d301aa005e274824f189a171a00ac003001a16742e7400d800625040018021002e0014006814f12ce060c0b284c908b6089c02a84f10bb600541f182ef021d00562ce8149007a00840c18013000a0594264845b066e25bc014820f0136025c1d2883f07560372006c021029200340c1801d12d2005c4b3801502ee000c40c88f90a8a0bbc00284c91336116c1158093044e059402b84b10bb21a9416085dd08f62aa40e98197043606ec188813b077604042c888f701b6038c3e24015802e259c00e81490042189c0028093044e060c00983df02ca132422d800307ba052c4238a63041e035c264860900ae17644b789850376149a006c021000600340028227002e259c0c181650992116c0a484b10bb21a940e9803105de1dac1d5802b032e2aa424780af07760f340a8801480631d0c4b4401d800a024c1138149002e00840c1845b022202c40ac85e6802f000c4b488f90042060c009800502920074018859d008e059422d83dd0b6e1ff400b81f8808f011c3bf877d00be0bbc47c818302ca132422d825f0cf20e3c04583b908060fa45488a67146617ac27b82630ba2024429184b5139e210c27483c9169e1044223801480bf1ff40fc801707d21a1c1f4859d00a61abc06088f9084603cc47188cf119225dc11c8a670bd618542de401791f2060c11384c914c6059422d801712de22bc13486fd0df22d32023c59d0ffa1f02018c01d00420014001803105d6011a018c0050992000c4b4803105de266c11388f90042060c0b2845b1032015c25885d90d4a0a542f081d3020206ba023c4c91336024c113818302ca116c02b84b10bb21a942ee8aa903a604ec0808537035d00c63a18968803b0524002802f0042060c00980050992116c27184dd07060e2421b8227066e176c33f8516802b060c42a8a370a2d004e001801d0b1e000c4a181490062259c01088b9000a2bbc00e800312d2291c009806b002900c600e842700050076023859d00be259c0a480031286008400284c912d200c403087fd0756007401e8449029e060c409816508b606841d8884509a6080c01c893f01a20b6c354406192ce00f422489430306129413e875509de0eac1d8866880bf000c4a189690551011e002814915de008422d82270006250c0c18969102623e40f180930992233402b85dd00a20212018c003128625a440988f90292008400687550b1a130442d803112d2000c4a18021001a163443288488063259c01e83ab128623e421e8209152a092c5188b630d0100760108183000a089c00b40159286291c40987b50eaa16342e7877f134216443dc886710c61e8404c873a800b000c002858f000a258c00181490042250c523896911f20fb400980470062007400a802108b60f74335824f02b613f40c180d2802b0054336404792ce000c0028699128625a447c85ef1182258c523837b0b3e264c36b8682806300142f7800311f2052434c8963032e198c2e3401d917201142d18a3f17fa177a00ac69909fe20643a186471341004663e8967192618845c14007899612f44f34005800625044b18003000a1ac43744005800625a447c80110042206454c801d008e078c4cd8149075622e46e18b690062189c14a84b108f600141f08a4d00b60512002c00311f22fdc5b489ef15ee061439884cf164e0524248895116122e2c3a58ccd0a8633841af879d0042001c2248005030619d42818285002a342c07e4047800627cc275401d97ee2da44f78af7030a1cc42678b2702920044248895100060084003803116122e2c3a58183089200f457980051ade116c4b186391796338425284bd068e052c2908c93038e342c1398bb5003a000c01080070022116c1a384490a42017c4b488190ed61d5c4b18299115500765838ccd0e120d7c0e082eb0cd605f42a181bf0f3a0bd408a842f131e10cc3758d7b0fca005463f8d5b1ac635dc6c8801d1b1617c413783c10f621fbc3f487e701921c4a00ec3ab08260abc03380e911d900561d582a5053e2dac25889568023004400189630d621ba2008c0151b8600741af8ce117ee25445b48af7030a000c008803116122e2c4f7873108322c9c63e8ccd120233b468189630c722f2c37b87530a221d2c6438869051203dc6858a2b086605243678007000a35bc0308ae316fa2eac3e382f5131e1bac6bd87e516ea1f9c3898bb51681005600e8005000e00441af8ce117ee25445b48af7030a000c0188b09171627bc3988419164e31f4666890119da340c4b1863917961bdc3a985110e96321c434828901ee342c515843312d2259c6b7814910322df4023815305ea263c3758d7b0fca356c6b18d771b2201845718bb50029018634d85910841) (q (ReplayFast.packedGroup 6 0x18e45e58d0b030e2c9c3cb854300be30546668c930c42269c571840d170a2c7c0c387970a861cc42678b2700ba2da43328d9712c60cfc6e289330c722f2c6858bb5177e2e2c06f817d02a6335467784850f4e20542ac85b115ee1674569870b05b2245202fcc7d00222e2c643815319aa33bc24287a7102a15645d48709176a2c1a02ec4090b42146a009cbf71ab6000c0048c15199a324c310895116fa25144d38ae3081a2e1458f81870f2e150c39884cf164e35bc4b1833f1b8a18e45e58d0b002631f4008805f16d219945848b8b190e054c66a8cef090a1e9c51583d700c200240018945134e2b8c206895116fa2e1458f8731099e2c9c60a8ccd002600446498621030e1e5c2a18c7d00be2da43328b091716321c0a98cd519de1e9c24283d71a1628ac29f8d6f1af61f9407684b10d9e258c19f8639179603046c18d8512a621f41be808302861cf402e88cf0b3a014c45e897680c323fc4c7855917521c245da8b0680bf00240018945134e2b8c206895116fa2e1458f8731099e2c9c60a8ccd0026004463e8c930c42061c3cb854312c635bc19f8dc50c722f2c68584b918562c245c58c8702a6335467784850f4e28ac1eb805f000600244a289a712c603b43fa859b09620f7419f8d831b0a106c041874105d612f43c789fb0f82149c191841e80bf23fc4c7855917521c245da8b0680bb2bdc63e8dc5199a324c02383d10ab2263c21287e7176a181a009c003001230546668c930c4225445be8945134e2b8c2068b85163e061c3cb85430e62133c59384b112c6166c1ee81831ade1b3c19f8dc50c722f2c68583ab002611244c08bb5053e2efc5b58b8b01722c9430c80df0f3e2bdc0078c2b13821c240be83b519aa33bc2428a2b11fe263c2ac85b116d20bac25e8aa7010227ea02dcbf7171501662d288f5049901564b1891714e1011e3678af7176a17f2014c04f12c6089c014804392c60594243402984aa258c0148165097e118c0bf81e7141100a641e825b047900260048963000600a409584bf02ca2514453893d044e27dc4668049002e000c004896302ca233409584bf127a069441e8947047900e60d28a3480370eac0d2823d00b211da004c945052a000c01489450012229c0fd8761121225143ab876315da17ec57e87870bd618b2004c9670756002401e8029128a000c09580130036013c2318279005a281c22a8b57058209241a788a11036207452f855516c6226402d87988037000c4b38029128a004c4a88b7d15c610345c28b1f176a2efc3988bdb0d9e333400484011b8a365c63f8673192627e40818b690cca156c1598543003633345be840d170a2c7c3988bb517b62da43328bbf0ab60ea43d78b811a162fdc30c867d15ee321c596823f100e2af4011ccd50ab233bc24287a71029006e011801a802701fc0b48c4f125d002600180290256251430c80130056242463f89670ce62fdc571840d12a22df45c28b1f0e6230ac5848419164e1aac3058b8b190e22fc1448bcb08c6013c16886cf15ee05fc01e84011b8a18e46cb8d0b075609e40f5805b1ab62ed4004858100ee01ec2368b691496313c5b183710e220f5420a8cd711ba0ce412b8a9508a100ae231804f02fe06044b3803d075609e40f5805b00f611b462780e503261054021822f02b627da009cc7f12ce00a44a28619036a000c2008dc50c7204ac6cb8d0b0fea2cbc08189f9119a23244678b6900261d840fd823b0ec612cc48b866115fa13b454a888102ce0bb4130879b0c8a097420a8b5f00f6313a009cc9316fa1b3c57b8bf715c625440e18c87193619cc2068b85163e1cc46158b0908322c9c35587af0512060466680df176a004c66a8cef090a1e9c40a855916822f2c0b284bf034a2d7c41e89468053000c095818312ce11244a28029096209f401e845b005600e201dc963044e12fc0b2818308b628744238087011a282403a803a805300a44b381830892251401e845b087a00ac2588039852a24bc20a822f0bb2259c1d5819b015100a6014818312ce11241ee862708b6140c141805512ce060c001840107ba11242818945126600f422d829501da011c57984b10072099c0b086a503a6074402f805d014a08844b38449007a0f741d58113189e07cc03f84ad058224fc16b86a880bf1fd44b3892f0d12168452f85b50b4a1b7c35b87d90e82092c0b483ea8073259c1ee84490a060a0c02d8627047a011c0c18945052a000c200803d08b612c402f82210072010c3b087d90dc211ca02fc295082a08bc2ec80430ec62bf42f58a950c6e18c202ac963044e211c08440478306259c22489450c4e0f742818283052a03b400189330fea116c34c85ef148e24bc20a84b10b6a0d6411786b311921764023826702c2169412686b70d4a2bb43ec86df0496067c0658740808f08f402187610eae07ec49386308087259c01e83ab02d2115c03d831701421aa40998334806301ec083402980522044018860b005100c64b1881712ce060c2248945007a09f400180a90056092c34485a10b4a0c9a015c6990442259c1d58c4f00fe19a2014c003134a25ac4b387f5007a20440158029125612c4466843d121e1b041728875008500a64b38627075600f40c186e70fea258c0d2817b03ce260c4b184bf02ca089c1058967074200a402882b705fe1d02015c0030306) (ReplayFast.packedGroup 6 0x214c4cb8a6b078e24f4016403b8fea251400687030e021f2c2d282d8806300c44b186cc80631ddc57b862b12a200045be8b85163e1cc4267800b1796258c31c875315c630ac584802107e2000c2008ccd1b2e00145fb810317162da406f874b03b2150c66a8cef0f4e00ec66680df19de2bdc57186cf16fa25445b48bab003202c46e28c93128a0e746b78d5b006a1afc1e88063175e00c201dcaf70c562544000894516fa2e1458f8731099e2b8c6158b09004233345fb8b8b01be002c5e589630c721d4c1f8874b0a86040c5b481d919aa33bc3d386cf000610046e28c931b2e356c01d8945116a228201dcc7f0062259a01acd85164a20d441c8123018900c65718b7d199a35bc4a88bb501c21afc38a8d831b0a254c20e8143138a027a017c945116a228200dc165097e006a016c005006605940018001025612fc016801b82fe006c450402d82ca000c09584bf000a0bcc1ce80b1044e069402b86a5009220f43098609185e0c6c09283b7010e12044b6402390421a645608a470b3e16d456d4001800a000400184e50255005600a86be8013232c0764001800200bc0024001800a000c00084e5025500060018963128a0004004896b12461d92004c001000600144b186350a1a259c45a8967073a24243b087d301561e24589845d098d00064b18003000a000414785190b350006001894512c600240c780010dce1fd4466873a801300244b180030b360014179839d10650026004896712c6000c2cd83dd000a0bcc058845b073a251401183a5081e16842cf805904ce2a5434184b1101a059c27a8031062d008e004896712c6000c2cd83dd000a0bcc058845b073a08bc0c185d90bb600b42d0859f0b22016418b8267152a008c406402d999a0024002896300061b3c5be86390d622bdc3158b8514721cc42678bcb111a00444b38c7d17ee060c117845b0bb2176c05c8401176a2efc5c58c8702a6335467784851b8a1884649800b0ea61d9c3cb85430f3e25446b789450d120a5434c8ae300322da402e8607164a10bc2a084331ab623fa011c16700610026002896300061ad42cd400191960002002c005128a0024001802d004600244a282a8805b04ac30582270fea24cc45381a5127a05944fb8a0d009220f400689150b420b6437f87068047060c0028227128a0024060800302ca182c0c6845b0962145c1d080d503aa01443fa8c15025612fc1ee818914c61824617800d04c2149c1348087098e020c39d877505de17b444988cf09aa180c01185e50c9200da011c03b040a03bc62185b314cd004e6ad87ec800b251400482a90012000c4a289a715c610344a88b7d170a2c7c39884cf12c60cfc6e28c15199a1b3c31c800b17961d4c0608d0b000a365c45381031192233c5b480530cca2bdc58486fb00422f545a183f10e96150c0168003128a258c0098463000a013c2cd8023140e033416e83cb027e12f412f835500ca07aa016cc7d12022fdc4a88ae3081a2e1458f8b690cca2c245ea86cf0df62d0c63e8c87199a2eac3e38cd519de12143d388150ab22ed41fe4023807a000c0048279005a24cc4d3817f122a13443cc85a116c50016258800312c6166c0c1801308c6001421e842900460e040e88035045e28ec4ea4023809e11641e584bd04be0d542a88089026900160048003128a269c571840d12a22df45c28b1f0e62133c5fb8b2708f2004c02584b112c6166c1ee818308c63054666833f1266013c31c8bcb1a160a4c0e08c7d0d56150c0118b690cca2c2402d890102fa186457b80470f8e335467784850f4e28ac3d58005070207445b582d3045a089435282d512ea12b406188f0800b166c1ee829318fa1b3c02e898f1ade37141e584bd04be0d546ad8089000901764a88559176a0ff2011c699148e16d402c854b06721a0a009c009128a0aa43678009000625144d3895116fa258c19f8dc5182a18840608d0b004635bc00986cf0012000c4a289a715c610344a88b7d170a2c7c39884cf12c60cfc6e28c15199a1884649859b0c722f2c685818309b2277422d84b117ee11e459387970a8610a402e8b690cca2c245c580df02fa054c66a8cef090a1e9c51587ab0c322bdc0238067000625144b1859b0026186457b8d0b0012269c571840d12a22df45c28b1f0e62133c5fb8b27182a33340c184d913ba116c02e8b690cca2c245c580df1926188423c87970a8618e45e5817d02a6335467787a7090a28ac3d584290962137c367833f1b8a00f402f8af3176a16c4030406798fa0f442ac898f0dd635ec3f28c1900ce17640e88035045e28ec4ea406796d2333431080b90fce2ed430340239b2e229c46488cf02062da40298bf715c610345c28b1f0e62133c3328b09004233345e58bd512c618e457b86fb1686037c649800b0ea60fc43cb854303b2018c01140538fea258c2ce80530ae61ac44628655117a1452031cae319262852030c559131e35bc1d582eb09d2356c47f82af164a0eec1b782ab07b5017e01e85d903a208bc51d89d480bb000c00489451266269c2cd8699148e03d44ea85b500b208bc40781670d4a074c0e7819f034620040908127095a30ba009c009000625144d380ed0b5a2fdc4a88b7d0012000c4a289a715c610345c28b1f01da004c02e8b690cca2c246cb86cf0e62133c4b1833f1b8a305466686211926))) (q (q (ReplayFast.packedGroup 5 0x1674004800302560054005881d103600444a28596802b258c53a82c511fa2112005c001128a00442ce8003000a0024095800b12ce00ba008c011103a206c52f80050012000c095860b142e01340148017000a0004001812b128a002c4b380c1009e01341ce88bd165e2d8c2aa88c90e4a233c4dc8897112202540b38014802f001400080030256251400589670182013c1e280b108c601341ce817f081e06d45978b630d6604dc19c88c90e4a005602a89770f9e293c328824b007e03c4234400b803202c4026803d001605fc5b18798802300040028009003200440008945000604ac013802a8023002c4b3802e8017118c13d80cd016d00260188227000600040958031128a006c1f481650fea00b400280310036000440c8bb5128a2df40018015003a2b8c4b380090b3a04ac3d28b690cca254400f8bcd160e33345fb840d170a2c7c3988bdb164e00443108c9318fa002c3a885110f2e150c33e8c8702a6335467787a71b8a35bc6cb874d0e8e066438483d1002e1de42b189af1ab61afa00bc3e9103a206c0b284bf073a16d445385bd04c60ec400b803f0c3e11a2016c00d141a229a00fc945103a206c59d401b800200544b388b5128a228200ac777001200c40b28003000204ac25f8005128a0e740588227034a00cc00c883d0036005400f893d165d007e4fb8609008a042c0ae8316802b00f42ce8945003e06ac2da84610ae100263bb8af70c562544000894516fa2e1458f8731000a02c45fb8c93073a33346b78ae3003230ac1948b0908322c9c004896718fa004445a86ab0a860054666800100060014571832917ee2bdc315895116fa2e1458f873118562c2420c8b27001231f435585430022259c00c80b10d9e0e746b78d970802040c6e28b690386321c0a98cd519de1e9c0168035176a08fc1e88d5b0d7d00b645a8945114100565e686dd190e054c66a8cef0f4e22845da8d5b002900260018001025600140188bf715ee18ac4a8894516fa2e1458f873115c630ac5848419164e0ca400c80b119260e746668d6f00662ed44e980df0e96150c01680091036207452f8005073a00640008003025600c44a281a5006620f401e8227097e2cbc5b18443145a0974234402d979a003c00d881b103a356c52f802d0002000c0958005128a00c400c8033003620740d2883d044e059401d8a0d114d00b663f8c87100e335467787a7002b20646e28ae30d9e2fdc6cb8103006a2da400a401b93f2069441e822702ca12fc00d8c2e8013000c09580050062251400484db09c200b44fc4009800610040958031034a0014019883d016225143fa82f3073600243ff811316c2) (ReplayFast.packedGroup 4 0x36006800b000a000c0958945001e138426d89f90066069441e8019044e02c40b284bf185e184c0bf8611004a00e417c801383262a2a006c001128a00f40048909000a0e7c01980030256002c22e80b10b02089c0d2883d116a05944518a0d0fea0032007c005000604ac4ef800b92c61b34000800900062514005801112cd002e5e589630c722b8c206895107462c7c398887f16fa30ac584802109220014001800100162fdc5c5874b192609cc0078003000200244a28010801f31fc6438289007a0e7c05886cf15ee00241a08dc50c5224246b78d97176a160422e800f014e2184384808f157a1e7c66b8cef1a06008c5b4873719fe10bc219801900e2004a005cb7d0002002c001800100122514008400b965e0004001800912c627346498ae31856254420683a3163e002c63f8c8719362f2c31c873110fe2c2401084910e9609cc14480ed000a00f41cf80b10d9e2bdc1a089450c5224246cb8bb50b02117400788611636023c3cf80150b6a2b6c5b48bf7176a37145718d6f0e122af466b8cef1a061cdc67f842f0866006403880e6802b232446787610fea07ec48485a105b22fac45e8b630f9a12ac25980410bf6245c276862d1072210445040118ec60a2c40e802e801b131c006400b92a20272004c945052a002c1f489450022)) (q (ReplayFast.packedGroup 3 0x144b380030002251400840058016182c00280b112c6001c4a2859d03561ac4001857300161fe4002800105f201e409440078012000c4a28005001609ec09580b1078a0334220800d09b61384027846304be001c47282c7049e0b2c166815b0a6a105c201400d800600240958005009a0c2c133817f05ee1d8c01b400b800600240058967128a000445a876311422074192400b928a000c09580050016003400a801709c2136c25f81650162089c1cf803d001e00cc021883d13f206243098c2f071a18445af82f901de004a00bc003000200243b188b51142207419240158016000c09589df0009003e03788d300f9) (ReplayFast.packedGroup 1 0x961000600044af400392ba25843bb400192ca25a4000800310220832001c0050012256c00140058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800840000044400000000000000009000a000000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800840000044400000000000000009000a000000410200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800840000044400000000000000009000a000000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 85, 87, 100, 103, 170, 174, 178, 202, 207, 219, 235] 0x8000800840000044400000000000000009000a000000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
