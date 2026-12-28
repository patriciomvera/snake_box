import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xce19431823) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c631461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e2844f897) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1922a444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1d436865) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16228448889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd219431825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2744d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63d4798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1606b9296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xee1bc33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422744681d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429813) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1722644b889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021e43b839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1422741081d)) (.fork (leaf 0x1722d459835) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x14624c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219c32829) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x13623c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x104177) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12e25449883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1578fe)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d432855) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2c4568a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f636c6985b)) (.fork (leaf 0x15e27c4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc33847) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a2544681d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x20220438841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x6604c)) (.fork (leaf 0x1622bc568a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1d439835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xde1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744a88d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021f43683d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x20238460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1a62cc49883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x17a2ec1e83b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [29, 30, 93, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2bb)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110a1f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b435865) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xea1941a825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15224444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xd619431843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a632c61883)) (.fork (leaf 0xf21a433865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235464859)) (.fork (leaf 0x13623445883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c456891) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2c45782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e638c698b3)) (.fork (leaf 0x16629c51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc53897) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e635c69853)) (.fork (leaf 0xf21d432835) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2844e81d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5b036)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1171a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba16c2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1d21c434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63746d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x102a03) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0x123816))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16626c49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e29c4b837) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b7)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xea1a432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b23544a855)) (.fork (leaf 0xf21dc39867) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1422744c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x130830))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2cc52835) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023045f8b9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b899)) (.fork (leaf 0x18628c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19626c45883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0xda1942682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e2cc53837) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xea1b434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2b45288d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae33c63847)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1822844f891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x14622c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x6b056)) (.fork (leaf 0x1622bc56891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x202384688a1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xda1a432863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239452865)) (.fork (leaf 0x1b22e44c889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744a81d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1de1bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a2644a893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xba15426845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bf)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844e821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19631461883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10e1ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0x15226444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc48831) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39853) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xe61ac32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c48851)) (.fork (leaf 0x1e61cc29833) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1161f5)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19631c61883)) (.fork (leaf 0xe21a433865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2844f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646a899)) (.fork (leaf 0x11e23445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c456891) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2e45b897) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da39462865)) (.fork (leaf 0x13e2744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d432855) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3182b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4f01e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10f1a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x1b22644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635469893)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63746d89b)) (.fork (leaf 0x13a2444688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a26c4681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e470881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b5)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2d459835) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ce394718c3)) (.fork (leaf 0x115195) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19623c45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x106a0b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e634c59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x720dc1a833)) (.fork (leaf 0x16e2cc53897) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x18bf102ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xee1bc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23a472869)) (.fork (leaf 0x17a2744a81d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10616f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10915f) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239462865)) (.fork (leaf 0x1b22844c889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15a2744680d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2844e895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104151) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bd)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227448821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14224446889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d452895) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c64859)) (.fork (leaf 0x19224444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c457891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c234467891)) (.fork (leaf 0x1e61dc39863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39471865)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4d897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x19623445883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544e85d)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc4b837) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xca18c22825) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2b45588d) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4e821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2022043c841) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0x124898))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846e8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xfa1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1131c5)) (.fork (leaf 0xf21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15a2744688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c63897)) (.fork (leaf 0x104a07) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0x123896))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc53837) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b9)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ca1d434865) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d459835) (leaf 0x1646c1580)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b859)) (.fork (leaf 0x13224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644b889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22e454889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1962ac45883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021e43b859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18ff1862e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462855)) (.fork (leaf 0xea1942a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1c22844f891) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde19c23827) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0x18622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c437869) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd219431845) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0x12789e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xee1a433847) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021fc3b85f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x63e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432825) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622bc5388f) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b234464889)) (.fork (leaf 0x1da1b435865) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1181ed)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b859)) (.fork (leaf 0x19226444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1101a7) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239471865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce19431843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1101b9) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(finish h)⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c4c5b64421920e242c130441d96ca08f45de823888170f9c5b6896b12c90fe65b5894303ea251a1fbc30907eb0d841ae825287e70d9c1b2825287e30cf41a1828e87df40bc81f42f985f239aa1f6c2f91cd10fae17c8e6687d30be473243e385f2398a15fc2bf1b010f3e15f8d7e87870afc6be43b5857e35ea1d4c2bf1af10b1e1638d72874f0b1c6b843a1858e35ba1c2c2c71ad90e0e1638d6a85970b2c6aa43798596354a1bbc2cb1aa10dd61658d4e86e30b2c6a6436f801635121adc2f719dd0d6617b8cec86ab0bdc675435185ee33a21a3c2cd19990b4e1698cbc866b0b4c65d42e585ca32ba17dc2e519590b2664f82fb05923242198c2fb19190c9e5ae889486472d742f8416596be059218acaeb0bda1efa189cb1311562902186c90916d90c261e083ae860f1d946018762860b1394181c6ed0ec50c063b486d90e6d0bfe0888b6285f3397c0008e60804f2d8c0868027022506ce0d9873880572da418c802b06410bbe39b8bfd0e690b466628cc7011b17bc0468b6a859f18145b642cb9a920a6c6a542c79ace35a437d42c59aae2edc6ac42c39b061c646c242bf9aea0a7c6bb40ff9a6a34cc5d88d0881ef347407b8d1e8017002c6978d1d1a3e04cc00582f505ee34bc07f8cdf19de340400582f7059a34bc07f8d311a2a345c6848cfd19da0bfc66e413399e62ebc67a40ff9a3e347466a8ba119ad002e18080ff05ee33c417a8ce305de334c1698cc302660b0c16282c705960afc005903d2076314a005c00b18c10afe15f8c6e85970b3c63c42c78596321a162c2c7192d0b0e1618ca682670b4465a40ff85ee0bd416682d305ca34146838cf319ea33bc66f8ce119aa335c6678cbd195e03fc16482c5191e32446458c7f026631f207fcc9f1932326c07f82f886030bdc17a82cd1a32346c68482fd1a0233bc67082ff999a33145cd8cc685fb34246798ba919e90bee17d8c7b052a31f217dc2c518fd0be63428b6285ef339414e8ce685eb0b341778cd0859b0bd417b82cd05920b146508ca31936323c6488c8b18fe04c463e42f785ca32c217ac2d3197d0bbe17782e505a232ca177c2d319810b96654800319550b4e65b829919710b4616182cd19490b0e16382c319290b1e16582c719090b2e16782cb18ed0b3e16782d1207640e462842d18016317a167c2bf18d90b3616182c919250b0e16382c319050b1e16582c718e90b2e16582cd207240dc62742cd80163172165c2bf18d50b2616182c519010b0e16382c318e50b1e16382c9206e40d462642c98016316a163c2bf18d10b161618c71058a0b1c819903118910b1e0058c56858b0afc63242c385860b1481a903318950b160058c588587319c15fcb5f18c5002e5ad8c54801300245fd800a857b00245fc800a855700245fb800a855300245fa800a854f00245f4800a800f00245ed800a800b00145c78006853f00145c68006853b00145c58006800700145c48006800300045c38002853700045c28002853300045c18002852b00045c0800285232d845ae8b7a851f2d7c5ad8b7884c32d745b08b7684a72d6c5af8b7484a3002c5ac8008849b002c5ab80088497002c5a980088463002c5a88008845f2d3400542299692002a113cb3f00150896592800a84472a6c0054221952e002a10fc9e9001508764618006841723040034207917e001a102c8bd000d07d645d800683ab22e400341d3916e001a0e8c8b5000d073e4598006839b22c400341c5910a000a0e1c883000507064408002837f21fc00141bb90fa000a0dcc877001506d6387800683631c3400341af8e16001a0d6c707000d06ae382800683531c0c00341a78e02001a0d2c6c70005068e36280028343187400341998c36001a0cac617000d05ee30a800682f3184c00341778c22001a0bac60f000d05ce306800682e3175c001416f8baa000a0b6c5d1000505ae2e4800282d3171400341638b86001a0b0c5c1000d05662df800682af16f4003414d8b76001a0a3c5b9000d05162db8006827f16d4003413d8b66001a09dc58f000504e62c68002826f162c00141358b0e000a099c585000504c62c18002825b001c2c080048257001c2bf8004824b001c2be80048247001c2bd80048233001c2bc80048217001c2bb80048213000c2ba8000820f000c2b980008207000c2b880008203000c2b7800081fb000c2b6800081f3000c2b5800081df00242b4800a81d7158400440e98abe0022073c55d001103962ac800881bf153c00440ab89de0022054c4ed0011029e1fb8008814b0fc400440a387de0022050c3070009027e1828004813b0c0c002409b85fe001204cc2fb000901de169800080eb0b3c0004073859a0002038c2c5001101be0bc800480db05cc002406b82e20012034c16d0009019e0b4800480cb04ec0004063826e0002030c0ab0009017e053800480bb0294002405981460012029c0a10009014604f8004809f0274002404d81360012023c0990009011603b8000808701cc000403d80de0002016c069000900ae032800480530184002402780be0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3d66668ce101ee33d46798d351a66335466b80f50cfe2d8a07bccef19ba33b46818d1501ee34aa1a3c34719fa0dbc07f8d1086b30dbc07f83591a2a34b40058d468ef30b0c6c742c59b42367c3bc82c51b211de61698d61074e0f3c1bcc2c31b190b4e1bc877906aa34b416983591a2d1de66a183551a4e347468f8d411a6a2ecc699435585a6344c68882fd05cb0b2467c42d385920d1c67f42c986aa1de43bd82d305ca1dd4164477b85a2332a3bcc74519b51dd664c85b11935001e72880071ca5160674580051d190f9e2c08b631eba0f9c7af45819eba16047af45319fa612fc7ea451f8a623ffc28f8ffc8a6314c45b94773a03e0af4810435ba04e00248144359868e340c1ad874505ea337a1a3c3590ee60b441a347738e8a33723accb6d1cfa22b473f475184662d92240c3fb09011d265b286f710b61f8212dce0704b638223a2ccd5012e335a3a1cd331a6a1aec35a82908e77020c03c472d85221cae14e828e8e532dcc48886ca8e3b166439c470f8dda1d82386c0010e191c2e47a870a8e1b0b7416a460987960f043048676892b3ecc24a8fb48e1723ec14847098c46165c2c84707922e178c2ed47058df6025c3ea82328e072d8c37286218c42188c13047018ebe069c0b48290834f1d6c0d3875e8dff0d5c1a6828e8dfb219c378875a8df32dcc5668c3b15a908f611e8b648dcf2dc426c84b08a1314245b946e596c61a5433186e38d420a42370c0cb07c20ec2368cb690482090c123828f06921aac5be46cf83b2076c12946c996d20c8401584530896028436446cb95ce27c456b46c980da0a3a363c0cb0761026604c828e8d8b12dc2608b7c8d8722ac4b246c196e213140c284a88d5f07b40cd82af04e51ab60af82328d572da425b834b06411aa60ed80788d1b02d45b14689897a10142254683890e1224147467d817202f4129466f88361064129466d96d6251c61789488cc72d8c34a81750d2119761f8831a8cb7250c5b5465996da2594267895a8caf08cc11c80690ca30914147464d9f66295c7da464b930a26241484635842a2e6410c44bf897e2dc230ec4a916e113de27b82728c371024254450396ca140c27e82328c33178c33944939252124a30bcb650a9a1bdc58a8441148114c67fe8fff0a622bb45b546158ec62ffc3b04613930225ec14846118a5e0e22307ca5914be2dfa306cb1302f22592018c03116d1182e4af8b6c8c1317a45b546079b763742302ce07049238222f8c71308e517be4eb89b48bcf2db458989211152177e4b28c0712bd045608a8b628bb32dc420784d90b89175e4a58b6a8bab2a3c2e444cb8806132a2e9cb71081e136c2e245d192ca30244b1454d96ca219c2fe87a30a99126e24d8b7c8b9f2c5422085cd948a30cc52445cb8daa1b322e4cb71094e2fb4255457196e213642b8430589c60c122e2c4a716e1170e7f382a91fd1170637682908b7f2f4413a411796c60abc08b44cf82f2133a2dec2ad09f116ee7d98fb514ca299c148456b96da22ac589856a88d7210c156846a8b73045c5b144f3908613ca2dbcb6d13a6117a2dac86710d60bfa167c2cf16c904465b18b9f022116ce5688c2d15ad13be1d88be507590b3e37b84ee812f025c1678b628b273bcc784458f9ed60a9c7b64585a01216122c6cbe70a15162e3f18b648b13100c283458791420a42155c2ab2025161615590108ac315845b5458394a2293c5bf458193c22db22bfc6270ce915f638986f308f115ee1ed8b7c8af3219c42f887109f22d922bbc50d179e14122b9c5730d2d15d613b8bcd04e515ce5ff86988ae30fec25341ad8e6606b4398456f9486311c52345539626154a2a6c54d16c915b631085da8ad713d44ad4569913e258a2b3c78f0d99158e29085088a932c7c2a44561871a2f841c7455f8e2a214c2aec76b0ec515663b5876f16fd155e7d9848b1f6914c67fe85311ffd15564788c0311dd154e455895a85574034155900e8aa31bdc52045458a8a2d8a29ccb630b5e14e22a7c7a70f4a09822a6cb150a931bdc3ec44f5924613d22a3cb6516da246c23d8b1708fa1f7c0d482908a8b1a4460586928a732d8c42f86250d2114663d187a104c113fe452826089f718b4339417182e2098227cc1f104e513d6490826089e7213c0f2827489e31d6c60e875c89df2d9458a8a8b0fb21e8c3d0844104c2229c52044ed8ce6302c338446b909e11aa273c199052113963988c1d0e5d137645288e689972dcc0ee84ca899f0874148442f885e2daa265c51d0a15130e2208312894b24a43d1862d0bb5124e493826089231e745b94097812e2d943038b6c84fb0ad413e448f880610241898b72891b0fec25644818896114c0368487051d11fe26d84dd0eb511f64ad81d112c111ee5b28b170fb111e614d87950da61b3223bcaeb159d11d614381e504f111ce379875a88d7075c13e446196da22a44ad445f92c630d44b0445b96da2c4c484895a88af2db44b68b0912b9111e0048b2f150e2c345a7444596e62b7c582844396e62b546208ad0888327ec4fe8260887f07dc0cd8272887b2db41b1835f12b610ee5898b72886f27244e88b7e886b15045918b64885b25ac216443387920ebc218c36906d6094a217c3f9128e10b64b7829088572d9429f8095046510a63b28c190ebd109e08d811d051d10965ea87be8847) (ReplayFast.packedGroup 6 0x3f0a44acfb11f8122467d78fc091173e1c7cd48899f0e3e62443cf4907d9221678f8f3691073c8479a48819e3e3cd243fcef31e1521f67658ee090f73b3477048799d9a3b8a43bc3c31d6d0be671782f890eb38c417c48739c0a3862438ce031c3121b67028e1a90d737646f6400b80163722432c00b1b8d218e69183708593218c1648cfa90c733dc687435ba02e0d6a1e7d01506b50e9e80b901a86f3405480d40b7816e36c2198c0b71b5d002e05b800b1b650b4e1988d98816f218c1bc83cf074e02dc1698d6290c70cc46ce48558662366a1add01906b50aae80582aa8a3f3fec28f48519ff2147a3c1cff70f0521167fa87828a633f4429847459f9e14c2354cfcb0e89163e7e386a887db3d6c1f643eb9eb20faa1f3cf570b1e0f9c7b2458f8b1e3dca420cf1110733bec41bcee910673b4c418cebd0eb7160475443c39cf60f0a1dace7907690e8673b83a08eb339cc1c24581800e1d6c2c08e710eb23a022c0c5811d1d1d6e74c8e9a85f3390417c43759c7e0dd21a8ce3d06a10f8e71c8334800f20bc1f180071c6e1d6c7234007800e3952417ce21105b382c415cdf51053377c411cdcf0eeb36e41d4cda507070b0c6c943719a720bea161c77305860ea41c18d5b1a6e0dc2161c2c31b0d1dce69085c399ee342a168cc8b05a10fbe64482d086b70fbc1ad877320490d6e1ad902c87df0fbc2e187732045170e1ad902a8a63170c7f285311fb5170e2e18fee8e8b1d147f185311fb11d162e18fec8d531aa47f085311fad1aa62e18fea87db0fb41f38f6887db163c7bb43eb87d60f9c7b343eb8b1e3dd21f4c3e907ce3d8a1f4c58f1ee10f0e1e183e90eb23a221f4c5811d2d0f0e74c8ea2876b0ed41e187591d0d0f0e2c08e94876b3a6475043a187420ed43ac8e84876b160474943a19d323a7a1c2c38507421d6474143a18b023a421c2ce991d390be617c83850eb6393a1c2c0071cb90dd61f683750eb639321bac0071cb50d461f583510eb6392a1a8c0071cb10cd61f483350eb6392219ac0071cad0cc619883c3016e357c1d043318586362a17dc2fb076a0e141ba8d5c85f70b0c6c442d186a21d14168833505f60cc43ba43219fba2a347ef42d593ba2db204cc00116d20c84015809905a915062a086c28caf195c5b2415d8532025435441418536063c0ae81409043000446388a711111c3e3b4870e8c130f24304471d8eda1c72057c299015e025403c470785321c1a0f6c0cb03da0abc0cd827e8e130a5438445cb8536172a365c6cb16e5206e14c856c891f0fec24744a585321292119cb6508da11c411944a7894e2dc22adc675180a19ea260c275178609e215ec3c7057a13042ad400990de002454889e3169d142e2858b728223044408a447d88fa2db22bec9fd0af902b614e80ac902f142c5b945058a0a2dca286c50d16e51f863f08b648fbb1f745b247df8fbe2d923edc7db16c90e261c48b6a90230004444480d800a2312405c2bd0ab5187e14e861e900b25245b5480392c62db2400c95d16d91fee4b28b6c8ff325145b5444793aa111a0b2c6fb02c91fde00082d48feb251c5b545c78006171a153c2a713dd1fbe14d8140870f0e1c5b5438b87162daa1c6c38d16d50e461c88b6a871f0e3c5b54711853e1c423f6c29900f10c6618c8b688fcf0a5401744a989522dc2256c4ad16e112ae2558b708d9b0a6c3664237846e2d9211cc23916c908d611a8b64847708ec5b247e386422da218fc31f16d10c6e18d8b68896312c45b847d9857a2d123ebc96116d91f564ad8b6c8f9f2b445b9478180122d3a34dcacd16e51a6656b8b728d2f2b4c5b94695959e2dca087c10f16c504360868b628a0f141c5b946938d2e2d8a22fc45f16d9176e14c85da8d231a6c5b145658d222d8a1bbc69916c50d563498b6285cb1a545b1413380121592020c04116d102de1bb80b71a7a03fc6998d351a7e1a9c5b18d1f1a4634341728cf3019a33d205bc78106aa347c68e813306aa34743c080b705ca343c67b83510e8a0b4419a82fb0eea0cc46448b93191504ce6848d0d02660b9205bccf3016e33d23e6c1d70f8b0abc13f47c39e46184c79247c196e62c543ce86f88f77032406282528f5f2db4455845a8f5b36d43b88db68f3f101c129478f80121592089c11316c50c0e3b483028f0b10a40d3876d052112be2578b708eeb1dd464e435586aa349a28fc51f20051e0e28f90008f030d5469442d185a233223a2c74519b11b46122824316d20a3c17186d106411cee06781e30e750c3e10b8bb904350c2e18783f10616053c224806f04311dfe76783451da11cee14c83610e751dee70387ef1c111de679189711e49026e5b4831901360c6a3adce4503f2390a33fce151c2e381c7048dfb17ae37ca324c7d916c916461d68ba7076d0c7618e8b688aef2da41908b910639121e218850e8737032c13f436f95ca2b7c5bf435985ce14bc225434792da25a45bf42fd85c6121c22742f785ce146c22542bb83120a1413d42b396ca180c23d41f985660aec5b2886d16c507de0fc81f704a50bd63018690859b15dc5b942cb8dee1d6a163c18904e90b161cd897116d50afe20184bb089503de14a859081eb2d9437787e90fb9002e1628779057e0b1c1698d6505960d641a3800b059a0bd417b8d451a66351c67982fd01ea33d469a8649198d))) (q (q (ReplayFast.packedGroup 6 0x22845234b37951a1712599cb1514d32b9c5344b2d8e722c9e60a8732964b3b3c1ab8ed0953f26f454f4b238b5e2a2c4734b1d96d60224297838696332dcc3ce8b170d352c462fd860a89830a1c2604b0d96ca2c5437b87e08ac32dac1e28560961734d43538d32961333cc3148cf4960b054c36f821a95fb2db4148889b0cb12bce0c982ad04f52bbe15780b304f10e0e16883ef07061eb43034aed898a0624572c4a917e212aa045c0890116196a503ca0716d916762ce859501ed2b7e5b884c5030212b256bc151007e13340db4ad18fb6308c324486585aa273c277400b87de219456b8da303962b440054ad78662002a0e5c1cb1b212b565b88f7908123dea1f7cd5702a63562168c2d10b360fba569cf4f07aa3d32568c2d3016d17f631c85fd0bb52b3e0c484d909652b3606089a8958f18f42d480f683a7074c5244ac38c7218f41304ac180ae2ab255fc1f5039a1fea55bc207039e1fea556c0330fcd2a96349813f0ac91a9635186a516fd2a8e5b582e9153f17b432d4a9d980a175a54dc20703aa1fe254ccb6305221694372404b8062012c3f34a978bfa206a54ac8ab14992a4e0c989c7856a15d2178c2f10fed0f564e383d516d1271e4e38b6a951f2d8c2d28a7e950f00dc3f34a8182c605643384a7f96c6180c2a24a7d8ed21bb43ae41d383a6290253dc5110a1d29ce145818904ed29c65b8818914df12f42544a6d8ed21bac3b24a6b8ed21bac1834a6993e21f3a52fcb131441296630187e494af14fc2874079812a01e2528c4b516f9272615689c8947f1da414849bb8faa26ec3fd8179052128e63b5875e94532db458b8a278c061f5217dcfbd1f7e155c7ce8fa68593381c3f88e0881ff0b2407f82fa94473abc76143158db2212c18a41cb9b6a072c6db448596da12145b24a2196da10b42ef845f114617e41484a098bfe09820d8c6ed149206c43b145df8bbe2db2503c96f0bf21f5a4ffcf911f4d27e61bc83ce828b0b2c37b814493ef37746f241af96ca1bac3f081af0ec527be28e850e8fe7381c3f98e088c973c8c3258f24832b06840ca87f493db054422841a98fbe06a432449eb854a0ae424149e9868e1fea4f3c1e103c6094a475c8eb186223b24d6c9ad16d9279673682e91cdd12162fd87d703421f7a241c4850905278e3fd81790fa90a0e146828316f905160a2876293c316bc5b1494596ca1fa44a249df8d9a09824eac9d516c52776148842d113e259a4eac2b50219274678d8f30939b180413049c9832609ca4dfc4d909610bce17987f693772db444f87fb040e23c24d6c9ad085a1f5a27cc2af09f126de44f88f0935b2db460485fb131d26a61e283ae934f3e547d58fbc858b0b14147448389062df24cfc7eb05210ade15b8b7c93370abc5b149998e261c5c13048d991b22dc24cac5e50bb5257e5b884db12bd264e5b68b630c061f5c23e84e70d25262e5b189db1315263e5b6842d0522227c3fd498b96c6180c2d78564930f17842ed498584e62efc13c498396ca1bac3f487e0836b06d40d587e092fb1a4460382e492f72dc40c4897996e212f430e497596c61a7c2fc869292db2dcc0f289658a42141a4adc95b16e1258e2ff85da92c317b4425867292bf2dc40c985c492bb168c3af816105c9256e0c984e30b89256614182a104f125565b286f70c062c7c3244953908625024a8cb6301960abc086494d82c6056433a494b817602fc1294949951a12aa2c1c9b91382160a4a3cb69098a00fc18c49458dde1f824a1c83d12831c5441a493d951a12aa49dc4090e4524de54582ca8e431c8438f82608e471c8c254492b830a094a44cc88d11322042493ca850ede1d7a48ac66305ca058c46e4901855a09fa47ec8e711d6073c38043ff88020ffc12948f786362f7c18f45cb8e36172a47ac5e90d3e19da477c9f313ea0982471c4bb11b1236e4f988da91bb294c52a829091b7223c41048d989522f14258479f880a1e7a46bc151099a0b9c1ac8beb0891234e16d87f6919700cc05f817f0fcd231642e8b64882f2da401b88c0882b105c20a8252838f071c0e4828e918702241c448c196d20b9c2668318917f12ec30d48bd806a065c3f348bb8c6e176a45cc9f713f2098245bc9f7114a204245acb69137e0f545b542e985d22da2459cef71e0122c625d8b7107f61b9a457c34516d1225e7c68fa287d33dfc7a983e890c73ca479e48419dfa3c6241ccefd1e2520de76a8eea90673aac75f47599d563b121f1c3e30eb120c67068e22905f3834714482d8be637da415cde11bed20a66f08dfc87530ea46e848239b2a36b2161c2c31b4d1ffe6ca8da68eeb1d6c4208f2a8eb7160441c8f148b03160441b8efe8b030e144198eec870b0cd44188ed6866b001c3ad8ec0800f160419a8385000e39d22c0c5811d590cd63b98335105e38ea3b9c72d105a3892396c6d71056383a36bc5f3105237e22f9c5f31046378a2f9c3a90eea374a1d4c383075236f21c1c2c3070636a2161c3710586365a017c29500ae00ba03cc299017202040f7807886af0d5c47c8903069a1cb22b3c71f13ea0a6c37986d70acd15b649185e105321e5c2ff856c8b8727942f9454b952a225a298cb390ffd059e2a5816685930b2443142fb8592348c17d87731a750dc616483710b86349228fc5310a3d214629888508e8b1d14428489d9f5e) (ReplayFast.packedGroup 6 0x174030805106e6097c2e888ad16da2fec11b860316c6032c13c827f0f0e067459f80a90fee0ebc575839684bf010c1cf806100a2097a60dcb170d2d2fe6208841304a52e3e5b88b6d171e2cfc3fb88ad0ff62c4a5c7c1f904ea18cc59a879312a51b0e482890916e6141c5fd866f01a20eba1cec0c30fd90e5e3378c3c83ef067413f406580ca010c5b6837b073e0184028837303ee032c1d7890504be1744455425f96da08e459086c284bb134c26f8c1c846f2e3c12e41f786f60dcc12f8b6d00ca0abc5b2839f120a174445540a996e619bc283406580860e041cf83731836010c1cf8397073a018402881f716da2d8c3018b6500ca2db45b880a908362dcc590890911561fea054cb71033612a425d8b6880cb08e411b8065015107de5b68b630c06010c1be837b07020e7c02e806100a20dcc5fc8b6d00860e041cf8373189a0e7c0fb8b6d120a2d8c301854116c907de5b98b4503ed31362848b1303ed2fe612f8bfb04720ebc0688b2104a62fe43cf8b7097f3141c3fb890917f1306e60d8b6d1212117a60dcb6d16e6142421a88ab10012e3e5b68c19189a2dcc283890517f619bc06883ae84bb2db411c8b21115620020fbcb6d120a1fec45540e5966a2e3a054c2b10542097425485c501ca02a45be404383ae2d945b8837d06f60e7c1b98043073e075c5b68b65120a17445b688aa80870ebc5b68043019603445b1860318322dcc58f81f70cde306a626cb6d0fae2c7a625cae716e531263198c4190b61e744a945d18ba22db261fcb7312122c4c5344c3d96e6102461dcb13088530ce5b88c2f897612a2614c41105e130967a283ea882b034420a425f84be0eba611cb6d084209840e187fa983f2db448585ff08bd3076144828116f9306e3fb88ad100130665b68909162e1f5a60ac0d104a5304e2cd8318982324245b94c0f818203ca606c1d30521206e2f1881a98171db43b04c05855e1072601c161027e1d92600c3e107712fee06787ec97f322b43fd4bf78186031c1294bf58b1e22225f8cea71d5d2f96058817f15592e5e5f28b6d0ef22daa027cb6302262e5c2dc4047808e013c10b4bef9e5a2fae5a38f4107cd2fa602e8061042d017e029805f042d195e010801916ca0abc32b4be78cee2ff433c4a3f8eda28fa5ecc0970c062f625f2cf23073e3c92094cd351a6604a45858b6297c70cbc3f147d995ee1f625f0cecf17c63b42431c86307d126de4e789b6978b2d8c4eb85648fbf1f7c60b87dc930f1e2c3008986830f18b42f0878b1789060e0c1818704a50166109805904312f765b28df10ef637ec70849a78d52150c4d341c9807207240db4a9f95d62a7a5edca9f16d51946121865097b302b41228b6497ab0d7c290850e8ebb1bb4545875d18421d825e8c0c109812f3e3b486eb0ec506a65b28aa50352264a2a4c54916c911ee5b286010f4611ea5e6c919123a09825e2c91d0c02176a5d9c19d001a00d45d94bc3806a0c62528c4b914a119fe70b867f1be237ea5dfc27b174a09ca5ddc9f111ba29222b9c57316c52ede58986ca976b031c3f34bb384a619f43f34bb18b5a2ebe38b859701ed2ea616487f305211c2645a831e89371c5c38444959f663ed424a849a974f2da418e8bdd063519765b484bb0cb92e465c88ba389762da25c6c49d051e29945c64ba18a863e521c6cbdd0719191e2f482908c8b191c3228260956f2adc2aa4b9f812e1f525cdc9cf0fa92e6642e864897232e445b44b95949630645224b93907e17b43394b9191ee00ec3684b8f8f262bac56c465d8cba2da25c6c00305212e2e5b482e70d912e26454881084772d9411d8b9f046d2e1e1498212970b052c2254b8396d200ec5c0c3d316b12dee545831296f3273c3614b7783f21f825bac9f116262b625b7c38d0722020c16d8252809b0bfc026810c82e3191c2494139827207140b84b679d763b6c753883296c30f141b183ae92c718e44b14b5f96e62d145b6891b0d2d2d7658a869a96b703045394a3990b228e2371c69f0dc52d665b482e709760c62035c21300d6085a5abcb6905c21f8a5aac5af05c9047e08f812116f92d4e42f894296a329e4255458996e6146c2c4469383f20abc3494b4f89760d625a6c2e30891295e28e8a5696970fd44d44ad583f2216c11d4ad3853e0a42443cb6b15d62a8a3fccb6b153a1fe22c7cad3110d0fa656a8ad307d10c86190858e87cf2b4c1f3485587de21521f1c9e507c5001e1f789e505a2001c76243a193ca0e82396c3ef05a21cb471443b593ca0ed243bc9e510ed0cc61f7833085a70fbc16940b787de02da2c0c2d113ca0fbc2c08f12866b0fbc4f282d1066920b61f782d110591b5e1f782d10dad1d6e16889e507de1d6a1c2c2d107de27941c28eea85870b441f782c28ee70fbc168877296930b441f7872d1c450ea61f782d107510dc61f782d106e103fe1f782d101fd17ce1f782d10be637f2435c00b10d51d1619087448a3f0c8428f485186422142354c3210d51222e56a888a91132b5444443eb95a60faa1f6cad31e960fb25a3cad51f05150e56a8f84858318ac31782608267150c26b83e5058204ca0c8c15f0fdd06360c6819104a52d165898b6c96872dc425d827509522d0606780d10f3d2cfe0cd819d04a52cf63028e1496772d8c09185a30dc92c9e38e85990eda2c9a59cc29111ba)) (q (ReplayFast.packedGroup 6 0x1e7c59f84a8839f073c1058b9499e3146c173840308a5093e703824f1c11261615780cb130908760e8821d172933be5b688a3172a08742ef4ced92122db2675c3e1016a0ec2674c4bf0955339e5b88403116133961308bcd102105060a581409613194411e437186e203366798cf5161203345b14ca79bce37ec6534ce3839a08145ca4ce18b5e276c4794cdf95fe3b1a66ec51b080616245e9850c934f30944d349ed897a27b240fce1f103d08560a7821486e30dc407f8b0b1a3d336e3cf84b099b32d9437b8a8b03a5335e5b8840312f533565b884bb080612c2669c189098a12aa480c19312010d5e1ab8554986b07e44078574948f291c61a8a4899a3063c0cb8430999f0f6c1df83b0999b062c0c2843092ab2d94433895499970a140f282c687230ba4173839085fb0b8c17e8bb908a530ae1de8c2a8dff3b3c37f8ed099930d447088e26872f3b3c1cb8ed09987330c34d4cc7865e0c7254fc1d704f50e4654f8b6a82930524225405d871201741c8435191160d421f1c88b07c50dd6445837490eb222c43a42f991160be219ac88b06690e164458384998b2dac575865a9987309c34c4ba397462dc2660c79f097612ca65fc2ad04e532f606480550fcd32ee0658629131532e65b98aeb12121f3a4eac4e30b9111de5b9891108ed016e5b1805b13a9084e0a8828513ce020c1094cb796e62cd448d869a996b053c244845093ef385433f877b13ed2dde13b85bf16ed32ce2978212996312fc502844b081310245b84c0b8b4e302a657cb71098a06242544ba595e62e944e44cad96da227c4b585d0995716bc42f81a699533b3c4818ed0994f1814708498b9316219c5b14ca5919216b44734ca39482310c5214ca18b4e327e48188e8993b3e7422e4c9b802e00442184c9990ce1bdc3f248979f723eec3268f89112d0e067d98fb514ce0e0223dc1f908f5325e503898e992b26643b04c938de6130a648c0970a05323e2d3876d0ebd233e46787008c8f191c5b5476b8ed61dbc21b4c8d800a0a425a9cb350f262d4a645c08501e532263b685951659117e5b6842d189a17ec22f4c8784860862642c219042a213c046867280db01b42294c838e3218722b2c5ff0ac9320642781f904f531fe5b68b6b085e17a462646478c8e10ba5f2c5a917c9313e5b5896b189d277e07e81030e261b5437889de8caf024c32b4241848e09045be415b96ca090c0ad823a98fb1e543cb826098f71b643f487690e2131e60fc885b08e923d637a86cc8d6f2dcc492869a8cf319e45fe88f48d631ac435b85ba911738d44278e32816f222c05b8bc91b5502de05b8dc2979336d46db8bc91b450e067d983811f69277e45c89de98ef0d7c4d44c6190ce318263aca5516d623742f4842e98e70a1406581890f9931c654685c498df0764209819098db2a3426c8a488353180c0d448c583f209fc2ba81d7118931ae3018aa498d30ee41e683bf16f90bb617687f698cf2da425d82dd063126fe20789be94d3062c53444cb89962dca31bc6370c76098261cc5e30bb520065b687d518722002632c2d5139e0eda631c2d513b60eb4630c0cb16c502b61478651010e011e02f8be9008e02b262fc19304fd31765b483c105ce00aa145c0c1051616fa62dc1f9055e27843af45bf8b7e09da62cc7f507970f2c5b44c57850a279c13a4c558b5e2f92480c1d71201314e312883498a31da436d8736915b22b45b64925924a2db2627c8930ff131365b6842d052230f645187fa98570f1c5be4c15850e030413a4c0587820eda5f2c867059519e62f4869f0cf12f5e208841315d92e765b189db14fd2e3e10c8b9d04352e360658a9296bf165c33d438f96d60e3c5ce839090e709d45d5827a90db21cc4368e071c1237fc6f98bd71be105ee33a817b0ce52d1e14381e504fd17c654585f096772dcc34a8c2b0d31222659a82748b1f058c0a383768a87163c2a143ed87da150a1d0c3ed11110d461a883a086630cc46e1488b816e37122a1c54311150f9e2a18f9687870f9c7948f42876b0ed44f283c31d712cce1da8eb495ff0ed475943e787ce2d1a1f5cf4707d52bb60678c148367166c0d94629819a18a45b14643819a190c5b14641819a19045b14ad7850e279c13c4ad3850e03040c9890092c724142f2896295a3106461e48c396d614bc4614ac18a7e2d7a54ec11916752a6e1498ad694d302c456048f795da2dc2471ca6916e5236e5998b72917712ec5b848b7924222da3c8c7910bca22ea458c8e316e1208e2998afe8d8701545f2449b8b52126a252c91d12c50e5e47c86ff12062b4a1c0c49f17190df60ea8b6b040e2a7454d437b91ee2da21b9c90f11b50c9e4588b7086470234191426b85d20c9a12fc855104508de2f186010949044e5b18093022507de6028b64822b2b445b2410f8df61bdc11e80e5855e2d92032cb130d3101865b181151756043a021c04305aa2db41bd837300ca010c0308b6c80cb273c1d940618196276c5b1405195d61a5a021c381073e0174028804300ca2fa4030837307020dec1be80e504ce09ac5a18b6881cb2fec5b68b710d860ebc0fb8b7116da2e3c204879f033a09d40728b1283ef2dcc284843511561fea030c06500862dc45b6838100ba01441b9806112122dcc2838bfb0cde03440fb406180860e040328be916e22db41be837b073e) (ReplayFast.packedGroup 6 0x15ca6d9c8a311262032698cb65163e180c43386f7022932a676d8d308e571cac70847838b6203da097cd35025e34ca2c2c51f06420aac3c183a70b0a0d6a450c2b504fd1cae3bd8df289d732a41f1449d9f663ed42dd849f093a1caa0c1c18304e9059e52988a114950596275816702c936c6096812302562ce26d7c3e71f5536b62cd86729953346c41849f99d9e3b4465489f897c3229c59146a594b61a920a6c14d0ce52d9e6988be116cd36a615289e704fd369e5ee86051c21369671583749b4307944394c9d993a118c22745fd9b7e34b210bc241042d17962f285fc9b3f3b646984d9d865e15da1a4c34904812f2e0f481eb04a526267808f168bfb1e2c2fe438193120e0211acbcb0469366e3038de69a37181c415483790660e5c41b4c0d9db234c47804259828a3032002c259000a2ea25eecde71be22f746fd8d1a9b33389c1a84d978c0e379c6fd407b80f61fb26cacd0916c63474585882c9b2714ac5be47738ee60f8a606c1b11819354614281e51aa1363e24e849f051d271e06589c6970b216c53549b78ed21b6c39a48bd91f226da058c055016222f23e6c0b3050e1f3257cc51d17092bd657c8af516fd1e462ff87909b1b0f344054d8b8a2a205a6c4c833106d175e0e881cd0bad1e263c4878b04c1361e32c8a4a9b0b2da41e4831898b30ec42778c5899bb2dcc1af8cdc80e309cc03882749b07305c3af4d6d914635b23c0c8610f0103960f3878d01ca09ca338c1610ce11a2e343868b08b53606066875b1e1e1de44314d7f81260a3a6bec5af0be135ee15780cb04e535e62cc86a10ab535de60e827e9aeb304c3394c9796da276c64b4d7386060a442d187849ae30f045c54d6f93b2272c2ac4d6d94ca290a6b5c8a111f223a26b4c8a30bbd359e3b486d90e712c465b6896f162135963cd8c389ac71bb45338a469ac3032c27c4d5f8eda16643994d5d94ca20326adc6330c4e13e45b14d459b4635120a6c14d0ced35660f3879d04ea0a126abc3dd077a0ec26aac3d5137a0eba6a9c9bd0ce511fe2d6847e9873180461c4d51856a0e6a6a7c241047935161618d449a9b10b42f4866c9a9724144d64d4987aa26f41d84d4781a2279a445c51f0f06222a6a2c7ad0c0d2a660918a98952f178c54b4d43911e229c408477d989e191a3bbc7770efa0a426a0c88f116d34fe5a2853f0d3134f65b1885f1a45096670382591c11301e3718a9d0b461a4660386909a77167c1304d3993a626d269bc13f02c21d7a4b2cb7306be2592686c3f9032a0a4253dcd0d076d012629b8a7a806300c40244d0f827e19c2531ca5d14c62dfa422c84516d9318e4e78c629a17223c5ed4c8394ca0a424fcc8f9052127960a28290912f0f741dc484591562112445c2ab0b0a27e2422cb6d13b61dd63018b1f100114467ce8fa7112d0fbe422858487d32dcc2888537102d0b462998ae70895033668580cd1906222c1f489e505a20fbc3ba8f3c8707320c0668382906f342c41b40079906033444580068e5b0334641872c90ff342c43f45939a16164a2c0cd0b019a320c4458580905b0334641882c8daf033464186d68eb7342c64180cd11161d6a161c0cd05851dce0668c830ee52d260668c8316910ea60668c83075103fe06680fe8c0f320c30345f3990603342f9486b990621aa005cc83001637646f742ab9a1e0aaa2c2cd0f0b0934c66858eee9a5f320c6eb4d2d99063752695cd0b1de102863f1802b014219425e9ca8111d10756540842d0522075440247e79156292a024c0490fcd14365b9850d17a6141a5d6c3af175a0eda694c3e101960eb2192c3250fc5267e3768a55148d03260178430806f1fa44cf402f806e03240174d27806e32f2692c7bb0759348e5b1862513b625d454c438596d20f244a343359906342c0668335106e34441c24d218c0a37c268dce131bba20aa68ccae701122daa47ec5af0cc623f212ac25516f920be4178350863f2da414783f105ae0c7a68bc14b196534565b189d716a9344e5b9891100a134465f08eba9a1f2db48028b21200d342e7728d0b1dca2db44868ee69a172dac1b18ee68cff380433f4cd98e42217c41a425984b2095c1474c839b96079c6e64b3d96ca37cc6ff8b3c987b10246414bb981820f241d7458996e60d7c2c441df99c62ee45b98c3d043a077c1b687f883bf2ee45b98cd903be1474283840316e1341616a8590977330f45b58d0512122db2227c4531772113a683c651061d3416671821d0ff230f65b88b6d11462e5461e8b7319e22da261ecc3d1a0e342c5b688a3172a04ac09188dd14ca14bc0678d0516d1343619487e29a1724946778b630195341e61e8b6d1146087468389250ff60b542774d07987a0c245b44d0585ce0c2425d80d10f3e114a4d3cf31134d340e5d08faa9a03231c4648260987b338c10e8c3d16d62db448287f8987b2dc461e8b7316d233c45ca88a316d933c6095812311ba299425d8cf099ff166c18c4bc387a62f0a67dc2af19eb2fdc13c42bf85ce0afa495c18b125530f65b48c3d09762dc261eccfb1342087467a8c3d16d933f641883e299f733ec5ca88a316d919765b4828f0076197267dccf50d322da4095812311ba299467d8cf708062dc267dccf5043a338c3fc4cf98346098267bc2e70a36114a67ac91b16d933ce17387e2976318c44648bb08417)))) (q (q (q (ReplayFast.packedGroup 6 0x10b21a5c14d09cd0d26121824506920d2c1a9828e9043110413084931041397e25e814886330e2418c808d1b59397602e86c896eb2ba448d8b749c03214c430834695bf136c56f468982a21a221c6c08717d20e4a1c5cb6b071a0e2a4fbcde5167a38044fb4da79516369a72dc6290759396616a89d307651cae5b182530f76015c026435186e221546d585fd1bce17cc39583509caf2dc40c084bd1b1939561e28de280b72d8c1f080cb00b5394e26a84aa963737cc58d4a6394c63eca728c9db0bf2259a727c40908061f3a5c3c07f170d393665e82528beb2dc41fd895e82831e7c0a045db8bea176a725c00d07e6020c3f647d796da274c3eb4e49812e1a3c0864b5d96e61e745ae4b5996d20f045ac4d658f3a1a6a690cb73162632da5c0cb8116d117de58a85f70fc91f863f08b7083f708240fd887295df24245b64607850e075c577435186e221546d585fd0ffe181c6b28ddd0dae0d44690882e959f13145674e4785aa0f844ba4e45967e1f32244c14f0912113269cc1930955011e710804686b7217c4a9429789720a5c1ad4b8782a22e1a367cb7308821b3a47ac9051a7101b6036844a84af110447a4211829e095c108478f87be14f43c74d2588fa00da296c4311a490af629682bc9c871b8c5f34e418b26220271fc9cf1a0226d23ecca770fb138f61ea877c9c7709243884e398bc62f9a71bc4b706830d042bb424796ca077429b8247047138d61e484311bc52a965528992856f1c546af42a385460ada3b3ca3f0ecd2e264f98b889c672f2c4e247758eea2db2588cb6d163e2c426b4cb6d085a35a4148447796e61e4c59a84769c632dcc3c98aeb0d29011e3288047051d1b3e58986f88283094c367814098a7210c6294c1b96e61e7460d4e2f832612ca028cb730f2601425dbcb7312122eda716c4e30b92064a712c4bf09611b360cb8e248b971b342e5815308a1362e2078d8a9c573f1435441618b32156c0b08b2c8a7714ec29a86c4808f0214023459d8b3a0982714c5ff0fa9389e42e82f4968f02cc5a3406f829e18d4037845094f329e42584e218486388252eca5d1f6534961f08d249c4b063c1294e2385aa2882710c14f0c692d1e0c982b5168d387620184b09c3724245b646958d2e311c34a4e119c220dd270cc9e718bd344e5b98b351a25385e76e887e9a8733f43bd8d4294e7350c416877b19f91f862018c3282ef19240bb87e08fbb17ec3ee41b5816629ca0bbc1770369383e1e48bac8c97042c3254e0d8a3a079428347d78c061f5a603cc070521373e1fa8dce9c1707e42ba4a498f3a1f3a0e9cb730f1a32e20daca4903a606d41484d8d880a12a25e2c28513ce21ca4f0c9e117890d6e2958d8c85570aac1ad4c318fae30c43054e058b5a1102701c53315d614322b1cb6510b61e1c2b14dfd8a3a14325eac1dd17a937e645589db164537de2d786628e3f217c38f87210c6e15926fac92b095137be08c8c068bdf18fc2f743eb9e5a0faa6f6c2ad153d0b2616487429bc702d4600428b83120a2a2c5cb331d8d158e5b286eb0fd2162a21acb13086a158a6e1c7bb1801001e3a18006975706246658bab1b8537863908de104c123ae2d3890311d537862d6885b05952e264478b8891430a144504ddf8a662b9c28347e7819e03443378cae879f2c4c3f3437986f20f3a6d3c6f71b4d34de650829098131bb452149839146328a450cbf70f890f365fb88a0842f34dc14840ed879a03b410b458b8b1630244c14ddb98622c425f9c96517e6158a6ecc46d08c614126ebc0ff0ffd37562fc869c9ba73b746964dd186be373e1e08bac8ac70d7c2b14dc194aa19626c5c5351b1535465b185af10ce2e72274c17d1aa105960b284e89b4f2c7c4558ca29acb37746f288291b4d356e78e8f308b0b3ee42c24d439bba1b5c67e8d211635200e4b78802869f14d428a850a869309041a783489a570494085864684b718ac6b242559c0e382412d82548eef36d43bb8db68dbb1b743884bb38b461d7a109c015001a084a4efc1e5182921de08487a113bd21d6008800f17650ed643a83b485f30be41da43a790ea21da155c2ab074d0de6155837890ff34ac43f4d2f9a563c1a696cd2b1e090cc61988d2e816f02dc69743759c5a0dd2693cdc11a5907560ea8b6a8417082c5b84c39921630e2072c79301c9334e4f98d42993b190c6ad4bc397862da262dccd316e126fe4df8b7096a718fc5a94bdd93aa2dc2569c2ad18b5269e0eb8ad28bcb244c2f24831993a3e720d9c15303651e663cc89f50dea172a395c72b17b90f8e41883e289333c6c4d34497892e1264213479b96ca1e6c300885b0a912e6604a8252815f01fc0574a6394c63ed25a4cb650c062e624e2c51d0a0d26561f0895085d70bac3fb415d81060572047c601132901ee047807a8fb327143ec4b1b96920f8a0bfc17f1a4d297652e8fb48f032c6c3c04ca79c2220ba395c72b194d37360ac855a86930d243284db3885a23746d98290980f2d8c0918c068e5b0d7c18443518e5a0d426e5c8dd14952a7e1428a9e9b933c0c7868f169b8f00046e2c62d0c6209826e1c28503ca09ea6dfc3c507ea0eba30fc5f90c3d26160eb89848d232d8c37186910dc928b67da85bb145a2c426dec607105136ee4e78ca4906320b4302883091170d7c60243218d520c844454db98bfe) (ReplayFast.packedGroup 6 0x1c7e2048a8d08c6292a233c4090df6119c522456f94aa1bb42b7447396c6274c42f8df913c216bc46488c70bfe1c7c23982609db3241476c8b6a984f309c5b94ed99236247c4b646578cae2d924f2ca8d09c6290c451872113c9051e0a388f09daf27c40b34ed596e213642e24ed38c06274c23e4ed1852200dc2fd87e49d9f0b544e9888a9c5324747144a5990ba2962766cb730a7e163216cc2d905d5197e32f8b2c8c3f17a430f4ecb96e61e946904ec588123482760c85f1bdd20be4168605105d25f64be8b629d7f023473e4271819e09c4068879f16e1321e0a78c869d7b30243768e6508a53ae6299851d06993ade0a982ee91832da41e9803f11813ad625d84e3096519d63f183d5063a166c2bb867496932d943ce8b4884e309c46178b689d671104613461f8d3e25bc30f4cab8256048c0968b6d163e35a2486c909121a1f6a617cc2f16e106460a58190842f32ac10b4ead96c6217c31f89e09d571c642e242e58cc60b940b18290895f0fec257448d8976123226ec8c709b901660a580171796147402c4ea983162a1a752cb630c7e275c3314ea396e2064c5ee44e582a605442724e9f852228fc0a387609c3b2dc425d8e1c9bb70fd41e08dda9d3b14cc297851d16d624441a64e9b8eda167c3b04973914625cc3fd4e838b461db4214478f8562137c3c74b6192122d845b54c0994ce3022730c1e703e225524b3cb7303422c7c40b81f116c9202e2fd896f12cd11865b68603163e11821aacb630b5e276c433860306a9125e48d8c26823f125c08f428d851a202a726c261114a3392618cc3116d909de0fc885b04ed392e5b6842d113e24142e845a190ee09822cac43118c503de2ca85a101ed38ce2d688c90c621c5c2cb80f69bb7032c6004cbf84e632fc6ed4235846a1d42280c1e70a01376e0fc8b9d16c9309e5898065184e1a6a580c339066e04322a5c40912f51406280869a82830b7c0a0426b84d6208c2a58b0092ef2db42fd896f162e24246ed8c1887170d1c4bb838a9b6f1ac453144cb83422c7c2658b6499a338b45b84cb596e2104c2e24b2199a2174a239c5af151611ca34ac53f0d2927164de85e31c85122665a8bdf09111f6e4e28b7283432c845b64179834205e43ed4db596c6189c4e98572933716c42d7899b02192f1e04b8e6116d90cc61988db5016e0b4c6c88bc71b6d03b61df80ec8b971c6c2e54dfd9bfa2dca34ac69516e538660608e189143075c4504165951a05926d4c2811b51295e0ee8a568e571cac5b143a9881e3a0a04fc09f16d10d461d4835084af03f412b4e278d9a3932467ce3316e51c7e38f8b62919b233446743b3939e0eca56fcadf16e107ae0f58e4a9a7334e45b8435b8c4a0d6a6c5cd8b16e5242e7138b62811f242c0474bf397e62dca6c6cd8d16e11e065448780869f0d3c5b94d2b825634aa2c6cb730b1a14123efc7df16c916ce2d98b729c9307e472447d9909a1f62057c1db015d096e485825a8f23242c3c842c5858a3c8a74bcb690782105a032c06516e52f0646e829111462e522eec1511781176e2ee85da978313341ac4ba396e217145e084b084db09b474b8b71080a2e8c2584e99897600aa250c4bb09610af614482bc84db3a5c5b8826d1d3e2da2136c0c101963a5c1368643019e03441d583a516c62dc4546899117ce3a642508e990e32267474d85af1d3a2da2750cb711d3f10144584e9d8e1e0b743718d6b0fc53a6e5b8840505353a665b88ba31b193a5e06780d11746082a74ac8431ced3a4e36d87109d232dc425d820a9d1f27c40324e8d908605326b2c69f17cd2f8e6018290968b35945b94abf957e0a42513cb6d163e289a3e1c29f0f852b0636d82ee8dfb28fc1834695968a2b04622869a88472cfc2e2434d8d2a2dca192c4230ff50a6e5b88b69097612c410582dd064a1c32136c26d16d202341d583a516d60b9c308417396c61a7c0b9837684db2dc406780d10f3e178c2f68d0104da178c680829b15da0b745b4426d918e26640468e89074a2e8c1368be3096109b60658b630b5e0a6c5768b69133a0eac1d28ba3151630cc38682dd00561bf4131826d115a1f8c5b2830f11d20d343284e8b880a30ca744cba311b13a1e427884304f11a2629782df0d111cae1f0872a9d0b183c14843b385aa276c34683b29d0714fc5ea42c59e4a2e5c16248f9913e23a447c87e29d032d8c37182910bf20dda04fcb6b05c22d5c04f838e9cff2dac17388c281f703ec079408196d60f14040838885db0b641764e19850e386273ecb6b0a420d7c1c44e7b83ba090410c4c1b98362dca73cc8430e2a2c9a73bc71518a12c265848b649ceb2dcc59a891b1837306c6228b189ce722e45b94e718f262ba43e744a796e2063c20d84a69cdf2dc425d840311b133ce5b689cf162622ac48d89e294932dcc58a8a48840f2da425d8cf283a3074410388e89cdb12fc2544e479c8e2db2735c55b0cf619d404683d5071125fe38c84a88b7316e417f8b6d012e0b5458b891b0fa925de4bb897f16fd39a64258d6694e72a3466a42c994e60b2467e4e678afa0982670ca8b19c116065b9878d162a110a066c58110c603343bc8ef89ccb2a2c6514e63885a1fea16bc2d705d917465b689cf0ba139864e7855297d72e7c2dc44dd939e13725bccf2f17d5139e5bc8b6c88c3274c23043538e1e)) (q (ReplayFast.packedGroup 6 0x37641b68a3710f50d3e1b5836916da211459f8cbb16c621cc6ab834f183910ae5b282af08560da459f8d609da7276c5b64ec9947628dc76487d49d9b37c468d4ec993e22dcc1b6840908da0b326facdf516e1384e04b85ff0c022d8c5b282af03e21d426fac4c51be9118e736846319d12f7e2288bdf089937ae5b28df30c0a37ec70840ff81fe17f46938bc91bad37a664c8f0690d721ac7824b3d9a86374416a880116d50be6414888d10da2cf417c49e589b22792696cedf1a5934be76f8d2e90ff3b7c43f4b339dba34ba43ccb3310f1379e5998ec895ff2bfc43c43759c260dd26ccce131b310cc61988dea80170cc400540b7816e37a2446c0b71bd520a605b800a87070e0c414482b870620aa1b8c3831bcd097e1b8825e90ab0dc442a40ff81fe097a078c4bf151a12c2076c0f101d920be446826086a30d444174eb39e6e2dc20d5c4090355172e2e58b7098a7340477a414982922da238dc71b18a53a3e78c8b729c9b3acc5b9497992f22dc248fc91f16e5392e0848efe9c6f340472649c58c722712624cb35189105d60ba8b6c831f27f47664143831e050a23cc71308f104460888b709c533a3c5b9489b9232226a423c01f108d2d867758b7283b33b4c5b6419183b206424eac9d516e125ce4b98b6c94af04b472549679626259a3f3c91b16c1125e24b8b7287fb0ff452b415d8fce2dc2062c0c502b9330e6618b72952f031c0ce8030922f245c54b4b8996da274c71445018812140202cc00f00b1241e71b8b688cc7241c5c4408f8f16023a10bc663042d3cee3538c0e8aa7154c5b64f37832622fa79ac9f10b013c164368f049e630d7459f42f99b4a0be2782cf0505f1326607f885492832dac1fa895c8c8b2d946f986051bfd095e3018b1f1931040e3c381030e361b4c12b4171966a20f43c389410afa05c459a879d162a191404e89fb0d351fae3f5861e9e5f0b8c2bb4f0996da22ac1924e5b8a6614742d94b1b92122db2014c029051d1b5e36b8b1a8ad315a45b6415d86c205720bac96f02ea30c20d5c3fb0356123a6f0c48b089d18365f68de10f3d172e2628f08813b1c54315862f088218345b6809d0a3a1bcc5b487a516e238745468b7b0b962a52320ca8b18151836317864116d62db44848b690c66339c455862516c60274306862b0c5e09845b48b71080630bc000836b167d183672d840b0c1a2fac40946418c6619041af830916d107ae00981ea835706ac1e74ecd8de62dea0eacb6d1156278c5b58c4d03aa23a4687c13d1a1d38860ee8e209a870f241d849bb828e26ea5f5ca8b191e0c0c1484af996d22dac173835f1cb90bfe17f82d517d510362068af89637350c58d4de196d20b9c5e14cb385ba02625e5c015001a2f2c5c34c559516378204ecb1316d9024604e844a80fb01f4048836103de2fea042c02100320a1c328808503ae0c3a4b1cc7d12c51fbe5b983f312d91c8e0c9819f18a9055646c84b10e462a340a241438286055420d87ee8ecf048c085885b0dee1d9a5b3cecd16e5051e0a388e68c1b0b545b6856b115613d430644af96ce367a088c4db095d00b60448cb2805300a401681109e5724945b94f298c8618cc1394f27802600341fa83088847108c5b84e7f8dee3992654c5210a1f103c28748339b3e32a468888329bc70f246f1495d96d60f4c73f42b396ca219c37882b283632d8c0d8895d05212e7e5b189d305e92a5e3d18a968fdb03145cf87ec9ce32c4c738461196d6020c3084f218a66146c2d94eb58c262db26dcc1931d6925e63cf89789a2736e45b14b938c662e4a23bcb7308ee311c6894f1f88822dca629c7a510be314a78ccb170a321a6a78acc8f182e302a74bc84f107a09e235ac1a11626163209dcd351a6604a435a8396826f04ec09b842888f31bc423c47f18fe209245b24149899a2dac173814907823a5c1fa8e5c9bfb2dc45b984031bf93b362078ecc9e270b8c1474f11949e0d1a356cb650a7e1ab201cc11d007203ca787c5a30b8d1a762d7869c9c330ad470c4f0b879233aa645c11b1915026e5b4803f098a0f2404d4f09925612aa783cda30f5a3bca782c9f71b493b1e3198d5283070a140c1419587f2065451f46e7897e1b9a6a2c96f1ca1247e482891f16d614842844c9399262082423c019004202b241dc54f06b50dfe6a2882a843720ec4238b7e84332d9400d82431612019c10c837f04351f0e4548ce4858b1f0c1624ca58b2e2cb25cdc8ab1516329243dcb6d11562e6a43cc87910f634447634b5596aa2d8a116cb1f13063b42115c22b045a0432670c8ab19c13bfe4eb88a71a02239a62aca8b18a91ffe1b887fe9dfb180c34ec9db0d393bee5b884c509593bd66e88b689de736ac2fe4e399b4e2db220fc41f1f6534fe4de862d1c7133b66768d3e9de310242078b948a5b34a41b4852c9ddf2a347554eed924a246c6944eeb93e234824a0c85b1281240e1488903040d05065b5814111853ba64558b6c9dcf06240658d5918e62d922bfc6e30afd3b9615082b116f93b8e5468c5a9dc32da41e48c669db7075c14382789d333a645b442fd85fa19422e5c403091612ec2e5489b939e22943ea488d913622346724e158eda171a6ffcdff1c290016097800498f71bac63d42f596c6219c17a47678e2a1d9a54cc409095129166ee86050ee5278608581191531) (ReplayFast.packedGroup 6 0x171261bcb6516da39d47378b688e5f16c439744ad897e12b2485c6010fa91cbe5b1863f121505a60b4872e972716943508efc849f3aec68f824f06f523b64de8b928d6336dc35986b08e032dcc1af87008a5309c418444b991d230dc47643d7897214a41eb828c8ee7367c3b984ae9a5f12ec7174d1189762da22fbc0370bed0206040879e822312ec0884b2582760f8a127cd890fe2093c5924b33966634446974d859a6a1aec69947739a3e1dca266c03f099a0b746c246818d02206a3b9c13b0ee5381e7588ec3095d1fc670487f11c0d1bfe085811913f1006e095812d13f1006600c801b0dfd39265b989f11ce126067538d60872f26041cb4945928a392407a4e139c262362259c4db081e12ca0e2c1c5139a15aa215cb1f0c0210aa259c18109653b262168c309cff10c41fe440b8816352272fcb73162632e270bcb7313e213d47384b3d9b7a2cf2419c8331e0136ae09e829081ff36ac07f494596ca2c7c4a24b859be62e145b24343880630ba01dcb69068600ea3abcb7103262db45b48b71116217245468757091d384e38f84aa9bdb09c43964de7855a09c413f4b758f262cd45ba4dd99b3637aa6e5c0171b9d20b64168ca69b870f046e14d619d5e2b7a15bc40316d212ec15b4b859b362e126a3cd9b1b7904fe4f18dca827b04fc09e4d2d875a09c256fcde71a5929be5b88bf915bd146e5b8840314dd105e5b482e7082e351a09ec13d0cf50e265b582e70a360e22690ce1f04e1324675387ad06692d5642f8b5497c31a0c49b46b986be0f046004029809a00a2275cb651be6181427541ad81e206b2358c6b10b761ae45314b859bf62cf63028cc895f316cc50a8b94944f10246904979914e051a4a6ce831ad1003e5b88013001e06144bc47018a361432285c50b16d5185e38a8b84873b0bec190437b8ffe346c67e8ebb1b1204ec19a41098212339c5b442b796d22dac28d83c115f107565b689db144d07165b48ce7021106fe758875883770dec5b64109821200045b481e5081e30bc70e8b3f06d611b44f741098202042420181c5037e100c0dd41bf837e13d45b641bf8202041c08488210196229c4fd8a8b0aa22d940f882af000220446298b6916d62db46578b1316f61bec37681bf01962d941578bb919222cf20dfce87037e318c6aa85530c2e075404b85a7011a23a41ce894d167e027427c41bf83e2032c1578e8716da13f41b58705167e182c27c8e6d056e10b20ddcb690002229c4fd8a8b037e06ec5b68b1316f630bc3768b3f13760dac6314551962a154230bca8b16da0c942a98b7b079e1bb426744f796da2c4c64b41c596c607144ed8b6c838b041c5458b630b5e392c08088a70c2e100c0008be111d207145b48c2f0e3213dc000836b167d13de5dc81dd167e033c3878309075e2dac1ea85e70aa613dc0e880970e021b8c5fd86871ac136ee3a38b269b5b025459f4515962a39fa287c5150a1d36665b189d30c7e2174635407b8186078c03d4d7f96ca35fc584421796c616bc10b8b549b272d8c31286e48967131425946ff8dfe2da243fce171a2221fa6c5c0bb169500ee1e4803a87ff094c1ff814b06b1085612182149a5b374c6968d119a223b0a6b0c08d17cd2e9e5b484bb040e2e9c45a8dac9a8f094c3cf8e5e9a4f2d4c5b14ca996d20cf47974c83951a12c25e4c189050a09fa450c18911412e8e312867889db16642764b91852228fc2cc8a810d76171a51dc85f0e2a35ca519c1f910be09ca250c3fb09b212824f9c1530dbe146c15f434997220d245b442fd848a1a0c17e45258a4a364a4afc27b1a8e15d249bc3fb089d17f65218c091905097e12f85fd1a4e2f243ff480381960ad4139437b939e26ea01dc03b06f51d46492806516d91c8e6de8cc91b321ab63028ecc8a170f14461450596c6347458582c281ff17f40e580fe82fb05f46f644f796da17e4401434f8b6213c20f9c1f30d59067e4f18c4c8147028c1a789f116e6067c23684711c262db20cfc0a305322dc44f88b73081217140cf8369167d067e1a780a313e22dcc2048b6d0c022d9429f82cc8147028c5b88a3b14661024477819f09b236ec5b6419f974627c45b9819f1cde2da20cfc8ef16e227c42048a791d561714051834f147a28cc74d875103362d945b685fb033e0a4427b82950fdd13de52b8b6a833f26dc098870e814727c45b8834f0ea22d946b088ef052a2dcc204895f13ea27cc62a85ad09ee067c391819b126e2d8c21881f918c22eb41d680a307ca2da40f28d8b1bb209e476484b089ef10244f88b730b8a11b43a88b6512be07944f88b73069e28f44fa8a3313e61024282850b16da180465d88ef18aa13dc2d68ca89d9312dc60e4d618c022db2654c1f909e11d464f88b730812257c1a78097147a28cc29f81f10a0a2db41b4836b084611c470988ef0b5a13c40fc87d10ea12b56138827e946f14fc0ee8ca88db72db44ed8800869f27c41a78a3b146e10245b88b6d16e617140ce819b0862318c400896d16d516363ff8d1a88572db448e887a869f2da44f88b7303ca10245b884db069e1c544f88b731bb211b42c68b6b06da11c451d8a3d146e310c5b6860b12de25ac51f8beb0c822b5421686db0fe21c421a7c9f116e23b245b98dd91da62d8c238842b13e22dcc6ec840908da16345b58b7109ae13441a789f116e6))) (q (q (ReplayFast.packedGroup 6 0x105c053884316d62da417383c109760fec1ac8c13029613941fd827107ee06747364417951612ec38a83c104e2203c1848303191e0ec4492835d16da0b5459f8b131156186c6c343ff8a5e0f043448416814f029c5b8439d90722fd45f78863113a3e44288839c858b29f437240a796d20b145b484bb16d60b9c05080a707fe17045d8861116da2dac41ac52f05ce12ec3f788ab139e2a2c1e087e3015632845b185af0c4e23e474047ef962622ac545870d83563af2308c7a3081a14622e0ca8b06120f04492836106ba2db44328b3f11562c4c4f187fb0c361f8c10e8a4119421702053cb69014e2d92206c8a708190b1e14282c6881b11041a7ca8b0aa102865b480a116e20b165b583c101a2033c173852f09761e7c1ac814b07ea39720ddcf89037505ce5b181731ac906ee7c88d2f05f61aa41f78ed306f102865b58b6901422dc45b9840305ce12ec20687ef033a1f82050c0a116e1060e5f78b79172e20dc41c40e796d60d8430840a196d22dac05086891516039c2ee8183144e2db20c1c3c10d1214bc793841681cf060c0c4828516ca315c13b86f7069e3aa2050cb690e1a0b145b689eb10861c545b582e709760f041fd89370a5e039c3198b35189220d41ad8b8b0142075c0fc81bb16c5039e5b580e693d72dac17384bb078214bc4f58633144e11cc72e8c2f018a0d740ce820a93d722ac5898b6b10ca0c24793872d124a0d7478489e313d50b165b4870d07fe3be46d18d091b221ffc6ee8c911bca1eb46de8855016e27dc3028e111c3e1c8c4c0886d076a39d42c98b6d16d60f045458f9d1c3e1eb425d8f891df23aec6ee80a71156219462e82b7040e13ac65082c5093a381c4418f011ab60e847e28efd1a060fac7868f1693d71c5459f88bf0d36087440a8bea8377024c20e40e789760fec1ac814b07ee067425040ab923622ac589818f1516075c25d82af178e15d413c819d033602ac3cf81ab053234040dd40ab85ce14bc1ac806d08a612c40fe80ab047208f407381648f371bb454a470d96d212ec5b582e70a5e2d943868c490e2a185c42d8309078224945b68a8b10ca2c5c78a84850522227c47c87fb0b5a3ad43cd838707f6021c364470d96d2029c5b244818dee2a2c2d7886709e1029e25d8b6b05ce0af41e08b6d15161f8c5b5852f162e354443280a711561bdc650848f08a61b2414e85fc814f1f8c5b58c5d0a5e0fec49b84811cba021c1b0835d070e2cfc05389ea88b32c5c54588ab0dee110452643ff96d60f0425d82e707f624dc1ac814b095212c40ce845907ea1c3430883fe93d727ac2ba421391562c4c20481ab079e219432c41838a5e075c10981828c1f1afc307479b96ca1bdc545879b098500166ee8cfd000a1b5a648c8551e0d22465b98b17112122565b98b1719712246484869689330fbc1bc40199d763c3400c8b6c855722b448540199d5e26047618885112a2fd478088911b3e1d1400c86ff05560b1424c490b96da2c5c485480b920a202a635c517051912de5b884b71ca516166818fbd0d52220c5f78bf51f220f9c7d385849233274c635480b963e202a13ec0b304f905060a0825e88c32db448c846098d30f6c634459d958616722b4cb6d12d615a25f8c98113a1202e45589cf10152cce24a8fb890ff2fc459947dd97e221fa1ccc7dd052105a60ac8168872b324441c40bf872a0e645be40bb81762db405f89051dbe2dcc59a8e309dbf339c5b447d38fa21f4c3ea40bf96e22da405d8b6d017e1e4c51388b08eaf12ec25841d59106356c72541cb915607520a0c1cb1de502fe5b98757056e2dc205dcb6d16e202ec05f8793162624245758e4f11622da205fcb7319ce2da205dcb7116d602ec1b08ede81772dc47758b6b078a26a405d80bf028128264ed8a090ad53bf644e8e089b171e7c4584cdd9f220f9c66e82fb0e8a362a775cb6d1a623baa77ac42113b93bae5b68b65163e1e1c5b88eeb1dea24245758e4f11622da277acb7319ce2da2775cb63016a2dc45b589a906c23b7e5b4860d1161126624c83ee9dbb0fbc1bc4ed38a3e22745d085571f393b367c88cdc9ceb3a9c57f4e71914a28a244ac8851e2e2fd44388891184a1d1468182ab1f7a2252725cbf5184a38be4488d031c131d147de8d8b86f2225635483ee87873cb41e143e787ce2252697c3e71f592e865d0889499bb2e847d64c779e3a3cca442cf1b110921c678d8f32905320a4438486d905221b2005c00b10d91d167f8874490a33fc442843ef9fe20fba61bcb3516e507160e28b6c8f871f0c1304b938026362a3a8c75116e504460888b70944f100c5134b5596aa2d8a48fc91b123d2b960838e4a8be70dc42f9489b86ba234a11ac23516c912865728b7083e707cc5b241e989422dc20a1c1e902850e0e1b883828803226c5b641918802064252bc12314ad24f638c893c86e3097c1b8407986c201e2590c3fb09b634ba53fc85d0c4a2e4a4a2cb65163e25123abc75716e1252e2c988828eaf2db453f875708062dcc3c98c3e8eaf2dac1e28a7f0eae2db42018405080e3374724894b16ea24941d7469592362cd434a4a7f91622da23abcb6d16ca2c845b1885d13b61d5c53f4b2196ca2db46d38b6d186e31dc5b28787187e2da45908e0e98ef30dc5b580b516da31dc5b98e49124a26a263bcc3716d602d463b4db78812) (ReplayFast.packedGroup 6 0x3abc76184a1033a066c1b2897f15163ce44338bcf05923c046cf897713f10d9e3088f0105910d961fd8f391c3e37746848d1f05863c04164c557047614740f2846d090d093e75d8d89049e35144fc42c39d760b0a021c04316e10b0e7038d9f02761b5a11dcf8916da3c343bc888113a23c5c5fa8c2517de33720e2c8ff068d057e2d7870f192d03363798b3881570abc0eb815e800b34243ff8df11bba346c5b28ebb06f61fc43f989f91b120b240918004808702845b6890901562d8c2d789db038a2db40558d5116ca0ea40558b6300862ec40e8404381422db478680ab16c635445b28e1f1a12377468e8df31b462c2c16185c10c0a33f43bc8ebb10aa02dc64889f71b4a37946fd8ca70b1621ac73a87dd11023ac476184af10fe27445b489db0b5e242479c8c2507da010c47b8d910f5a13947818f1717de3a9c5458b13140e3f1428f80cd13f212ec1fd897f0e1d07165458b1311560c9450388e916d225ac1e0852f09760b9c3f78902815702845b689090476063c58980ab03ca04245b48dd1139e26f42738b9b126a0714130862d16ca0abc5b689cf11562c4c54580cb1d0e20d40a689f1027d02ae5b6823b11562c4c54580a112122da41b289cf09ce2e6c43d892f192608dc0b68b6511c6032c055436581960f041848f27082e0d745b28b3f117e15421abc36506ce2cfa11dcb69019608ec5b48b6d0142010c0b98b6901960c24793835d167e144211dcb65018a075c3578d7b033a2cfc1fa8bf911a62d9409981d707820af425d8c5d09621b44234846f047505ce11b887702b705cc6808d4080870f0429784bb07f60b9c6178b8b033a066c021808707ea0e4a082c1f91d0d02865b8815b020a2dac0508b6916da2d8c3128b7304e21cb423940a1820a2dac0ad8b7301422da46e881e516da09c44e7835716e607945f98da686af2d945b382af17922e6c73c8b6d11562a2c4e78b7303ca259421a84091cca04fc3798bcc82b7056c5b842ab8c4a217c344415b820a02841558b690d3a056c5b689f1151618cc5b589cf12360f3c189899f08e622ac58983c1178e2a2c5b281d7021e19640018e79194219442628b5682b72da408282ab0c6602842f78b6d0d3a0aac1ab8b6503ae02844648105118e153c34a865702b62da45b583c10d5117be5b18ead0b5e217c68a8ea516da17fc48d8b3510861c545d8871b117223dc680882f0bde28fc32f46a9818a1aa21abcb6d0d3a2d940eb8b69020a0aac0508b6b078203143728b65166a18cc6398bb10e2a210c73c891b139e26d44dc89c103ae1e9c2a788b90002229444c88b7167e0ba425084bf1d2a0a444f181a1160e2c3c0ad855906ae1ccc2cd87088dcb1a5432b815b0d5314440ce819b167e0fd45fc82d705b63a64147469d820a3124155c10501420aac4f88a8b16d62db41e7899f14a634f45b483c11ba22db458989f115160f3c5d68925143216ca344c5f90d3e1a7219acb0b0669184675d8ddd1c0e1eb427545c18f5a346a28fcf931a5e19341f38e08855704145b5827116d20c241b0835d167e1442082cb71020a2dac5b981e50b1108fe6d187ad06f50416155810516d202842e08b6d047e147c5b245c196c623dc2d0c5af16da063c5458e3315ca282228fc2af03ae0aec5b8423f91ee369a0e8cb6d0b5e2a2c0e88ae50e2628220afc8730aea2fdc637815f03fa08fa288cb7107f630ca1cbc7ad1b22368c6848ea706f50aae1558b63020a2ec41cb871903a10e5e5b68d5116ca075c5b18397146609b46fc439796c62ec41cb41d196da246c4eb85af15162c4c4558ae514121bcc0e8439796da16bc5458ae50be22822155cb6916d602840828b710782032c1cb82ab03ae0abc6bd80c50d5e3a1c38c819d167e2c9c1fa82db071e1442155c10516d22dac0508b7116da246c4e78bb116ca369c43b8b170a3e06740cd83f505560a640418173114a078c3f6451f96d202845b88b6d16ca369c25d84a08a232db448d89cf151633cc5898f0911ba1e6c30942ab833a2cfc5fc800111360aac1304397814227c2082c0a116d20e5c5b881050312131454c88f718b62a345b683ff96c616bc1428d51079e267c5b28a530b7e2a7c371862903f225f2082cb6b16e2032c1e081890d8e0c242ba835d020a2a1c5e24397872e2dc20e8c8e90e1e3c244f181d11d3d0e5e5b68fc501422da477c8d0907fe2dac1e0841716c62c2c6a88df31e1a3ce442a8ddd016e32444fb8e1f1b4a37946d18d910ffe1eb439189811d760f0420b8d1d0dae381c780860509ca210463b8c2510d639d42c9888510720fb45bc864d07ce3a9c1cb8f931a5e3ef435483210a3e14441bc83a907dd0e5e75d8863019a3c8c7928b97072d13967538334892723f45b1441783ae35ec0628f3117590ffe5b2841716ca2da45b583c10142032c5d68e391e4e0d7459f83fe882f35445b643ff897612820b9cbb10b41029e5b185af0c4e275c0b940a1814e02840f38b6b0b122dc2053cb69014e2dc45b582e70782039c1ff40a78142029c3d387a5082e34045b48b711762153c24984e51a021c544218b6b07f62d3c0a9871d09760b9c29783c118261ce43b487e30d920a745b68291151622f2272c4bb16d60b9c29783c10fc62db44538bb108822a2c4e787ef162623ac32c83ce882f2dac5b482e70782039c05080a716e2)) (q (ReplayFast.packedGroup 6 0x1552127c0a1000a2da406580431dee342442a8ddd016e32444fb8e1f1b4a37946d18d910ffe1eb4391898110d639d42c98ebb16ca37cc275860503ae0abc3578d7b1c0e0c4c74387191e022c9c12780a1137a00140658b6503ae0abc7438d7b0e322c9c021830d15ce2db417d424f9e722db47868779110a3c5c4e88bef07d60fb41c0886310720e5c68f824e87032db418680cb15ce0bec6aa84311f8a147a1bdc5af15161c3c2c38b2285f71df454589f10dda0bea1b2ca8b13e2267a0b9c5e3094903365458a7c815702ac545870f019902ae379864080e32dc405580a1000a2b9c5b68d5100e23b9c5d5889080e300144f88043014200145738b6d1212313c0558d5119762da40b98977147e355c3ec8877162e369c59d8ad903ca103c3d18071000a02ac0508ae716da24246d38b3b081e2da41b58c9b167e30ba038cc631aaa0eb41f283650e3225fc03886c50a76143a1b2c36503f21f247438801194a13fa1b2ca6b060e1df43e585a71e2a2c9c6188927152221241a34321833632d2055cb7101550c4e0ce80d10ae906460cd819081570284021800501560c4c5b18b6d13b62b9c4848c4f0b5e2a2c4f8806502120c840fc85f114fa1c0a190c043014200145738b6d1212313c4558b6501560c4c5b18b131a8a28fc4f88065021233b454589db0b5e075c22d85ff0e0a3252189cb6503ae032c357830d1af606745b68ae713e239fc03242fb91562c4c63a8a4c849f16bc5458d7b0e321c3c12740ab800a27c45458b6516e202ac639818907fe2db2055cb71000a02845b484bb015625fc2018bb716d902ae0508043000a02ac2d787d913e22a2c51c8b6d12120f3c4558b13149e177c0048346849f032c157830d1d0e2c9c27b40ab93e22a2c5b281d715ce2d8c06582af061a35ec7438719164e2db44cf83cf085a286c3fc400596e202ac12780050b4102ae05582850312001454580a1049e2d8c43981d716ca1bdc5b681d19c6607420ddc8851f123c5c63b81f31c963c8c7928b97070102ae002824f0b42010c127800501562d945b181d71af60abc0658e8716d212ec77b8da31a1236443ff8e1f0f5a37742758c911bca1c8c7588ebb1d8612bc78086051be6347c42a80b713ee36944c08bb11f3a02844de89111f1221ac73a859316da3c346798779139e063c4428f1713a20fac78483a112d63f140dd851d0212098414c862d0bc62cfc0a682dd0fde0a420ddcf891a1238bc0dd85bb078636141ca40ab849e00145458bb10dee02aa11fc2a504f1074611b84c281572db421584c2800b0fec538824f176207445b480431dee368c6848d910ffe387c3d68ddd000a13ac6488de50e463ac475d8ec3095e3c045b286051be63f1468f8b6310aa02dc4fb8da513020284127886b1cea164c5b68f0d0ef2274478b80ab1d4e08fa164c1f91af907ce6128f8911062fbc1d081ba81572d9415789111f122db47868779110a20e41f583a1078606ec29f83fd19362f1c05581f3033a39fa002c0a116da1de40218ef71a1221546ee80b7192227dc70f8da51bca1eb46d18d910ffe1c8c4c08f0d13a23e244358e750b2622141d08b17049e273c4bb8b6909763f1468f8b6307f6244475d84a112fe12c4545819d03363c5426884d7131e0a7c53581f905861b5c7038f011e2e0fac00280cb07f614740f28431090e09e429a8281059100160dd887b07861f44753800510710b26615889718390b0e25d8129025e3c4c5f0424f849e062425e8d8d058612f40c484a085870dec5b18393019e0344105424f9f8a3ce468488551bba02dc6488e1f10d627dc6d28e7500863bdc2c980a11d7637946d18d910f5a1ffc39189810586033c06880cb16c6347458586d71d623b0c2578f01049e3ac475d8ec3095e3c043cf89811f8a3ce45b484bb1d2212c400b82c8849f093c5b442c380863bdc68488551bba02dc64889f71c3e36946f28da31b221ffc3d6872313023aec7e28f3901420d94161848109d63ac476184af1e02093c5b442c386ca3e740218ef71a1221546ee80b7192227dc70f8da51bca368c6c887ff0f5a1c8c4c08fc51e723e244358e750b26028475d8b6305f6347c1b28a8b1f3a010c77b8d0910aa377405b8c9113ee387c6d28de51b4636443ff87ad0e46260475d8fc51e723e244358e750b26028437b8b691d4e3abc76182c31e020c8438c8f1516da3c344bb877906263c5c2dd89d107d6161455e823a864330bc2478b6c85f72d9427581d70d5e0abc7588d7b04f23b0c0ce8281051212bc7808b691aae2db47868779110a3c5c4e883eb17de2fd46818f91113a06ec17d8fa70a3a100c24383210a7a2cca1c9c285031216fc2408b6486f70a140c4895f03f212f45458c731dce2d9458a86f70c3605dc2d384f0849f12046f98b650b5e2a2c7ce87ad1f12215405b8c9110d627dc6d28e750b26368c5b68f0d0ef2242458989db1156221478b89d107d62fbc753845b17ea340c2ff81bb06ce042412789990e1d0d9e7ce8f8916da3c343bc888507390d960218ef71a1221546ee80b7192227dc70f8da51bca368c6c887ff0f5a1c8c4c08fc51e7221ac73a859301420fec5b484bb094212c40ce819b06ce368c05080431dee342442a8ddd016e324470f886b13ee369473a85931f8a36443d68de50ffe1c8c4c08b6907f612ec2588ebb1d4e) (ReplayFast.packedGroup 6 0x2edc5b6400996d20022094cd910f5a1632004cb71000a002420484bb096224ec09480710f4e203c51e847f088104a66ee8d091922379442a80b713ee37ac75d80a1000a01c47538cdf10da0ed473a8b650c0a37cc6fd8da3025236443ff87ad1a36329c3ee87a5001227ec16088430f4e11042cb855b052a1c847ce8c2d158a2db40538779156610245b884bb1f123f14254819b1e1a05d444082c3049d04a65b28b7118e500265b884bb0142001403887a50f4e30b46848b651f8a2db448480a700120fec258812916e231ca094cd91101e08ea004c0a1000a01c461687a70f4a2db448480a71e722a2c68488551bba02dc64889f710da37946f583b51cea37cc6fd8b650c0a3f1475d8da31f3a2dec1e78b13115601943768ea715ba337c004812916e22d9463941299b221eb438a87ff1a36329c3ee8eaf1d861dcc43f880f0196323c78686590376219445940a78c6626f471f40098012086a038c07116e202840028b65014e2aa458d812916da31cc153412996d22dc40388b65014e1024617812907fa326c1b58b3e825300145b880a1014e1024038871516da2af45b28b1b04e21eb4617835b1a3e387454684bb1e1a14740848f890ef22ad40ee8d0910aa377405b8c9113ee21b46f28deb076a39d46f98dfb0c0a3aec6d18f9d031e0274455819b18e606741328d910862121c64387ff1aaa318c68d854113c6329c4b5858b0fba0b5c094812f0e86058414742d7948a381c161887f05ae2e6c13082990bc63a4474682dd0fde10b216bc9d11f8a3ce46e88c251dee26242c242c39f6a16ec517864082c30b8c75e4071814e2dc4050800502c201c45738b6d12120a9e73c87151086282c5028a0d1d2a1cc4216859b16b21fe2038cb6900e22dc425d80a1000a2db438a80a7081212c454582c316e2028400280a7081212ec258807116da0a9a161cc8f0976242438a89fd13f6117418182c1126e10b44a982e905ce2a843fc42a783f2242438a8a3d188e27f44fd846d08e219041608235012e30c4383896f12d610b42208a3f0b5a1d72038cb71014200145b689090ef23e2475d8ddd1a1232446f28855016e27dc6f58b650c0a37cc6fd8da302c236443ff87ad1a36329c2c5886d076a39d43ee8715014e10247e28f9d1516311c4fd88ab185e0a9c40a885310c2063c16088ab15163e74484877910860d340cd819d15c63c344408071049e26f42738cf31c0224c44b58e8d05221bb452d8a42854f0b5c647830301960abc0cd819d085a3c3464b83251862220416a8097049e009c24e424f9e72373c7258ef717e105865b28b7118e501c60388160814f2da40508b71000a093c5b284031636029c61782a707fa326c1b58b3e854f2a2c38a8b6d16f60f3c58988ab0dda323c32c819b033a1652127cb6d014230fc5b480a1014e093c1538d9116da001416b8d0916e20fec7e284bb096208ee38a84bb1516323c4848f391d7637746488de510aa02dc4fb8deb16ca18146f98dfb1b461ffc3d68d1b194e162c43683b51cea1f741fd855716260c0c22e8e5b089e122417382c31dee260411d8c971e02347c5228e0685af18cc59a8952854f2d945b88c72849f2a2c0538b65000a02845b6890916f62c4c45583cf0dda1be43e78b3116562b7438a8c8f04e210b432c8c3105aa272c04b85590ebe266a10dc8ab151616bc31289db1a8a23a40e7870b04461b8c148821b1b99029e00280a71029058e7038f0082c316ec3588a630bd2270c33b40a7814e00145b28b71014205841fd816307fa326c1b58b3f18662da20b1c0a116da1be4589416196da24240fc8b7b15162c4c45586fb0dda0f3c37c842d0cb2139c61882d5012e140c69640a7800a20540028c2116ca2dc40508813100e31cc6af85990ab6058c5b68a8b0b4e22ac58988e90df2318c2018c9b06d62cfc736407194ba1ac45318347138623ec4e582a6808712ec5b283fb05fa1072002cb7100e202840028043014e3b9c5d5830d11b5029e6a88b6c80e3010c0028b650312075c6bd8b690312131447b8a9909562a341ff8b6c8087093c0218d5116d9010e0218ef71d7602840028ddd1a1232446f28da31b221ffc70f87ad0e46093c5b18b0b1a3a1b5c7038f0110aa02dc4fb8da5130221ac73a859316ca37cc30284e5108231dc0388f39184a029c37f8ea71b021d6c5bc81610e2e1c4c7e28b6d0ef2220c1f6851f021228220b0c59916c616bc3b686a10b8e23fc5938849109a2db448489db1d063c244378346814f010c050800516d2093c5b180a702c21c6425d84a082c302840218005049e2d8c5738b6d1212313c055c9090b5e2a2c4558b130e1e351414840a7814e0d945b640a795ce2db44848c4f085a22ac5898e51052101c65b281d7049e2d8c2d780a1000a2da40388ae7008624444de89b3134226bc5d880a705f60dcc08c80030d4235e44f089c506ee213c0fc88b9012e09ec0b0871903360eac57680010b3a02ac20e8bd705ae19421b9c043014200145738911137a01c44d789a105f6093c0538b6916c60a441b9837b0e3212ec2504373922216bc54583730dda0dec0668bbb13322abc3408d3e849f093c065839501422db4002824f162e2a2c4f886f7152a25dc46e43958b4e1bdc32083930e32382a1c9ca8b0dee13c20b0c2731d0e1c640b04381967e30ba17dc5d706fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3e743d68b711f12368c1578c731d0e36440948d790ffe329c2dd8d611d5e220c7e280531c3e13ac3ac8d9f1e02356c1d08e2f07d63c3478b405f843601c46538d611d5e220c7e280531c3e0b1c2758d910eb20b2c6cf8f031082356c1f583a11c5e16ec54e81051af1014e38a885f19de2faa013cef71a1221546ee80b7192227dc4368de51bd60ed47538aff0b2600145b4877f1be637ec0038b6503ae18145b58b6d0ef21eb45b88da31e72009c10d8071194e35847578fc500a62c4c5b589090e2a189442f8cef1bde02aa029ce1f058e13ac6c887590596367c7818dc91ab607ca013cf391dee342442a8ddd016e32444fb886d1bca37ac1da8ea715fe164c5b8800516d21dfc6f98dfb000e2d943028b6d16262dac4848f9d0f5a368c1f08c731a92364409487ff194e35847578fc5004e2dac38a885f174633bc5f540279c3e13ac7868759181a06ea003c0270dee001402f800716c62dac5b68b7116d229cc45f819b033a0744296402796c6032c02f800716e200140f28b6316ca0abc743840316d60f84089819b033a14b421883b900922d943c78b6307c20794201851d16d212ec70e83c7077a08fc19a84d30482014c1858e7b061e009c21c808d0141044e45f8b6880bf2db402f8b650dee2dea02fc05f16e2001c5b1840316d2001415781e507c2032c357831308620ee4024823e80bf00145b88b6b16da2d8c00381fd18922d9413882af16d2242401e8e1c804f12ec5b182af089e2f7c17182dd0296053c1478a971732009a029cb6316ca0abc13881e50a3a024c32b804d0226014c093824709fa015c02f8bfb04ca097466041fd800a2da42018d2919360dac59f8c2e803718b4220400796d2001c00d8b6d16d608dc0fe8e33088107fe04a82dd167d07f65b6801b0dee2dea0aac8a90aa1006e0038b71097600145b68b65003610242588b6b12122f1c19b833912a100f65e38b0080372d940028b7116c6001c01e81d716d62db44848a8b16f60f3c5e386fb021e2d94121824516c60abc0eb84bb07c2032c13c802703fe07f400d8d7e807b2db45898b6b12122cd465b8ecb0f4e029a003cb7109762db45b587790f5a3bdc6ee8d091922379442a80b713ee368c79c803d1c3e21ac6d28007040a10242a58c3d0962364454687ff1e1a1c8c43c859311023c347e286f716262dac48487791f3a3bdc7c48c0b145a392c0aa89d0840b001c37b8b7b16d905567538d60800f342442a8ddd016e32444fb803d1c3e36944358f391a3e2d8c5b58b6d0ef23e743d68ef716e23e246f28da316ca37cc30282a705fa2cf42758d9110f23c34758859315be22044e88fc50376392c7808fb31f6a1dcc5328a67000d00f65b8800516c61b841de83c707aa34a425d8b6d16262dac484871504b210244fd89fd09620b04546803d0dee216c12d8bcf02aa31042168aa10ff234ac1028646807b00145b884bb081212c426f84d30c36099413789fd13f60b044218b6504820c3c046803d0ce62cfc2cd82dd198d09664218715000a2d8c3708b6d16262dac48485b315ba2b8c1ba85d506e61bdc42d8b4504b21d8c598882705ae18221b9cb7116c637746848c911bca2d946f9860518e637ec0948d91194e3f141b94205840a27921bacb6d06ea1bdc5bd43759a12377464887ad1b462dc40c48d910ffe37946de8b651be618140948ca71f8a0dce77b8ddd1a12215405b8c9113ee1eb46d187ff1bca36f4004886d076a21e42c98b6b1e1a3ce45b687791f3a2a2c5bd83cf0dda3a9c44086051a3e3bdc5b58f891bba34247578d6113a206ec7258f011f661dcc53287590e86291211fc4bb0962134c26f80cb066a08fc615436583120a145a1433589760ef412e84b0839f228c0e78d5c801f003c4bd840511410bf60eb82af05750ace3d082b285f7032c35c42d78d661562094cda3025101c66848070859734245b18d1d06690a9e68487ff043626146c8423b85ce0f0449f8d74803f2d9415781d7003e008432b8bbd1afd086e684850483ab14bc46b412f9a9a0a42002cb69000a2dcc28e81e516e2100c283836906d62cfc61740a1863a166c763407196c63474585837e8037363c5a64005800a2da2004ce110d5a0dd2002c005001202845b68909162e01c400d410d9e2a0a42038c85b0c4a29fc30189db0d12185c4ee401b80122db46a880a1000a096c06586170e2a2c5c4848b7110b612ec545801b1e2a1284216826912ee263c61882d5012e04342d882ca8037063c37b8c550202130a004c01b014200140048b1b16c6217c31285af15162db438a81a71bde325c5588ab906b5006e5b4800916c600145b689db0a72025c00d8b6503ae2dc425d83fb094212c41348232803700245b180050c4a217c5b6868913b637bc05087791d7637746848c911bca215405b89f71bd62d943028df31bf62c2c68e837f194e162c43683b51cea1f742d78fc51b463e745458473162616ec79c8ea7003600245b6800515162d8c4ed85af115623a442f8b1316e232bc20481ab039e348a00dcd910f5a0b14522801b1dae381c6c48f8910fe3c0c0ea400996d22dc40028009025e2d94038810907fa153c64d836b052a3a420b0c9d90f0104be038800915722aac56481df014200143d38b7102121c842a7809d1636210c2cb855b02ea2fac4074009801202840028071185a) (q (ReplayFast.packedGroup 6 0x140458c86fb012e2d94368823c82232dc425d88d880ab001c5b182b5056609c44218d911d4e2da47c48d09166a2cc4595882716e23f1425d819319ce22c45ee8ea1022234e425b8eb3080e3e7454684e102d60c345b688ab16260f3c0d585b30366096477b824f00aa32f417f859b0ab605d435e86bb0d7e3a12127cddd1a3e0e0c5b687791e1a3aec5b18d5703263ce415a8855038a02dc12f89f7074e279c6d48c5f0512095424a8e1115fe337c2c98881049e392c65389d11056374c6f9897713f105ae00382b3166a2da45b884bb1a722a340c981111162101c7598ce7104e2cac5b182b504e2210c5b582e71b9e0f0418484ef00aa304c4928b6d05aa22ac58982130aa63c244f182ff0b661aec11288230cf62c0c0b585c306450b16496881085870fd41e083b885672d8c0038b8d16e10a765b689db124239c2073cb6b05ce039a14dc3fb169d09964ed848f0c062e7437a85ab0ad509763d389230d35072e0e58b6c84b7100c286411387ba044a12ccb6d121224cc4328f08848b246c58b87d6847f0acc5b2423b89762f8210fc9d503262dc210ecb7109c6064c2e44215966a0f842774205880636e20fec90900c907ce350876d1e1d074649c823a839f35c45b441c5816e21b20ddcb6909760b8c19e87e2836734d469987430d7a183a003c005000e0c9c5b4415583ca2fca073c3c101cd04de318862d003604a60aa8260824f087467181ce80bf1c5438c8574803718c400d4007800e2dc4094805f024e2d9437b840916f62db2094cb7303ca1622093c05f16ca1bdc58a8127025215344338b6d08c23b6415981d90fae09840bc849b147e04da094c00516e204a40034173843e2dfa094cb6301962da41e08c0106ba0d8459f8c2e824f017c5b28005000e01f42408b6280fb032c1f084ee80bf00145b8800700be10245f68127080a101c57681d716d20b9c1e087e316da2c4c48d81290c4e274c677807d16da274c48d8b13080a0314055879f167e1c54513885f052a17546b9854f1152278a03ec07d167e175451985af058904a6202840716d22db458982e717da0f043f184090a5e2d8c06282af01561e7c3958a27052a0fc42a7814f1152112424f8b9480fb075c297807d010608541f84127800a001c5b8805f080a101c57684ef17da2da417383c11e4e1f8c59f83290955017e0028b7100be001a089c3bb077102ae0eb80c5167e35ea050c333180902362fc857280bf075c2978b6916b20b9c25d83c1169e113c4bf8b8b02960a7403e8847109e2db40d98b13147e228c5328b95117e06741fa829a80a70f843dd84ee80871d4c2fe400796d22dc40038b730a3a100c0f28507080630bc0cd819d0861009e1b583690845007e0cd819d0a59003e5b282af0976075c00f804303fe2f82003c007000a0c9c5b44007804e27ec0038b6b16da242402f81e5001e2b245548abd13f627f43108b1316d624244de89d311ea05cc136844113322da402985a914e61c3c63f400f801e219c48b8cab088226645f2849b026e28c45888a3e801f2dac5b6877916e2017c0038027159225547868ddd1a1232446f28da3000a152c6c887ff0f5a2af41ad8e1f0e46215405b89f71b7a002477b800f1d622b7c4e88df310da0ed443c85930c0a3e747c48f39184a340c79c8f0d0a9636447e28ef716d62da475388bf0eb2066c0ce84af0a5a3c041658f1706cd017e003802713f62db45898b6b1212017c4338917088226645f285a91d0628c4536842d0bbd017e77b8ddd1a12215405b8c9113ee1eb46d18007004e152c6c887ff1bca36f4004886d076a2d943028df30252329c43c859303ae2dc44fd89fd0c4210245b68b1316d624243bc8f9d16d23a9c25d8d611d5e30f42588883151a017c4de89d30cf202342758e1f1a42217c0298303189902365b484bb187a3a9c7e28f890eb212bc7808d5b07423c3478b83eb058638ba02fc007004e2d9475381d713f627f43108b6d16262dac484805f1c3e348442f80530606325a02fcf3916ca18143d68ddd1a1232446f28da3004e152c6c887ff1b7a37cc0948ca71d5e215405b89f700123bdc6b0886d076a21e42c98fc516d63e745b8800f0eb212bc7808f0d0375009e003848116e2017c2018b69097629cc4bf800716d62db44848b1319de009c08580aa804f001c5b58b6d12122c4c67780270c5228fc6b9886f10b22ffc38786e31ad216646bc85c7109a276c0e28f0880e3063c504405f96e2009c06880cf0f3e032c00282711a422db40388b6b0ef22d943028ddd1a1232446f28df31bf6332442a80b713ee37ac77b87ad1b460a9c2758eb115be3a9c3ac84af1e02356c5b8879f10da0ed443c85931e723f144bd81f31b22017a007cb650c0a37cc6ee8da31a1213ac67e821b001e04a2038c3ab074a0a6a02fc2cb1081009e5b880270806001c5b281d716da2c4c5b5890916d212ec539897f19de2c4c48488ab1a8a1b6c0558d730d0e014e6bc81051d05009e77b8d0910aa377405b8c9113ee21b46f28deb076a3a9c57f8593000a2da43bf8df31bf6001c5b281d70c0a2db45898b6b12121de47ce87ad16e23e246d18027137a274c313867900be001c5b58027137a189c33c8ef71a1221546ee80b7192227dc4368de51bd60ed47538aff0b2600145b4877f1be637ec5b281d70c0a2db458989090ef2) (ReplayFast.packedGroup 6 0x196c501839e89f710244f8896c879b064c1e642fd96e20bf41578271179113e65d884f796e2042473344eb96e2042463e43318c9a3e22005c00b0283050419840ff81fe0cc202cc059051d13962cc81f289c7213c64341839dee060a270c6591499055e68781570ec1135e08c8d0f172113561818dab0f0913466878bd2899b198c13044cb96d62bec4cf842e896b278c55f43999ada0e6219dc9cf1735097e318833a82773aec684885504be22345b48e7510fa369409d8370895f1a841358674895b2da41e08c12824f358c0938290893f2c4c20a8d690d3e17b420a842d0bce127a252cb1312121054510449f909615b43108b5f04c102365b1869f011906fe0df8832893b189c721447f96d234240b18b2518190d2e5b589bd0bda244c3fa83f9109617b43c5834b0db21fa43df434b937a18b41a58d3e830711fc092818282c73aec0b14495937a0f2c370447f9dee2dac5f7864b03073aec0c1447b8e1e2ffc1814471860610b2237c0f1073d0dd60fc837488d707e454e4415909635e2206c53f17aa1cb41bd8414827b04f41bb41cd96d625ac0e687f8873f28fc560829084a300dc14886eb0fc900266a380088363209c0d84231846209441cf41fd821607f2135c59904d5041e0808107081900360068b92828321540a08c9081ff37a464c80fe88d33efc71544399f7a214221bcfbd1c5510ae7e2874486e30dc433f44259b3619fa211c40909510eee68083ba847b1e1c11e418d83ae063220ec6351909105e5048b6c837706ec32e424f963e093a12dc25b16e5044626c811084bb09745b944019626132a190c32116e10ffe48c8b6287bb0d7c3a8406f80de001a1e3c42b16d90f0e2668b68877b00446e543b5876a39d21ddcb6d105e098414885fb080106ce684825f0ffe366c6fd8b691ba6260409d882c83232bec5b589bd0bda212c36f81910f121efc3f48d0d0b322c9c0d98998875f210c5938e770ef904be0978b6a8623103c567419196d62bec4878d0a82af055c3384087881e2d940f882af0a7e27bc0c88c9b010e2fdc18843ab96e62b6c5838698874b12b475b439f886e26e44da439d96e2131449584a0872f3b140c98c2e87072aec3cb879518fa223c71b43119b5a0c4218ac78d0fd20c521bfcb6b0bda0c046af842e86f7033c79343759d0e2c9a0adc877046e056a1b9cb7315d61e3444842418ada0902135c5a304d50ace16d82b286cf249448d83088677165c4b0431196ca075c11c820104f1015e02b831117690ce65fc8efa86230c4419d43378b3215fa19ac949035612a2191cb7313e230ea0d8cb6310be20940d842cb96e60b2c34d419983321bc45f1431996e615b42208e5e8617032c27742ff8ace385a16bcb73162627c457389090b650b2e622869685670d74614426b8d4222bc70a4129888204a2132c5ed1aa5096642586df084909565b98ae91e6907f6095878d03f9093e3c387e90dde29620fac6ed148107360fa81cd0bbd09163c9883f0c4a15b466c42418936098211ecb1f0dee216c7684225951622ac4cf86ed08121ad473241fd8dee219c2fb41d189a612d425841cf8a2614dc28441c58c5218944e441b38bc213ea0cbc8a91945063614282710f8905d65b189d312e905ae1228b6c82232a344cf40e783423bc2053c99908f6017a043cbf709f10196370807d1c790066427884310e5001e0038b690032339c5b9405b86d20dac0c6880280ab1b8c530805a8033001c5b4801916422dc2012c405185d00665b48b710976021c5b280250032001c4588d3900aa0ab40c98a8d08d615d43128d7916da276c4848064810f0064012884480ab2dc45a088b0804b2dc45b48b6b07820b9c0738019000e12ec15b8b590fc601545b582e7078212ec5ac82b70a5e039c58a808708121e7c0cb802502222dac1e0816b166a029c1d7416b8976039c3cf819712922e3418981f904ca2db2088c949022218943ce8b5d10861adc18c898d0a510446073879f171a0c4c0fc826516d9021e25d8b6b07820b9c29780a71cb901565b2808708121e7c14a8197004a04440ba8b6d00aa2db4156816a810f12ec5b583c105ce14bc72e81cf124a2db404389db070e0e7c7844175881212ec4a48b35075e0ec44ea892516da0b544558b1303560f3c32c85a5193d04461568312814f24940e540659e1206ac216405b8d4a1b8a00cc05b00320fec5b84019803201945b18b6516e231ca032cb6d00b61024455834e80b72da4458800680ab2c4c12e86331236273c2738ecb1a0238dc032822503ea26d44e0826a8033044400c83fb16e100665b682b300b6001c5b182b504e22da402a811102ea2d940eb8b7118be0a241408409117634e427084d5151a0c347518e6f1f8a3a9c68488551bba071405b8d9104be27dc1d38de51bd62bfc6f98dfb0c0a3e744218d1f1f122c4c0fe848f0356097437c86fb103a1e940e880a71dee3ce46ab85930482125411e8019012e329c618882b1b0a10b20bac40919ce1f02088c00711622da202dc055000e0acc5b481110bea016a088cb690222001a02dcb6302ea2db4589840911762dc44e7891b1c6633cc43d81930806289c04b894904ba3b2c2a7805b079e06ac680897915f905d65b68b6b056a37440b5c2e70782102445d802b162622ac1388b711a720c2415e8a8d09c22194492848f087a))) (q (q (ReplayFast.packedGroup 6 0x8341048d61089627447278c250f6a10ac38e85ba82772d9437b878d062a393c21780f102ad01464258b7315d62db44848b130bda16cc02885110812209c07884d48267007c5b98b6b15d603941868b6d00ca009438c8ea71b22032c7c4890916263ce42f688ab151605a42888e1f03062db45b98b1316d62424575813316da22ac5b581cd0db635143478bea8267347c5458f0d0f5a18140998f15062a1f44764413396da2dac3bc8ef71a12368c00587ff1922050421283a7027639045fa8ebb1b4a337c6f9815f1be63aec6d18d090ffe32445c2813282bf06cc6ad815e83072d945888f15062a0a44205842e82d32a2c5b688ab16d624241818c8f085e10b46a482d5093d057e78b84368267288c23f40e596d22dc403284bb1f122dac00f8b7315d62db44848b131e721de42f68ef71a12368c005814119222d8c68e821b161634c40eb860501ca07a47ce813316da2dcc58983650a9616ca099cd9110961eb42be83710be63a9c28183a71c2210247278aff03a6309c3d8881f1be6187c5c283e31ac206fc4a58d5b17ea3094215841f0b76166413581f315020f543f140e596da2d8c69886051616368c10d8d1d16d22dc403284bb1f122dac00f8b7315d624245898f390ef23bdc684800b0282324475d88ab151635444ed85af1d4e35146f9864511d20e9c1be87771bb22bfc0728b6d12122d8c58988ab1a8a276c5458d3103ae2dc45b4818911ee0d9424c88bf036103966c88a3b1b2a0d4470f8cfd1ac2058c4a58d5b17ea30941bc8bef108236244fc83350e3211ea032cb6b003e2dcc5758b6d12122c4c5b48f390ef23bdc6848da30282324442a86cb187e0b5c75381e70f621ed43d9878d103e2d946f9864505f236941538aff02d2032c17e80e5055e355c6c8871904f21eb438e8281051208041068209170a3c346b08e4113a230941f6813317de3c5c0af846d00c9057e3d68b6d16d624245898ef71b463aec545815f1446347c23f413396ca2dc45b483311f3a12ec1fd8133090607dc0ff845482d32db47538d091922007c5b98b6b187e1e3442a890916261b2c40f82f91b4605043228da515fe0b5c5b282a71be61ec40f38aeb189e27c479c87791dee2d8c68e8b0b0c3e1ddc5c28d61129605a40c18b7116da2da462d82bb058e04440fc8629180d060e6c883e303f6356c61283ed09fe3e741988bef1e1a3c5a0b4cb6d1d4e3424648801f16e62dac61f878d10aa242458986cb103e0be46d181410c8a369457f87791dee0b5c5b282a715d6313c3d88b630c3e1ddc5c28d6112962c2c68e8df30f661ed40f38f3911562a2c4ed85af11d205a45b68b6313b622ac5898b7116d232bc62d8203058e1c7c0fc8629122905a66c88a3f07c611e45b689db151622ac2d788e91d4e2da40b4871d0e323c34231818288f30a4446e86ed0db911b63768a550ed21b7200fcb7116d22dac2f68b6d03ca11e4065851d0976100c2008e1d121a29cc254819d0336007c4258431090e141c6aa8c6308da22ac4438cc509a23af425a449f96da2424192447996c62db469881e516e22da45b585ed0a3a12ec2018c2f121a29cc4bf819d033611ec218884b0a0e380c2be849f09da18a46aa44538c4237ba0c6c1d716e206240c6845285770a140c48ad505750dfe5b58b6d0dc20c341ea837e87d711e409443a187d60e82050c535033a066c59f879f07ea226c05084b08a6b2da45b883c1185e17241f3840715da13bc194820687032dc45b483bd06f60e02296cb6d031e34046fc452996e61e5c49187ce89af2da45b8840305ce12ec1e0835f14f612c209ecb630d422db42f085ff0279025652a8c7a809f0abc5b481190216048c26b814d093a190c6e2804f00020254748451f96e62bac186402596e22da461780250a1d0d0e5b8834316d1144e1de80cb167e143a288c81500a1143e5b98b6d16e22da445f80e51cbd0e0e5b68b731c6624245758e2907060c8a186cb6d16e62c4c5b88ee7061910fe15789bd10962dc42f681190216048c2cc84d7029a12744768643193a10fc0278719033a025438e82530da6371a286c403185d14165b68b6b16e624245758b1316e2064c5b488bf1cbe074c2d981e716ca272406880cf16e2362c5b4450396d62dc45b6890915d62c4c5b484bb190625fc23d81cd093e188445485e70d1625bc6b944ed96da13b421744ff83d22da224ccb6d16e22da45898909117e146c661433989b20ce2234ca1d14261cd2229c285031221ca223c409096110e659f85be883b194420e43a1874210ae6818ba10855096623d849c84732da45b884bb0e3225fc02f8025804a101c5fb420383ae0aec5b841fb9d4e06fa087cb351075031e4258a8b16d22d940eb82af018e212c54589f115d22c9c12c856f021e2ce2063c35908a6054c101871d021e08e40d085fc818715d40fd827b0186031c106879f08950d2e5b58b7315d616041a58440804b2dc40128b6886cb2dc41b28b68886f2fbc1f583799d9a0de212fc9bd04bd10ae21b843909310de619883790aae3e720c1cf9d03050fbe434844687cf2dc47458b6886f30f9c27f430d96d22dc42628b7303120c3421187ce83073bdc0b18f1718ee30942a18183066336bc44e842b06f20fbc21b8469066227fa0c1cef702c63c5c0c144ff885610dc76e44fd937a2ec447785e307f2) (ReplayFast.packedGroup 6 0x3040288b63001a386c0708b6c801b2dc40608b7301022d8c5a98b6b001a26a41ae8b3f03dd03865b98aeb0e2a217c7418b530f261e445898e5f088216a42148769085a28846b482d50bd6316206ecb6d16e603745b58aeb01021e4c0288909162622ac23b834d0a2220945b48a8b0182350c16a8303191e067a06ecb6d01022d945b888ab16e62c4c54583c501822da41b388651e12154c4f1809711822e041038041006a328438a883d1ace10b414886131ad616c42d7811716c6038406e81ed07ea15820e7c1cf16e508365b98b710f1e07c4060825b0806012428b81d118d22df20e8c1d116e102060408b73041a277a128c50d16e108365b28b7101022dcc0ce819b0862147412d41598eda169c56984b91d2e05620f7cb6916e21834617408196ca030404082870b7d02065b28b710182066c0ce871901022da45dc8d4307ee2db449282d516d62a2c784896f12d628fc5698eda81032db4040860716c902065b48b650182083418e8b6503de2d9418e857d16c6020417e89fb1c66094217ecb6516e20c742be8b6301022bac1e484bb0e322c4c48d8529184e26bc191834505f9083614385be83df2dc40cd819d079203040f884030f1e083466a843112b2134c1dc80490af502065b8819b033a12ec1e480c116d6020410382c312b20ca40f7860d096102065b884bb033606741e480c116d60f5c173820707ea0b0c483833f06520f7c5be84b10a460202191c57706360ba40208ac70f850c765b2857d063a181c5b1431d867637e4463841686330fd472a431587f625fa180cb630c7e11ca17ecb630afa15b44e985af151622ac68088f285f322ac4e788f90e1e240c25c42c78c0e37c2153c33b0afa042420b4289962e273c48d889f0512242c680422394ea1dbc39a4173844605ca144c89f156d05660ac873884b30ce45b8425192c6098211cc7190c2908b66b58576843715f40848e3304c106fe5e382331c39025638a878710b6025437b81be841b0f642648c6a8407273c6a541ff8eda2eca0fdca5710162fac0fc8474836306c45b841d396c6275c6fb41cd96ca2d8c5cf823f158506fe0a2822c836b1db474d859f1b0506ce09681250232219c12841b189b217120d5c86707fd06464338a6a8307179443389d3120a2c7c510846113323a0a0b4c60716c50396375876914d618540fc80e482bf215c2ae415783ca09d20a0c6f70f1a219c12b89d309e2168c012413b8dee2c5c4e78e33151622ac1e3864108821382099c78d10ce095c4e98e83004903960da8b6280f71bdc5b683c700f62dea05dcde91b4636443d68dd71b2d024e78b88710741021e1e3807b9c661102032c48d16e1014602889a716e101465b680511a622d8a027c04f16e501565b9891b078e38cc726405196e202ec0c989c6809f2ba41914025962e1f1c692400b801601445b589bd16da24145b98aeb1a5617b41fc80550a3e2da40328b7104be0d2c5b282af097615f44258887047200940ce804f085e0a7c734859b18260c741f88093010e320c3cf83a300f5021e12c870f0b622652032cb6b137a2db44828b7315d634ac2f683f900aa097c1a58b6503ae2da45b884bb147e212c4438b131156273c5458383178e134421786ed0db206ac22785fd14ce38ec0fb405596e62db448289bd0bda2d8c313856d04be28fc24e8be70632393437686d90f622ca459780550e2101465b68b6b001624144de85ed16e22da40f28065010e050407281330a3a12ec2018a7303d230bc4bf819b00a22d9437b813b0ac631ec1818a6703f2113c22882dd041233d209dcb6516d610bc21687b70f7220141cc82e9089d01465b8800b010e05045b58b69080630bc0cd819d097625fc66a805101ca2db4482813b1cd2166c0ab84311c05055e5b589bd1546331a09dcb6d16d6241421684e682672da45398b6b137a2db44828afb00a217b4217813316ca2f6c425813b16d617b45b684bf140626fc265413b82760c020a0c00b00ca2da45b8808700a2212c5b589bd0bda10fc5b284bb0dee100c539897f02ad04ce5b5825f16da24140c840878016021c5b28b6d0676061c27b8b71080607945b487db185e06740cd8430810f002c5b6806516d626f454588ab139e17b442584d101ca241409d8087101631343e98a6a810f0194157800b16e22db40288b6b137a2a2c45589cf0bda212c26880e503ca24145b481330a3a12ec2018cd5095220043fd89e30336025c4b4896b085a2fac376808704663af4429886114862a8c52d8af482770abc11c408796e2100c5b484bb0a3a2a2c5b688ab010e3af460482dd08a2082467d413395162db45b58905137a2bec3be8a551a561bb427e8a9481cb2db45b8840080cb2dc45b68b6b001624145b48b6313a6189c04684150976100c2008a7312fe11ec626405196e2062428d400b96d617b45b68b71003e2dcc589890915d603940128719109604cc370837f07aa04ec5b5801f16e62bac07280250e322db4484884b02660dfc37083d51a5617b41fc80511546032c58981d7055e09e4005820d041232c40e9400b9e7201947c480e516e22da400f8b6b004a3c345b687791dee2dcc575830d0e323a9c6848da3001636443ff8c9102821eb421283a71bb22bfc7208bf5055e075c48481330dc20f546958aa303d23e7442580cb09762c4c70f8279170a)) (q (ReplayFast.packedGroup 6 0xa47378b68822f04ac0928b6d0dc63752081c123066d03d608880a081c300a417d8b6881bb2dc45b4840304a20d5c04a40a196da2f02036cb7100fa2e34005402996d22dc425d8b7316da01b448d821f0722002c297802916c615b40508b6d16e601b448d821f00522d8c69881d7001614bc5b4839103d22dc425d80e101ba152c77181511ac6267c22440e196e601b45b6802916c6189c48d89d3011a15b45b4839103d22dc425d8b13109612bc0708c3d127a266467788a903ea0a42070cb6d00da00a45b1862716e6246c10f89d3011a2da41c88b71109612ec0f484af00162c4c0708b6d16e601b42be802916c627ec4d7824081c333bc14884ad1cd102866138e4d078210244f8829506b2052c364825f07ea017204ec1f9055e2c32014c02916da2dcc036821f00162da40f48b7109760f040658c0106ba0d84055820b167e2d9414a84230baa061c1f5406d96d22dc425d8ea300160dec050402980522d8c5b9879316da2c4c0368b35196e27ec122406d96d22dc404e827106123c9c1ae8b3f0a6900a604e8b6905ce2dc425d8b730f2620fc5b68b1304e23bb429782151c92309c34b840913fa27ec22387bd0f7201b41608749048a0abc03e8ba7067a0cb4194802881bb14bc5b98b6916da246c1c88b71097605445b68b630c4e274c0468b7316262da45b8854b1dc60aec0fc8def0522049c2248b6d16e62c4c02789f115d2077a04ecea30015023e5b88b691bea01cc4a3406385ee018c1f9405196e2106c360403796d2131c1a0402794ae03041e48bb907620db416a8cac804b0b544e78d42801b00345b9802516e200345b98403033a066c2188094804b09445b4400d804e2d8c5b88037011e06740cd800d1c6a2da2006c00d0f1a00dc0138b6307c200940288c7b16da2dc40608719033a066c18c8b6b1cbe0a1c5158bcf0e1e07e442d85b104f208ac4a2408f80a215f4006878d006e009c5b183e1004a1da45b68b1f0dee03042ea8571011e009c3e68b62811f03d44a286010b6204a438b8760804f009400687690fd22db45b880370182219c698824f013a095c5b981e50f16100c3c7895903a20fa4106836b06d2009c59f830502ae26641418461199d00960128b73011e09445b4408f806e00945b9808f16e206740cd8e3516d102567068b72811f00945b9803716e201445b68b631a621e3c730800d0182100c38081d107d22dac0c18ccf0506023c30e827f05422942047c051001a2db46988b71004a2dcc201870116d6060c7308867006e030438c819d03363a0c218820d075a256416a823d11461dd2012c08f004a09445b4402596e22db4047800d0f1a009472f88bf16d1009601b8025012a00345b5807b00f9023e012803716e206740cd8b691c6a2db45b88037004a066c0ce831916d600343c68e5f13f60dcc06087e7163e2bac72780510e3215f478584bb134226cc641845f011e06d41304025801a01445b181fd16da34c43c6825710ce03043f38b1f0dee0094006805103fa2db4698886716e203043f38b1f0e3206740cd81331d0636fc06e40258baa050427885a31ad200945b582d509dd03766b48b6a81772ee45b4409d962e1e3430181b2812b00dc1938b68810312142a34037806e2dc4201809d010200dc5b8800d00a2216c1c985b116d221d430b8a8b0e2a05145b68b1f0f0e1bdc76880c1033610cc0b88a5716d60adc0aa8094813b30bc5b4408181022dac01b8b6913be00345b6805116e2030438c819d033607ec2194081810200dc5b881e50b1102065b8800d006e01545b48b7117720dac1b48b3f13bd01561e3821a806f014400680370e2a216c37b83070ede0e4c2d68a8b0abe05145b98b150206185c5b6823d09ea01545b9810309ea216c3c68081013a2cc41b7409d9c9a18ac4a1408196e61e341a68a49104e261c220405596da272c4b9403780aa00dc5b48b6d1156003402886f70e3219045b8819b033a2a2c5b98b150f1a03045dc8d4307ee249416a8b6b135a242c44a8e050e1d01565b68b69001a1bdc5b98b71117e2dec25d84a0806f01540068b730afa2a2c37b8b150f1a03045b683c71156273c1448d01028e00dc1438b7680ab2dcc0068b150f1a01545b58aeb010e110a02ac051001a1bdc545871902be2dc40cd819d16e60fbc2be83c507ea2dcc58a878d16da0f1c02a88ab0766246c0438d01165229342e888f1088a05ca021ce1f19920b1c05d403d96da2d8c4c5803d053a1c4c561403d96da246c58b8b6306aa262c14e886702d606440ec8199158500360068cd716d22dc4006803d16ca07c42018c2f033a066c21887da807b2da45b8803d01020034021825080f31c5442f894c808706740cd843101b900f65b48a8b00f200340408b6516e203041e4803d07920144545809d0f261c540f880c113e61cb459a89431dd22db4679815916262dd420184bb05ce33dc02182f8807b2dac58d8403185e12ec01e819d033610c41dc82d516da33cc7848b1311562dd410d896b05322cfc16e844f0fc6302469b407980f22da206ec0c11bc6349c219407996e22d940068251033a066c73f403d96e209440ce819b0865003606e808116e61e4c006803d08ee3c2c5b4403d96ca003415780dd07c22dcc0408b7101822dac10a84ef1caa01e45b6849712362d4c1ae8b3f007a36da006cb730102) (ReplayFast.packedGroup 6 0x119c2e68b090dd23232074cb6916e2050420c841b15da1cb44d2899d1362103c003835f09f62db40f2843505f62d8c0468a331bde33bc46e82911de2267c08881c31dc633a41cf80df93321d3c2b240a581d2029406f82a31aed040e08c8102828330bc5b4413d83ca030423a895918d23b9209bcb7301c22d12094cb7312521e9c34d41278c8618fc13c4069801a01a40448287016d01a60cd81e1182a2dac16b8b6c80cf01a40338b8e82432fe40d84115801a002a070cb1716d903765b582df0a15032609083d101e502de0f08d168013377464c80b71bd227dc6d18d910f5a375c00440c7962e2db2061c82910da1dec6ee80b681532c5c5b6406d83f2216c13c40518a3a2f2a003c00b000d007e5b48051003d01565b58b6d120a26f40058007009f0494095812e80532dc420187da803f2dc45b48ccd0191006e5b68b6b0016001c545899f085a22ac4de8bb1025e19b45298db1112620342f186f311a23392007ce6f16d1002e00f800f16d6006c3148b710052003c0058b71080622c45b440298a1e064c005401f801e2dac00d862916da2dc45b186250c46276c00581930a0a15d42de81f916ca2a3c58f86030fd6045437a86ef1de9003e00f801b0c522dc45b4800f06f60c241ae8b3f0976128200fc01f16e62dc45b4800f16da22ac02784bb06f60ef401480ab167e2d9445f89490aa100a600d862b003e2dcc317844116d20b9c007862916da2c4c455886506120d8c21e8f21064a2a2c5ca8063099e169c014404f96da007c5b98b13003618a45b88b6911562d8c31289db06ce154c51486870d0a2d940eb89c915160334014401f803618a4007872d16d1006e5b88b69009e01b400f800f16e22da41bd80550a26013c5b88b6916c612ec1fd8b211516006c4bf847a80db2c840054055809e007c0078b6916da22ac6e8840d06be2d8c5b28c630ee9013e5b88b6900aa007c0078b7116d20dec0278513009e2dcc2978b6905ce2dc45b6840100c6006a02ac00b03260944282404f8a5e2da4173800f16e22db420084bb003e22ac0f28dd106be100c2c48b6318c612945458ebc803f003c5b88b6916d6007c25d83fb16422a2c4bf838116c611ec00d401f96d6003c5b88b6d16d21004173852f003e2dac5b482e716e212ec1e0840300aa39f41078358803f2dcc031801b009e0e0200dcb6905ce2dc425d801f15160f045b688ab16c6276c2d7808d0035018e5b48b7109762a2c5b688ab0e1901560078b6d003e369c5b281d7044a2a2c5b488ab1ba21cb41af843516c6057463184fb194616bc0b388e905ca3a044258dba80532da41738b7109760f045b6801f115600a2027c01f1516003c5b483c116e22eb41b183bd16da22ac20387bb10ca084c6508206805323a447c89e31205006e47488f91205003e007801b001e2dc42018e890015006e282800a801f003c5b688ab16e22da400d800f16e22da42018cae80372dcc0c4828500362dcc5b6801f0676003c5b482ff0f263b142ee401b80362db400f833b03ce31f443988c71bf22d8a00dc04f03aa1774036840916c60d3c0c68b64801f003c545862d0c622db44558b7116d2006c00f800f0c5a13e406e401b96e615f400d8d0119ca0ba40148b6d16e6246c319862716c618b4314801f16e22da40eb82af178e09e41048201015207dc12a829a80532d9437b8255026e116424584bb091e113a007c01f16da2dc45b4833b151601545b9857d09760b9c0938b6905ce2dc425d805516e615f400f8a8b16da0cec031800f0dee0382007c05500c62da41738b710976003c1fd893708ba12c2007c0c300aa018c2978b6905ce2dc425d8b6d16e6246c00f833b11561c5459a80290f26125c72683c106023b142ed84230bc200ac5e3800f018d030e02a806303ae14bc5b482e716e212ec5b9857d16da246c00f88ab00da2d8c1578bc701861c640ce80a9053217843cb879f0bb6031a093cb650dee0954070c18708b2123c6f0812881532db448d8b1315160cec4e788ab1a02130c37689ba80db007c5b6856d0a59018e5b68b7312362c4c00f8a8b0676273c455804f18fa1ec4463846d1375015600f8b6d00c62db45b884031db210045b482e7097614840f2801f0676273c455887b13c6025c06e84f709d60a9c2f08b6300aa0abc3f081bf0e32031a031cb65030e13e406e402996da2dc45b48b730f260e5a00fcb7116d200a40a0801f02ba332a00fc029028207945b88b6d16d2018c314801f00c618a45b881410c4e2d8c54980e10015007e036872d16c6007c0e28d3080c700a409e812700c6050409e806d16c62db401481e516e22da4290872d11160dec1af80d105aa19bc05484a5185e1bb43b4820514e608e2093c127003d04f60148b7116d204f4031884b04ca166c5ac8b70827b0814005406380522dac26b8b6b00c62da417d802880c700a45b5852116e22da4031814516da2d8c4e9884b005204640918b271bde04f42cc87190e2e216443787470e9a23bc2bf85d90b06291a0a2cb6d16c6274c0468d3100522dc45b581e516da0d7c21a84fb146e08940504063857e100c25d8251041e06741e08063071105060a08cd100150506014814116d237b20a0cb71028238b400541418052050417d8b6882832d8c014835f028200a42018b7082832d4c4b6413396da2d8c3128ec0824f)))) (q (q (q (ReplayFast.packedGroup 6 0x44e33186f30dda0b04216866d0bc609845d7873f1949039e4b38e6d0a660eba052c02716e2006c1b4836b167e2db400382af16ca17646d34067800e2db403384091cda31c44c1839e80cf001c46e8b71014231b45a88c50803f006c013800b09d2007c002405b804e2dc400d836906d62cfc025800716da020c33181e50016032c279805b000a125403380270016016c002801b000e007c73c4067975615d46bd801903f22d944cc85e30c0205340b7854880b7009c00d800703ca13a473c805a8037009c005801b1a5200146738b688037009c025800716da020c33181e516e2032c0338b8d1756006c089812f1d0e2ff40fc82af16ca1bdc052876d18061cd40988428814b044c00d802716e2019c5d58007025e2ff44db8b6d010624140528055019635540f280e6826334fc36a8d3a825f044c00d802716e2019c5d58b6d010624140528055019635540f280071abe3144073c8dd01cd044e5b4871904a1006e013808301963554025800716da198c00d871313321c9c3928dc50c31006e013806716e22e345d580a5000e015406581e50036048c5938e8703f22faa00dc027014a2dc40898067175612fc4df8b6d0106241400d800716da241402a8a0109f9039e0738ae70ef9019e089802716da020c48280a500aa032c6aa8007025e019c73c871511ba04c453a8a77027e280c2048a010ff203c43be8e01060504fe089812f00ce009c0038b6d0106241405280551cf2237409884bf137e006a098c715004e001c73c80a516e2020c0658d5503ca2db41d78e9515ce039a033c02700cd04be7168b708227009c005800519ce2da2052c02716e22da400582fb000a064c1a14083804e07945b88b69000e002c5b680cb16d60d7c39682fb07820af421a8ee90226001463283b903260ad41f2839b0502174c25b8b7d010626343ea80971b4e091a041c02716e2002c5b48b6b05f600140c981e5056a0e6c14080cb06be044c1e083b907ca0af440180070e5a12dc5be85d31e522db46328ee909f610d4025812f004e2dc40058b6916d60bec002819303ca200c065872d096e210c15a8f2906be2db41e08c651dd210d42908a8d12922cdc25384190106166c18b8ebf0ce5020e0c980cb16d60f041dc82bd1c4e32f404187ed16de029448f412f828e210c0038b6d11ce04fc525891b123a237452a81cf02f62d9409887990775040e0fc881508e902a638c871513bd009e081800d03ca032c013808516ca2dc45a384030fb631e4054812f16d212ec4bf8140825f29ac30b871913bd009e0978b6516e22d1c01389df0e32032c63c8a6b0206079420187db01522da40a0cb6d12ba383c5458f150405009e0978b65020607945b884030fb602a40658b4718f21e745b4895d0e2a009c5458977035e0432097cb7116d20f24006851d1c42040c05787cd1c8a067433784bb1965040e1b4836b02062cfc5b840c790b629ac06389ac820709445b4404b809609445b4401980322c9a033c00716e2002c0028b6d16d20c446398da716c9012e0258b710016066c0ce8193086200140338d2900aa2dc40cd819d0862002c0c9800500ce34a44d2804b16d6062438c800716da040c06581e5000e048c5938e8703f22faa081c10313e22b9c627839f097e26fc00d410396e2002c0f2819b033a10c40c9800500ce34a44d2804b16d6125438c800716da237407388e111be1c3a02ac10b00a9039e5b5877d025e14cc6ef88a301ce1422033cb7116da001c005804b0e32066c0ce8431032600145b1806702062dac6aa8ae7121234ac074410396e2066c0ce843103ca00a2074c8d111c2237c38784e51b65019e5b8819b033a10c45b680cf0cde019c0d08b130599019e0258b6b00162dc40c98b63000a019c074859911a207ca033cb6d00962dac0058b710312064c5b18005033a033c337826d033618a42188719000e0edc16a808d00ce180c37b877518c215cc60188a308de35ca033c0070e322d940338b630b3223440f9406780ce27c46fe40e996e206243148b63079619e40058193000a001c0f2819b033a10c4067866f0e3203a45b88b6303261202074cb6500ce27c40144067800e2db45b88067025a044453c839e80cf001c1fe80a080972dc400581e5000e2db45b4835f086a0f0429084fb0096066c0ce8193000a0bec5b180e904da18a40678aed04c6099c1db866f0566234c16d82d9071a0b54456808d172a33c452a88dd0dc6000c54e8573051e219c04b8067161103a65b48b710016012c0c9800505f62d8c0c4819d0e32066c003835f09f614841e08b6d03ca10d439683b91cb226444d889a5011a03a408180970c0607ac5b282530752234c16c8cef115a0ccc51f8b9514f2295432c82ef000616640a9841c820702345b1847d0ae61a84371839f022212fc25840e996da02345b18521000e2dc45b4840f0cde33bc04181eb012e16dc2b986a30d421b8c1cf899f14ea29dc544838a80972da41e0800b16da2dc40f2843506be001c0a0841908362bb439683b9134a03a400284b70096044c40182b5079a0f9443d8c1d012e091c300879918a5012e5b48b710282106420d8aed0e5a2db44c8835f134a03a40058005133a001c27d81e5086a2d8c5b688ab16d22dc4396840f03ca001c0e5887b13c62e245b280971a02240415681eb109e19bc081804b11ba) (ReplayFast.packedGroup 6 0x2ee04d8006816f108c72d4091897a054404889ec815b24245b640a992122db2052cb6d0c0610b460c409591122dca041cb6b15ce313a033c1e516e6079c0eb80670595020656d8b7280cf03845b2401f850e2dac00f894080ab246c5b9404f923638a2025c28704f9007e04480b6802b06e41a3400f8e321c5413a400396d626f44828003009e003c0258011000200540338b6b137a2414001804f001e012c00880150cde007c38c871513bd007e02a801f0ed21df42998ae715ee2bc43b581e5102e0684626406796e62cd45948b2f15ce313c3be8a3f00ce19b432d8b6905d2020438c8055073e10242518bf915a229d45088aaf068e2e544ab894f1092079c1438b2d194a194c3308cff0a32036c5b2869304f102060088015024222fc2ea899e80cf007c2f1899880ab013c5b5866d12d610b41cf8a790222280c500865a80072dac4de800f120a012c08581230b3201545b98081001e01545b9804b03ba16640018123021604645b589bd120a000473c8a3f0c0e0a1c5b1862713a6168c3718def06ee344c11788590206266406d80d701aa036400f8b2d0cda21344b8834717b2088c033831e81032d940408e79147e0a1c04180b31b42040c38c801f165a19b442688490cca169c3af85c7045208841a3408396c6189c0d5408180220054337895a80cf090c5824055801e2cd45b58001043a101402a82870c0e075c5b186271bde07e413c80db01b2319a02acb6510ee08dc1308999036a2da45468756801f2dac482804b16d201544de800f16e62b9c4f88c4f147e0f9c20284bb03d21c642588a8b02221df42cc8469079d016e5b68b1313e22d8c31389d3011a02842d18def039a07e40eb82ba8097101453840298052049c1648ac280932d945b6891b0c060202014c6430c7e1302013c00b0009008e1438f3a801f003c5b8401b96e2003e5b6802700362d8c2d281230232003c06089db0052066c0ce80231bde189c2198b688053003c14380c100362d8c4ef88c51b25009e00d800f0182009c014836b06d22cfc5b189df16da0d7c5b5836d00460aac2d78b6d080203346b4402980362d8c00780c10046100c0f2809513de2db402d800f03ca100c14b802916ca1e3c02480670806003c00681e500522d94024878f13de14fc04a8b6d01821f9c0d0801b16c6009c01182970a3a1894041801b16c618940148b65001e00340f2840313de14fc28e8e21009202143c7809516da03043f381a1004e008c14b83db1c8e012c07780ed0375020e1dc8591077e03b40ba80ef0095019e0e8813c80b704246a885af13b62d942a2853f0bfe063c1308e330175012e5be8a5109a6320c2238cef147500a601481890a3500a600d800f004e2db45b186030052100c04a80c10fce07944f781a10152008c025862713a636d45528661035a2f3a025c00f17722da2014c6550cca15cc6da8d04804f100c4588b68804707e442f8474803f19a43358b2c801f006c5b18b6916da002c00381e5001e00140138b6b06be10d400f84fb0052016c01188dd00ce012c38c85d901422e544cf88a901bd012e033802300362d8c5b48b71004e2dac02d804b16da003c0058005003e00a40f2843506be001c041840f17e61b9c51b839f16ca25540968acb1325020e033801b16d22db4007802716d62d8c00f8029000e008c1af84fb03ca10d405086ed0ed216bc3b240678046006c5b18b6916e22db40138b6b003e00a4003835f09f6079421a886716ca28dc11280a08047006c5b18b6916e2009c5b5805b0096002c0078005003e2db40f28435078214841af800700061a8409985a309ca163c6f78d1305ea025c0fc8b650e760c4c51b866f004626647778747032d008e593884f04f6066c59f8b6f05b60bac05680230431016e31486270e59012e00d8b6916e22db4007802716d62d8c0058005003e00a4003835f09f6079421a82bb06223b8c0fc899f014204cc6f78629199500a65b1869f0bf202346da86290e59009e02580cf0c522db413881e516e22da400d8b6300b637bc6bc802703f2213c13d82dd167d009e02580d116e2033c337862916da09c40148b1b1626009c005800f000a0794003801b16c637bc6bc81f910de2164427884d04f6066c59f843105e20bcc5ca8f110bbd016e0338b7116da00a458980270016003c002800716d2016c041812d0141020e14881111c39019e00d8b63009618a45b689db0119012e0148b1b000e2b9c5b68b1300362d8c025812502161a7c2fc85e912de36d47118c588097012c0038b6d0cc6003c0f28b7100362d8c04181331996019c38c87130af2114a041c00700522db4589802711ba016c4558b9480cf0dd4741405b8016003c00281e916d100a65b880290336016a014c05b03ca2dc40ce84310051016e1288b68804f012c0038b6d0016006c5b1866313ea126c13085ff0842206c3108c4313e2354445589db0a7233840468573004e163c35187ab183e1f542b484570a6210b451a8a3f1d262d9412487fc804f079c3d4401f96da3b3c5b4401b804e002c00d800519ce2da200dc02716e2006c1b4836b167e032c00f84f300b60db41af804b000e2db404181e5092a0294139805f009e044c09780cb004e0794041801b16e20da41b58b3f00b6007c052827300be1254279836d06be001c5b680670806039a097c40f1da9)) (q (ReplayFast.packedGroup 6 0xe140948c1b10b6044c53689ad01ee20246444129824e0d745b5836901c2048408a828704f2079c471412783f216b41c941259aa22db2090cb6d197504561b68f2a82270b544d083b0814b38b438a885b079212ec08980a516c603b467540a5979e2db44ed81ff0149044e54684b082232cfc60a400d801a002a00cc01916e5016602c8b72814b02945b940ad815a2dca041c08316e5031e0638b72807f00fc5b940e181c22dca031c06316e5043e24f8b7280f701ec5b94109821e2dca083c15b16e5029e0538b7282070a745b940f5820e2dca079c23f16e503be20b8b7281db31245b940eb831e2dca073cc9316e5037e7768b7281b72d245b940d99dae2dca06bc97716e503565bd8b7281a316e45b940cf95de2dca066c82116e502ee1e78b72816f0b445b940af90ee2dca054cc1916e502863838b72813714645b9409388b62dca048cadd16e5023e5718b72811b1e8c5b940878f4e2dca042c91116e501e64f88b7280eb2b845b9406f985a2dca028c9fd16e500964ed868d004900665b880a90036022c00c807500de269c38a885f151616bc74181a700a101d65b484bb00f21c545b1801b011600340378085003202a403a83c916da33cc58982d71c66139c4b58beb101e3a74513808d05ba1b2203cc06f0036269c045406f8032006c03a8b65010e1f0200ccb690e2a006c03a80a900320d345718eb9011e022c14b8271001a0f246a184bb16da0b5458986f908123acc45f84471906066c137826901d601bc04886e116c6281c23d807881232db4589871511563c243d789e312d6025c5f58a3b10b638045b18b6504660aa46ab81651a9d006605482710036022c40c879d101e2d944d38b6d16d2350c16a8019151611c4784408f80360b5c5b6408d9c8a0a643678b6c81172db416b800680eb20544128b7100322a2c5b48b6d121201d200cca8b191e169c0c9876716ca269c0eb80070266023400c407580ea2cd45b88825102a03046a18b6d05aa22ac19284bb085a0cd40c9830280eb001c00d82d716d901c65b18b6503522db202dcdc1172901664638b6d1c6601c2028cb6d13a600fe52f8b6c807b080c5b6403b84f22efc0cd867c806318cc321803b03ce130401f8b6500362dcc0708c150e320a1c13c81f9033a00c4535819b07ea00f40a08b6880932db4535813a806300fc5b2801b16e600ec4d589b11366265c4d186310a3201245b28b6b16da038455388a50061012659d81c10c9e196a01cc981007100fe313803e8073058c01c403f96c618cc303403b807600fc5b280e116e6006a022c287087100fe319862702d100ee4d589b300362dcc34d803b1366006c4d5869b16e6021a01dcb650c66181c5b186390c7a110201ccb6d1e1a1de404940338eda1da422f4031858a1fea001c0330062000c0c4801b16e60a2c5b280e1018235645ad81f900722e3437b84bd0baa108c1ca8176807300c400d8b7300060a2c5b28189018235645b1895516d900ce0c484bd094100c600180c100060a4c019838500ea0ba45b4803f0792033c00d8b73166a102409b8b6500622d8c42f863f1a2a1a9c33380f3011601fc68c80cd0b9500ce5b48cae806300c45b9851b000600c45b9800d00a20f0c4954031897a006c067803316da00e40188003015e000c5b483c3073900e60188003166a006c05784bd162600e458980d100360b5c06784bd007500e619d8a8b070a0f0c174892b1926108c094403396ca2cd40708b4500b100c6001800d0006054425e82930036034459a80b5019e028404b8049008a00e402d840900ee1e7c09b892b00662ab401885d5036e16c438a87710ec21d7c37d81f9046a068439485011cb602ec023405b80060e8c01c808e8077016c04880b7007500e600180cf016a034400d83a3008a0a4c0ed807f0072026c683404582a212f459a8b650f3a03845a28697081214cc1688073008a12f4204892b095101160228b8681a3006c59a80cf01a21e740708b450d2e0b2c2048533029103465b28c72819f033c48d8b6c819f2dcc00d40a180362dcc5b6891b162621ea01dc0030f260a4c0f380bb0076011a048c00316e6016c3c981e714d22c4c59a818506322dac39480bb0076000c1498d0700fe0f0c495405b96e62c4c65b854a80b3108c0c4404996da000c08a8293030201245b980a102a212f428e8403039202444e7805b019e10c40a18058819f01245b989cf00b6100c72b88ce80b7016c5b280030d861cbc46540a180922dcc05084b316d1028602d8da716c9012602d8b650f3a03840508b631b32274c42e804881432da400183c9007e026c1498181016a322c0e38a9a80b7000c4d3404f96e62cd40278b7280072da45b680070036016c2628b73123638cc4f88b130b662cd40948ecb1c6e285445580030302384a046c181050a379a02dc00316da006c5b9891b02fa2e345b281cb16c5000e5b484c5000606242554003800618cc005800509b2001c5b68189003609c45b98b61186a27c45898ee702ea37bc07a40038016001426c8b69000e2db4142818900362dcc4f8891b0222016c439802f03c2019c6ed800313cd016e5b6801b16e62c4c00389f103120a145b1805b0c4e274c000808d12be11ac05040cd96d213145b189d7000e0a2c1e4803f0c7e0c6c1978a8d16c616bc42f87151ad6085c0c081bd1535) (ReplayFast.packedGroup 6 0x3ba063c01b15f1030e00d851516e502ee00d80ec816f006c07540af80363a3a054c01b01cd029600d80de8147006c5b0401580360052050c01b01b5026e00d80d6812f006c0684095803616ca049c01b019d024600d80cc811f006c5db408d803602ba043c01b1675021600d80948107006c795408180360b3c5b9407980363c7a02ac01b00a901de00d849080eb006c04640738036021a037c01b0109019e00d808080cb006c03c4063803601d202ec01b00dd016e00d8c3680b3006c34b400b96d2002c0f480588017006c041807700ce2d940eb800700f22db421d802711562a2c020805b01aa292c06c874b0e8228645098a1d0dc60bbc00582850b6600da02dcb71004e064c5b484db00c9016600d80770a5e2da41738b710976001c03c8b6d087601741038073003601dc5b8805d040e2da4173852f000e01e45b6843b068a09ac45589db0b5e2a2c67080eb00c60cac02d80d900b204e41858e8080e7009c6fc88ab13b616bc54580d501d6018c3aa8ca100b623e409c81170521017603b83c116d1002e00d800b0a5e2da41738b710976019c5b28b6d1e56015403983c116b2317404f805d0b360a3c2718e6a810700245b6407796da00245b5406796da180c4ed806700122dac455843d00e62da41e08bad131501ce5b480d30611019e00d8b6d00aa072a030c1e703ae1922023cb69097632a201bc1d715e62dc2015cca9005615dc01b8047067e149201fcb6d18223a0c23d803e80a312ec258404d86ba0372021c737194a28943e140418dda22ac52a8e6501462a52004c0071156006c61f8009009a0024021801b16e201040c98a8b0e32304421d88ab0b5a1c3c731404d809a05b4049404d8086001c00d8b710082064c54580270e32304421d804d0086001c00d8a8b187e304421d80791156068c5268a550cb101361308cd311c20d4c611400980122d8c0218b71000e006c0208193004e2a2c38c8c1118960b544e788e50d8e0c2c38783cb0ef90026021800700362dc402081931516009c38c8c11187e10ec03c88ab13b6351400480e908f6277446e866302da33e454a4043800e006c5b8804103262a2c0138719031230fc0f3810b191e302c59381f903463a1c31480430036001c5b8804103261c640c48b271516323c61f81e703f2032c743404396c6276c350800901d2344c2664041800e006c61f81e705ae010402180410b32048c08c8007003630fc0f382d716c61694350804d0c521a44640855a809b01045b185a5000e006c16b8c3f03ce01344ed804316c501360918119182230d465f85f1004e1c0c27288d119a5010e4e38d7b01960e545b24041800e006c6088c4b16d2010402182d513b6273c5b186c707960f043be4043808210b400d88ab021d01065b88b69000e006c03c8a550976252425080ba8073092c1268230806704ac091812d05aa263a00fc00d003d00961438c0e802b0144765400981fa040431085ab01f226640748bae800b001403b88b116d1001603b8b71000a25fc25d8b68800b0d741b48015000a001c0928b6d00e604540198009004a2da2004cb6b01ae2a3478a85bb16e21eb46d180071f122db43bc80e11dee3c34656898f018e2ea4072819116d2387c3038d911a3e12ec0068df105a603fc0048dd7008620c46ee80c31bfe346c1da803880672dc403b84b109762da200acb69002a001403b836906ba2dac5b880a5000d005603b8a710dee049400280070c0e2db41b480010242029c5b88125000a001c37b835d16d604841f0828716da0da40398077022a0a5c00a808f0122010432a804d16da2dac07080330ed63c2c5b4404d860e01b40f38c390dee0c1c299806102a61134033886703f2001c2d885b5009a04746c786830b5a173c5b9406795161d82030c00705de12fc0788e2503a2113c3b084df0b62047c2da4041800a01041ae8b6b06d20054048808f000e04945b680e100e601dc08a806100661dac7858b688083001c0208ee080c31ccc39c84bf02a602da00ac005000e0a5c37b835d16d6048409283e11a92181c1b480e116da01cc03b8001022a00545b68d2b0dee001c1438b6b01c21954424866b109a0fe43fa8a3f060e01b443481e7068e1f3c61c8a831e3e16b43b0401580ce2db408a835d16d6048409283e11a9234ac0028007052e1bdc1b480e100e601dc2cb801500661da451f876d085e228c655896b0c9e182c5b48ee1012e3c2c0718061133a1e0a033c09b0f9e3c7c3008c390bc61f7c3298195002b001c3998307097e03c422787610b62074425885b509be047a002c12506ba2dac5b683690002048408a8c4b000a0d745b58369024a2db400a8b71171a0b5a002cb710016020c0458c3f171a079c04d830d000a1bdc1f087170b2e35246958a3f165a0414183401596d201dc6578b6d06ba2dac00a836901c2312c08a800101361f3c73986010d2e04841e48113015225bc23e8a3f00ce028432986551659019e03b8719185d00e67208cfd007100565b8836901c20d745b58b6d00e6048408a8717024e16b407b813516d20e1406b8025195a28fc596884f002a306c0334015995a28fc5b68227002a2db442b822f182e1d8454288d513d100564668a6d124e1d7c1488a9111aa171c00a87fa80cf019c13c40f796d20f242d6807306ba2dac38b8b7106d203845b68121022a))) (q (q (ReplayFast.packedGroup 6 0x944da88b516d212ec14b8349061e01fc088801705ba2a340158492804b001400180150c0e2d8c4e98b6c801700140018b6d0016008400a860716c637e2005c00b16e100865b88005000600543038b630042231c46481d7050e009400180c0804b09e40fc8d7d01990086002800303ae2e92005c00301120084005401f9b3a08b200bcb710976336a005c003000a075c143800d008e341a002cb6d000a2d8c067800516c62d9443380dd16da276c3018033001630c423e8017003e2a9406a8620803f1bac5b24017800600145b180c116ca219c06e806102f2130460a87190df9002e5b6800516c62d94433803301ba01dc05089db01aa01c4413863b0c6e06940574005800600340058017003e2dc4143814f004a007c0028b68804b279c0168b6b005e2da200bcb71033a005c25084bb16d1005e0018b71033a0a545b680b3050e2d9413b8016803f2da40128039004a14cc5b8803316ca037400f800316e20054005829f01662d9406e8193072a00f200fc01f03ce393c619401f800600540258003004a14cc0598033050e2d9406e808500da021c02c8075003d00e62978b6a804b009403d8b64804b2dc41fd802516ca002c5b68b6901ae1222012c00300160a1c0068b6b011201ac5b880150422009401c8c3316d100e60018b7100160a1c006808900d6084401c8b65011a03740f387df03c62cfc0008b6d0c0238cc13040258006078c0f380b3004900e6001800d00160a1c044814f042201ac0f181e7002a2dc4059802516e22d3c5b440258f3e067404e85748017002c5b8400580062d940028bb880172da4012800a803b000c1ec801c803f0e4c2d680788017000c5b483c90016007c01784bb01662d9406e8a8b0072078c4f3879f05ba00144bf80990fee050408d88ad0dd61da40c88a6b0ec207e42d880968073000c059828716ca0374036800f191e2f3c01e402f804a12ec017831500062d9437b80b3005e2db406880a6805f000c1e480b3050e2d945d68005151600bc4f3806d179d00960018b65004a2e3400280151771007e5b680030166000c14a8b65033a0a1c13b801707f62da40ce8c32802f2d9406880b7139a0202009c0030026005c0f081108017000c5b5808916e202cc1438b6907a6002c27780390006007a01cc875006a03ea012c00301623862005c00316d22dac1e98089004a000c5b8801516d22dac15e83d301662d94170800b0d5600e40ce819b07ea0b0c1c7809f07ca38e405f84a305da0a9456b403980062dac1708b71057a0f4c04480b3050e305401c857503c20a9405f838f070e0fd4293803501922df2012c427004a00d400f4039800602cc15c857480172da45b88b65001601ea019c033015a2daa019c00301062b3402a8b6c805f000c04980b501ba350c545809b00660432008c0030022005c5a540279c8a000a010cb830005005600a8018803b14ac1464015802a02ec5b24015802a2d8c5b8800316d603140268e44802b000c5b5805b078a00545b582e716d1005658e88c3002a079c1ad401580062dc4143800d078a14bc0448d1700d62fa41fa8295033a17240dd8a8d16da16bc26e80da8017008400e82e3047500260a58407169d001e001805b0c0d000e5b68009000e00540018b7100162d8c5c6802716da029401f80cb16d20f0405182b318022d941b08b3f0aea07e4024400980122daa003c01500062dc40058b63171a009c1f0803f09b2032c5b48b6d0e32017c75584a106420abc208846516ca1bdc053800716d6370c02b83f4800f001c5b6808f135e198a00acb710006002c5b18b8d004e01f45b5800916d9000e5b4800b16c6022c5b583c1005e000c02d8bac8007001c0328b6d01be2dc40698161008201540018633009e00547198d0101b2018c048803910861c5450f8559008501060458b6b00162d8c0178b6907822eb2017c08b16d60d7401f8b7100162d8c02e8027005e016c020841300a5010601f8b7109b201445b4402f96da22ac06f8a8b000e0194041808b16d6025402e8027005e39e438a884300822934031806702c201cc2ac873d0e7e272c4b989e30f0901ce0458b6b00ba009c01780070e2a210c5b88b2d0b362d62017c35d06c200fc5b88b69125600bc12c405d81162dac1b0803f16d2002c5b1805d02fe29ba02ecb7101162dac1b0835d0d9a00fc26d8a8b16da22ac003806501be020c04a800b16c639e442187150082293437b874116ca2cb42cd8cbd1c4e2fe41d28c6e80832db406f800715160104455806300ce283c50b86591ade1cda01fc00700ca2db406f80091156030c5b58b9516ca028c01f805d00e628641ee407396d201cc0058b6316da00245b583c1175901ce5b6800916d622ac00380c316ca028c01f80731516019406f80551c66031c05440a396d20f045b8800b16c62e34065802701560d74600403f96da22ac00380df16d200245b583c100162d8c03280a3007e02540418bac805f002c5b18b71005e2da201fc00700ca2db406f8a19172900be0c5802e8037006c01f40df803610ea045c01b0115006600d8018815b006c056404f8036013a034c01b00d1012600d804916e5037600d80e0813b006c04e8b7280f7006c03d40db8036042206cc01b0755035e00d8106814f006c05340d58036040a069c01b04b9034600d80f4819f006c07940cd8036) (ReplayFast.packedGroup 3 0x1c5b689db0c4a0004002800700062ee406083c901120dec00883f5004e00d45b1802316a9001e5b88001000a000c00381d70182004c60a819d1695001e002800316da2dac06081d7050e2f44303827504f22d8c38c81f91516276c00d400196d200140018015001a0a1c5b8800703ae000401d804500fe0c3c25d801d05620f241a440078006000405e80b91d21000600180c1000a000c005801516e210140008287006e001c5b185af13ae075c13c800f03f22a2c01481d31a2235cc2588b6905ba007a005cb71000600140058b6b00de008400a800d03ae0a1c30380c1182a00c44d382790e3206744ac81f90562)) (q (ReplayFast.packedGroup 1 0x2dac5b8800116d2002425d82e717862502000cb6900022d8c5b88b6b001500060008005000600345b88b6b00220314722400d80060302005c00300d2) (ReplayFast.packedGroup 0 0x2001c00c40018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480000090000000a0002000000004000020084004000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480000090000000a0002000000004000020084004000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480000090000000a0002000000004000020084004000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 74, 86, 91, 101, 122, 157, 173, 175, 204, 207, 231, 234] 0x480000090000000a0002000000004000020084004000820000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
