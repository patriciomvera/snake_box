import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467851)) (.fork (leaf 0x1be17c2d84f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x6a054)) (.fork (leaf 0x1b62744d81b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63746d85b)) (.fork (leaf 0x1d61bc35863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf61cc2d853)) (.fork (leaf 0x16629c51883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19626c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdc5b1360)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xce595242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x116a2b)) (.fork (leaf 0xde1ac2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1622b45588d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe75c738c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xba1340e80d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfe1dc33837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc6d8623e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15229c52889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x11018f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1dc33847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822844f89d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4246)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61cc29833) (leaf 0x139842))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6565234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1b22644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d53a8)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae35469853)) (.fork (leaf 0xe619c32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11620c05803)) (.fork (leaf 0x1422744d895) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xc357f23c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x10e1a5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3545a875)) (.fork (leaf 0x10f18d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3646b897)) (.fork (leaf 0xee19c31827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x114a27)) (.fork (leaf 0x1021f43d875) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c336)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeadce252)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3646a855)) (.fork (leaf 0xca18c22825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102139) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4781f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021e434859) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d22e454889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844e899) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd95ab248)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x85)) (.fork (leaf 0x17627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10115f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3ac7186b)) (.fork (leaf 0xfa1d432855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc157b2f4)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f636c6985b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdd5b3364)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1a433847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7a0d416825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122894)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc758e3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1298a2)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431845) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2844f897) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1141dd)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622a452889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0x102159) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844f899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12222408809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc4d82302)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e23c4580f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe05b9370)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ce19c31827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x123896)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61dc39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb4561234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xecdd2254)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x121812)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe65c5250)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a432829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227448821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdb5af24a)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x5702e)) (.fork (leaf 0x1b62744d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467851)) (.fork (leaf 0xfe17c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21d432835) (leaf 0x128649276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc05792f0)) (leaf 0x16e2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdcdb2362)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1422741081d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de3ac738e3)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe7dc838e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c69853)) (.fork (leaf 0xe619c31823) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4d897) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f63ac658ab)) (.fork (leaf 0x108177) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722a453889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe2dbe37a)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1722d41c835)) (.fork (leaf 0x14227c4e821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd65a5348)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce31c53867)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11b806)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b826)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635469893)) (.fork (leaf 0xce19431823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x1422744681d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63bc758cb)) (.fork (leaf 0xf21dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc3d802fe)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1141f5)) (.fork (leaf 0x19e27c4888f) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xce18c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc31853) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a824)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1b235462895)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e42c839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xcb58f240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844e891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x87)) (.fork (leaf 0x13e2744d81b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12c8a8)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021842c851) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63b47586b)) (.fork (leaf 0xea1942a835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e88c)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4781f) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd159b244)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c436851) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x115195) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe9dcc252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1b432863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2844f88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e43a869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722c454889) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe3dc037e)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f63cc69873)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb956b236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x20238460881)) (.fork (leaf 0x13e2744d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf15db256)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c69893)) (.fork (leaf 0x1c61ac32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11f88e)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b43284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2dc4f897)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5563234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x10ea1b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeddd4254)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba35462855)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcd593242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023e4748d9)) (.fork (leaf 0x16a2744a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61b435863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba16c2a853)) (.fork (leaf 0x16629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623c45883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10c153) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xea1cc32835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11d80a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x6604c)) (.fork (leaf 0x1b62744d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf55e3258)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e234467891)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x79072)) (.fork (leaf 0x17627c4d893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d239c54869)) (.fork (leaf 0xf21d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xbfd782ee)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x1662ac51883) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdcdb224a)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1a433847) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf616c1d81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1161ed)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xced96242)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023846c8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe7dc8250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c69893)) (.fork (leaf 0xe619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1d638c5586b)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc758723e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1da1c43684d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x12223c46889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4346)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6d66234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1422644a889) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeedd63aa)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf21dc39867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc357f2fc)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ce1dc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43683d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x138840))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeb5cf252)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xea1541a815)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcad8e240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762b4558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x128820)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x1422744c821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd9dac248)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439835) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c828)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021842f859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfa1d432835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11e80c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15a2744888d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12681c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4781f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd0d9a244)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe95cb252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35469855)) (.fork (leaf 0xd219431825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e43b859) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d22a452889) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe3dc024e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x20230440841)) (.fork (leaf 0x1822844f891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e478881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf0dda256)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11f80e)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4780f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe0dba24c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd45a1246)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61ec39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4d62234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xed5d3254)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe65c5388)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1a233c2884f)) (.fork (leaf 0x14e29451883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xdbdb024a)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1cc32855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbdd742e6)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c48851)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdd5b324a)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x14227c1081f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x122814)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x129822)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1a432863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1021e43b875) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d22a453889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe35bf24e)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63dc79873)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb7d68236)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22844c889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b8a6)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63bc758ab)) (.fork (leaf 0xf21dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1161f5)) (.fork (leaf 0x19e27c4788b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b924c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ce19c31847) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021fc3b85f) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0x123816)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61dc39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12a8a4)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3646a895)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcbd9031e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762b45588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844e891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbcd722e2)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xd619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e440879)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c69897)) (.fork (leaf 0xee19c31847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x102a03) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea5cd252)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xda19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xba1540e815)) (.fork (leaf 0x1be2844f88f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e43a859) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x115623444))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d22c454889) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda19426845)) (.fork (leaf 0x1822844e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc59873)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd8daa248)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb9d6c236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf1ddc256)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c69853)) (.fork (leaf 0xe619431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x19222424809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc658523e)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b43282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be35c4f897)) (.fork (leaf 0x10d1a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x10d18f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12781e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ce1bc33827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd55a3246)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5d64234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee5d5254)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746a855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcdd94242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x118629450))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a893) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe75c7250)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61b43582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15629c51883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdc5b124a)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d439865) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x149862))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf5de4258)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ed442944cd90b62ae442c44cb934a203442944c990ca267c42a44b9832227e2259c8cf11a20a7a253c9ff0fb225243f744a390b62ae442c44a18a3a138a24fc51f136a27ea244c8630911123e1f483cf091b0dd41bb829c89171174424848990ce0a8a23fca650e2d11c64c8898709d511be405880f053d118e4fd820b14a6081a22fc7f513fd11765008845048221221b4c36d06d20a721b9c37306e20a7222dc34b06a20a8222bceb31d850d7e1af8cec88ab0d7c675445186be33a2227c35f19cd11361af8ce485bb0b745ff444b85ba2ff2224c2dd17f510be16e8bf8885b0b745fb42ff85fe2fc2214c2ff17dd107617f8bec881b0bfc5f5440b85fe2fa2185c30b17a50f8e1858bd087870c2c5e743bd86162f321ddc30b17950ee60058bc2876f0ccc5b843af86662dba1d6c33316d90eae1998b6a87470bd45a7430186022cfa1cdc30116790c161828b3086770c1459742e196420cec1708b1287130cec587438793e21e821c2c9f50b390e0e4f8858e8703261c2e3871686ff26941bec7b711cd0dee1f083ce86cb182c4eb876686c734043dc8d0286bf33840008ce286bb06344fc435b929227e402a89fe86b3234c46a829e82d705ac36b404793fa0c54023831c86af27dc36a8a950da50d565a38b49010f17240438a0086172f1c1548bc885ff2f945f3812193f2048434d89fa85fb2f545258bd685c7300460182df82aa27e216ecbf3057e2fd216ccbb5176629145c540d781ae2e7a005c00b175e2e7c16d800b065e0ccc5d782d916c22dc45c1800b06660bd45d782d917622e5c5cc8b8b16fe2dbc1aa8b5e85b72dd45208b7685b32e7c5ab8a3716b1002e1ab82dd06662dcc1978b6506162d541808b4505fe0b6c16f82e305fa0b640058ec11d7e2b52005c00b15c50b6616c8af085fb0bf457d42e385c62c2216fc2df16310b6e16d8b2885ff0bfc59b42dd86660cbc17a8301060a2e1c5c48b7716e22d845b18b5916a22cfc598835905c20b745888b13161a2c040948afe86b32c8431c8b1c86af0ccc19782f517362e745c5834917062dc45b18355969e2d1c5188b4886932e2c5ba8a3d16ed0cee19d8afd054a2bfa19dc2dd16010cce5b382ab16d10cbe17a830b16a50bd6197833305ea0b8416e8b23164a2c745888b13161a2c040938afe86670c14599432f86022d02185c30b060a0bfc59a430b86022d0a182cb2b00062cb2180cb39054e2cea17fc2db05ea2c9a16dc2df05b62c5a16fc2e305be2c1a171c2fd05c62be217ec2fd05fe3afc75e8ad285ff002c57042fd85b22bba17ac2db05c22c5216dc2df05b62c1216fc2e305be2bda171c2e305ea3af475d8ad085eb002c56f42e385b22bb2170c2db05ba2c0a16dc2df05b62bd216fc2df05c23aec75c8ace85c3002c56e42df85b22baa16ec2db15e60b7416f8eb71d6a2b2a16fc00b15b10b7616c8ae685b70b6c16e8eb91d6e2b3216ec00b15b50b6e57482d993e62b92005c9ef15ad00260048a9300150b5e0048a9100150b560048a8f00150b4e0048a8d00150b460048a830015001e0048a6b001500160028a1f000d0afe0028a1d000d0aae0028a1b000d000e0028a19000d00060008a1700050aa60008a1500050a9e0008a1300050a960008a1100050a8e4fa89f114150a864f989ef14110a7e4f889f5140d0a764f789f314090a6600589ed00110a5e00589eb00110a564f3800a850726f4005427b936e002a136c9570015093e4a9800a84971f3400342478f96001a122c7c9000d090e3e3800684831f14003423d8f86001a11dc7c1000d08e63df8006846b1ef400342338f76001a111c79b000508663cb800284031e5400141ed8f22002a0f4c6af000d077e356800683ab1aac00341cb8d52001a0d5c6a7000d0696352800683331a8c00341878d42001a0c2c6810005060633f800282fb19f400141698cf6000a0b3c5e7000d05962f0800682c3177c003415f8b6e000a0aec5b3000d05662d78006827716b400341398b56001a09bc5a9000d04d62d380068267169400341318b46001a097c57d000504b62bd8002825715e400141298aea000a093c5730005049600385710009048e003856f0009045e003856d00090456003856b000904460038569000903e60038567000903de0018565000103d60018563000103ce0018561000103c6001855f000103be001855d000103b6001855b000103ae2ab800881cb14d400440e38a660022070c52b00110376294800881b70b8400240d985be0012069c2dd0009033e16d8004819b0b6400240b185aa0012054c2d30009029e14e800081470a6400440a18272001204fc1370009027609a8004813704cc00240998262001204bc12f000902560958004812704a4002408b824e0012044c0f7000101d6076800080df028c002406d81420012035c09f000901a604e800480cf026c002406581320012031c0970009018604a800480bf024c002405d80de000202dc06900010166033800080930194002404780c20012021c05f0009010602d800480530164002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5e44fb416f82de27da342c17513ed05de0bb89f685370aa43424205840a27ea103c20713f5001e003829a841308244fd433f867e27fa369c31d13f90c6e18d89fc862f0c5c4fe46cf8da627da366c6cd13ed16ee36a89f68ab31b3c4fb43c385ae27921a3c34713fd0cf619e89fe875b00244f44305854e16ea16dc0090ab100f601e89fc815f0f0c0578bbd176619945da40af8e2a0eb45cf82db075a2e7c38a80af060a2e445bc83ab0cf20d541cd833b0d860e245858a2316190b6e5c58b8f05b60c12057cb75015e2dda39cc28704bd1cbe6d485df1b5505c60b889f689970b3c2654725818202f414e47238ede171c30e457b8af627da390c6e509111c7e3db84ca8e3b27e4089819b032d1c6e20d829c8a7f002429f85588d871b0c58f43ad875a2e9a27fc4ff1d0d1c6627f8e848e2b0eb45d4435586aa2d2a33cc67916b51c4e4a28934832303140dd81908e2307cc52681f68e1f39844a58e628e1b042405081f48e07355c1a98d5883230a9c1b681908dcf321c39b8c888dc736a44348daa8dc3331c1458cc48dbf325464b8c87191231ec5338c728da31c944fd46cb879a28ec1eb4319863227f2364c9fd063a288418c46c585820e3235dc48d09dd1896061854704bd06560ca89f88c2326144c08a0e8b070f4c53b83cc8a0b0b04286843688d321944308a0e88030af4234843a87b70b0427d843687730f6c1fc83d6875f27ec2ed8504874713040a1849086931ad435d829e85170a2c3c789fa8687074c0e8829c86670ffc200832f8bb6193a185c39f10d2280217fc34313fd0bf635e86bf053d0bd620b8497086d0b76152858281af27ec34b87330e51002e17e86c505ba0bfc1808be306160ebc1d1800b05ea0cbc1998bc317662f145ba834901ae2ddc5da86111691035e5a78b6301ae2ddc5da862516b1035e5b88b5f16de2e145cb80d717550e8e1d18b7f07720b645c943af87720b641d78b97175a002c5e246c585c6303217ecc21183e1b1460782fd18211b161808bdf0852112c1f1c2e318150c061f186c5075a2eb418083af17311b165e083ad174e2e7c5df8bb5148e2eca1d6c301172a2e4c1a4830585c22dea180c2e107462e02170c3ad0d8a1b2418083050d860b82364c35516991b1633c8b5c8d871b0c58d859b16391b0e4ff89f9163a015c58d46c199a6001c66a46b19a1e001468846af93fa34741798d1e8d5b378c45e8de48d57395c2558e5889ff3a0c27f8e808d533a8c16b8ea4876f3aac0048eac875f0e8c5c283b70cf20cbc5b043a3875e1aa41aa83a28d5319e45af4203840627ea33ccb570bba2d62339cbb3176a19e433982a2832301f4038418d8b0e1862049c9f9031a024c0c846a785461a9615582a08d3f0004176869e8d470ae41c646a1938224f4497469f856e0ab234ec935157624ba34dc90111e116de1f583e10b6e1872239ce3708e638e233ec67d0d051a462f785870b051a3e09085dd0e46080a2f6c5ed0bde0a7a341c7d30fb20f3a340c843140119fe1b383610541082e10589fa8cfb0fa44fe463d8ca618f433dc65f054519de06183ff07a106d60d981b5053919d64fe831d008e10fc21b80d901360a82338c0a9054119be3db885c8cdb28cc0fa466b842204140fb4669836a01c2333c7d10fae0a7a328c4130872191e234846b054118fe4ff88bd068d18f632981610c9d18ee12a825f14d21d9a31cc8451401182642e852710a518061088208812b080c10380950bd3084c15045e7927e0b0418a45e583e228b40fa44ab895627f2270c46b020e10f226cc9fb09c2136410145e38dc61b7c50745e18dc21b9c50745df90ea21c415145cd8a1a0e322e5ca4f0325172647a88fb141d00b601689fc8b73232c464829e8b6f17145004341868227fa2d9cc3d18a516c66438217191116be54b86588b5b269441085ab8f6a16a642e8a9f10ad05f64268a0082bf057c0be829e8a4b105c292457d882215f22d3c85d1542216a23ac475141914de0c085368b4b189c31c86208b4739ac1698e6c8a4f0594293453d850a14f22cfce371c72240448182a28ae31edc4d285708a671dc4299459d916213322cccd7b1b21163e6f882d11be5160674685808b1329fc27545858e5e27ea2b9c41709c9061e2b9818711d9158e2b18e968b03158c74a457f93422664507456b882215aa2bec4fb09d9095e12b8a5f04a515ee3b885f10c3515e64fb87710d72072e4fb86d103961b3a2b9c57313ed15de35c89d31269061e0c389f68acb26942b245758bda16ea2b9c1e903aa1b322b8c53510a515be3d5885a8adb1404274456b8a3a14922b4c933159224c22b3ce3708da38e22b2c7b710a5158e74882d51d25158654083d4830f061c0cc86cc8abf1c2c384829e8a6b208c29a455d938e27a22adc64f154619422abc7070e060a7a2a9c7710be218622a8c8c706fd14f60e482528a6f05a4367453590420a7a0cbc19713f114ce3c18531837a0952297c29f0f66239a296c6191546185a0b3c167054514ae4cd89a3141d14960db85248a53216c56188548a4f092c151448b89162802292c4fd09d5148e41487070bf216ea290c9ff068a29cc1a04345868a27fa28bc2d50a6d143e17582e50539141e21b843f013611a4150423990a608e442c450593f626a4392450393f6044c10544df85521a2c35a868489a7) (ReplayFast.packedGroup 6 0x96248fc65d0ba2195248ec1bd1233140427243a389320e8a48bc5d7060912be2578490900b171c3bb86188b8720144008a0e8b6f19742e1861c8b0b16144fd40b787d219742db40b3816602dc14e4205840a293c103472d8d2e1cb246ec1c911b92456142825e92170c5c537831a920f171432e861c91cb182c44d85c50cba1dc430e48e38eda238635c87668b0b173c39a8585154e1caa46ec0b910d9236e14e81b501f5172e4fc85cb097121ae17780b710d51c6e20c871a8b43269c4fd4387821612a41608505150a10d2161ca0113fa0b0c4a083870b42250a46bc2b50f2100be01780b702821b52468c10702ed233e3b381c9118b1e244fd48c3839e073414e48c189fa070427248bf93fa00cc44e48ad85721e42455c2b7053a040421081cd084b046439d4423884a108c14e416f93ee12a4085816f14aa05c2454c19b033e0a82453c085071922764fe82c109520c5244bc421111713ec277486d850a09bc09f825e90d700c40ab86d490a3180c182484d81fe07ba111c9fd113a0fd450042198432088c47342c5858a27f2425ce131c5921267098e26889338146ec8448908f36bc6e147c99b0a367a3e0cd851b311efe6ae8d7286c70d8c6a347a79a62351a360cd311a991abe36086ae8dc3323465046c3991a329a358c42d18ed1aae6308c768d53318463e440b8816314a171c2e3185d1a9e60a8c2e8d230b8c614444d982a30a21dec3890dc2357a1c4c3630d6235221b1c36307120ef42268cf686c70d8c69943898cf20e243e08cb88cf319c43df8ca28ce3168c3618c8e8b4710b43558c78885b10b43548c62885b102c3488c548817101c2168c3e880f0b8c2058c2a85c70eec1718c168057003c00682a500a2143c0154367917a101a1b0c3670ffa201c1b086a68aeb208c2de82a70df6175c2ba45a191821e9a2a7c9df0b410ea62a783a88463153c11842e185c21f2219dc2e117460cec33c8bba87770b841dd8671174913fe2d184fe8d5b1ab427f47c58b461f12422c6ad0f89210e71a8e46908338cc723483f9c6a391241ece331c8920e67068e20906b383470f48339b9e1142413cda71b791ffe6d28dbc8ff3369c6dd47f79b4a36ea3facd7b1b251fce6a98d688fe335546b447ef9aaa35aa3f2c42f1a790d7e656835e8fc732bc1af47e1990a32623eccc8519351f3662d8c6c8017002c62547cb801631223e4cba307750b863e482e116f91f265bc8b90876f3a6c1db444b9d320eda214ce9b1d3d0f8e74c8e9e815f02bc6194355815e30c2005c0af001630d2180c355183102be3e483e3089610a4057830117c11f261aa8c1c8f8f0d5460d43b79d3a0eda2b1ce8f0ac513fe73f84fe8f8b39f427f47199cf61c623e1ce790e31168e72a85a28d5b394c2d1466f9c9e19ba22ace4b08a911466f08450889f377c227458f9bba163c3568dea8b1f163c6fc46e19a8a1ac61b18d2e885f33f4217441d99f61072206ccf908191abe67a83bc86c7113435786b119e60d8c68246b18d62344a357c6af1a410d7e660835e875732f41d5439b99760e6a360ccb7071111363e0844d0d8232d43708cc88d831b0466b47c1993e1efe64586c398ea1aae62f86a998a21a4661d842d984e102e1718c1287772ee419d42e38cf20b8c216840b17b22edc1dd42e385c6301233ccba10ce32de45c6431d961a0c7222bcb0b06390ede22b83b70d523aa21dbc3b71d61115e22b86710d523a9a338c3b71d5d168e2d18e690d56397a2d1c5a31ce519be3378e670d563972337c5a31ce1115622a8e650d56396a22ac5a31cdd114622886ad1bdd11462c78dfc889f113c3568dec889f163c6fd444988921ab46f444498b1e37da217c42f08920d8c68644498d62346a217c6af1a51107620e842f06c6342a217c6b11a3110763578d26881b103420e83631a1110763588d16881b1abc69243bd877a10341b18d06881b1ac468a43bd8d5e348a1afc35f077a1b8466843bd8d82337a1d5c45507561b8466743ab8d8233721cdc45107361b84666439b8d82336a1c4c44f07121b8466543898d8233621aac355089202bc5ee841c86ab0b8c604433b867610bc20683bd17b50cee1718c06863b0eac33c835507360cec1c486c2855b00044fe831d008e19c415646698692199c14f85970d21147e28f866e812b02544fd457b854e02443344035806200cc01a857a81f70aa40a7811901f51ef6133810b03e91a6e3d6869a80e30a9c03c80708cdb0aa420a810101f519ae10881050cda19aa3ddc2a50d2118064fd81130c011e9600082b708260ab22aec2a9029a046c07d4009801215723d1c2a70ae9148e15385228f4324ec4a2893284ab186c54d862082eb095452c825882e727dc0b98a4902e91e762758a8109cd14de29b89f6814b0aac052472d8e5a27ea394c72913f51cae39589fa8e4f1c9c4fd46d78dae27da1c6c38d14011e6e000879c8f330b4c4ac42d585aa26fa3cbc7ef13fd155616b85548bd70aac2f54795909628023c9c84714011e4600082ac8f1f212450045b5800616d23bfc2d111891dee3fc89fe8e971fdc4ff47438fe227fa3a0c7f313fd1cee15480fa87170e2c500438f871e28021c8c39114010e561ca8a0087270e4c5004715854e01c218ac31513f91b56152802a8327064c4fc4313862627f2267c2d3099d063e0c789f882f3))) (q (ReplayFast.packedGroup 6 0x355c53d8d588893211c2244af9941a12dc0d084b895ef1f6c17e4af58d7a232c4964af391662bc644d8892894f27fc3db84a682f327dc0bc8a2502ed0df64a4837c8e8f17e42de86ed0e8d2bbe0a3814905390bce17989fc95db034c1504aeb83de019c0fa4ae993f631c43738ae798f63242572ce410cdd2b8e0cf817a9413261c50445e9842217a2570c36b0a0213ba52dc0b914b52b7e28e81b70f392b764fd8a15034a059a557c819103a0a7a3a3c81d0bb20c1236fcc970dbe31c463d45098b0e0b7223ac50913320a8a239ce371c7211cc23a46c5990e1d1c64444b389662aba28bc8690a2d088e111889b13fa1b145004ac788ee0a844808ac695a7261c5694adb9b6e39046e58e2f089e2b665468e1a94db29b41c84ad7915e214a56ac9a912f928be5008395145e0e3a569ca0107e602141c84ad18f121b42567c76f0b8e1862566c00305412b2e37a898712f92b1e00182a2958727f4160867495831ed43cd427584ea07ba55ac103086d2ace148835c955f26944be46059a82358c69687a6895f181448b4493892612ba33dc65d0cf52ab64fe82c1092e0c52551c653153a195a04cc1ef013207ca550c9fd05761b4a2cdc0db054115ce27d857280af015c2cd89fe953717d430e4a99857a10d2549c9f7021628c6019814902e128b627e897492af14041c64843857e0a8a419ca01130e282a3c9ca0102fa1e4a387c70f10851f1e38789568d5b1c3c35646af945a20ca224ca31145a112222ac70f08a9163e516858e88af115c3e3467193261aba206c99308190c7622b831d0ce2329a20ec99308391f964c987e486ab115c1aa430188ae0c02171c31d08ae0b8a057c457015d0e2622b8993063a0e221b1c31d08ae264c1b146b188ae0c7435845a388ae0c742d143bd863a115c4c983bd1ae51a4618e84570d2119e622b831d0cf12a4618e84570ce23282205c457063a102a203c457063a101a1ddc457063a0eea16cc457063a0b62216c457063a10b463e47cd80161f32422c70f108913fe38784fe8f8b1c3c3e2466f8e1e19ba41cca31107120d65188834889f28b42274451945a37442284a8f94623822546ca311c152a1e2fb85fb053d2a160b8804302ed2a0e0a68151053929fe1508647057a10e253ec11f041129de12d8a4304b91d262d88c948e8f1d243a382a294e727dc01d827502dd29c66ab83611ab1282644d8a0894d727f4018890a94d3321c1158c8894cb15344e9817494c30bb4178829c94bf174c42b4a5b84d205d252bcbb50cca2eca52acb750bea2dda529c15314a30a1412d4a4f90ce058442c4a4b863a115c612840a94930d341a78a0c948f22bc4494a4588b60b2c1a349df8a1a277a520cd4313fe35946b38a3d8e06352c6958d34947735846b187031a561e9a513c5630f8616045134a3989fa06f42f24a378e4e2ab436842e18f121bfc1704a2385fa24b2382c6fd0e0a1f2e05c82690a8e05d2005c4570f9628dc6118a351446002a51bc355001528d60d18c0e946337fc4668e0088af2f540868bd6863b28c418e858d08ad28c64fb89fd08ae00fc18e4a2d9baa0fd46e94a279d420eda511c301015d175630285d5060908d611a824510b528860a98155125d23460cd88d0943f269c463897c943b0f941ec4a1b848a08d442a4a19853e16e434c84de928325044fd4a1793ee0a7c1a4868b027504a609481270c9d285632a81330c9d284e54c861a942319843318a0e941728041628a098b8e18e20beca9b02f9281e122823d0f25281615185950c79011632e85cf0ca900b601680450da9280e25d84908f4717543d149f58f6e23ca4f9c15313e30a3412b4569895212ac4fb83490ad11dce33087730c412296166879087eb22941fa89fc914b229450049ef8b2a156a4f6c0330da927ae06d83a50541156e2ed855a93d313c4277409f813e0a824d1c9fb134e1cb2398c5db0e6125d628e84ee80e702340394971850a25d24a6c9a312990596429897110ba059415149e7935227962ed8852908738c4421895713c7390472185671c4638aa4f0c79f0f35142e285855493bf02144d749dd986e06b461c4509990e1cf4644433b894a14242aa42e18baa1b4216cc2e105b20cea4eacd61139334d46a546dd986e1b7461c43818d1a1ddc1c041a3986e068c61c495b92b627fa4dfc4890b5213343d785d1054526f62eb829e9377219c2e888589373385c71549b787c6112a4dacc5d18c926be08581ee934313f4277499d86921a1a4cccc870e7e32224cbc10b0879069639581a50da125364a6800885f70b3c42942f785f60bdc14e41c5838a071c14e41bb837206ec14e474193fe1d0455b845e932b36046c4499399de0b14678495588ce25524c8c85d02ca214a4c5c27304ca2832343c687053526264d485db075e0694395472d93f61ccc39649818d1a27da4bdc2a309121eac42f49799b1a25de6d08db680e701cc38a497582a6094a167c2cf0f2125ce17882ed068525c64ff87ab10ba09143bd49638912216209dc559027616ea4b0c93b127a283a4aece2f1c81256e3db89490ef5256618582a092af211433785630f860f8c2c0844a92ab11945064953851e28324a8c3d314f20f3a4a5c5c10609059e2ed88590472059c32a49438f560a8a4a0c7350ba61caa49fc001053d24a624482a30f562172492c25314ae) (q (ReplayFast.packedGroup 6 0x2de64fb810102e312a40b840db82062de2050c0db01420a825e6c7890dd2238a189c9fd09520c4a5e5c10b16f11cde6a088471a851b7e74489b31d150dbe6b6836f1ada20446b7436f94020dbc6b7422b99021b7a10ec737043a27ea113c22b044e0a825e4c14513f12f1e0808424978b31340df8c4e8e9327ec6398c7f0e912f0e27d836b09c92f0605c83e9079d15ce2a1836b0ae52e6e5cd84e2977f10fc526843a975b0fa45d64327864e1b4a5dec2c1112e009418a47d595b238ba3e7c7cf0faa0a7a335c03f06290bd616082f483ef19ac0fb4bbb8dc219c22c6c2c1177500fe2c6803f13ed2eee27d843e977300fc30c4bb785821b4a0fbc5e90542020c0fb421b990e086c6444bb5850e030c4924997882e13f44cb4bb3848e1d0a5d8c14d02a212325d7c3ff015a0f425d6c3ff015a0f523cdc29f155e1e6a5d5c37907992ea608180fa974f0fd41eb4ba594aa2e7c52b8406974717a410543bb94aa0eea2ddcc6718f616ea5d0ca8f1a9d2e7627d84170ae6298c27649978932265a5cdca8909d12e6637886f3053d088622d8221149107c608481f08777295c1dd4b97917a176c2944abd926a2af44994ab987ae290c1ea429b8d7a0a6a477c8ed157223ba5cac14f02ae12321efc3f907be0f42504c2c505822822200c2bd0802293421f4b938c3e187457f803f04f205c259cc3dd167119fe6ab867f1ab12e461cd8c9119492e3e6ab88431ab1027604e82a0971b06c453b432d80ae0cb43cb4a9993ee099c08587bd150a05dc575809d0c8e2a641504a09941228025afc101086d01a61c680690729047608e866c87372d7c1cd467196be19c21d5cb5f07551f8e5af87e286bf2d7c1af438996be0e221b1cb5f06c50ef65af83bc95e717cc5794b8986a61b4a5c3c3f31401224638d84970921032644880c9079d1c3e2c7870f1c1e385a5c2c9fd06d60f843414b83850a094a027c0c1009e1b525c0c49f06f913de27b855495ab206c56a4b7f84ce24525bec10b04ce06ec03e81ee96f70424235843c936b325436f86e713692de628681ee96ef12ac46684368dcb30dc3728c388b4f1eac43185a694f7355c4038d588b7716c4648413b827629ec2dd44f989f215525bace3f1c1e21225aece371c72240c5ae4b73937624a25b8c00505452dbe2448b3b0ba613325b6c2f5092e026a5b5c21103e9026e04d843e9603023c5804b69842a083c5064b67802e00442464b6582aa14f25b1c01700221232514c9ff068e28a417f46fb8df21bec14f4b618d320a6a50fc6ef143d2b4e263847b12692a565698a95120d2d7e6598279196102be0578c2518592d7671b86b31c71131e263894913fd2d6e3d88597053d0b26164879096b30adc18a4b578c06181c14f4b55834206745064b538b7e0c12052c853157e2152032c88d05e60f3a02fc2a10bd2020c032806b00be0292554c937155224b25a8c9fd07c20b040234b4f8686225c39d4b4d87d627f259bc2e7166d26b64d683ac922b06c448a48e193a61e242f888e09697274c17e8789169317c43b34b479042134a5a2c8b1117a0f425a1c1f515d6027422d4b41810e18824c9c99305b92cfe1ad835c967b02140f74b3b89120a8c3d7885c8f7703c43dd4b3987ce283259bc3e107ad2c76084843495a7171432e861e951b22e42ad4a3383ea28cc0fb49f3818627ca3ddc3490f75299e643822719110e4e500839314660e524c9c03f13f91f863ed87dd0aad1f663f087d9190e322463f8c7314ce31c241cc269106b06f412f455d82061572228c45110711036228883487370e6c206435586aa3112057c0af188d20e654688388b1f2a3470e442f8b1e36bc6e4441d883a264c2178d3e958f107469d4a8f883a34e22c7c58f151d113e6e6844e8f07031458e416b8b1a05aa263c4c713f109e613c878313ed1bde37b86b90eda233a2b4c4970ad1281e2a582690172054c48a48a79402143445349898a222b4a468c8d113ed25364c489fa8ca717c43c286610ca5237624b84a9095627dc35c869c916f151c46e48518de6170442846eb81ee1baa257c81d095d210e3fe867f100e210a359c479158d0b8617089fa848b22dc4a6417d847a2804122817d140d0cee1f8833a8d171bc434586b30535242e48589fc8d4f115c35345238b7e17642914b3593fa2cc43ef4a37946e27ea599c7dd0fb60a7a598c4a5093a2832597c13905452cb606383ce9657372c2274b29919a231c2724b2782a22c9602986d4964709ac1308a0c964320344d48858963f151c44580c712a12c76063829c9637163418a454187fa15041eb40d58172035258cc9fb050a04641054b1794921b4a58ac54709d10dfe463894906fd2c4e450877e9623263c1e14b0f89ca1c5444b4b0d839225d2585c6eb053d225e20f84210539222e4458897083e0a72584c3ff07b1286606287148dd703cc07786eb14311abe3578834874b0e943718a0080af015c4fc4b079136280202fc05f00c207ca582cdb316072a3c6e3858e840b008400c89fb0bd2023c10245e1986e178461c41af986e06bc61c406b80d201bc0f9406580ca01ac0f94b01804200644fd828701292bfe30e8a950c3d2bf635c87710dfa1d9a57dc7890ecd1f7e4fe87df0fa61b4c52489fe8e4330dc61c86dd0e411bf637f86fd053d29ee0f482a2874b36a41d28daa908f) (ReplayFast.packedGroup 6 0x1812620cd4b186130fe56d85b1192105c64fb803b02e108ee123823a987b0afc1504c3b91a6155c5fe8358986b27dc2548a308a7332a41d542778a720f9c13b404980922bb2619cc4117e1300e1a58aa097a306ec6014aab97a219c22e0c5c1155530c66b08bf4838307040e1829c95571bb42ea493792662aac49b4c2f93c238e236fcb2b1b661b7a3dfcd650fee2fbc3578d8d107a36843df4c2b8b66319a36fcb030dbd30a62d986aa8b9f38ac2c08e3d08aa1c62022c5cf0089306e22a8c198e3216025fdcd371a952fae6b08bf51b1122ee45d8bf48aff15fc4be4be393ee099c09f817897a331c44fd8b8b173e2ce452b8a910dc21b9c62e4b9d9526225a56dcc6717391efe56d87be952727dc1338a928f8b2b6473b87c4946328c44fb4b9d98e22ba463d8bd096e732941cd4b6d93fa00e41a8831896732e2c5cf8a570d611f167178e410cde1f12512c4ab1579142e51289fc89f327f427c8b390a152b2e4fe82e71672292418d44f993fa0b9c5f1427784ee13e255ac3b50629297e3c1825e93ab27545fa4a258da6289418d4a5b89fa042c2548897086d19e633c867094a712a45eb4a1f907a2b644aec95d0f7d27c613381bd1831278623b84790541263606189f092572d5c14f89238b2e0b7214dc6890d2a0a6a2c8c1cd178d153e2a785909223261c50f490f89fa2ad2484c98f131a283a470c29f10a3175c42848db8e0634aa3fec8c713a6269456547a98a2a13cc275436f8f4e0dba3d1c0f9091217442ce474193fa0fa418a44878cce2faa241c36b17390876643821d191104d609a85f1090604d424385f504ae27e4260828518291cee2ab87a28d9722e42ed86548cd3040c39d44858b16197c12a44818f52278223dc28513f5117e38088e087bb0a9433440cb81960c5209ac135036227ec4fc84c109e227fa09acbfb13ee120c09a845f13f104d609a880d17f627dc240847b090a121c24184c713f2231c50184c113fe26942a887b711e206ac1ee469b91722dca32cc8bd11621b2a1eec9ff117226ec1ee445f84f21dc452943dd93fe1edc45c8b3b0b16197c2ca82550e86201c364413597f627dc09a8771037a09e42418a5313f10ec63d687fd0e850d863d785a8826b06f409a423584fe098412d413593f204d426084f113fd061e4338a5e82bb1bfc60d4135890612044fd813506f213f4531413593f604d44fc413b933e283a09acbfb13ee120423d8485090e120c50184c113fe04d41d883f516360c5436989fd02ba121423d8bfb13ee04d41d883f5163613044ff8481090e120c50187b7098e24ac49189110d720f740c38a5b0cb222e409d845e82bb149427e843716da04340b585591172243c484895b170206641b0413b8cf6175c11a4135898227fc23d8481090a121c2418a030f6e2fec4fb84c70b7e17141ee852509fa127c2728437087e0ddc1ba810d02060a7415285b9170223c434d81ab054604ec2c5890f0dae057409a874087bb120424186b916ca0d2406280c700020a7408188da876311ec2408485090e120c25f84b117f627dc5038619163627f41ee8a4b09fa2c8c27283b11229309e09c861c98470fec1ee83d093ab350c4ff89fd1a5a1c0c4ea4c2187ea226c1e74c1f8686138a60ec89b0c31306e2ec8b5298330a343124c1787ea226c1e84a538982294c60ac9ff09e227ea609c0c703752fde0d88a52947713fc38c8bf69177350c4ff8d371a9628ea1d6c8bb0759291e4048a46981b04545024bfd8b7e1e8a11dc23b08bd19665fe89fc808b048c08b867b0cb22a5c0224c0b990e089c6444a9f953e1962604cb33180f22c44494c058bba082a335c9fd167219aa601c0ff0e75300633d861c97ff26c41be491986d62462155c2ab05452bce3e98af297fb095401f8bdd97ba1872193c32707ad2fee240847b17ad27a628a89e884fb098c13e825a86c70d8c1b748ff91f223fc5074bed97da0a7a22fc9ff08be2a5c3bd4bf98dda1e8a5e2c7fd054513c63db8bc489db13c428984ec97ef158c2c089b6978b22e45bac5db1362029252ace231c562dd23e1c7c30b01292e278851509d51c3e27884f514191b7e36f870e8f8f2f1452a8a4a8f7f1b7c3e3436f86de1efa18eca55178a0c723fac36f0fe916661b7859885c72954171436394aa2f141b146b194aa2f1435845a394aa2f142d1469194aa1a4233cca55178a19e2548ca55178a2a42205ca55178a102a203ca55080d0b6652a82d88b672f142d9442d978a295421647cd978a1f32005cbc50016316c63745638dbe158a2c0c6df0b012fd61b78d7697e72f1462c4bf1978a315a5f7c36f1af10366369804701b217a25dcc9fd17721b4a523c7d3148d2f7e4fe876f0e462f7c12a45af8b5e19525f6c5b90d32239a5f5c9ff1172165c3cb4be98f6e23c2531c4ed14c613925f3c9b3014928fe1e78a3f07ad2ee61fa8bb897cb0ffc06183cc97c72ce458b402b806600aa5f0c5c70ede27f42f8867b0c421c8c5efc03f17bb0fd418a4bdb82021cea060c033018200aa5ecc033009d2f5e08584fd086d291e44d89d90bfe291a5eac9d90bfe1d9a513c5f11172247c50243bd891a13921c4cbc506de29541c487bf0e6e0ef23e2c6df0f8a289a5e9c5b118e12f466498c5d0d551b0e361839a96f327dc01d8b78979f12ac49742af93fa0a8422d82af0635)))) (q (q (ReplayFast.packedGroup 6 0x69e61b8c3913f227740d34aad93fa0f8455641c58f0607145c14be78f6e2f9a5e9c9ff0f6e22e43cb45b3895227f218ec3bb08ae30b4619844d0b662fe462e85a3063a2f4c3614ce7917a0ffc48f4963834a258a17cc2f919cd320e3058c8289cf1474273446b821211ac21c493992c2199c4a4893899db1b943524275821609d2675c3f5147d33a63d886fc980f2024603409b813610da673c4170982150c0a98491092e27f229fc3fd0a3614fa054c34101520cf2672c121075d08a6145822899071e246414bcd8c162f32671c8b102cd338633d8afe99bf16643fb420793f606dc28a8215040d087e1a58351043d28564d583ac82cf28540b34cdd82260a825d4c0b3079d254e36e86e50545089613f8952843f089410f41c18382328a0c3c9b1030d0d862448361054507fe4c5825e83f707ec0ff81f4836706cc5d441b5853a06d45d44007800e28325a4c7711691336e0a9854b0921069e0d382a099b31b743728b3a99af01341a04cd588d22162087c8bd07fe2b7207ec0fd021e1cea669c93b127123860908ad082af11bc470414f82ae053a114c12106b90896114822505412ac651a8c328e531c9c3948ab113f501c60e1807099a3176c24487af1362217a667c3fd07a133362eb88528c9f015c02a864e99971ee43db82fe999327ec28e811f040529f64fd851d14f92b9e5738b72865f1e2419740ab8a8a02ac66445e584221792343c6950d0d23e647c8e36829f053c14e45e582121792664c153051a20e2648cc910755331e466892c91db23c455388ec994f27ec4d88ca692f32a3c56c8d4f12f11d963c185828ec71d8c3b2892c998b2d540b94cc39aca1fd259ccb8b173e2ce452b8cc197761b9c5f84b7793ee099c5bb4cbf87fe2eaa5bbc10b02ed01d603a8b76997b0fa451f4c4189fa06f42724ab78bb62162214c9ff1a861c0c62043b788520eda42bc859156e215a65dc76f17a9248e288898714c504a60948922889f36cc2274b8d8f0614f2584c28517191dae3b5861c815b02b458449799aca25e25f4cdb5089d2df64d2849f0ad9112e4d28be887c70f8c22540c18e4a03045be4cb98f062dfa574cae916e532de695836e95172464545856c996b29841cd4cb395161392658c2e7161132be16c844c995b35945c04cab9b2a1f02654c36b07c228fa2b6c36b0ad9294609f8a5083e7140404281f2988704fc5da49f1827e27c261fce191c56390c33784ff08520edc60c84550ace38f25fccc5d18ca1aa461f4bf39b4636da05fce3d017d2b7e20884fd15bd2fc662e85a317762f4c5484bef90ce216a110c51309e61e7210fc221043e29220aec5f702b92df61ff8b4f891a160a56ac9d10fc22b523f1c4690b390fae44d83ea8e77005c0098b4e8abb03d4076873a88bf00540068b7c882b1dc422f429b91961bc414d41b9882a06e42ae441d8fc610721afc35f08391f963f187e48ac70d7c3f244298ac610a21f1c56307c51fd65f787f4977b2fbc6c74b8197de36321aac35517e502be0578bf2875732ac1d54adb98862fc2503cbbd13f908ee11d89fe919f06fc46748a38a3a2e02064c54d01911eee07687ba902b06c4503477d8efa228a2e0c8150b811646210859084ef12b413b4ad38b7a2fe2370c4ab15a505ae086816a870b015c1c245bb8b762b6a050c06f014100ae0a4802a8ce31b843384745912e31da16ac4690e8a23f416a4ca78d322b42652c36b07ca254247fc8ff1c712b464fd85db15a1328e27e84e499430b1c3c84c9f98fa2f661788bd8993701f42bd41cf8d322ffa0e6c1cd039e298264cc7891429252e2ec894a992f23bc47889b30d1d2dfe09f8b7e975f049c3cb4141828204f414e4a91952219c25d6c207041604845c04a8185ce0fa45d68a81175d2f660a08bd8985f30bc71b48f991f238e2647c6330f1618a4646c4690999228e4518b10991727643e9892c990b27ec0db81dd041131f61bb8c7c99071ba43b345618406018410443eb87d6158460b4c7d891a225c2c84bb997720c622e7cc910d8516ee2e785ba98f336546ce439b86d60dea18ec31d07350a1e0e482870c4931de27d837314c531d6063848c98df13f4636c89709c92e361338b8c890f27fc3db8486956b0f2455a4c639b1636546ce45f98bf217f414f4bb584ce06f412d45eb8ba217aa54fc1b1176918f633d8a9f0c79318627d8373165126be27e89ae92bb20f44ae4c5f912e298a62dc89717ad31662d986a88dbf36746db86de8cef0b9c33b47a3822e1e8a370c6b10b621b8262bc36b166d28ee33784551475302644d85f31811312e33780be97eb116c18d497997de25e45954b798d8230c24dbcd6317e91ce657787388e3327dc137814716f1173e6258c908b0319bc6d984ff1606158c70b85cf136d02fe27f84550ac61c642148581076d00ae05f802a8c73144427d8638978f04f45e345858b0a1cb41514a9d953a035a625c6e718e51eb662586708d4b38dc71c859f08f211dc352423b8f5a08ec478493f927e1e0a62ac0390625164609e859098a707242a38b9a98a300fc30c4c4f84c6097a626c8971785312e61486e0887710ec54484349893225c34f4bc59a5a27f44ff8d430e060dba53dcd571ab229ec5e24c478b2a2a8a622c8f71421309e6138618965f0b9c4ff46b392061aca423c619165e1872302cbf5108e) (q (ReplayFast.packedGroup 6 0x12a42824095801227dc44183c5110e0ed44fe8095014e27ec07f80870b7a16fc17d8a01037a127a07fcb330552104c3c140958fa627fc4fe87dd001227dc44183c510fe221c1e583b505e6183c0a38b3305521e0c15b88a50f223284167850b069e0c8c1a8834d064a16e41e189fb039203fc0c2815f11d6239c429885d049e0a0c4a389f90bba33f414285cb033a02544fe851b0a2a283416b84ad142219ac30f40ff910e220c0a38b3305521e0c3e989ff07960f144fe82b705e60b3c1e189fb0f2200244fb83b50a160c941a683230fba223444381c9037e146c28a89f9027e27e44fe85cb04ee2d52053c1c9010e27f400489f701fe149c07f81c913fa1f4c00489f7078a0f2c1df82f301e60aa44658783014e099c13b83470a36145418389f8868f13bc27989f9050a29441838af7068d149e59985bd0b7e280424fc267056a14044268782868f33cc16d430793fe27dc09f81e9069a0c1c1848cc481ff1f4c4ff89fd001227dc1e283b505e6142c1a682fb16660aa43c1879106460c9407f851b0a2a27e409f85cb04ee2d5207fc1c913f20f2c1e284e313fa1f4c4ff800913ee0ed4179850b06a20d2c4418887027e0a1407f82cf13ce269442985dd012903fe3c180ff08490bee04385bf1a1906fe27184ef0a2212ca0a3c5d70fa627fc4fe800913ee220c1e2888707960ed4179860f060a057c17d89fd0952221c1828347037e1f6c3ee887f028e04045ed849f0aba230224fc9fb13d207ec37d8cef17362f0c272827d0a36282c27a87de85f71e0c15b82fa83f713f44d0826703f50d1e0df851112ca13921a2c497008d06d66888a0082bf06fc24f896909c50026004888702be0d144fe8883078a0f2c2098783055223042ea8b3280130d141e283cb13f606d446389fb110e21fc446815f068a0d1c3e989ff13fa220c1e283cb05e6183c00489a512fa06fc27e80b912ea2bfc32f89f91a121e0c15b82cf1a2e239c42988f10356149a0dac4fd14c500264af851113f6221c43f815f0fb60d141a387d313fe27f444183c507960ed4179860f0172031c06281c90012125c0da851113fa28244918d02836b246c4bf82b7036a27e24bfc13519b627e2004c60f01722bfc33086630a2227f41e283b5144a14444bf8009056e1e0c68489f880130f144f28abd0956258421b8009020618a43c184cb0d3d28965008d130582020c4f28a250ce927961a489f91a121e0c1678ccc923728044fe8d1301060b0424b8bb705762d44628845b0bd209e4489c10903e90d1e1a38345078a0f2c489834513fa220c1e288870796031c20981c0922727ec27e8a6288271a7c3dc83c3936227921a3c34513fa057c44183c5110e0d1c2ea8b3305521e0c34f87b913cd0d1e43f815f0c1e0d1c05c8aff13f624141a287d313fe27f44468883078a221c1da82f312ca0f0c3308947128a27e45088d090f060adc68b887308d20e4a1a3c15f068a02e443f860f15fe197c32e891b12261f4c4ff89fd11060f1444383b505e60d1c15484af16650d1e3c182b71a2e245c4d28b330d0e2cec2ef8392868b03140638896813b116c0f44041832a010404e415f82be1e0c1548087078a0ed459989fd0b7e344a0f4c9ff068a28ac1a3415f878a0ed468c8d1b0b7e00044fc80c5018e223444183c5110e0bcc209815f018e031444b415f8fba0d2459989fd0b720adc1678b7513f60ef468b89a5106e2194430897d14a6057c0c288e711d624144a381d503d1346e3e989fe9a33021c68989fc83d307a4304441388260bcc45282b713f9345e1678d15934a21721e1c7810785344e50082c10b99096613c877104b12a1633d8d0a8caf048c32b49599b560e944ac46578cf60a8c2e88656813f2a1404f4aa193ee1dc458d85588577280415d8aa101a60e4a453ca010582229a688c2b50719267650083e500f60e32349c693133906b615088a9035a0d5a243c9ff1292121a686ca010a020dac1c64cdd8b9606540268cdc99ff231c6864041832a01041ae493199fe24c2687c9b10ba60292024c06900920e525d1cba313f52ede4fe8497176d1e9616687a49a1b27444a487d3155118fe4ff88bd0c7e28ac1a24d0b84aa188430d808707ea0e321dec1b109fa225c2a383bd1a1306c40a68d078206109259ec2690a0206f459e46cf837a140404c41e993ee162c36785590f02178a0eac1e903aa0d5a682c54913a21392640c86f10e6283a62ac9fd06a231522eac7070ba928a63718d808a0f0a8415e8506858f0c745b940519b6a2c0a025ca290682012c02882a1058e0a725dcc8b109a50b863648bb885230484170420d823e0a44106406780ce3202628c9fd071a0c540438c509a0701a433a4d0193f61e2451b4c4b9c4638647158a551c86312a67fcac5125d09be13c826f0c3133f609f89f899f70a742878b2595062c92536ca0114da0e3a640ca0100de29b467a49b598ca1d2464089b499f3171c44d861c99ef27fc45787d30f6e1e5a67ac06f00ce0e3a679c4c7097e131464589fe99e317d41e6492b917a22c41e9439785820e5a2ddc66712550c761dd8457185a30cc633842d0b760c72677c6f306092fe627e841109c92ade4fd878912992a466398a9091ff23fc71b485f9172174442f427580f209d238dc40307f62d520dac71b03691c56006837300fa1c524eec8b1156d) (ReplayFast.packedGroup 6 0x1d5c35f875d0d7a27e40028575053e00043c18bc719ca2f6a002c9f90d7a1d7435f875703ea0264500824d049208fc11b8bcb010e00140ca81210492183410783ae800b08dc1248bcb0106021c45480050cf609243068ab7041f14d448b8bc7127d07ee085850d13fa0b045f18b430a1507d632f81fb0132280437a850d13fa0b044fb841513f61dc435c8251049208dc06383e103ea34244fc41f58f060da400089a5059e01a41c9855f0b0e15e42ac85df021a16a40fa881b0422085410783b90a822cc415641fb813228044fe82c113ee1ae44e98251049a08fc0fd8615007e0f845568b1b012a0c6a0fdc9d313ee1dc430686b90ece1054319862913f227f44fd865f0132093412485790ab2043421281fa812b0d441a58a0107c20b0446389310dc2025427d836b00d22cdc1508329012507ee50082c1018e0f843c18369059e14a42ef84fb072906666848999052219a2092c5bd095d047624b8135092102660cc8307013206640858251024a031c1268249047e08dc1aa84fd0426085c0f78087064a04744fc8c7d178e07ec3c1844b098e252402082b313fd112e23d88c7021616cc22586b3087911ee4ff83d7832a22a4159c2b31941047608e87a4864b197443385ea8333094404c81250492031c0cc848d194506662c889f8824b049404c89fb04a2092427e812313f61ba43b780c704a20934124824f15a204845ed8783091a000424384e4824b031c1288099049a092427e812513a61d8465184eb091a26cc1924125849208dc27e8099021607bc043835513f61e2406180c704a202e4126860d024a02e43068576824b176c0d68123024a27ec0d68114824b04940908bdb091a13943808ab715ba19ec45e83d7169a0662092c9fb0bb61e2456887270e9e1cfc39e82a30c7a19ec092432591c22f6a092c13104a9048e4d989a909d504560918115024a26c41b041ad901a20446514199833212a44fe4199972627f204cc24d04a208dc3068249017227dc3b8848509fa06b44fc8d0909fa27dc12682510c1a092405c89fd013212ac35c8771090a031c06283bd0f06123435d869f056e25d44d987b9086e2efc40685a9118e1224481882911d623c44ff8199098e05ac23d8325063106b64fd8789082a328c27580c706f212344d985db1121026611b860d0492093412880b913ee1dc424284fd018e268405c82510c1a09244fe89f9018a031c27e81ad13fe02644fb86b90ee2121468483bd0f0612344068001056e269414182cf0b522ca424481cb03aa161c475855f0d2a245c14f49a193f610543c485db194613ac1bc848d1366224633481030242340439381f50e7e1cf41b04577901228920d6c9f904a209244fb84fd035a34244fd8415178626820d6c0c713ee1ae4306824904a202e44fe8771090a1e0c35d848d0d3e26cc27287b9082a27ec28e880d118e252434d81d511e102664fb8251046e092412689fd0d721dc404385c70b7e13f40f7810d020615642c38a4513a60d6404c869d018e03143c18891056e04d204cc5c7049208dc043871113ee09344fe89f9148a10544fd82130d721dc427e81ef021a15642c385bf06b200fc0818099047e27fc17c8577098e116c0d684fd13fa27dc252849d14de27fc20a89fb041e08541288249018e1aec28d8aca835b0c6415e81ad09e529162e38249046e021c27e81ef0206094463a8ca2945b00e45714a2b8bae2d4a04fcaeb013d289644d88b1012a224a511c29b06c10d963c28364897b1a5c0b3427384e6097a10ec21d09791b1645c832e8a7f26cc4d28b9a897b1b9c36289fb0006086c1504289851212f429f43cb936626c427581c913f502d605a8031079506564fc81951456065a504c6b913b224c24f2c5db13622ee24d0c4f11401248e4ff83bf0b72248a32ac5db11621e24305865485571b7415581a6933334242d047cb837a1f2a4bfc70115f525a61a184ee92cb0b9c667495f8d720b7c5c189f892b30f444a5c8bd16e9248e4a486671265155613985548f570a7c3d8879a8e5f1eac05241bf8e5e000c0df487790ee2c4a367c0850d9d246e1778cda91830d0c34944e789f6104427348a593f6155c4d48adc911b0dac5004851948a0a82426ca830a7920d62558497126120a64a4844a8ffb269442947df918e1ef64a4892c8e77094c5c1873a894f0b9c25347a5891a106a3c8c0f101da231c4a48a228ed706ac151473b85162a344fd4715960632ac6da447b93f2048434b847b06b91a4e65984e88cd725244ff45d584ce20d2292c9b3136214944fd45bb8c42162601f89fc8aff00b414e446b96f629bc235455d858a0c52293c5b1133227ea1aac4fd037a1ef2180c355186e02bc1808c11181e297461c438393fa00fc1c141ed83da323a025c04b13fd13ce66e89f889c7118c5d6449f90123022243c7011695106e0db8a2c88270bf42dd42bb857627f2205c0f30d250c76205831c8797004459242c788160b1a1dfc0ed090d070e0e1871481fb003c07e43b1901e252a1a3c3b113fd0c8e61f8c4a860f20343fe42fb801e1cea16bc58909c50a0e17287a484fb20a42ea41b3883606ca0aec80f02b9093e4078850837f25646d4419d93fa0f8445f4185839209f200ec01d0032069a0bbc023003e069a0afc6610ed5051e2558930813f10f404f817681ff18442bf40a78216))) (q (ReplayFast.packedGroup 6 0xaf415043dd929e1e2c4e78a1486b3234c1ac88d507b918562a589f28c2726d429c419b93f204fc0cd460d8bfe30722f5ca8317051716433885e8b7b0fd44a842818502313a2d9c19b13f116863da879a8afb1edc56b44f789521ae44fb44ad84e214ec25684f68aef139446684170f7914be27e841109d514a63f787f10e6e353a226c3bb089914162ed88b90cb513ce5ec8b4e89df0dac2be44c593f2047c5594487951e1fcc6a785990f7d11ee6538aae88ab2024578444b985a30ca219c7dd0f7510ae0e48a50884b104458643d7934a20344be4345868a27f21e0c8eb158a23a21d7cc7f192902764e9809c85571b94155409d85fa02721d1c0f907450eb62e386228747044460643a192921f4c49b43658ed20d920cdc1130336065216bc80905ae2802192c08701b10b6e45e8ba681b7350c5638d4f0fde29042cc8b811b42209c357883d1b6e2cac56c8e2f1c8219bc27f83e31832115471e8e2b1c2e2c0c6d980db1b390b5e40d881f12390b2e58089fa826f04dc3bd42b58f12176c67142b38bb622c411c42b191620f0a156c74705fa32ea0d2c9fb0f12176c0d24291903a333213dc7890e61094628e82d6849b27f417383e106d20ad446b8b370642142a124c2b1194108fe4ff88b912b508de466847d179d083e4ff845b0986335c42841fb88b60b2c17f41f982ba2fb2082c78915f9007e011801f13ee04144548be283eb1714192419f97c6067c4fb4199898a0b6a0b8c2bf17e9058e49684c706b9036e69a80da828f1ac42d886c280c3080c1048061115103d64d5878b128e0eb2079c4c7167d036e2148d88800b001420f84210f05034e108850280bb28044fe82c11512281c02e805b0719017e1a5835100bd032e71b8b5d08562baa04ec6670fbd02660848b6a812f2524645409593fe0b9c04e408b93ee12a4544845f173901be35c8b4880db27dc0858170800b27f400282e700da27f400282f3049a09244ff80c505de29844e982a90f221f7c46389490d7227e44fb81f517b601bc090811b0a5d01b6002825104920f04651406393fa0b043698bb7028d009625584971269001604c8a0104a209245e1800513fe093412480250fa21f5c4fc80630552066414f4063813228044e980b9000a27fc01287d70fa2157c28688b9046e183412689fd13f201b41f080c715760b041b48783115a1ee40da8069010e018c46e86d301b20ab432e88d110861ae43a1862d0ecd018e46a83590a6a245a012c099140227f4160800513fe274c1f088c711ba0c5401f802500c61c24380841313f600043c18d0913f1018e3068099017227f400289f9004a231c06389d300c628044e984fb13fa0b041f089ff11ba0c5401f86d316a21d343c489fb011634241b4408b93fe22e450083e1072a342c03480d30cbe19743168c3d1086250c3a5406380c601b43b34063849a092435c82fd13ee00040318782804b026400280c3018e27f44ff860d01e603b407a870b13f214d445c85d7004a2314452406f97b62f1c0fa8290804b03b450083e10a6a245c0438d0900dd001e4fe83f300762272002c0991402092411b8005000e00943a886b913f227dc4ef8bcb010e2a6c1fa81fa804b026400380050492183411b80c7017227f44e98a0107c201b4012808701b601be1b48d1280db28043b880a713ed0096286897f0b7627ec485834b06a217a4489805e800f00144e9809914020944126823f0c1a1dbc4fc800713fa0b0403380b907c201b435c841513f601bc04c8a0113fa0f8405c824d04a227e403382c10ede274c124823f010e00945e38425021a1564550803f012a242a037c5bb01b20254485406d813228044fe83e101720b044fc876f000a0934124860d13ee12a406c808700c60092033c49709821242031cbdb03ea2f1c1074025818e28041b4878309f61a8a003c4ab0ede001404c8a01049a08fc30689fd0582032c06c8087008e07e4045845b000e293404c8a0113fa0b041f084ab13f2092418a838b004a058c037806313ee105458c8096800f07e4126823f0c1a00143b784ab013228044fe82c1008e022c06580d9010e08dc128824916ee116c500833b058212ac20a858d0866001c1d083e10715001e4fd845b069a0d3c500836b00ce29b4277806d0a36001a04bca0106d20e32045c097011606520fcc099140212ac28289fc808f1b4c1fa804681b316ec5ee40cb93fa0fcc065404793fa0c6401f86c90c35001604c8a01000a12ac4fe8505000a07e44fb893b0cc2198c35c89d3046e092404c8a0109560e8c5a4878b01b2184449e8a0f13f218cc31484150ee2043404c8a0113fa0b044fd84ab0a1a2efc684810903d60acc1fa8613008e0e341c5871713d6209413d8858856727f42558a010c1a031c05c836907c2314206cc1f913ee10544fd8005046e092404c8a01095627f4160850d0a0a2efc08482b30e220f8406c43a393fa0b0420a89fb0dea14342828bbf02120acc38883e101b10ace4fe8087010a020c33a845b07ea0c6401f855283f3026450080a713f907d65e385a0800b001406381f513a602645008251049a092411f823705661e0c1b482b91942231c4d289f9074624d426383af14021434085808319ea07e21d7c9f911520f5c279820f8242083a159cbdb134a04841078bc713f1083e4fd870115a100160fa824d0492) (q (ReplayFast.packedGroup 6 0x1904646477d92c21df249ac2e70b7a2f043168722909f165c0ab47e389120a8c28f847102f9123e3b5848e879b04d402b89d9079a1f8c46588c9109e04bc0ab484f8bfe226c60347e39012276435c8935038e24f43c587850c821f8a1e6c4c7158a08a426f8125093d04d62a18134877b0a6c244413582a604d2188c41713fa125c53c413593fa019c4ff8417092e29ec17789e100ae27f420b806713fe0bbc24b86b1026a0c442f88789000a27f417785c70ede015c4fd83bd10d61b5431685ba877b0ddc18383bc86230b1415b82c1060e171c1e688bd000a30841e783110daa0d0c60f84e517ce144431c884f0d011ace40586b294f7105c4fe8497148e29e617789e094bf30ac52f4a778bbe2152415c82b0e4504ce0998a768c97192c5cf460d85360a8a1e6c00507990cfe3d5833e8127024c22d454f92922bd21d6c13302620eb201fc03b007e18321c2c42116bd0e0e1c2854f070529de0988620872b280416084fb072929c650082c109f60e32335c2f305ce19ac496419d94c20672537c00519390ece5b683b318a91cfe457873e88fb233423e84ab0d3924be24b84ab09ee24ba0c6c0ef01e20632536c80d12f928f61b583e119611b7e5008d7f0dc6362436f47ad93f631cc2d887ac8907150c2414891995a28f44484a5f98f629762d88b90949b14642898a0c948b0b0418f4a2f93fe1ecc09b4957810a255a1c7c395145e0e3c04383f50ede1862520c94919ed1fc63f88c5d13691c2669a8708875b1dbc1d64a2589f6298a033c41700cd285614f82fd16c109ce29d82729427151c4884a0793c628ea501c8b913cd27ce0a98a0293c327f450084fb07c20a4a4efc7b31042273a07dc00f118603ea4e7c8b9078527360d58164936f1a5c48188f28d8334dc360425385161e2412949ad89322f5a4b4c4fb12d10da64e5894713590b2614e83690591126e24d86b0935729ec4fe870313fd19fe33f89fc9343330c0c787f491b727f4150845b0e6f0fa446d41f1842207c219fccad1122063e39b8d4a80870bfc53c833e8053010c014818e8ffb2e8c2ee87fc933b02d414e49998b9e036a3f7c9fd06961fba4bfc5f1152912462a28417092125d653b8c1304ad253e3338aa892871624296493f919a10440e7431d863a2b6c612844c9227176c2cd491181860a341294507950609a448a44e189c2141a0b9c9f7095205ca3b5c2e705e2123453081cd121e27e43b584f113fd1dae142854713fe252415382f30f6e22e429f8137014a177466483bf0ba216e464b88e704761daa487ca01058213ec4ce48e99366147447848e18a2a146c52448db806e242a46bc78111ab1dd450748d198b22e44383843d8b6210f2462cb9f14ae1a42456cc33146a0b62453cc29146a115a452c13f1611130626384c112691f362e88bee831b2a1c3b8818c8c9f22c432747498d561d222cdc8b90149053e2a1814f172a02f41e6443d98e230a221cc43d14de10e22c6c58d0136166a10dc9fb18e616c463d8c9082ef34b44fe8cad112229c46a58177043634d46158ae685b30b6456d8c25195d18161dd8c2b0c0a303a309c7cd0c250d7e35486ab0fb21d241af42e3903e0b8a448cd671701205e6b38bbc8feb359c3fa47c79aca2ef2294cac70a511eae5638d508f372a3c2944709951e35421d5cc9307551c1e6498b7286030c04635400b8602002a057c0af18d11aae0578c6a8d5302bc00546a78f8e1aa222bc7c70d550eee3e38c66863b0eec35342e98776115a16cc2d90d4d0ab637482ac828f0c740a3406785d2019a376c7cf0f551ace464879a8837074c384440b90261aca056c2e70159034e06989fa8797300c4fe42eb934a0f2a05ac2eb016903de07b840a827b104420d411b827a046a361c8170d8512b6008870687e30fc4256429191620a4207ac9cd01e90efe07783be81fb053407e43b18dda0ec2158caaf0561217e4588aaf11252146162811c8c271f64309435f8a720d7a309c61306bd1eee3eb87ba908700c40a8882785e2013a40fc2d908ad1eee2cb87ba903b27ec63985b1075d1fc64fd8c710dce0eba39ac9d9179907d639a81f48fdf0af436447bf94020dac38b47a793fe0efc33389490b7224b23d2c7b71a2919b617389fc8a63099c298411b823619b226dc5a309b50586433816110ad070e00981c28f371f4456045e58c8e27844144405836e17920b2c13702c90a4e4fe8a0105820dac6814199852610140cc47918842243a26dccc115210f561ea84db07a11c4e08b80f916dd18ce14d829e838f24ec389408d827e2c24002863280ef01dc046836d038e28623b4c021003209a42f4807f03621c423a8cb57193116ae40585aa8ab300f401d85588e9b176c45888528e9706f43ce4137826e1e5a302c1a313f110a6214860518611cfe3e9881f06d62c1c449460f8c1e17fc129437b802600341b4837a8e7b30c44db87370f4d1cc61cc82a0815b0fa4056471794020fcc45341b5970e06d2262c9f900aa130c262470b853a00cc67d4709802a004c2a38a5e8e0f005415b8a5a8d871c1c5fe45cd940201f42e646b393a22442358c2ef0a861242351c2e902a6019a34ac5ff159d187e509861e817702ec64d42178e7a085c4fd467586f22034272465b99ce02dc1e846338a8e2dfa22cc4590405188e6a189ff0a521fcc46d8a8e8c37) (ReplayFast.packedGroup 6 0x14341877b13fa009c005800507360bc4176836b13f607243db894909f614fc594837d11e206ac12380bb144d01864fe8027009101764fe802713fe01261738547000a0e6a013c0270e8e002c013862d0dd232ec09682fd0f6a0ac2013c04900c2151c02482ad13b217fc39f89fb13fa0174153802705e20eca013c05d004e1ae44fb82ad13f6072415389fd07c222fc6264061948e280202ec049148e0124013812d001618b42dc89fd0d7227dc3e984a9055a27642ff873f0ede017417782e7074222bc55786ed12b6224c11e826d113e0b0a02ec29f0f6600044fe87d3129212a44fd89fd07c2278427d82c1000e22fc10e805d18a2142c46182bf07b221ec43e8b9b065626cc0b24049804e27ec0248547001618b401380610de60492030c12d13fa27fc35c89f7028a0f841738057053e2ccc2dc80010b420b14285834b06a20b9c4fd8285039200141f8819b0c9627b4150826300ee238403040499402171c09685ff0ede1ae44fb8049116e3072076c5c7007d01260988382804f009c2cb82ad004e27ec4ff812f01da03bc2ff876f13b207242a3804914022f0c11b8547039227f41738127025e0a9407680ef06d60f845e184fb05820ecc031807708b6164c24f82bf039a0e546288d0b0bbe21f4313859c8093276424f402793b21dbc00585ff0ece1bcc3788049052a0c44500836b0a8e009a024c9fb055a27fc2ff89fd00161dbc02b89d90c5a32ec3798b990a8e0a1459985b90b420b1402489fd166616e42d082c5155e00042a381c905ce05440a68a83144212342558b9b0a7e22c442f849f13c21344269890f0446189c192404980ce24b40b18113098e2ccc4fe89ff05ce172c24f89fd14020dac1f084fb0092018a156c00b055a015c005876f0dea17fc4eb876709ee05544fd8285115e1edc40d89a5077a231c1be89490fa6273441444f78dea1dbc2ff89d70ece0ab44ff815513f60a141de42ad9036279415643bd93fa0b9c35c84f713ee0c1c38e83bd0cd70874500464b850a001412f464991922e62320cc2b043518b637886bd19750a5645787cf08a904ee14a813a832f31ec52e400b8eaa002a030c9fb053a050408c8061032d163650084fb09520b041f0839501120b9c04d845b0b1a00e418f45bb86d613ec58643ef9862205a1d9c4fb18bd0eb6177866a86031ae466942938bba2f9a10ec9fd07c20b04044839516a22bb4285400b8a8e002a09acb41044502ee05d88971a120a72049ccbd0b75022616084fb00d1002e3c4800a804f28044fe83e113b213ec04b8b2912e627f446688cb0526199c41a400b801628044fe8135004e024c0058a0106d61d5c04440938eb623343ab866b000a0e6a044c28b011227ec02b813f0e3a009c466800b140213ec4fe82c1026a072404b800507e2097c4ff8263043a27f42548a0109f60b0440d83b30c8216741f0839500d2024a10ecb9b0a2a146c57c83ef072a3154034873081270e7c1504089801628041b58027119a04d44fb86b9012e27fc4ec876f0bfe002c50084fb13fa0b0414580570c5a024c3b781350016009c2ff89d913ee233435c862d083e280427d89fd05822a0c03d83e10cd6342c5388b1b010e022411b4093839a0f843358d0b00d2162458d890b0dc2024a0e6c421083e023603d899c811321fc30e407b94020fcc03d8a70804f002c50089fd014e27ec0058a0109f604d44fe89f70112002c500836b004d02261b58a6313a61ae4463866b000a0e6a013c00b140213ec4fb813513f61ae44ec81c905d627f45318b291036071c4be898507c20e543c587850c8232042ce400b8f12023409f808d0dbe107c00583771505002e36f8411060e39dc20f808d0112303c4fb81cd1a8627f44ff8703184a002c325881f185a22b418087d91a5a1d243f287f318e627ec37185c71c1e04d47248d950ede009c2ff89d91012226c0e483ad150614fc15386490ef9009e6df875905ce295c31686490c8225840138a6f0166230c29c8b8b090a188429f8ba10776049c0528cc318f61ed43fb81570d5e0a6c10e882b137d1b7e04683070dbe0ddc1ba8a828dbf27ec27e8a62803b007467641cd8f12023409f86df083e02340e68377150507364fb87b7083e27ec52385c713fa2a9431686410b3614fc0e688c3004e258236fc08d0dbe0ddc1ba8a828dbf0c1c4fd84fd14c50cfe69a833e8b7733ac30c408d8f12023210ece231afe383c6ca8ba1195a36846db86df165630c456c8d4b12ba34d471b8e39172211dc480821c877b31f41e289ec811b0ef404689fa879b27b463e43bd8f121d6c1de8421083e171c4fe876f079a27fc3f3875906ee26740028cfb0c5a16ea3f3c3cd13fa27fc3f387591269253e4a4894e92c30f3c61083e915fd24d600289348fcf27ec2ff8809113607241d6853f0c9204943bec49f053626fa1e6c3bd084223344fb86b90b8e04d44fe876f00ae19ac1e6848d0eb2001436a862d006216ea1e6c9f7026a0ef4466894915521f9c4fd83070c822f9c62943bd8f121d6c4fb83cd0d7204d44fe877d13f607242ca8961025e1f443f38a7906f219040ab83bd099929e61838ca292c327dc35c81351292153c49688c9109d1df64ff8759000a24d41bc8961025e1e2c3c286490c82093c26685b910ca21840e3877d141d258635c8931127624f43c587850c92))))) (q (q (q (ReplayFast.packedGroup 6 0xfa41a3824f0b42125c2d289fd092e0dd41f489ff12920efc35c876d124e24345e9805710d6123415480fb02ae043435985590ab9169601e82a9091a29ac196886a8b43137c4ff824f077e1ae42d082a91246055c25586b3058a1e422d0c4df13fe15bc40888b90f6e1f342c2837506ee27f41f4824f016612340188a6b065a2a0c36a403d849e0efc2dc89ff129222e435c876d01ea055c33386b3145e12044ad82c505461d04364868d018200f4400899f0dae1b6449c458589be0f444fe824f077e16e44ff89490d720bcc177876b12660aa425581570d660b143c8456f89be0c1c2b789fd049e0efc2dc89ff0f6e252445c8347173614fc5f380c10ba208ec1798bc0847704dc11d82a28adf07241e84507916e27da1a3c4df060e2b7c1e8432d93fe252402b832d0e860d1c33388070c1907fe0e48285150607fa282c9fb13621ba46538789049e27fc1df88b912921edc33385b908de055c09b84810b090f4626f80b90a8e27ec27889ff0dd227f44fd89b1194e176c3c483e905ce25444ac83d110221ed45ab810e82531afc30387d70251121e3c485f1090d035e4fd89b101ad13de0de8bf889bf1efc4fe432593fa1644192829c85c70b8c61944d18b321fe2266c4a9148912e652089fe80c315140304193832612e4090828b146d126e12789d90c5a127a243c5950cbe141208dc1d1023510a61f0836b073624ac25343cd91361a520ccc51b03310ef61b58a2487471adc2844273892e246a0cbc7d313fa1a8c4ff406785d230b4139869100ce065a132c6dd0dca09921d0c42119f5063e3e3818f102d0e0e35c893d138a24c21b2c2ed064b00ec25482b70e8105062a3814086270bdc2bf42c39a6e352c21442b18dea0d92011cc89042e321a010c023004219fa156c0f9022226aa00cc019003619fa14acd2d067d09ce558831c84cb2dc40d340d7825a191406b4263965608f673b8a1e846f0fa42468144800f27f401d83f30582001c53a83128447019c63d421d8286126a0d5c411172a12ec24b86b082c7276424f41458ed62ea209ec48d0279050620885ba825f31f45cd412d93f626c439640618392001443640498392192a013c0270092093c50040278a8e009a02ecc7314be27ea013c0270092018402e84f1140101764fe89ff140201743da85f113fa27fc17385c70ede00144ac8b7507ea0fa4317861c80bb17c44d886e90016001402e837706ea0de408a812d06ee0a942c9848d112e34242c2412d96160a7c4fb8141194d01862f8806081a3133428f868e81831edc4a488f103560df2033c3bb146a30aa030c0c100ce002c4fd81c9000a03441df85b9025a01841bb83750a0d01863db89490a7e19f4478837d03560182096c76f001627ec0e480491402019c14280d101820efc2ca85b9152e247c707859f000a171c097837706ea2a0c1bc89fb009228041838b8b184a2a5c52b8b9f129239dc2e38d7f004e36fc69689fd0ede051417982ef05e2392449b8c7d13ee303c0964145804e36fc0248a010dc635fc5cf881f0d52309461688ad0d561f6469687490fca295c34881310f3616644fd83071b2a1fdc35783790b2a2a5c73b8c7313fa388c0058057079a27dc60781450cce213c5608481058a289c36e8147067e36846db8b2b15b225740b18e48825f1edc4a4853f0b3623c41be862703561874097806082c7105c08e41458f6e2524378829b09be289c34d848911b2325c2b7412f85e63082068c9fb0182019c0248a010ede07242e380050f6e19343218631077e16542cd85b90a7e0ddc1ba8379099a122414d8667109e2b0441685070c390306033894913fa012450082f90fd203042cb85b9126e30943f6800b0746247c2cf8a57173e39243b789fb03920c1c7078e770b8e35fc0138dbf1a5a0014097837706ea0de4541814113ee303c068812c825f14fc02e412d903e1aa461688ad0d561f643a487e51b2a1b8c63989fb1c462e2c34881310f3616643fb86af12ba2b645958db71b420cfc0a38c390e421b1c2d284cc818327f40248a01004e0ffc540876f05ce171c00283eb0c621872033c04914020c1c4fd81c913fe350c0978067025e0de41ba837713fe009c4fe8a8117160ba43b780491402171c09983ff1b2a1c0c1738d43060e39dc37189fb1afe36fc6968e231c1e030460782f91c920c7432686430c62133430e8867182e167c09640679b2a0dd41bb8049140235fc013800b1c1e2e7c40f86a913fa1c0c73b86e313f636fc6968e230ede001454180671c9205044fb8c0f05b21aac3a487d90fca1fcc2cc87f70d5e051406884850b3e2e2c4ae816312f107364fe82e706a21cda068c28504be27f417383e904e602d4068826512ca225c4858a4b1491058e5cf82d914ae2e94098414585ce196a0a0c5910e1504c640f87490c82068c60783bb043504b6537812c818316440a080c0825f27ec4fe89ff009228040e480270a7e0172096c74906be14e4243405d85ce171c3b78bc1000a04cc4a88583184202dc45e861d159e189c09380a50f5e1ed431982a28093151c02e89fd004e01244ff894906d60f843db800511720e6c5c282ed05e204dc4ad834313621edc4a484fb165223b45ff81ab048e0a8c68785d314ee0e5202ec54700b902ee3ae87611259018611d8a2680bb017403087b712920dac4fe83e11172) (q (ReplayFast.packedGroup 6 0xe22191c2f3120a0c6c2c481ca80a3383c20787c10d5e01444208e170646278c7158449147636a46d583a51c7a21d45ae454f85e627f450082c1036e13f41b583e116a221fc44782bb011231442f482a104f2042451940cb8b3e032c13c848489ff0b9c0db8b8b089a0f1c6078be5095a0ddc27f44cd80721332283c025177d14165c5844d078e2a7c607438994ae0e22045c08b13ed0f1e5c588c4870f14341c3402f9c1e28046bf82951b12103c6ce86af085a2cac01787d5160a21046d48dab074a0eec43c83c707c501ee575807a89ff0014133873889ef32b4131443d992210f41d544af8b7e12ba0adc54b02b6031c12b41bb946206ec54c449b9c46383c6ca86e3081e126a214c5f5085113d62a38ca889c338642ac44bd9a5a0e22258c67308ad126e3e086af160a11244208e1714aa281a249c0c5018e3132045c08b014d0c065008b850a1a0c044ec836b0aed0c0650082c107360f841b582f106da0c0223dc2ef07350db6500836d0b990c8e420832288b3151c27b445388a61162213ce37185e109c5a8444b8bbe0a8c3d78b9682ff05fc26741a794021a7427d803c80c330dc61c81af034e06a403043ad96561f543fc8b050d5e385c4208e2b1c860eb21f9c7d51c9218321eec33f04c50ece27a8554817f1f54720866f0ff22c143578e170aba38ac05f41ff938607fa1cec8b1101233421b4c78d116a0da21ccc44b06390e5e724866e87170174109826486e31f4c3de434590322792180c4fb18d90b560a9815512610b4627d841f1a090b264fd89b1097a28da158c7870f1a283a144c53d109a05441b883b2847b20c44d8885884231ee43a641ff91321de4588413b88e6036a05ac4b119b501ce227823c80c30e641ce8a0c807b12ac6814007800e1f2a017ce0f0c59001e039800713fe0be2003c073000e00f40178506807b0be4282402f80e6150c4fe802f07ba01cc24b84170fa6001c0ff82f9049e22c4305880905de276425c83bf129216e460385950602225444c87a3016a018401789d900e6001c17c860b1012238c4f986f1007902d63c2813b016a26fa0ffc73513f501ce03981ff116d01ce003802f00e6093c37889d9093d02d648482d5141d01ce003802f13fa0a241f489f705ce276430586f70eda07fc12788090172151c05a87a304220ac43ed87dd16660aa414d848d07b201cc29f8897133a0d8415b869f142e0c8425586d2856322c430589d908a90846003802f10120a244fe89d913ee1e8c30588e30f0a02d43b686b90a8e07fc14286f701ea0b9c0e68735049e0ac43ed87dd166616e4154829b0d16071c24681210a7e0d8450b84ab127a1fbc23482a10b3a084460242b1800e00bc40489d90c16238c3c282850dee03d439a8383141212ac49d87ef08d20a842ce81130bba0844105428993ee1ae4003824f005e27644ff87d313fe153c3d341ff800e00bc4fd8789093502366c587c10f9225dc217844f081a18b2040c4fb072d01ee25484e080eb362403d8e371c7211e420786af1b3a10b459587d5108201ec1dd8e39076e240c1d181bf0b49001e040807513ee001c500408180ea27dc45b83bf005e27fc4fd86e90bb626c423d857c80eb00bc03a8081082e33fc20f842113fa02344ff408183fe020403a802f02a62804336860b0dea275c3b686b90e6a00142a3836b0dee27ec50e863b092627a414483f91315020603a802f010227fa0ffc075134a1bd401789d71036231c4be80f50d720ac40e3861105a2261450089fd05821cd44fd860b0dee33fc4ff8005116219b41b582c90a8e27844f48a1d131212741fe8c8103fe0b3c68a40819036280427d89fd05820fcc4578cff082e125c21f809b05de0d145618081071627ac3d2408d816a28041b9808c89771edc4e7444b946a112a241ce0f1b3a10b459584bb0faa385c4208b05077636ac1f18875078f0e8c5ae8ae4875b0eec27f407b881e3674357842d00f50b8e16c8a3505c501ee41e8b2b0f8901d6500802f00ea120c39a89fa80eb00bc3058a0106d60f9427d86b913b227f437b82c1011201ec03a83ad13fe0f1c2a38c4c878f02d44fe43ad93fa25243e98835198e2b0a03ac2f3078e0eb4530893100ea2ca2316ce170975098e3fb89770d5e098a306c3bb1c8213fe27f83e28ae322e44de85708c0f11bc4bd44ff8cde0e8a25dce0f0976278c33783a307c613fc2e5c84109be16ee2b38e228b4b2c143378e1713c5168670b84ba8b1f34b43cd45858f62279a217cdb3085d15be4248e3e8abb163c41f45598b1e38c226fcad9107d12ee56c8e30885b368c6dc440f9b421ffa1e8c6a90fb10eee73b8844874739dc3e14305810e0c121a3c5b91429003e0078bd08327172c0c9432d8bfe1cfa044c08914010c964ab8a0085930ddc487427381f610b211bc5fb0745051607d86a6816b003405a40658a9a019207dc31d077502ce53082c88077103c25d8272805f151c017403191722f9a017c3d1005e22dc4fb402f805e27f401883d106ea0ddc4ce84211a1100c601789fd05ce2f02017c4df07a2093c4ff88b90f6e27f41f4802f0842107c3b580b3046e0514006803114d620443e6832d15061b52017c4df07a227f41f489ff0f6e22e4127856f10220ddc3e6858501f600ec192802f065a242a07dc4df13fe0f442b7881111721edc3e6858513fa) (ReplayFast.packedGroup 6 0x34a0c7c60d1319032e4ff89fd0e06350c5c582e918ba02bc64e8c0f063a184c3f989b50a7231944fb89f90a8a39240de808b0032152427e8e231c1e17cc4e5889b152a22144448d950dc634b45d08cc30fee063c6ca808b0dc627fc4fe87031a862e2c1748c5d015e3274607831d0c261fcc4da85391a5a2e8466187f7111222144fb85f311362a5463289f90a8a39240de80190a9213f452b8e231c1e0e245e18b7d173e2e940658cd911a227543e38977081a20f41dd83e3074619bc72087d5089e36746c58bc5184a2fc20c7cd7f195a25dc20680730b620a140c785f311362a542cf80cb049212120c7c83d07760f8c1d1866f1c821f542278d9d1b1227545c88c7b18e626c466c88d1184a1412039ce0f1b2a1b8c4ff89fd0e06350c5c582e918ba02bc607831d0c261fcc4da85391a5a2e8466187f7195a25dc20689f70be6226c54a8c651c4627e44fd8c7113622dd44ee8c7b19b21ee4430818f0aee27546c48072849313941e28258831f31745c5831d18ca27fc5c888d114d2299c5d283ff0129032e2f9889b152a032a014cb9114d200a2045c9f913fe27f400c8a01011628042a481bd0aaa0b0417383e106d60db4440849314e20b446378a83010e2c9c299894281a7383c20786af1c460ab2014cc5d11a22e442938264803327e44ff89fd0a92295c7118e0f17160ba462e80af12ce25b431689d1138e27044e98b9f1b7e327417182e70a8a06f430989b51c9214e4014866d181e051400c85f514ca0e6c13582611b2a35fc37180d30b6219f45c88cf107f20ff42398d2d01b5034e4ff89fd0e06350c5c582e918ba02bc4fc8a5705c6184c3f985990dc636546078145136a14e47118e0f13f631c408a845709620a54696858080332e7c5c58c5d14ae303c0a289f7193a0ba405789f905c626d429c89ff13fa1c0c6a186130fe6151472482e71b7e388c70786e31a5a2e846618d9501a61fdc2d886af1722275469a818f12ee2cac3ea88410cfa09244fc89fd022a2e7c5c58c5d14ae05142d88b911b2a27fc3818d4305d202bc17186130fe626d429c8ba119861b8c2a28e491b7e388c7078c250cfe35fc00c80db0b4638dc71c8477055509266398457177600645e28d7f18c60b041cd8c57160a031406388bd1c2e225c4dd8e2b13c6342451d87831c7a0b3c47c857710ba0a6423440d39b2a27fc4fe87031a862e2c1748c5d015e27e452b8b9f05c6184c3f989b50a722e8466186e3028a36fc7118e0f13f631c422b8c250e0e193469a818f01a60dac6bf858081a727fc4fe82e701a62a5416d871281a7383c6df89ff13fa1c0c6a18b8b05d2317405789f914ae2e7c17186130fe626d429c8ba119861b8c0a284570e0e34d4326818f0ff21abc7118d9512ee2cac3ea8841022a176c4a9802118c62c1424d8e171afe38ac4f18c57147622f471e84a310c215da014c54913a606f44e882e71382271c4b7896d12ce13f450082c107c20e6c62b808b06d60db40348393071a03242a080c7117a0b6458f8087112e245c070803d05a60a1468487830002312412482cf06920cc419083c31322217442988710bba034c1508003054607541e0831b024200a2169c3f9117a27ec2ed89e7021e128c167828b0f0e2a0c16989748cfb1374684867c8cff0b9c160839b18ae031406388bd112e2dd468482cf0f05160600c816f01b50d8e0a28b9108ae2eec45d8dbf13fe1c0c6a18e0f04ca2d741b18e4118c6160233ecb6706ee1e0c426466d837a042c133813f0952299451680c5018e18ca32dc1b30f0625c21d2c00516fd0dbe3e487c100a210b45f487d480432e7c6a18b3900410ab66c483a48033383c6ca87f70d5e388c4bb8b2b0faa21046a189ff0c9a2eec6c48d9d160a126c70b836f1c56278c6ab82ad003228ea326c70713a9191624282a282df29a42938b5c807300e4133816e89ef04fc133810b095228b431942d99402163416083e106da225a017cd7f1a8634b45c582e9099a02bc16c89b50fca1fcc2cc8e231c1e14e40178ba11c6e13da017cd7f1a8634b45c582e9099a02bc16c89b50fca1fcc2cc8e231c1e14e45d08cad04c638e448084b1005d10f662e843c83870dcc0e18c6e8c5f162467d443d98b210f22a2c5450c5d12c616c8c65171631ec5c88707004612c2320cccb10a518ce133810b09fa06f444b8a5b15d6186e319861a8a47148c46389a70fc2220c4478ad51666216411c8713106e18ee07b88468c67042438684388c5f105c351462d93a627440de82e70c232444306cbb117c916fe25484fd0582117c62d45a584aa02dc1a88589121515de2cf84850eea1e0447f44cd815e0f4203ace231c1e0a5403a449986a213321d6c3e106d90e966ce83a517e60eb20f8c1b10a1a01dc03e81f108b5052e7118e0f031e103c13186af0749033e5f88bc4813f105c4fb89ad132e033c24c810b09fa06f40a58267013d120e6738c1680432e2c01040199c46383c71e856f0d4a112400c8351196e1f021cec39d0cf500be4ea802e85a732041698b22874b388c6d483a50dc62654241455d84d629222acc1b713fa155416084fd0ada0ef41b582e707c2124c28d8515119a0f6455e83f909561b4c1a78b230132017a2aac2e709260e6a039cd9d00e50e260618a3c80f710440de84fd0216099c03d402198ba0dbc01080191816))) (q (ReplayFast.packedGroup 6 0x35fc6568977081a20f41dd83b7074619bc72087d5089e36746c489d511a230942824073837a27e44fb89ff13fa014445885f300321154004817504f220242a28e49193a00844fd83690bb601cc2ce8d7f10d220ec1f0836b1786020460e841f084201f4317406185820f84191855880a327fc4fe89f90042280416081bd05ce0f841b584930ada0e4c1ec817501c20fe41fe826b04c22cc458b402d82a200b2010cb8b1c46295c4fe8019181e27dc4fc89ff0042105463989fb0b62350c6968c5d063a319417480af136a086c5d0805100c21ae43b885f10dc603d44d28d95118e0be40e38e49090a20341738dbf18f613343f28e0f000a0e6c6bf808b16c60ddc26e8a831a12123467d802d0b121a9412a80db0cba19842e7836108ae15e45cf893d0c6e18ac66a408b8be227dc3b8848513fe0b9c6df8b8b181e0c746328c7b05d202bc4da84cd0fca295c5f285bd173e25fc22b859f133101864ff82e71b7e1c0c6a182e918ba02bc18e89b5099a34b43f287f31986319463d8e0f140236041888ca9073632b47248d95173e29bc22b864d177636245e2836e80a300844fb89ff13fa1ae42f880190ee2231c028880d1136239424289a51162301c59d87dd0fb6157c25786871665014617389f90d7210544fd82850be21dc446784fd14020b041f0836b1a1a0224043802f069e0d3422d80990c02145428d8b22805f1ae4031890b10fe16242a9402197160ba462e80af181e0c744da84cd1a5a1f9400c89fd14ae388c4ff89f91c1e32742a281bd0a7239240178dbf05ce063c5cf8ba5028a36544d280210b6219f45c889d500a22034371806113fe27f43818d431a5a2e2c1748c5d015e303c18e89b50a722e8452b81450b622e444ea87c705ce36fc26687e50fe6330c4fc85451c9227dc00c8e231c1e031406388971a121e0c15b82cf0b5221a43908867011636fc6ca86e312ee2cac4ff85451c9231741f0867f01021eb40418bc516ba02fa045cd7f011630942d1406182ea0e6c2c1826b04c235fc1fc83fd027501464ff87031a8634b41748c5d015e303c18e89b50a722e843e382e71b7e13343f287f31986151472484fd1c1e28046c082c107c20e6c6c4836d0a8202241c980c71b3a225c561842d094a2cac03087d5184a033c0284021993a00bc4fc89ff13fa0b9c0c78b9f181e2e2c62e8a57028a36fc2a28e4905d202bc18e89b50a72133469687e518e2115c010808b1afe0e6c1b5802f0bea383c6df89ff13fa1c0c6a18b8b05d231740578c0f063a26d42668d2d0fca1fcc64e85391742330c4fc82e7031e2e7c6ca8a57028a31c422b864d0f8e103c3578e2300421b8c4bb8b2b0faa21044fd880d022a176c4d285451c9227dc1f08c57117a26ec590823d10d220ec57f80810cbe020c23a8c2506c502fe63180be81171b8c4ff87031a862e8432687c70e0e36543f98cc31c46383c2c0402193fe27f43818d431a5a2e2c1748c5d015e303c18e89b5193a14e45d08a5713f200bc173818f173e051463884570c9a1f1c4fd8d951b7e13343f287f319861514724801909fa388c7078a011b020b041f0836b073636241b6854101120e4c0638d9d112e2b0c21684a5165601843ea8c2500420142017c9ff13fa1c0c6a18b8b05d231740578c0f063a26d42668d2d0fca1fcc64e85391742330c4fc85451c9206f463289f70032388c70785f3005e16c41428d95134a206c458867d0116226c54a86e308aa33643fb800902ea14f412c826b04c212142cf80cb1136206c2ed8522819731cc63d8b9113aa1f1c4bb840d107a032c0a882e7050a06f416083e107b20fe41fe8b3513d2145410a8207112e08242ee81f10312062c32040cb9afe36246ce844f0faa390451d8e3d1c56385c21787c1178a1eb4612850481170b9c0de89f90a8a13f450082c107c20db4686808b14020f84160836d05ce06f44fc80090a9e05d42f583d904c2107c1fc83fd13d22cc2045c0cb06da13f406388971a1200f43c1893100020b3c04540cb82ea257c2f581e51262107c255843681170a441a4402f8be606f44fc89ff13fa15144fb801913f6269c1a2881b1162176c4ee82b305ce00bc44d84550a460024045402f86d2231c50082c107c20dac5388393010e21d4437887304fa0d240e388d7118e071c13e83690be600bc43f87e10c762cca017c9310d4212ac017408b84f205d2017ca1101b1006604589f913fe27f42a484fd037a00bc2f889d9000a1d4c3b082e70032042c133813f06aa12a41d285d504ee26bc57580cb051e021c0bc821f049222a200cc08b13fe27f42a4801913f200bc4ec86e31b2a06f42aa8d7f05ce36fc3ad87610ea600142f885451c921c0c52b8e231a86383c5c582e918ba133405789f7181e121418e8c65136a34b43f287f30b32032c2d880d30b3e098c6568ba1043632440a28b9f07fe2eac08a8953087a309427f4249857a0b82069c5f1090625fa065c5f1090a27ec653815d1362069424485ab053e161c12a865d0cf60d843d7894b175500be0de89f913fa152427e802f0216099c09f84a90a6207bc516805b018e18ca017cc9d13f227fc4fe85451c9206f404580190a921c0c52b8d4317160ba462e80af181e0c744da86130a721fcc0658dbf0aaa0b9c6bf85991b2a1b8c0c78b9f028a00bc6968c71174216c46568b9113aa) (q (ReplayFast.packedGroup 6 0x3044148075024226943db89fb14020f8414281b112da0dac06883950c120c2c00187fc80eb01d40418949118e280428687bb15520bcc3e88571030211f41b58b5100d20aec15085e51639020e4fb810b095210d423b808280eb25244638a0107c20b0405389f70f762aa417987d10ae2060403a408393ee06c4133819f03ed00d600c894913fa28041f082c10976277c01a88b90f6e208c2cb83bf0fae129c3fd856917110206142815a80fb311433d407586d6069a039c349034d017e45c88210b09015e50082c10759014620f84210f0632d2026c5db135222e45648a0310aa20944b58535072601a407b830b159a177a025c9fb035a048c4298ce912c501162a383a4807f17c401f40438cbe311a01fc789008900d646389df039e15c2016c543082e298a00cc9f9003200fc4fe802d082213f44ff84c3037206f456f82e70e9611642a3805f044227ec4d9851906ee0dd42468cfb0bb62a0c0298035117a02943dc8043069e0c24026830f04be09fc27c4035867a0d042218309061e10fa016c9f9003227f4016810b0952099c09f8a2d00f500b64fe801913ee00fc4fc880d13fe06e417384c309fa10440de854708d600b42a381bd082213f440689ff0372130c02b805500a6123409e86bb050627ec4d985190a261e0c20a817504c209ac0268035117a0fe42ad8b23166225540bf8252806b27fc1738051042207a2016c05f00e622f402587b913ce27ec030813d005a00d2025c9ff037220340de841109fa11ac02f807307fa0fe445e854709862694021834f08b6018402584150bb605d442c826104d601340eb8a4d12aa145a039c9ff00be151c17384c3041e0cf429087b9059a01844d4874d00a20f541bb830d19f501864fd811f050a14742b0405f818e1e0c246828280a30a0c3b2404d84c21572025c1bd082213f421c8aeb08ca119c591403f803227e44ff84c3007e01344fe83510096280416083e106da2a0c0dc87830625012e4ff82cd05ca0bfa01fca01003227e44fe82c108220f84686836d010627fc17382c10a1a130c2358a7f054200d40818053016500d64ff81fb054100ce15c8650805f04fc1738053018e27b2014cc5d181e0c7463289f7028a101c014402384d60cea00cc02313fa0064254810b09fa27fc4fc81bd04ce04fc1aa8c35003e067c5f18aeb09ee0a840d082bd086a038c0588277083602541fc82248047008c4fe8019095227fc4fc810b09fa06f4133813f06aa26bc5758a2d010e00bc2f88771000a151c17382770baa0a3c10f82e1057a22a4150817b01fa1624019803f0c3212342de402f93f2006409f89fd0a8e14c406280c709ed008e4fc89fd0032280425482c10f2213f425689ff0b7e117c063870a8033151c00c40218842342200cc04b006a17c44fb89f913fe27f435c80190ee2233c01780210dc6365417c8e49090a0b9c6df8b8b05d231740578c0f063a26d463287031c46350c70784cd0aaa35fc02889ff006a17c44fb89f913fa1ae400c8771119e00bc01085551afe001402580230dc636542d882f91c9212141738dbf17160ba462e80af181e0c744da8c650e06295c7118d431c1e13343c480d30b3e34b43f287f30b32098c6568ba1192205145cf83ff175604544a9843d184a13fa028c21b083a188c2cc8d2d174232b4131859f0d4a19742d2402393fe27dc4fc803500960be472485f10ee212144fe86b90032233c01782e71b7e00845c582e918ba02bc607831d136a31943818a571c46350c70784cd13f631c43c48c7b000a15540698d7f1b2a34b42cf86e313621f943f9859904c632b45d08c910756008c22b8361197e2e7a025c0350be227dc4ff89fd0d7200643b888cf005e00842aa8a00806b27fc4fe802f05ce36fc01089f917160ba462e80af181e0c744da89f700321c0c52b8e231a86383c64e818f0a8a06f42aa86130a722e7c7248a011afe36543f981450dc6166401a845718e216c45c88075052a22ec1318e371c72240423b82ab184a136a01ace231c1e1c1c03a82951176098c0b78bba805f365401786e313fe27f43818d4317160ba462e80af181e0c744da84cd003227e469687e50fe631944fb85f300a222c422a87dd0fb6041410d8ba119861fdc6398c7b13f616c44728771090a167c00482e705f23924404889b0d72233c07a802109fa295c7118e0f050a00d44fb88b10be6115400482e7101213f41f0836b0ada2df41ec85150a360d841fc82bf00c20d3c591805e806b35fc6568977081a20f41dd83b7074619bc72087d5089e36746c489d50b9e115c5cf83ff00e62d8c1bb8035181e2e2c4fb89b319b230a4612844c806b13ac1658601119a108444b845b012a012c0e384c119f600d43dc893d0c5613245084073901227dc4588c0f0a7e33646148c25089900be02885f313ee27fc4fe86b900321dc4467802109fa2804160807313f60b9c1f0836b0ada343404485150a36021c017834f069a116c591809880e7280416085f30d721dc44678789068a2bf4152836b18de0f842e64051916236542f9802113f227fc4fe8b8b05d231740578c0f063a26d463289f700321c0c7118d431c1e32742a281bd0c2614e472487f300a2226c40486e308aa2a546968009174205d4661827904d609843fb84850b3e01cc4af853d029a05442468c530a7e23841b08cd900c2) (ReplayFast.packedGroup 6 0x3141bd406180c227e203ec587100901ee17189f8809b27e41748c250732181464e804d15d101be4fb89f9034630946088c9d114a2aaa034cc0f13ee2e2c71b8e3908ee240c48086730556051a030ca830989017e2e38c1c80b703ec63d404d993a0b1c4528c0e8097068c4fb4029960a28a401440498dd21ccc34b827a807328042348038808f090411985a8808b231c060403f93f61bbc4d38a9d134500e6484878e8067046407940298f921c52010c0a9044d007e63c842c8033099c09f8048801b06f44fc801913fa003400f89f7004201144fd402193f200644fe800d003e1e244fb88b90bb6121c014803f025200cc466842108222ffc5538020806727dc01c82670065008601085db117224fc06086068043280402b819d0041007e4fb84ad0952042c27e81bd1526007c133813f033e18cc57589af037600cc02d82a1119a097415e8949050a10ec3db89fb08ee23b2019c10b09fa2bac30d8a52805327c44fb40218952280402b82c118b500360de800d004200a456f89fa8053003401080330a8e006445c800d09fa0084208879d1366176c39789130dc61eec56f86751376254c0148789090e012a014c9f913fa00345fc81ab1c920dd41bb8a8b1afe10446ca8adf18e2295c00c8e0f17160ba462e84cd193a011c0dc80830f0601a45418539173e01ec39d841d0052309460785950fd614a459c84751a820a5425e85990586103c046404786ea0ddc5418a12806728041b58458805b276419640218a8e00cc00684fd00321eec01088cd0b7201843ce4021804200cc058800d008e27ec00c802d06f20dac4fc8a570b622e2c1748c5d015e20746398e0f099a01342928e4900be003401689fd003227e4019804713f600840588379009a26cc2928e4911721edc3e6859f06d635fc5238dbf0dc636542d88b8b05d23174057881d18e6388c70784cd193e303c18e8c65043631ec20e8205171e0994696879b0b32098c19f8cad0b9e2e846148d41184a13fa02fcb9f05c6319410d841d016222e43db87cd0b3e36547118b8b14ae2e7c1718c6518f635fc5238dbf0dc634b4612879b00be16642e783dc80c3175c0184051853e199c240404d81821a6a016c00d13f227f402389fb004203d400c88b9006602c452b8a471b7e1edc6ca85b117160ba462e80af103a31cc35c894909fa133427284e9165200b429f8421083e23a40188e49018217442cf89ab0546091c612839918ca086c63d841d009a1c94321858307fe1d0a026cb9f00be173c294804d11f6091c47a80191172295c2d8800d13f231745c58a1110ee17846968d3519721eac4d08c0f029619e45bc404d927a271434e4047806613c400c4035917a0ffc0b24033801a27f401086b90032151c00283008043006400689f913fa00cc278854713f600d41bb83750042022a01ac9fb050a151c27e8b1509ca2ca40188421083e17743c185eb09c605d40ec8a188067151c4a484fd1402015c1f0836b0ae62f0c2498683165201441448aa913f6222425d401b8cf623f403e400d93f227f401a8061003600cc00c89f913fa00d40dc841513f6011c006804c80c327dc085819f00f5017e5c58b9f078e229a026c5470279011e01d86b913a6029c34e893b127a237420a89fb03620a143b887bb101a22e42f881b914c2013400082b70abe332403785dd0f161e142348857133614ac50888a1008e1dfa026c41513f606c414288b91506020c02f89fb036213f40308547009229f4235804c814f1eec40685f111a60d642af8a2a809b075c53f40338036006445c89f9006a013401989fb050a06c402fc71f0bba114a026c019003627e40598019003627e44fe80350076013402f89fb014d02ce4fb88a509e227ea053c4fd0a8e19f4212405f901a22e43dd86c300be26a42ed8c3b0b4e155c1a4829f10ae29b434e80f710ca21844c1882f106e24ec244867b0562162c30b824511a901a61748c5d015e26d4034831d181e042c2548267027e28b2034c2e918ba02bc4da83af063a29a46058c0f0c8e12a4200404d8032006c4fc89fd006a06e42a688b9006627ec0268011027901364fd81b1050a047c0dc878314ca1c7c2ee84630406076c0eb8447087100ce00d84f10031006e01a801b1402050200dc035082200d44fe8a01070e27ec00d89f90076015c0dc8a6107c227dc00c87bb0582017c50088c70ae20dac35a81a6803727e44fe8035140200640a080570372298450083e1070e27dc3dd82c113f6176c4e8854d1172280428685650f6e20940268069079e006c08480330f05022e3c185ea810706e43c18a8314c215fa01ac9f9010627ec01a88a5074a151a023c801008d00d604589f7003225244638083006a27f44fc880d117226942a880c1105215944df85d7000602c42a38121101a15943db89fb036e252446380a7050a253c34787fd0d6a135c15e84770a0d02c62f887710909022e0418019006a27f44fc808a814f06c4177865b02a6026615b84190239022e4fd81b1050a27044e389f71292231c27e896d12ce22e42a880c10aca1e9409089bf0bba1a3c43288610416000c32f85950b16135c2f182130bd216d42f282bd100610e45df8a0f021a12ac3ba86cc810700d4278801880eb03040e78667047500d64fe801913f2280428682c107c20c444638949006a27ec45c89a50aa2)))) (q (q (ReplayFast.packedGroup 6 0x151c20589fb050a06c409f889b0b8e27f45c1860f14a209bc2c484a915690076037801d0dd6011c2a389fd00960b9c500804d06f2202c23785ed054a01f45a685bd1572031445e889716ea1ee400881c0809b00745698b8b05d230940ad86ab07a232740378a011a5a158c0fa8a5713fa012c38186e31b7e35fc6ca84f1022a350c4a987f319be01346bf8a010dc62e2c1748c2502b61aac1e88c9d1a5a158c4fe804b0e061fcc66f806f003a1bac37380470a8e0b9c6df89f9039202343088c0f173e09cc16380fb19220cfc4e4897717d62cac2288d9d160a063a026c7f10a722e846568977165611440de8d431a5a011c2a389fd00960b9c3818a010dc636fc61289f91afe2e2c3088b9f078e01344e48beb1b3a2c140c7401d9402034c037804706f21b8c6bf8c9d171630940ad82e906be1d2429c89f918e6012c4fe82e70a8e27ec0e48611173e295c03385291a5a0cfc26887031b7e04bc6298d95181e14744bb8e23165611445c58e0f031e1f5458285cb1b3a04c45f583e30d820e8c338801d028d034e50086e31afe32745c58c2502b60ba41af87490a7227e4639806f009627f417380470a8e27ec0e48611173e295c03385291a5a0cfc26887031b7e034c6ca8977165611440978c0f028a1edc6a189c917d63674582818e828b1b8c64e8b8b02b60ba41af87490a7214a4696833f09a236544bb8b2b08a2295c63989fb0b521c8433886c117d63674582818e825f0724142854705ce04fc01784a9124a10ac0c2812f018a09c40b688e111560c62069c9f90115011e4fe804b05ce01bc5008547008e1bac02ec0a9134a20343bb85c7022a07d40ba83610bea17b42c587b5030214b2023ca0100de012c4fd89f901a6303c64e8b8b184a056c174835f0e9214e4696879b14ae31cc4068987134a151c4fe82e70e061b8c6df8d7f039236540238cdf0166350c5d08cad12ee2cac2288611173e05144fc804b13fa0b9c500854713f607243088b9f1afe1b8c64e8b8b184a056c174835f0e9214e40378d2d0f36365466f8dbf0e0602cc6a18ba1195a25dc595845101a6303c2268a5718e61c8402e89c917d636745828671178a1f042248e0f0279051603385a913921ee45f58d9d160a383c09e84490f822f1433886dd0dca0aac4df834b0c7d04f627085cb028902ce4fd8285134a20343bb85c70f6e17142cd85dd027601141bf8361024204a42c580b281a722944fc408d827e27f42c880a70a7a02341fa85f5000205ea025c9ff0f6e280402589b11225012e5008d2d13fe0efc6128b8b02e6303c226813d0a8e1edc6a086e31b7e0ba40ad86ab07a227e46bf8c9d13f631cc3a48285039214e40698ba11b2a337c045859b0bba17442eb813b0b72030427181771356012c4bb89c9165611445f581a0811727ec0e482850a8e26cc29f837506ee2a0c045825b023232120b9c9ff0f6e28040b989b1122505ce4fc88a513f504f60378a0113f2046e4d2880d13fe1edc4a48575077e22e42e2813d0dd602a4585866700a2046a09ec80d13fe1edc4d285c51172151c4a487770b8e27ec142859b0bba04ec022837f06c2059409081290b160bcc059411b945e0a8a059c4d90bea3084296406f8a8e05cc4fb89f913fa02cc6bf8a010dc627e44fb8173036e36546128b8b182211340ad82e90d56068c08d83d1193a14e420e84f10c46337c6a18a570a8e27f43818dbf173e01bc026813d17f622445f589771b3a2cac2288b051c1e16842e5814508922f143e041b793f227dc45289fa81670b9c09f8a1303a202ca0b9c173140226c44ff87b7122505ce4fc89f7114a27ea0a5c4fd027e12a41c287830a6105160a2814b02e638f42dd856e8357293c59d41a78dd6226c2fc807d161506866ce8b05031f383c0c7419f93fa226c5a685470ced067622e8c00831f16842e5813107c60e8c0a3814b0ace388c4dc418b814e0ed449240a789520724528813f0b2205b45c680a716b10626208847083032d344ac417583ea05d20bfc987118e15d44e883d70df2127a0bdc07d053d04ee4fd81c9050a3322094c7770909042e099863c820b0fbc085801f16561f540a3811f1b3a1abc41e812907c604ec71e80291371012e02e8105009505be3718c071a5a1f4c19f8d4312ee27242068beb02dd05e603d8222808f280443180470f2505d63bb80a90c8905ce094813b07c505be6ce883d089e0fca00ac3e30faa051c1d1401180220054624415b85d20e644fc414b9c860e5a0a3ce41072d051670b884a827b34dc3d5413b9c92306a098ce49077504a672486ac8247330c207411f8fea103a07dc0fb0455046e615822a821b1cf46c5410b9862362a028c5b900a1042632f839c820b0e2c4fd40fd80f604c207bc6fd068d005e0088017049901264d8804881e7269429240e38a8e0e22070ca430925036e49e81fe81b30d944fe40d3883a163a015c02b09520e1414e40cf83a2074c53084f4819717f428440bf90122eaa048c6930942108c28e857b01220784106400f93ee099c0de84ad082213f42978bf902160ddc21c8c3515de0a74222800e815f27dc146813f0c4a09c414084110952046c05784f309da1a4c20183fb0e361c3c4aa8173096a133c181830d147d02ce015848d17c902be5ec811b091902a637787330701029e17682f10389023601781c48107) (q (ReplayFast.packedGroup 6 0x151c1b583b912a2150427d850b002e0c9c194878312d2064c080804b16a90046012889709520e142c6829d09960042012c9f70eee1bac58583490b0e01746858395007a19740e5844a803f00744fe836b07c2151c01c800913fe1edc45c801f004a015c4fe83e106d627fc3db88b9004a25242ed89b1118e15d40148141007e13c442a82a310e20e5202bc02300860a9c0de8c4c80970374220404393fe1edc4a483bf136216e4014c07513fd00962ed89b1014a27f2011c4fb0a8e0dac4fe84ef11821184008401f93fa165421480428037151c02540098a8e006c4fc89fb004a2d9400e81c90a7a05440a68c61003e350c1b88009011e0dcc29f80c112922af42558029004617cc27d89fd05821ddc1f080670129007e00e89fd0046038c70789fb003a006c0e480091b2a27f40118703193a2e2c17489f9050a00944928c0f063a1d2429c8d2d17420d7c3cd8b9f18e6295c5d28179005229744e483ef024617cc29e814d02a21d1463b808f1c460b043bb83e105ce01dc213801f1b02017c033858902e1007e5f5801f1b3a103441e813101f60e8c0a387d5089e1b8c02b404193fa0f84069402593f600740e480e10013006c0148023003a274446389fb13f2009400e801b02fe27e401489fd00460b0440d88b10aea269400440258a7a2d940e389d113fa0f840bf814d02a20dcc5388087011213ec16089fb03920a14173804113a217cc4fe881b07c205fc2ba84fb0582231c3bb87dd0fb601f443f86fb004a2bfc25989470cc619844c280fe80830b54031803d08b6135c44b811300b2080a004c9d113fa0f8427d88c713f60724142836b05ce002406280c7072a02245548897098e00f449882d50692000426985ad171a17741cf811900822c62014c9f913ee27ec1428c428047151c00e801b13f607244ff802319fe023c014404792920dac5948aa8805313ec4ff87b7115e1f4c4a4836b0a7e2ca404688891551008e2a389fb13f20a144fb8c42803700744fe83e113f227ec1b5854700720194173895101060b0444b801b059e34243c1401b93f600741b5802900e601944fe83e10a8e2cdc45e82e701920b0427d8141039214fc4fc80a7008e020c01c888b01c6383c594896d0036151c4fd81c90a7e22f44fe82e70f6e0ce419a833701660dfc060851f132200441ca8871140a2a0c114401b981e14544e089c714ae2e7c1fe83f91b2a1c0c3bb8dbf132216a4011824b0036342c2c4858b1636179c1518b3103aa055411a40239a5a2e2c639805b13f6327452e8d4313920ba403d87490a721c24711835f0f3627e400e8e39020a30940118bc480cb01cc01489fd003a0dac1f08547007227ec0e489f913fe25243db88b909f6050429f8b29018223c403289ff129205042a3836b039213ec59487b70a7e23c406089fd05820f8445c877712da046c1ca806f0f4a18242fa88710b162a12032c08b01c21084032877b026e091c15180a50bba070a052c0a510aa21d41ca407393f627dc45289f8805327f400e836b07c2151c01c89fb039236fc69689f918e632745c582e900e61c0c59b82e701c625446ca88bd07f20ff40418b9f0bea295c03d874906be14e43cd81090eee0b0427d81410a7e029c023888b112e388c607851500b6297438481291a8627241f7811f1c1e1abc6128023178a0434082801f1b3a38dc71c8b2b005211e44808903027a06fc33d84491a161f042c58d81054620344dd402393fa2e2c3388c37187206bc0d48023141904a62ba89fb03922ca43bb832b01660dfc4a7890b007a162429b410993f627e445289f680e727f400e836b07c2151c01c89fb039227e44ff894902120b0427d8b2915520bcc3e880470106046c2ba889700e504264fd89f9114a27da07dc3e313b60eda06fc0c1132224a2069c2e7163502564fe888106d60b9c628408f88220942046c0c102c9022e2a383bc80fb0bcc43f836b18a101be4ff854d028225b45c288b9008a0592023c1c906d6151c07083ce80730bc4596401d803a17cc00e8a0113f200e4023889b0b8e2bfc03e828d0cca18c43158635018612e432783ff01be01bc03382bf116220244fe89fb0116023c2be80a50f720252026c5f319c100e60238a01003a226c2f9807d011a28044fc801d008e171c44d85f315fe198c330877700ce151c404852d0b12036c4fe81c901a601344e58039128a24ec14b89fd0d1a1b6c47b83570f32257c1e483b512160d4c2e189fe81a7280400e80470b8e226c2f981c902521ddc2db8547116220240bf86e31b2a2e2c1748c2502b61aac1e88c9d1a5a158c2cf852d0b12295c5cf89f91afe27f45798c0713fe350c17980090e0604bc3f9853d164e303c66f814d01f6123429c8c530a7e147466c8e23058e383c0b7408d93f601be2e083451615019e45888090b8e226c2f98aff0252042404581aa809b072414285470315011e2a38a01003a20240de8046809712b40a5404793f227dc09f8911003a011c025804d13f617cc45885db05920a2c5da404d8be627f401782e7027e280444d85c703622e0c2158185018a0f141da827104de16242548c531156238418f404b803a280440489ff003a27dc4fc8a01009613c44fd404b940227fc459813f1136171c0d88b8308560f1413c8a9b09721edc313853f10a5011e4fc89f71402007444d88131066) (ReplayFast.packedGroup 6 0xc1c4fc8af5138a007400d8c20803b17c450085c70e46057c331867b0f5e1724014400f801227f400782ed05e227ec0e48a01060e27e400d8377091a2a0c44b81190cd1006e4fe82e713fe22e462984a70a3a009a00ac18d005e27da008c9ff0f6e27f404988b9175d003e0048057000a27e44fd800f006600942a389fd18460a140e48a01002219dc0cf8be500aa06641f38acf06ee0dd42c48a8319f6097c08c819506ba028c25b8a0d0a2a3212008c009000a27e44fd800f0066015c012854713fa280418389ff0f6e00441f588bd0f2e15ac013401193fe006c500400f80ae27e44fd8285039228042e38547001200143b789fd0be2003c17389ff047e0efc4a4803f17a6009c005813b0a3a29f42ee818908fe16bc0be867b16fe2602007ca010dc600244fe800f129227fc6ca87031afe34b44fc8c25078e2e7c5c58a5701fa350c5d08cad12ee056c17487490d560f4420e879b19be36fc595845113f60c1c00a805a801f27e461283c7173e2e2c52b80fd02b60ba43a486ab07a2107400480050a8e34b43cd805713f6280418386e31afe36fc4fe800f077e1c0c6ca8cdf00220efc00486bf01e203bc2a38a01049e17c407a81c90b8e1dbc4fe87b71172165c3dd84130ff6194c4fb858906a612a418b82e107ea0b1450587950a22263c234826d005e2ca449940119a862e846568977165611440088015184100460048a010b8e00140c68b7f13ed003e4fc8c25078e2e7c5c58a5701fa056c17487490d560f4420e80091a5a1e6c500824f00ae27ec18386e31afe36fc4fe803f0b7224dc255800f0e06365466f805d1402093c2dc80050a8e17c44fd81c9060e27f4025815700a2000456082c517c22f7c088801d17360ddc0088b4d07d60cac369405d9a862e8465689771656114400a805b801228042f883070b8e151c002876f13fa0f3c61080b7184e167c707805b18a5003e500824f0b7227ec14281c9060e171c2a3876f13fa27fc5e9804b004e002c028851d14fa289c0c4847f0d1a003a02bc9fb001227e400282f300ae00cc00489fd00ae25244ff8d950e06350c5c58c2502b60ba43a489fb14020c1c3718d7f0d560f444fc8dbf173e0f1c52b80fd1a5a10743cd8ba119be32b44bb8b2b08a2005402e4033929227fc26382850a8e27f41ad83ff0cee2f941a0837706ea0c34541803319f5015e17989f913f60a140e4800914020c1c2e38547000a1dbc02f806300ae204455f880b101e02fc2378be5173216e445e89ff0f6e14fc5cd8855114617740b484e308fe14440ee81e30c9605445874057801227e402b805e80c717ec09587d700c62b3a027c7e31401006e4fd81c9060e171c2a3876f13fa2b3c61384fd0b12006c4d9851d00ca0ddc1ba84d51506013c684848c80cb1edc45c8b2901bd018e0cf89fe80af27f41798a010b8e151c00285f100ae27fc0cf8be50e462b3c1bb83750c5618dc2c4812b19f62c9c1548157112e0804269863905d5017e4fc8a57173e2e2c61283c701fa056c17487490d560f4420e800900ae188c50086e31afe27f44ff8d9519be1c0c6a189fb060e36fc6968ba1195a25dc595845100ba00564fe870318e627ec2a38dbf1c1e063c5828d9d17d62724017806909be15ac00a402f805e31f202ec009140217c417981c9060e171c2a380050ede27f41e78c21016e309c2cf8e0f1736016e26f851d002b04c4711801480af280412785f101ea0bcc4fd81c9060e171c2a380050f6e1f5c33385b90536012c4088abf18421c8c0af867b0cc62e6c47488f504862424340404b85360aa445c87b70be227ec14281c914020c1c2e38547000a1dbc4fe805706ee0dd43e6805b0be227f409980b10cbe27dc310870b0095016e24482a310b603442ee868b027627dc01388ef0e162eca02bc8b914023084613819d0912144428f84e8809705643a14047998e1f7c1de403f8c9202ea01ec7b7001205744d88547000a27f42dc893706fa27d4255841108da2efc16286b301ee2c2c14f868913ee0aa401a84f2805323a462940258bf617dc2dc8762803f0c1c4fe8723159e13f400e8589003500764d9851d02c20304151401b8392314c3ce837706ea225c5418826802327f456784fd0b120e843ce4009803a0dac008801f13b6002400d8747068a2c2c4fe83bf054a0d2400e84fb05821bac59989b1004a1e844668b2903a2074c1a1850f059e22243a64025803600440048747068a069c585801d003e270c2c3877706d213ec4fe82c1136217cc1f088891a160e544ee86611901007e004801100361d1c1a28b0b13fa161c1a481a7003a1bac599877713620da42f983e106d624c41ca8a71127a24ec04386190ee6320443e89dc803700744fb89fd0582006c4fc4017826a187a008c011018600244d8801d13fa0f84067836b0a8e13d4071803907a60bcc4ff88bd12b625243db8137002e151c0618925051a27e200bc9f709f62ca4023801713fe252445e87b7136227f44b6808d006a104405489b7087207ac5384017804623c406082470546174c0524011803a27f41f0800906d6151c01c801f05ce020c44b891d13fa0dac1f0854700720b9c041889712a217d459b88bd09f60b042ed89b10aea2d1c00889fd06d60f842a3803905ce020c44b89510bea2cdc45e82c10cbe2a8c2c98b0b13ee0fc425489f9027e))) (q (ReplayFast.packedGroup 6 0x50c10e811d001e0b14359800517b2002c00485430031002e4fd89b1076207e417e87d705ba264c2c38797117a004414e81010d0a060c17d4005804a27fc00b802313f5000601289ff001227f401482ef0a86252420b8027005628043db89f7000200ac50089f700520c1c013801313fa002424b84170a860bbc00281bd02a60a1c248800b0f52308c25f8b22800327ec1d880170dd6199c3cb8237117a2c2c00086b3029e2142009c02513fe25240048417005628042a187b7002622e41278bd301621d0c33381bd053606b402740139172004a015c00913fa00a42a1800508f500a62f9802513fe22bc00480291402202444d854313fa0bbc3db89f9082e125c3e98893129224844f980f3011900a6014854b001100a6014802513fe002420b82d7115e1edc015800913f227f42808bf703ce0bd2015c3c313f500a6004854b001227e401289ff115e1edc4fe8417032e25243cb803b004d009600489f90a8a27f2011c0090a8600644fc4013822e004a00fc9b30a3a0112003c00713f1007630582b480370fdc252853b0765005e01386c4802b00240d981530a9602040e2800f801202644fe400b93fa00241778495016900260068009001e002c3a380150d7a1afc17e87b5155e22c41e14015801e00244ec800b0ede320a009c0f90cad002e00780090ede27644fd85ff002627dc35c81c913fa0054173800b0dea1bc43798b3312620e0c255893b003e0b0427d836b07c22d4402084e707960f3400b838f011231444f082a110f621f466382bf13f2251c01380cb17321ed432f8a110bbe267c42e400b93fa0054173800f00121dbc4ec89fb0bfe004c4fb86b9039200145ea854700460b0427d836b07c214fc59483d9038e22f4005868b003617fc3b7880919f2036c0f6401b94e20e54043801b110e21f44978c508037002414d878501ea003c4ec85ff0ede006c44f887f19022bd446f885c8037013430e86290471002e00780090d721dbc5ea89f9001610cc3c2812501ea27f400d8b33053e2abc1ca83830f6a0072011c0090ede004c4fb86b9001e17fc5ea89d91402202467c80db0046232c0e381ec80470024007801b1401007e004800f02c6280200ecc8110b9006e0928162802b002400989f70d7227ec4ff85470035004e0078009002627ec00f89fd13f2007417383e105822f2414285b30029007e500889b13b217fc6038a010d7a1afc3ed8156803b27fc25c8a47004e05045004013801e00244fd85ff039227f4254801d00260b9c00f82c109f60dac1f08499117e227400a8589020e026c1e6838f0876225c53880a100b227e41428502803f27ec00e8009001e1bc437981631401004e00486f5001e004c4fc401d801e00243b781c917aa151c145801b13fe27f4173800f001227e40cd802f0a7e007416083e10029007609285ff0ede28041e6889b101233e40b189070272288a00ac9fd09521dbc00a80ed0629006e004800f13b225243e98a47008e280200ac88d0cd5004e4ff84b9005a291c0138a010392139a008c013017a13ca007c00913fa00142a389f9001e0f841b5839b007225442c182f313fe22f44a487b7026e1e5c4ad8025004e002c00e86e9136200440a0812d128200d41518a1b048e176400a80ef01e202740114015936216e447986990a6a008a008c9b1117a1b2c2ed8049143619ea007c547001200143b789fd1402171c00786e90022005400f82e707fe067c5f28bab01ae0ddc1ba801b0bf6063461389f70912122c3ca8511058a00aa00dca01033e00240ae85c7003600243b785f1184d006e500819f0b8e27f4244848b0f2a1444162802b13ee2c2c3da879f0035007e500800f09e227fa00ec14113f5006e0c382a2802b1ba42e38547000a1dbc4fe85f103ea01243c48ca7003a11bc40883bf0b0616f41998127159d00460078a0113f2002400289fd005200444a48b2f006500464fe80091402003c01481c9060e27e42a38005002220442c188bd07fe27fc3db8015054a018c3cb8091004d00564fe80050a8e20442c183ff13fe1edc405815d13620c1c01f401193fa0024500800f0052171c4fc854700220b9c0cf8be506ee0dd40308015001227e4500815d1362171c3b789fd0b7200bc4fb8b0b0f6a061c00d89b11402080410c87950d2e02c4244401b95821e7c47380250d2e211a008c0091402003c01481c9060e171c4fc89ff00360a943eb801106ee0dd42468a83112e0464334401b8012003c4ff89fd140200a40e4815d13f2151c00285b90096009400d800f140227fc3db89b113f200d434b803c8037160c1bb83751506327c4fb86eb00a2006c1f582f114c2225c683401b8b8e1dbc613801e802317ec2a3876f00360042025c7b702ba26c41838547000a27f43e8803f83f22c2c057402993f2072418385c70a8e00143b789fd0be207d4024801d1022160c45e832f004e14745cd401d8f1217c44d8811502160d82007c009000a151c500800f102227e44fd85c7003a0efc2de818d16fe27da00ec0090be203d44fe80050a8e280400788110b0622f4407880b157e27e44fd828503920c1c2e3876f08de2e642dc829b003a25244a289ff0b7a1c8c0af86630cf624243d786810486314c29f851d10aa23ac2ee812102d211fc105401d8012003c500846f0536203c2dc80f5000a151c408805713f6) (q (ReplayFast.packedGroup 5 0x85c38280170e4d003627889fe801331bc007801d13fa29845e040058002001c27e8547037a002405c8011107205340a8848d165210143b48013001a1ae413483e900361dac24783d9012e27fc00283fd07f2236c03c87ef0e2212745b440158a8e000405c8011107205340a8848d000606f4406880918de2e6c03885dd006227fc4a883e913f9004600080030172151c14289fb00220de440484f113fe25441f489fc8023151c0008007037a0a144fd89b10016176c52c828b09fa004c13480b900220a9c37f86030e5606941828add003a1c440f788bd117208b408189ff05ee19645a283df06ea12341f682250626014c25b80208023004c005828513f6176c14580190da21d7c3a78729002a003435c8001000e06f413480b90a8e27f41f4801110a6059c19782bf042e077c5ad8a390e2227fc081816b00fe01e40e682e7055e33ea00cc285002a005e000800b13f6004c00180b90a8e1a5c00b801113f9005e2ed8b6f09a61d42008c3e90021005614289fb002600043828ca6801b000427e81bd0019004e00087cb13f1004645c8b2f1689001622d83e911b629ac15e829d112e3282001c001000e06f41348a0106d614041f280850d9e00141c8806b019a0a8400180d5006e27f2001c001000e28041b58005167a10c4000800704d2280436781bd0a020dac1f28085072201ac00280cd0542039c074800303e6039405c800b0a8e24645708013140200040de854715c20dac28080850cca27f40da801113f1004e65283d313fe03ac1b3840904620ea41d385df042e007c11740118002001c0de826903e602e400585470f9619544fd891503fa0644541400f93f61c044a6400993f200040038417013e151c3e5881513f6003c00080b90a8e09a40a9836b00122802007c4151881002e000800b015627e2006c9fd000e09a44fb871900da09d40a480d90539002e00689fd13f2002c2a380ad13fe25241f480c30d061c5c27e81bd165209a4421828d14e620e416f8aa9012e29942c18b9b18de22f41498070801b1f2c4fc400b86ea0ddc0058a8313f1002e061854710720a344fc4009922a0be460a400594020f941924001801a002400289f90c2a17c40004005800a280400085f5004a27fc00485f10bde22e42a589f902a6095c29e828b13f627bc4d885db03ea28dc34c86970c0d001600085f5005200244fe854308f5000600489fd000200ec4fc4001800a002400089fd05de00944ff89f9002a27ec1d881f51172010a002ca0113fa0b04004849707c2105c68681eb07b500064fc89fd001200ec000802513fe00244fe802905de150c4a48497082e009c0158a010f6e) (ReplayFast.packedGroup 2 0x27e4000800513f9000600a8547000202e40088839029a05442468013037a002c4fd8789136200244fd8003001a00040038269037a01e4388854713f626c400585db00261e2400a80b9002220e40a68151091a27f41f482e712a20f64305801d021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080100000004000a000000000080020084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080100000004000a000000000080020084000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080100000004000a000000000080020084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 101, 115, 157, 159, 174, 204, 215, 228, 231, 235] 0x8900080100000004000a000000000080020084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
