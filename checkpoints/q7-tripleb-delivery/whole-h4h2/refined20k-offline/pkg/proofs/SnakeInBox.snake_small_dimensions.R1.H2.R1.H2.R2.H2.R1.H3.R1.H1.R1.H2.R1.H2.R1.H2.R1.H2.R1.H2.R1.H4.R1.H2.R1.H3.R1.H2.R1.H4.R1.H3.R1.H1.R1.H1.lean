import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x102159) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xda19416825)) (.fork (leaf 0x12223c46889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1b43284d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1d436865) (leaf 0x13783e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c678c7)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14685c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe75c7250)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2d857) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21a433849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11d80a)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf5de4258)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xc21742d81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd55a3246)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c31847) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb5563234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023f4768dd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xee5d5254)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234467851)) (.fork (leaf 0xe61ac32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be33c4f88f)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12789e)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11f88e)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfcdf23e2)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c631c61883)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x340580a012223846010) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd159b244)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee3646b897)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xea5cd252)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842f851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xde1ac33863)) (leaf 0x1b22644b889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11e88c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x14620c11803)) (.fork (leaf 0x19623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12e8ac)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742d81d) (leaf 0x133836))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd8daa248)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb956b236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x87)) (.fork (leaf 0x1021fc3783f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf1ddc256)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e635469853)) (.fork (leaf 0xe619c31843) (leaf 0x13683c))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1622bc568ab)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe45c1380)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da39462865)) (.fork (leaf 0xe21b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x120890)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1541a815)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61742d84b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xde19c17827)) (.fork (leaf 0x14224446889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcf597242)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728e3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x129822)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1b235c2c857)) (.fork (leaf 0x114197) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63dc798e3)) (.fork (leaf 0xf21d439835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12681c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d21a433849) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc05792f0)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf7de825a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a232463889)) (.fork (leaf 0xfa1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x16a2744c895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021c43786d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x124818)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11b806)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b8a6)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619431823) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be35c4f897)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21dc33837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe35bf24e)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239462865)) (.fork (leaf 0x1d61ac3182b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc758730c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x420740c815)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfedf63ea)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x16626c49883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde1a433847) (leaf 0x11f637270))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb355f2bc)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12a8a4)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd619c32863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f44087d)) (leaf 0x1722844c889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d432855) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe05b9370)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61b435863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc3d802fe)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de3ac678af)) (.fork (leaf 0x1e61cc31833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdb5af24a)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbc5712e0)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6604c)) (.fork (leaf 0x14622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf3de0258)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235469895)) (.fork (leaf 0x1ca1d432863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe65c5250)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcb58f240)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8b1)) (.fork (leaf 0xf617c2e85b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720d412815) (leaf 0xea1941a825)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d638c6586b)) (.fork (leaf 0xda1942682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd212423809) (leaf 0xce595242)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e434839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe7dc8250)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x16e27c4b817) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbf57723a)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12d8aa)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1151c7)) (.fork (leaf 0xfa1742d855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744a893) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10a16f) (leaf 0x141852))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd5da4346)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xce18c23827) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb6565234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x102a03) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xeedd63aa)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c48851)) (.fork (leaf 0xd619431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba3544e895)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x148689510))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe2dbe24e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc6d8623e)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x106605262))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1622b41882d)) (.fork (leaf 0x16625c49883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be35c69857)) (.fork (leaf 0xde1a433863) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb255d2b8)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xf61cc3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeb5cf252)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c821) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c440871)) (leaf 0x1722644a889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e638c698b3)) (.fork (leaf 0xf21d432855) (leaf 0x145683504))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdfdb836e)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc357f23c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x12222408809)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef25c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0xba1542681d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x10914b) (leaf 0xd9dac248)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba56d236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4f01e)) (.fork (leaf 0x2022043f871) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c828)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61cc33863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1de3ac578ab)) (leaf 0x17a2844e88d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1288a0)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xca58d240)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x130830)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631461883)) (.fork (leaf 0xf617c2d84b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x620bc1682b)) (.fork (leaf 0x16228448889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63ac5586b)) (.fork (leaf 0xe21bc35867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x122894)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c63897)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63cc758e3)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe95cb252)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1be17c2b81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd219c32863)) (.fork (leaf 0x1422644b889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc32855) (leaf 0x144681286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdedb624c)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1d21c434865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc157b2f4)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x11620c05803)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xf8dea25a)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xda19426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1161ed)) (.fork (leaf 0x1021c437851) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd7da8248)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb8569236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x85)) (.fork (leaf 0x1021fc3b86f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf0dda256)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e6354698c3)) (.fork (leaf 0xd619c31843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc8589310)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x11718d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xff5f73ec)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e324638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1a62cc49883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd45a1246)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee35c63897)) (.fork (leaf 0xd219c23827) (leaf 0x139842))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb4561234)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc7587b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xed5d3254)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c64851)) (.fork (leaf 0xce19431843) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x17a2b44e88d)) (leaf 0x1b22e44c889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe0dba372)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c6588f)) (.fork (leaf 0xc217c2d81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e27c4b893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xdbdb035e)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0xd219c32829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbd5732e4)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6d05a)) (.fork (leaf 0x14624c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf4de2258)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1a432825) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe6dc6250)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a4728a9)) (.fork (leaf 0xe21b43282d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x121812)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x14227c1081f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd3f8)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x118a2f)) (.fork (leaf 0x105159) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x15a29416825)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcdd94242)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de3ac678cb)) (leaf 0x1ba2f44e88d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e43a839) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe75c738c)) (leaf 0x1722dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6588f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4768d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d21c434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10b13f) (leaf 0x11d88a)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12d82a)) (leaf 0x17a2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 11 (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xba16c2a84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd5da4246)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde19c31827) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023f4768bd)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee5d53a8)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234467851)) (.fork (leaf 0xd619431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de33c5788f)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39857) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe25bd24e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc658523e)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xda1341680d)) (.fork (leaf 0x13a2344580d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12f82e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 3 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a632c61883)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16625449883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c244)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb1d5c2b6)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023e47b8b9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xeadce252)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (leaf 0x1422644a889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdfdb824c)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc2d7e23c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x18620c21803)) (.fork (leaf 0x13623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfadee25c)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xfa1742a84d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c2b847)) (.fork (leaf 0x13e2644b893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e23bc678af)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xd95ab248)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125643484))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb9d6c236)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4e01c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xe619c31823) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1da3ac568ab)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x128820)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da39452865)) (.fork (leaf 0xda1ac3284d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc9d8c240)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x19e27c4888f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18e31461883)) (.fork (leaf 0xbe16c2984b) (leaf 0x131832))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee19c1b827)) (.fork (leaf 0x16224446889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122814)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1298a2)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c4784f)) (.fork (leaf 0xbe15c2781f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20238440861)) (.fork (leaf 0x13225c4a889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63dc798d3)) (.fork (leaf 0xfa1d439835) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12689c)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d21a433829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc0d7a2f2)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf85e925a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b232463889)) (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xba15426845)) (.fork (leaf 0x1aa2744c895) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10f1ed)) (.fork (leaf 0x1021c437869) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x124898)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a844))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf05d9256)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae35469893)) (.fork (leaf 0xe61ac33863) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x14227c4e89b)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe35bf37c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc7d8830e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7a0d40e815)) (.fork (leaf 0x11518d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a626c49883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123896)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1a433827) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11a804)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xecdd2254)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344678c9)) (.fork (leaf 0xe619c32863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc4087f)) (leaf 0x1b22844c889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d432835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe0dba24c)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc4581300)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be344678cb)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xdbdb024a)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32849) (leaf 0x13b846))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbcd722e2)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf45e1258)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xca18c22825) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe65c5388)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0xe21b43284d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcbd9031e)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1422741081d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1025fd260)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045e8b1)) (.fork (leaf 0xf61742d853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a224447889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d638c5586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xced96242)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e42c839) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe7dc838e)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe16c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xf61cc2d853)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1d21e434867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbfd782ee)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf75e725a)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19231c62889)) (.fork (leaf 0xba16c2a81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10c16f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd65a5348)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xde19c23827) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb6d66234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021f43d875) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619431843) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17e2dc4f897)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe2dbe37a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc758723e)) (leaf 0x1161a7))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2744680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca324628c3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a625c49883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1bc34867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f81f))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0xf61cc3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a824)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023e440879)) (leaf 0x1b22644a889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d432835) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe05b924c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc357f2fc)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1322240c809)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba16c2684b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e61cc31853) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433865) (leaf 0x126645274))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbbd702de)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xea19431845) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5d8ab)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe5dc4250)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcad8e240)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1308b0)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xf616c2984b) (leaf 0x105603262))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1a22c448889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x140850))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd0d9a244)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x138840))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe9dcc252)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10aa13) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1cc32863)) (leaf 0x1722644b889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc698b3)) (.fork (leaf 0xea1cc32835) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b724c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x116a2b)) (.fork (leaf 0xf21a432829) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11e80c)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12620c09803)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf95eb25a)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1181ed)) (.fork (leaf 0x1021c437831) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd85a9248)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb8d6a236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x7)) (.fork (leaf 0x1021fc3785f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf15db256)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e635469893)) (.fork (leaf 0xd619c31823) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x1ba2844e89b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x120810)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x19e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xffdf825e)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xc21742d84d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4758ad)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd4da2246)) (leaf 0x1622b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1bc33863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4d62234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x110a1f)) (.fork (leaf 0x1f61ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeddd4254)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234467891)) (.fork (leaf 0xce19431823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x17e2bc4f88f)) (leaf 0x3605c0a01322584a018))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12781e)) (leaf 0x3603c0600b11582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61bc35863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11f80e)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xba1340e80d)) (.fork (leaf 0x13a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de3446788f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x114a27)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdc5b124a)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbdd742e6)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x18624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf55e3258)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219422825) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a88d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x106a0b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe6dc638a)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac718cb)) (.fork (leaf 0xe21b42682d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x121892)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0d416825)) (.fork (leaf 0x19e2bc4780f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x102dfe260)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c44dd45738912124404d84bb057d159e4db898d0f491556166876f0da21b2a29cc9bf0ede25ec4af4537859a1b4437e86ca8a6b075c141453387ce0f8c15f452f88b6151a296c6911365142645385088a5726f421584130a530e6c1ce82b88a431334441850991560b1a276c695136513764db857109b3027411744d594461e021ccc53b072f0e641cb82b889a726dc11c8a0b0469134621589b2899b26ec43f8261110513161c58387057113064d98435096b01ec06044a5937a0c841d0449d86ca0dac15f44699c7a393219bc3371951119e19b8ca688af0cdc6524455866e328a229c33719410bfe17f8bc088a30bfc5df444d85fe2ef2225c2ff1775112617f8bb886170c2c5d9444786162ec2221c30b175d10f61858bac884b0c2c5d5430d861a2e52205c30d1725101e1868b9088070c345c74401861a2e321ffc00b17090cb61968b3287fb0cb459843fb865a2cba1e8c32d16590c261848b12861f0c3c58143c9861e2c02188c31115e90c161888af286032b94180830515ad0f1e1808ad2876326c441143ab93621b8a1d4c9b10c8d0e9e4d685e880a726bc02943a5885a26f21d1c97b0c5a1e021d0c42308250d8639e8a630e7500f64d9803d01810d6e1c982b8866f32740008c9e866b238447182ba866726e41a38045069d0c7e5858b0d011718bc04589ba8147191405189b6861b2e241668b8a86172e9c5d481458dc205144db4307972e280c5cc4303978605a45e242ff976a0b445db42f596ea2dcc5a489fb1695002e0058b6f16bd002e1998335065a2cd41938b27063e2c5c1878b09061a0bfc181830706160bd40058e4b1c922a62005c00b154d0bd617a8ab486170c2c55f4307860e2b32181c30315b90bfe17f8aec861b0c3457d4335966e2d1a199c32d064e0c245ad8b5d16922d2c59b8b4316662c945898b0b13de2c32180c30115820b24561430186022b12196cb29059e2caa193c309063e2c52184c327065a0c24182830115ce2ba45708ad515ae2b44562811315850cb61888af6864f0c3c582431f863e0c441868af8863f0c3c583431195de000c578430f95fa0b2c57f430d85fe0c2457542ff86060bfc56d4303860e0c0c565430786160c1c55e430b86160c347248e47152d0c360058aa486170bd4559430985fe0c1456c42ff86060bfc5644303860e0c0c55d4307860e0c247238e4515290c260058aa2860f0bd4558430585fe0c0456342ff86060bfc55c430386060c147228e4315250c160058aa086070bd4557430185fe2adc18083031c8238fc547430380162a72180c2f515550bfe17f83011c863904548430180162a7a17fcaad05eb26bc554400b93562a6a004c00914b6002a178c00914b2002a16bc00914ae002a16ac00914aa002a169c0091496002a003c0091452002a002c00513b6001a168c00513b2001a167c00513ae001a001c00513aa001a000c00113a6000a166c00113a2000a165c001139e000a164c001139a000a163c9b1135a271a15fc9af1356271215dc9ad1362270a15cc9ab135e270215bc9a700150ace4d1800a855b268400542a99326002a152c99100150a4e4a2800a850f250c005428191a2002a134c833000d098e418800684c320bc003425d905a001a12cc82b000d09564148006849f209c00342499026000a116c811000508ae40780028453203400142139016000a108c8070015083e378800684131bbc00341f58dda001a0f9c6eb000d07c6374800683d31b2400141e78d8e000a0e4c65d000d06c632d80068353196400341a78cae001a0d1c655000d068632980068327194400341818c9e001a0bfc64d000d05f6325800682f71874001416b8c36000a0aac6190005054e30b800282a31854001414f8c1e001a0a6c60d000d052e30580068293182400341478c0e001a090c603000d047630080068237176c00141198bb2000a08bc5d3000504562e880028227173c0014105800e17340024103800e172c0024101800e172400240ff800e171c00240fd800e171400240fb800e170c00240f98006170400040f7800616fc00040f5800616f400040f3800616ec00040f1800616e400040ef800616dc00040ed801216d400540eb8b620022074c5af0011039e2d6800881cb16ac00440e38b0e0022070c5850011037e2c0800881bb14bc00440db8a5a002206cc52b0011035e294800881ab114400440d386220012068c30f0009033e1868004819b0c2c00240bf8612001205ec307000902ee1828004816f0c0c00240b586020012059c2ff000902c61698000815f0b4400040ad859e0002055c2cd001102a61658008814f0b2400440a5858e0022050c1550009027e0a98004813705440024099829e001204ac14d0009024e0a58004811b0524002406f828e0012036c11b000101ae08c800080d302dc0024067816a0012032c0b30009018e058800480c302bc002405f815a001202ec0ab0009016e054800480af029c0024055814a0012028c06d000101360358004809701a4002404780ce0012022c065000901060318004804f0184002402580be0012011c05b000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x26fa354c95f137d14f629e89be8d4b1a944da46a78596187a351c6a913691a7e34f89b48d431a9c4da45b38d4226d2203c6a313690fee00485b28623101c1fd8b7d16fe0bd45af8b65169e2cdc18843fb87f6210442183fb166e0c445a88b3907a21d9c18f83c9060a1e4c1e38acf13c22b42421c3fb16962d3c59b831090832d245a78b37062120fe5fa874917ed0efe1bf8533077d119623282b88367013401281b2907b22c445c89ca9073012c15f47938f262b8a2a8c5511c2120ce2a88e0e87f70fec5b5431f863e2c3a3b3c767163920c64dc8037009a0d22417c241047e26e415f82e509e20d3a416c321064a24e4487482b83c21cba414c21f140a088a413c42b1371209609780a10441208e687836d1a211cbe165838b0e5d1ece62387b31891204e6af88ad1ac120464dc8347017a0d22407c75703a60b1c406c005057d202e64182b11901202662a8c57188e312461d8a251865201e45989ca86970d2c4dc403d89a200f2402c2e91375200e49186088fff26ec29987fd93760dfc21183bc8fd305043f889b68fcf25d44b789ca8fc70dfc20b4411882e28dc20847cb92721f26325890e8f8b0ba42ae84888f7b22a445289ca8f530b9425d848c8f4b26cc06489df01891e6e2bb822e8f3326dc11e82368acf26dc32185668e271bf438182ba85630ac44db87ff136919c6148827a8bbb0a4413d81f983f207dc15c45cf8c861a7a1ffc5cf137d0c9e0b3827a861b1c4c38a82ba8617147c338430985921772183c70f0e0e0aea17fc3e507c22722005c3070f320bfc185830f174a0c340058b3706122cfc1ff82f516a5002e1ff82f5064e2d5c5b6800b170d1e661818bce860f2f845ef8799060e2f423ccc30f1742111c228840b86062f32187c40b0f320fec5b6830f064e2d623cccb8307f62da45af43fb861e2d5459b831186022cea187c30106122d02180c3fb0f321e6c18783110f260c023cdc31f16211e663b38b1e8f272b7c2ff8ae0800f323c0038c908f1f33240028cca8f1b26e466b8cd9064a26f23c3c9b51b1a23346c7455f9bca141c6f345518abe38342a88e0a8abf157c4df43fd9c5a0bc4717432d9c6a002471b432786122d141968767064e2c8a184c3fd0f0e0c7c18447878ece2c8218fcb0b063e26cc0438b0c8f0732f417e8cba845f08bc4db47679632028c58d46bf96e62dd436086bf058d1cc66848d1d1a3e343c6888d03147a33ea397c07d00e11cb616382cf057d1c8e4df89790ed2259238fc81b110d1c5e000831d05be0b62304c91715062442216c9b3085a108c304852c8e1b235c378c92312291bbe32e84c28ddb198c2f085dc8dd721bc312861e8dcf1b9c46788248dd30514051879f045d1b8e4da865b0dc3198433182ba86f70dec4dc4213937618ac331888104260aea261c839082509666e584c31b99093e12c824f0d91053e39b81f1029e0b1a364c9bb0d8e2a144424193936a064c0d886a08d8f21f44dd41f18e6607c439b46c586fa0dcc15f46c38ff61b7c39946bd936a1fec39985b50dba18dc163469d937200dc1be83488d3326dc2bb86990d3726dc0468097057d1a664db813b0c611a5e6af8d6107d222ec4dd46958e661cdc0a281f107550ab64d987e7055a161a349c1d303091a464df895d150a25921adc38f06b508e611c89b68d13015402d821c8d0b244453a89188a8315044df46818fee1a7a05bc3d3016e0f62338c2fb095119be46c88db057519764de842b13710e7e1cf89bc8cb726d4351817f0cb31abc16344f1937208f411f8243057e0dbc27889c88caf07640ed82b8813726e41a7833309221224068809b057d195605a82be8ca71a4c4d9465193e20882327c23f0256088a278c9b909e20dc41a7464d83b601c2325c835106e0aea323c4bb097a0afa322c9bb110629fc442417f936a1a8c0bf869e8c8309ec1428a270fa918d643f89ba8c6308fc11b408d845e08d4046862f84820afa314c92705d20d1a30ec0850181186e45b88bd058d186610e89eb0441141e28389b88b0704b42c14617897a04b42464615897a04b4247461385e612ec307c4b3141212b2306c2d1097a04b40e5815680df01bc15f455f9c1638342af897d1375182e2ae83b48c1318ac4dd460797f63042302cc47048a3122301ca610d51180644389ba8b5f261c2d745ed8aae08822f4c6d30d950b566fb82d51bf1176e50f827a87d3357c1f48d608bb3258453e89668147028c4da45d79a66351a2eacd9905a6366a2e8ce170ba1174e4de8391082116ee2dd8e208ba316ec70f45c18b8226ea2e7c545143a14ea2e5c5cb0d49173613e8a1b04f1172e52f86a68b9323342fe85b48b8f198430f4413882626f22e2c1dd0a81170e2a985408b830ee451783ba8b7f245454689128b7b1d0c3a389ca897f372c25f8dcc8abf382c2af8e0c8b77386c16b8e1c8b6b16d44da45b1936a17f42d845b98efe1df415d45a590ea16922dbc999135116d634f8a6b0d4116c64da87f70cca1a7a2d7c98b139516b63bd87790575161e2c389b28b57290c20945a782d60aea2d2c8730575165e0f1827a8b231ccc53887348b1310444de45878d1a29ac3454415882a26f22c2c9851312272a2c1c48d145e123a0d9c1430a2e06ca290c521137516062578a33096115fe3bb89be86370b5c2c4431586360c5415c40898112) (ReplayFast.packedGroup 6 0x27403c864c831700dc0dc818a90071c0440149ab853204940c3499f937e25dc46b86a8866319ac353432f865e0cc415c48dd91ba237c15d494791ba24fe410881485d70bac4dc492f9ad635b41f48d53124f34d469f491f86da26e2064c9b3019227b443b44559b52361422a49039ac635d2467cd3b1aa9233669d8d4e915f3454695480f99d633fa3c6cceb1a09114e229878c901731346304793989a319a3c7c449186d1e0e6108c368ecf308461e4425884a3042181c30317d91d865ea8bec8e5b0c0c5f346ed97aa2f9a373c6e5125e3592372c6e3124e3542371c6e3123e34f2371c43d120634b221ec3c91016345a1e4c0070f1e3402003c6e3079210f40038cb28dc71e0c67643c98c460f244668c788c4717ac4578c628bd7171c3c98c4e8b8f11243b38c38889311243768c22889310943738c128427040c0808193136a196c33086e30456084a212c40108922ff2200c303084a2fa2181c40106062f5a038c2cb00f607b4038437d86fa217443283730e59157e3a781cb101d154643a862305961dc431f85c688d3233c2f5444f927e1b92162c99f0ec10b0e16282c280b3113c02c43018602251a18fc30116ca0c7c2af8b7a88030c04200846916cd0b5616a855092870b544a1493b9276250a4d4cdc91bad269e6e38dd6934b37246ea49a39b8e37524d0cdaf1b7926766d78dba932b35f423349939ab635c24c8cd5d1add263e6ad8d6e930334cc6a4497f9a1a34824becd0d1a4525d62268cf6866f31b419b496f98de0cda4b3cc4518b125966218c5892c7311462d4961983230b24afcc1b185d002e0058c0892bb002c603494796ca1002180c94706022cf24a3cb3916a10cb6712832c88a3388c19644479c4a38a2205ce231c510c3e1878bf0878f0c3c5f7400b861e002c5f94311878e2f62187c947081611442238311061e2e8a4a3c3c717b925161e38bda865b389c19645bb9c3216ea2a8ce090aa1250e70385509067381441949419c0620ca16acde305a924ee6f082d48cab377c32a47879bba19522f3cddb0bcd119e6c5846688af362422b45d59b0e17543c38d928bab17546cf492f9a9a249e69c891f9a52240e689880b99fa1e3e3c18ce8889b32e4226444b996e112a221ccb508851e36658843c8f07001c3c6878f195e1e0c65f478f8f1e33323c6c78d19b50cde63f8336880731f420143d198f60f42229cc770791001e4668453000e31d44058c84800f001c64948cd98be22be6258793986a1d9e60f86ed981e1b9e5fc844997ca10961818bd288032de418f43038abe0c0c224842517362ddc200430386062f1a2afcb6308d32ce45a6430595a20c121fecacf06090cb6234832d07fa38ca196c32d1c7511a6234855f07fa38c22afc32d1c710b5616a8df50abe37b216ac2d51bfd195632a8df30abe37aa32ac2d51bf9179e2f38df10abe37a22f3c2d51bf5119e23387871b2d119e2ea8da288af115c3c38d9488af17546d0445588aa1e1c6c844558baa3672226c44d08aa1e0c66344558f1e3352226c78d19c5112e225844d0f063312226c78f19a5112e3c68ce08887110c22587831985112e3c78cd088871e3466f443d887a110c3c18cc088871e3c667443d8f1a337219bc337087a202c646443d800e326a201c4670806202c6454403800e32621e8c45707a2202c64443d1800e325a1e4c4550792202c64343c9800e32521e3c3c7089a0c445cf8442878f0c0c5e5431f863e112c21e840317390c7e1818bc8860b0f443b3831f07920c141e3879289e3179c01d89b2869f360c1d28d80868b23344da42d9848213c2061c00113720d3c199865505b103064dc89b30072030c060834513d21b121d8c7130c960aec2fc86ec8757051417e83ab0dce0ec2046c08d136d0e664df856d0731201e1458131044118866af8d610d2e201a30fc2cb0c42187a38fc9bb115e1c7a476c2cb00f201c2475c9bd08461f8a473c97912fe25ec4028490823f0b3422f8127023d1bae16586610dd5194611f812b0ca2193a46ac2c90dd91a4e01b86928bd30b342f448d385960274038464d859619322c1c4bd0b0518c64db81370c612346165807b070a01c245dc2cd02da04fc08f45b7801216da45cc8cd0ba522c616585c68b9317244da42c185620b02456c28d0a691a3e3a781cb16ea2dcc35b86b5101e042c4d943d987b228cc1ed45a993661a3c53284ec89ef09ec508827e85e310a417884f70b1a16a205ec0bd01a21232455c18913fe062a2a1c801001224ec46589a88a7f26fc2a18a470a7d02e616780b89133150c4df453b8a7626fa2a2c545137d1e9e3d389b6876b0ed44dd48158002205244ac2d71329223e17885a8818b03144d9441b883626f220cc4191379105e20b89bc8d1b1a344d9468b8d1626ca32fc2cf0cbd221644289ba910322044dd488780020b621d4c0a30751220e44189ba8c23000c308487f859a047a1d9c3b313750ede1db89ba87730ee44dd43bd877a26ea1ddc3bb137521f61658070819303244d94879818226ca43bc0c31365031e06389b2868f0d1c4dc4029859200a2438c34513710c4e002831282af0b440ab46cb859a1b2a119c233136d08d611a89b6846308c44db4237846e26da435c34f13710d361a689b886930d244dc485f92c226fa42dc965137d21564ae89be9087259c4df484192c6))) (q (ReplayFast.packedGroup 6 0x10f61828ad7152a10f4695472d860a2b5c396462395ae0c143114b1d860a2b5c2f58c60884b2b5c182842488032b5c182840085eb2b5c18282f488932b5c182844918792586005896092bf002c4af493b87fa24ea16ac3fd05a9250e1fe89428cab0ff432a478787fa1e1a4d0cad91341267656c899c88af0d3c22b4467869e35fc2334b1b95b236aa58ccad91b592c5e333866905752c56333866906692c4e0a0887e96231f6c5824b0f830e01040c6416d82da05bc15c4027936610ac0134b0d8cc61c3c184417382e605d415c4b078e221f2a2f1c5e10bc613d45834b0b8c0a31523ddc91d1242272a3dcc7bb0f720b1a584c43f0b112c1e0b38186960b1fdc38587d4960721b443782ba817f0fb405f82be960300e414c89c695ff26ec1bf85330b812bf6687837d1a212bee4d9842b005e21e257cc9b9005e279211ac2b10ff608d21facc4704be31221f6c3ed07ea272257bc5a3133613da57ac31d06460ae21d9c9bb010a15741d94af3937e1ddc4c6885495e31ddc4db4a559272051c52a47e3937a109c3f14aef851a13da2e2c9bf0ae21712576c1610ce12bae4cd89e8882310444de4ae996ea1ad45b94301937634dc1f4830095cf26f42ce84a495cb237415d881911e927ae1b383691391031e4d9887713d6031a571c07f0482088a570c13115c118764d98039086a18720d0c55d03412b8601c850503212b7e6728cee95a716ec4a085d115a52b76146859909ed2b6e4de832112bb10ac2d5c5ab0829002e56b895d00162aac5f1400b878e002a56ccda508ea369a56bcb9702662e621fec9391bdd0c164dc83fd007e0c121a7c34f13712b5621b89b295a738ac1964ad182ce2b3e28a84ee959720fc5e8416b82ca2b2a0a9c16b02a61a7a036c1b500d90b9e04082e7057d2b3617d843f07b918ee31d89b6959700b40144a7194e226f2564c9bf131a2a4a359c6b10d66272a563c9b50d5a18dc3514a6593760bac31686348c0329943004ac584c60974440465b936a0b1c2f9865a958724e42fe830713e5010e4da86ad0c6e1a92015c02b008600a2560c51709dd2afe31e88b085ef0b8417b48c3927217f442642f785ee221a21bc8c3086e26e2461c8c313752af60188028957726d432185b4829302440a44ab98e821b7439e4361828a0d820d4c56f0a8d06060c081a90b652a7e4c48a9e956f1d0416347438e861cda55ac4bf1ba12a861e5860e83430214550417d834205f42d94ab39b82373a2c0c139097a1602558cc470f6a31222acc501063f156444743019a7e354c6b342f586020bd418f4aaf86460c7454c4aad99de340a3adcbf50eb62fda524c15b1491241e3f283a2818b243448386a8804f03140138878810326ec04083e70b812aae5fa81bd17ed2aa66af83f91ac1292615f89c3006627f21efc57705f60f4c52483de8af715ec2b78a92946312b451884b0954f2fd43ab8bf6954b15e42b68a9295473074612417786222fac5ff8c0117ea2fdc37681770d1e0ff41804aa18262086a3dbc54f0a8d186e62387b7189107266af861b1ac1068e0e481a311052a7e49a85b6834f18040d38634953b0be42544a9b83d607b415c4a9983be078415c4a8190a22a044294a9797ea1d3c5fb4a699b7e12fc4d18dc31ba229a254accab05d632b2531c4b914c51b3636686ca8acf2634321856703e61e9a549c841151a217a53fc7ab14fd2a461a28851151f17f44da4089811218b443c411196ea2dcc085c10b02220afa541c6cb057529fe3d889ca94eb355c6b5414980e621f20a3c0ff01f6051c0a7411d829204742d941f9937a10ac2098323063a07e206cc0d9139129c6213841294d324ec3c385bb1282102c2e8845094c712dc4e44a5f8f5e0b1a52dc2b5139128e64de84171472104a52cc6f30dee0aea52bcc25187529562fa893910a529462fa893910a118ee3d7863b0f4d283e13c8a0f04fd292e3518a69080d291e4da86ad0c721a92520c5530a7928ee31f86a6946f26cc31687e50d1928ce388867085130a24150827e945f1f74500475f8006074c3af4a2990c621844e544d1903a0f4a216c4d108561ab42164a279262247448c4a23937213e401c8346940f08cc5038234943f0aec3828308943b238419a830d0611286e0f789ae9423028c34f4a038fb2280637a87d493ff26cc019811110ed27f60c48a01031d0b9e4dd82e707c60ef24fdc17302ea0d6a4fbc6370d5a1aaa384c9b7047e04dc11c47058e121c1415d481d81461a7a40bc817103a2052499c9330e8e1cda4fac2ab050927ce426885104aa053a4f6c45f08ba0ae2472c2b90cae27b223ac8e508ea26fa4f7c8d70ada0ffa4d6c393135927b6092815910fd27a638589e79272243a4f2c349145a0d324f0c9b70482025c11946338fb2070e38087d4837f06fc0e185328c3f18cc30f49df92f21aa2045c08b136527760dc8037115508e64db823713f208e2232c7011246246a231c46308c918764d982990c390af615382bd1391276e098850505d21f14526848693b30b7444349d785f2221a036c12d031901ae036806b0a7527563f989b693a726cc14c807910f127464dc80311361273e0da81b90a6504f609e887e939b11cc23882b8938f141409889c5830a28340c349c3836a06e415f49c1810a0ed24d8c9b905d214141a349af85560a440ad8284935b) (q (ReplayFast.packedGroup 6 0x17f43fb81f090cb343c4328d1097bf18146284bdd8a96223a5edc5f50e8a1cda290c52113752f6600282c697af1db450146538ca62de2049c09309652f5611f82209757028c1194b598c7e1a7a290cb590a41229e4dd88a717551b4e07880f50de61b4c36f86b897a7090c11e89c8979f05141194bcd8ede1dc415d4bcb975a2152588cc73053a31c2187cb11061e285c5f5430f861e300a50bcbf517ee285c5f14bc99a4e2eb469246b991ba2a0a0f4c6b70d720b1a054c21b015208720aac15503d20aea298c5610a62216a5e3c1d908de2c4a10cca190431275615882850b9a075c4ea4bc593660a3459f44b5936612d415c42ef85de221a5e1c66b0cda0aea5e0c1bb036e27225dfc8d70b7225a25dec6250d4d02e6192841280d30504256405b8ca601a402d80b894e72464539890e86170c2c28f82fb149a12aa55dc9bd06fe10fc55d4bbb97a21d845ff8c0115562f8c3764a8f85622a3c39b45db8bb609f25dcc883074b0e944dc4abb937a0c5c55d4bb785162a6413d4bb58256072c0c64bb3860e1cca4fac1d713e9070e4cd87f30cca070a5d8c99b061a1fcc5d7c6650fa928966b38d691026352c466433f867e0d8a3f6ca2506111ac64da87ed0d621a8a5d6c39513792eae40d899491ab03cc46a4ba98c961bda5d3c42913912e96146827a9577108c20d49f1936a232455d41c5844227c411141c18382071429948d58e2623525c8cc4704b631221ddc9bb077627c41de4a25807e26e24b3c977163122664df854f1131258e4b38963188e312461f8c33144a30c25adc28d03c60a125a9c56112ee2d8258cc9bf0d5229ec42149a18cd619b419a499d825222ea020c48d031a061c020864688cf119c4d0444388ce26721e8c3d108850f1e1e38c0296230c3c60249a196322682226cb191b71112e2258a95089a33e23aac44b19e91d462258cf288af35ec22b462187d226ec0e487550ea21882572c97715c92b863378b90958b03e4470864b05d6205254fc665162105de59b8ad702ed27be2ce828d02e227d2194c47513dd0bde194838705ed2a464348b5293830e444de4937937615744e045b7926e16da519c29915c128864de843f062e10622b3c567136d286e21f8a9083f328840fc49478e1628ca3b5c5991435189e439894686631dac3138330918f17dc5ad44c790ba1b144328a6884b3372c6e68259098d18060f6839311a515664638a9e84bb09744dd82630c022b12219c4330ab11c5e22e838f05f21c5a05ac0b501a212aa4f2c9e513711d864a28760974725ec4204ba1931a21025cfc76d0d512e764bb89be97371fc43bb8a2e973335e422b4539937e238c29c4b978bfa1cca5cac16f1727013c0144b9185760c1c36f8765170d13f619a8854896f13f425b849097172e2c4df4b8f91ae25dc4214b8d8fe227ca5c5c86912f61da45644b898dbe2e1a278c4f1068d2e1e36a86ca961b17dc5864b839706230a5c2c9bf0b321502458c62511612a4e54989be970720845614b818e8a1ce2366c2b1141d07be36d86cc835307bc0d44b5392f61da45a94b7f8bbe0c225bec66f0d090d3e1a7899c96f7339c677421f880210943038aab17c5016e02a805b043d2de64d9807f0f492c6e6b385d5963635dc2ea4a5d947a3462503ca07136d01a60318069043d194e02f8065043d14b64d9852d14ba194a55bc745156d2dde3f987d48ee71dd43b982ba948b007c00e811113662ba44da437b9a1e0dec68843779a22343c1bb89b8947b343c51e8d109207240c22a4899937e14f4522889896e317f4428459b8b3626f20c7c18f13c606325b7c4bd027628c25b6c16102ca0ae25b5c307121d0c9619289b8821f298c084810f0c8d033e06782be80c3086c030822096d326dc61887b316cf30ec6284b65806620060dc81908b6f20042db462f847e18ba2a9c3890aa6151a5b1c7410dba1cea5b0c9bf0ade077429f4b5d805e0d1a404cc57101230c461d45cb8b9626d237bc5fb0dee17862f0830895632ac430d82c6898f131c4e44b5b8dee23523dccc470f7231220e8c291031107360e681d1139120c64088831057d28ae58c8db6877328ac1dc4b598c560b1a5abc51709612d563bb8b53931a25a25a8c8190575022e0c68b0f00dd021e043808a969f000c5a6c3f3057d2d1e094821a83e707cc39c4b458532086a5a1c035057d169e09684bd0925046e08d82490b4d2d0667d8d1b19ce203a59fc87900be21da3a1c7ef0e852cf65fa8bf70396074c15f46598d5a196259dc9b905d213cc1a34095830e02540c44a67936a101c53386a0967326e4171886a966b17f42034b33826a21fa598c0d3057d280e3fb8a02965f12ec596c2e5090d2cae032805f04312ca60988b2780622c960b281869647082c102848896430bd45af4b1f8a522b662a781a8947f0ac43f88236876726ec04283b30aba28fc1da4a6985a20b1a532c9bb12f629924cac9bb0c0222021fec3fd14d10d3e1a7899488ab2b641a784548bcf0ff42f345d5869e17524a2cad71289114e54a8452800f2b5c54a8305000e3412221ca95088517ae56b83050bd6319a225ca95089525d654a8974878f2b5c1e3431195ae0c42181c30515ae0c0a187cad7061d1b8e1828a9515ae1b8c6a743c995ae2a5418283c88f1f2b5c182878e8b8f2b5c18285c68dcb0c1454a8ad70dc9) (ReplayFast.packedGroup 6 0x26dc0f284e31372135c5d3886b06660b64145882881a312342bb85570ab626e41458223031611040688037069601340c842279336322a10ec5610a9e1aa2068c241137218bc05080d101760d2c1ea83dd0062089c43f835a836321ac19980d10c5d062e11e89b9174e0ccc417413d8226021c0f281310516086a089c1e518da1ddc4db84610efe1df432584e3087a266c09884df09ae139414b84e309ae315c0f28c6d0eee26dc230877f0efa192c4cd813109be1394270893d11ae25dc23288430afa044c62b89b71372146409e818b0452145424980d10c5e281c110868905360afc267821c8227044c2ae849301a2316a089cc6d11ae24f43bf877d0c96266c385891b11e225dc27184d718ae0d6421e89b90226265421b82a5068e00fc27681b10aca0adc3fc89f30bfa26d214bc48d09121584385851311820a5c34683350bf61bdc3f5468d852e26dc4dc893d1086246c2be862b0d1a10dc19987290c8d23060f28c6d0eee26dc27184d709ca13840a085148fd71fb40c3472989362782315c03f0e52061a2b2c91d12421acc4da45158ab6155c10e4229852e06dc0c6421d937227245d3843b068e00c41ad841a822725dc4cd868d0ad618d411481150b7102a64de85150c56021c6368c8f0eee26dc0f2813109be135c271893d0aca02a428b8113091a037c10e8241047a230210ec28b0445044e385877d0efe192c4cd88d712ee210c48d8989130a248447886270b72044c52785fb10ba28a43f5814e815307942a78c87043a02a40708241118326e42898647174e0cca2b2c4df09ae138c27284e1159d1456636899b0262137c26b84e309ca24f44dc843d18ae145427184d718ae10f44dc8c6d133604c426f84e509c2291c64388d712ee0344460843706660d1c018856512d226344db81dd178e2c7a460c97711ae26e44cd84d709c624f4346803f068e108c31a8645103223c46448969111222442d845158a2a145c289870b191607943be87770efe192c4db8c91086e23041998347007e13b451f870b1336235c4bb891b108624744c489850d6626d251fc617017a123415f862f092e126c1678a3f191a26d2648c9b90d1a00fc1a384230852107c4cd893d03ca1df43bb877f0c9615ac24680d9092e126c14b8799014a0642647c99b191532364648b8299172c144da456b91ae25dc48d88f10c6915962a781e50eee26dc3178221052e0a6c2b281410a5115962a3841b0ad6159406a89c89913266c3be877f0c960c3448d4c5790d610dc4dc843d18ae0d2a643c1310a9e124a352c6590c07180c3524c85919217e44264c6d89be13846364b178fee17dc5d94a5f8f5a297a523c1310a9e1222511c8c91185287e4da86651192291c32d411385762c5c2fd8113143d036624680d901bf122406f848c887b26e42158a228793302c5e48b37079222bc4af843c95a720244a18ad2990718146184c818be21d5c4434c7f98a630743c14c7d8bfa05fc4f94c7b8bfa24e439b47938f260f4263cc1450e65049e01c8127099714140c340d38252132a050c0d301420afa63bc7f30ec618ca033c0670096033a63ac49d13c9120e4db8143047112062408483076931ce4dc850510e131c609884ca95e315b42bb8af1137d257e51e8cfa9013384c2bc8e1484bf302c60b895e8383310440441bf837e070417f425b84be096c15f4c0d936a1bbc33289b29133078c44c4113822a044c4dc87ed0a0a0d2a09ec1270279302e60581e518192c2e4db8c33187e2c2a637c9bd0856104a636c9bf03c62262527c0f10bf6312a502c9bf149e14ea248c491140a1232633c047057d318e349862e88c315c42304c618b4616644214c5f9456370a5aec43516b9316e0b3828b161e27e632889f898b3202c2294071813a0e140384c57807e1a32627c8cd120527e631782bf0106088a1edc3db13f20f72626c13105322b8a1d9c4350765312e3258a8088032cdc4da8b5f15d21002590cb37164131166138c3b17bd21662fe88c910b11ede3a88d0687a70ae404e83d288c311842ca83910f6d293e527854097f310fc5fc4c4382e227d245dc9cd1175009614581e3064d008e012802306950ece4dd82e9076530f617287a9140a12425d3c41f174d2c960168b2494d30fcc45b8a6898731a4c15f46c59a1e1b146884c3787a231446324c359a1e131c688438187020ae229ac28b0a6929e653c8854985b0c042ea4c2383ae0a0a610c12d097a121a60fc4231361306e1458131100e2c3c0c68061013e2cb63238b2d057d018e1da806307791b7636e874f0e69304e4dd862d181d05060a0811e87a32c441e844539622114a201cb11080525be588896e866f2c4419b43c996220f2221ecb11087930462ae8131090e29342444c0f937625ec31a4a7994f2210a4b5c96b0d6530262bb809707ad29a653482be910f1c2c3fb873685db0bb44434c0792720c1c48d4c058f2e1e743524c03855609e25b5c93916d501761ee805d07a52ff62b6857910b52fee1ad82b9065e275a5fcc42306fe10725f9c28b13e92fc64df897b10d2217a5f7c13105162a6403e821a97db19943ed87d4970f03e407a85fd1765236e46d8b8697d304bc25e848e97cf204c6a54aa398aa20243d98aa297cb153c2b6839103c6151a265c55d0435132626484cb057d2e062fa8b808ebb2fd43ae8bf697c3)))) (q (q (ReplayFast.packedGroup 6 0x2c642b08486973f127c24b849092cf26fc46b8966948f116c5234b13824a2c4a5c1c50518352dfe2af8bf696b3025c11d41c7838e27aa588c32516212d3e68c818a966f26fc4bd87710d512cc601c81d092bb0c5c4ae4b1f85a207a258ec3250a0e2c4642b89bc94330dbc5e943bf810a0efa192c32513791dd63ba8622846328641184b09854a309a56bc39316d92b4e3fb8b96957f075c4034a69854a1e0a419cd5f1ac22aa453445658c6e15920d8c833036114664078c350a31149e5e885271a3129a645e8a68952b0dfc20c4a6198f208ca293cd0f1a222d041b9885d059e149a528cd19031634fa06ec0d701ba0632527cb3d0a4f149c2294a4381d603740528ba6947f0a2c0ad818e8a4f260440542cf97ea2fdc59e82cf04110b0e6138a3e85830b04161852694830a2c5944a3f98622da461d8c7e944b25dc4b44a1f98ca0f4250ec3dd00ba2cc24f1c9b9006e0dac1a54981969226cc4da8b5f15d211924b6c78715a524fe49f89b892c3075c2ab8243100d158e2b185490a810a6e14d8bdc92830664142493f90d6278c1a643af875e114a2d5c5ab1379039e6a08d53144a039c6b34905801226cc4dc84e115b523065e182bb0bf20c22295c9bd1372215c017852a82ff26d40bf85fd11922d62457c80f0a31215e4dc842b068d214e4df897b173d210e19a86908cc326d42fe8a6b1192210c3308b82908718e42d9482f93362f5a20ac6e714861052182c3050892352c4098902904b25b454948099a1e28a468847eb8bca1abc2d441c38eee070a3f0c2c907611efe3bc86cb8dbe1b2a3c7c0ef175119065f186408e9f0d144da83070bfa1fec2e486c30c6e192c561472d83ca1ddc145827a816f02dc04647298456230a375c14714a11b9e21b84128dcb1c1c36f88da80870d140214641884a1902371c5fb0611105621b84148d3f206449f468d8caa2b4a344caa9057e196e6af83f31ac119061528acb043d010e021865a8c4f357c6b08aa9169e0722311c625157d1486453852084131d3c3ab82c683e708240f94151936a05440f38b868afb2064313456f8afa15bc4214607936a1fdc50f45658206040432c86a314c2010a12dcc4704b63122272c14d0571138e2f7830d16fe0aea0a8c9b5119217f434f815102ff192c0bf414d824a21fa090c121029a1cda26fc9bf07122902004c9bd001226d226bc13b02ad02ee09880a0801315944dc80bb09c221b4437800909ae137c272828b13aa077c0f0893d0c0e137c26b84e309ca138456046078bfa0c1c39b860717f5159605d85650012079426b84df0262028427284e1051627540ef81e1018a2fec28b8c7b1372181e1458131165200c42f5c7490321002600484e509c20a2c13d45d786fe12922e8c35b0b1105fe2fe88c902fe2e0a2e3cbad161116ee3f089ca8acb15944de456b81461baa2b2c4df09c22f92289c5fd0d8511564298a6110ad0bc642e82c6844f26e4018802906ae0d2a110c903060a039e1f48d3481c317ec3f640bb89c2137c44c89be815725040d84009801219944da40a18ac225dc244400980121f6c636876d044d0026636899b08aa0a2c098800909ae139406e818d0fba322a004c9b908aa31b4004886d10de0c344cd84e509c202842b58564814326e422a8c6d001221a4436886f175a266c09884d709c6139427080a10ab6155c05587dd031a144c05480a5050902ae186899b09ca138432040a1937226f426f84d709c61394270849305e22094110806101c2322c3ee818d161e02ac05082bf015202ec07480e707b915ae3ee87d513aa26d22b2c13109be135c4de84e5030e00c40f081df17f51156636800910da16e43be886f061a04c422a864b0ded115614584d709ca061c32585fb0fd90ff6404844d07f9087e6058b37043d0c165e48b3718162c4422a8a95060a2b5c3738d748a332f24457400798162cdc58880068a2b2cdc60585ea8a1b2f244c044ed9792175a181cb370605133e5e48b3718162c443714465966e302c3c74461966e302c2e344499792302c59b8b110dc9109659b872c875f2cdc605862285eb2cdc6058b1c85b32cdc6058424856f2cdc17a42a59816181a14bcc0b166e112211ecc0b12c1002e605800b183230ba111c8090b7506c640485d083172f24697413d9816305a08fcc0b1829044e5e48d30815326f45d389c90876106a004c50d137a04c426b84e500120a743ee8187137200c40898c6d0262135c2728009053a1f740c389b9007e1dfc0548905066a17ec50e40a989ca135c636899b053a04c43ee81e50eee1df43bf87bf136e02a42b0855b0a9e155c2ae8187137200c426f88430afa192c0688c6d133604c426b84e3023e138c27284e1127a021c2b58437178e0d6c209411f8446144c0c5411382261c5c54c411398da04c426b84e5030e26e40188b0f1336137c08988d7091a010424d811f17f60d6c048c09100ea21f2089c21d0926018432340d1891a1ca402040a989be135c271893d0912124c110821b0362021c1d784370c9615aa004c9bd18da089c0548c6d0262137c26b84e309ca07943bb89b70226021c09e80d1027a155c2ae855b0ac21c2c089808703ca31b43bb89b708c21dfc3be864b09c610f44dc899b0262135c272893d11ae246c42188f1132a0a9414582230c5608f42d482970012159214bcc6d0eee) (q (ReplayFast.packedGroup 6 0xc941cb8c6f136626f441a8c16808726d44dc89bd06361c5c1af829b008626fc02c893d01a21c2c02c40d1921e244c23a88e311c22684068871702620a2c19489bf0eee1fcc3ea82b301762a4c1458131182224f411387750fae0f0c0ad8b170bee2c343ce87370d0619d433f829311061aac14085ae878704c431588c0865326cc01c842b030e274c5b640d18922126c5cf828b01a226dc5208a9916da09b426c4227937e1ddc113431b8536010c02c893d133e1f3405042d79b9613246e6429b936a0d7c4de8043137e01644dc82d70e2e0c6c41a88370b720a6c1458475066a0b2c5b680d1936e04c45cf818701a200c432b431b82620c9423c89b3137e1ddc41b822685af016402189bf133e1dfc3be864a853704c44df86a9043a02ec24a8486844f267c4df877517520cd405d86a880870d7c4dc893d148e089c0508711137a0fcc4dc835f137a0a6c02c893d148e089c05087110086147450485110ada129c21d83290002236448c8a2712420c6c4da843b1372199414d83910a3a1444523828b03c616643e687c3050a066415188ab139200e401f82d70ac616a43598977131625a218dc9b703ba2f4c5038483078602740cc82bd1156152418d8031092a2392253c9bd13720e442cc841087e726cc01c842b08f226ac1eec9d315e90ca64da866508761c5428e85110ada0c343ba89b703ba2f4c503848301460f0c15e8bbd0a920c6c2dc84950a7d089e021835f00b226e419289bd08f2089c4d9429b8b1610a414d4227937a0e4441b8835064a14742888a47127a0a2c0f1859902b60ca460689b513ea0a142d588b9136e066415187750ee606345d3830d044e04cc16b85631242247435c897712d2262c3598c0480870d7c5238059127a1c2c0508043137a0c9423c89b303c61c2c2b6893d0b3209b42538345087e26d441a85fd07e616c43fb83dd0e65129e19285d287bb1ba44db4043927a0d7c52380590e16028419289b907ba26f423c89b3008620dc41a81e3148e2d4c1c883250e1615b449e828b0b320ffc2a3841108260a145df8549068a26d41588a430b6217f40c680a30f461ccc1038bce80870d7c49e8a4700b21c2c050832507ba26f423c89b303c60e442b689b70fe220d441b87730b32154c19483ff181a245c4bb89690faa248448e87d70b5e22fc38f85d30fe2010c5f089b487bb24f41af8a4700b21c2c0508325137a0f7441a8391136a17f423c89b3148e26e42cc84a709b90f761af893d148e016438580a1137a26dc41a839108e60c944dc893d0b320f74295841107e626ca253c41101d2008a23cc9b90072215a1f9c9b50eea1d3a1eec391087e26e42cc841086bf14144dc4227861a19bc48b4059937224f414580590072089c58883dd0e2205940b080a1121e11d40988491030a26f4215885706b621c45578af5009a0d7a1eec2271372016401c828b0262061a1afc1490c8d033e02680ce844f14144dc4205813a08ca06ccbff023d02864898a89121d01664dc80a10aee075c4de805902ca05841ad82270a0a03644dc89b301420d7c4df80590e2214144de816102ca0d6c113815b03ae267c4b388d7105a275c5b682cb013a234c58381e703ae15dc49e89b5170e0ac411a822f0416081424d849281b3124409887170932126c2448b6d07a6156c04e88d301d210ec59180d9054208ea113c05902c224f44d980a1137a05941ad871113720d7c0eb857708ea12842518495122e141c113816102ca0d6c2bb89b30e2211d448b8507121e20dc41a815b137e075c14589b9133e259c4bb8bcd02621c5c4f6847911e202745f78807132a08bc1eb83f318c62a3a113c13113da2ea4243809d11a603761058232814b29742934059937226cc050835f137a075c2bb828b050626d407582ab054217f42878b13014a259c322802306b6176c2c781310e2e2c3c06e82b9013a234c03a86470926155c10589c9046610ec25383d280a710ec1ee4023937224f41918227006200a41a5802300a6036c02c85250a45143e05089b3137a26e41af86450a1e0a2c59489b88a1f143c4b381311751143e22f828b0aee075c25184a1050603ac4dc81310e2e27b406e83d3013a10ec2ed82330b1e2f4a1acc9b913c6339c4dc8bd10a1e0d6451e835d159a24fc68c8ba70f1a0fc452749e399f6340c29346458a0a26e21afc93d137a075c2bb83910b3226d41af871102ca056c2828a470bfa0ca4487882d106a13742a389d7141e10445b682b1087e0b2c04e88d317661d3c1058bce89bb16641c881d70aee0a2c49e84a10946273460b89e1013a234c39784dd0dce0f5c1198087151e08fc10286450d262d321afc5990516176a050c9b3051626e449e89b7137a02844db893d072216642828a4706522fec388816502b605844878835064a305c4eb8411057210fc165874e814326fc4b381310a0a290438b8ba9014212345cf86171632126447080a50e22056c0b08b6d06b60b2c5e4835f13c52f263a78a1d0d2626d43fd8c7a814b1414098848d09361264244855b0c2e290438b8a99173e0a2c1418b0f031e2f240758a1d014a10ec06c4c178b320e444e682cb182b1044605c43f0e9d2fee2cc81e3051609ea5eecaf513ad2f5e0b0814087a70d6c1e94b3986ca2ce24f1c9b9062e0d6c4f18a1c97931c5c1ad8bc7953205325d4c475092a) (ReplayFast.packedGroup 6 0x202e22d854f16c119be60e846118b2320c17a43ef81420fbc41b866e8ac72f4c1ba856281ab26e420f841901aa24fa3c2c7850f011016202893e8fd716644de47cd96fe2fd20ecc16103b11f1e36f8bb284132fd41048bf68f8711346e184bf1ba226a44b645d3937a10fc2e9478f8be21cda3bac28b0b3209ea271c66901de138a2b2c565136907de0fb801111751dce009800d17dd070e3ee81c28da703e43bc86d28e6326f42ce8ada8e3f117c0ef899c889725bc2254337866e112a286c96f12e9111e19b89748447088c223440b8446102a089c1130a191c560898d44878f044c6a1413d878e04f2187c30f0279100e6358402823f300408f43bf884e0efa374c31717f114fe29f89be83b3076458946e58fd626ca2ebc5d713791a7e433869e8d0703c43c7467f96ba26e2315c50b0c550bbe22d82ee8caf168c209464d81de2352322c2ab151d151e07b8ac487fb11640af84f515810c060eb89ee85ef1d9437241ef8de607ba161c45d05ed05561fe82c281cf039c180411982320552105c20b0475114e2a3845283d317544678d6682232dd45b981e9022105760ad8bf282b305740ac82b885eb0bd422945dd86da24fa2e2c7f10ec61f522d8cc510f250ff61fe8c448b1723c447789948ac728643174553936a1fdc0bf4515917e272a1e8c51507a1152e1458c228a9326e4416850508f10e76152876687370e741cd8b6d0bb9151e2328605101514fe5e68bf08a5709bc13a822e87bf10fc1ef45279776047a0c5cd1b031514964d98039052221da291c9bf066a11c228ec47508b611c2093c29102c2049a160ccef05810ff61fe8c508a2310ac1a8450f937e029458c44dd937a0dfc211841889b32aec69a44cb92ba26f2264caf51579129e183864b0b7d128e31e874e8937028c2e4449795ea16aa103c7fb040d03a64da87fb0b91036e06d8870814f029c07444958be21a8a054c2a501522fda244cb7516e62c7c0884471937e266c429442d8b461664354897b137d0ff63d98c3281532f44054435986b2114a0f4c00503d10fde5b6827a87e72f7c4db425199f6340a126cc4718921ee4128824d10190fbe48b8b1d01410e662268dc2872f343c4308d1086e721741b98453059e0d66534880a86532a5c57e42f19a1e344443282f08637062c51e8b4085df16645f242c19a062d3a153ca9905090a0609885030ab6122212fc2c30c0a314202ec9c3178210ec02e42078dbe2e1a0d6c9bf08b603b20bbc3ef07ee2722086c039099503b644c89be81d30b0429140d7821a043a068c507092102a6152821f0d1e2fd2052c8e10b5a188c19a40598932125c25e8a1c8087141459340239372010c052899b137e26f42b6859b07220ffc25084a308e611c40118043014a01644dc4023936e07742e285630a96008c288851d01d22724054843b06460f4a011c9bd0ada26dc0ee84a302ee26f41c881dd02ca26f44dc832301a22af407680d70bfe008a068c9bd0516104414280d10b5505de4e6809d0466082c30040e9936e0a9c3cc40dd937a10ac2d54059927a03740b2815b00b103764de899b137e166c1c8856d082210ec07481e3170a152c2b187c70fa60a2c53b893d050a05dc4de8411087e26d41a2893d06462af463785ab0bfe06b44d9842d0d861dd406e417780b2144415189c880b3266c4df856d0b3626f41c883ff08e629dc02c40dd8c962e32052c04319ce26e46a58bd106220c3c09e825f127a376462e831b06521c440b2816102b62f8c052832902b605840b287110636010c4dc893d137a0f0c06e89bd06b6168c2b6805907fe0a0420840dd86360ca40b089bd078605941ad80430b4626e40ad8711127a26fc1408410814b26dc619860503ae259419b897501ba26644cb89bd1ae6168c1ad83c3136a2d7c5748177023e30ac5858c6908061d4405289b502c226f41e1816506b626dc0eb857702b61c4414589b9127a116c2a38a0f08220ac42fe8c7b0b921ccc05181450466081c10586930c0218bc5b68af505dd029670080a5137211e44d68af4814b2d2410f8c4518ca0f4467787311a12044c4be850d014a339c62e8c3317a20c44187825f136e18144b2833712ea04f46158b0b18d2100c3a88b5f1692087c6228c6507a233bc684897d0e62044c28689b503ae15dc5f18d4b127a376425189e1141e0ac407582a113da02742fe8c7b03e218844c78b5f1ae626f42bb860519ce352c5e88b49043e311463283d119de0d640c589ed1a8a20ac6ab8d3507f902965078411056210fc67d85fd18f6172468181f10c42028c052898f031635146ab8d6b1732119c24a882b1a6a34fc1f940dd936e075c2bb89bf0b360e5c1cc85410946273404e80dd0c990fce6a983f2892b05940b0835b17ba2db21fecd6b1a7e2e646a9846707e72c6c1fe4281887e0a021e1c9b9136600e421583dd08f10a064da85fd068a1fec14081478b9218dc4f94059936a1fec4de835b0b4601644e68411068a286c21f8147118617f412a86bd1366209c01c89d286bf31a42014329808626f42d1831b13720ca455783c313720ca40f0831b06bd0f0e2e680eb07862af42ff81ad00450f0e0ef8a9906b6275a1afca4113d90ca602189bd0b460a2c13d431b8a0a26e214dc35b08210a0641a88370bfa16b436186230c95089e55785aa81a303a41508ba680b3))) (q (ReplayFast.packedGroup 6 0x3212056c2e1015a030a1e1c3c3137d15ce0f287770eda193c4db4563807226e21decafb0571033e03180cf07790f0e1e18a8b15e50f4670083d0812711d404944a993362c1221cc1d705161942049c09309510de615f82e50ae505560aa8a1e80df35a42ea404d809a01ba1b8c23f0482158c1b88379057d097e0da81b913860bcc12f409b80c6026a18fc439063d0c5615c831502da2e4a1dcc9bb07720eda307cc251616310455144d7857e18bc26b42978c96230202fc86500be0e7a12fca1d0c1d0556590894517d60364613829702aa097a2b3c9b70fe6159a17acc3305e919be03c8492886310c456a465f80fa21f230cc29d0262061a30bc9b908462cea2e7c77710a9166e4fe809518cd140e54d8c02863f140c18f45498b1e164c4e441998fce06621e8cdbf0f85097e590894517d6036437682a504be307423083d119061e4a29dc4f915a1138627a8ad0899f2e4408844a7825e12f4245448d937e25dc24644a18c8e124224fc9b702861e6a02dc05d00b512663fb8a2e892704c45a2448d91ba1aa2239c5b90d5111a64d9829910c91196276898e887b0a8c52d405b8c5e016c15f44218d4229b42d943dd8fba2eba1e1c9bf0eee2e820b8c14316ad03360b8859d09dd02ce06680b309550e6e4df876d17450d8e5c789be848f091c4f5404980920d8a10dcdbf097e2aca0ccc8951395016e03f805a81cb30945b38a1e81c71d8441f80d881ab1fcc2e7405d847e04bc30c405991ae2d52028c59b133626fa011c9bd136e01640cc805d00460f741cd89bf133621bc1e189b90a0a04c44348bad150a1ddc19280e5106e192c19a82cd17fa1c5c0ad8267014e09d42c78a4101aa08a45e082b914c6155c249880704361284071805107ad0ffe628840287bb16641cd43c387360f0c2cc89bc87b3260c36a878511b50f0e0cc89b70ec601741928023049226fc4de89b90a0a11e44d987db078626d2140cbdd0571017602e839b0b3226f206fc475121d017649e8199137e266c1cd84e1004621bc436830d0142244c283890f08ea21a44de8bad01ca0164098828b091a037c1408b9f093212ec02e815b0319008e1cd80590fd6145c011425384a6055a1e1c86f17610e9e3e887d3121d0e7e01c842b10ed0e6e02c89bd13721c5c14589c7006204c40ad8a3f15322502011c199137e266c4db877700462b245798475017614144dc4199937226f40cc805886bb347408942c5969226cc4da8b5f13022ba4159419982620a2c0ad8717147e010c0cc8a9905050ace62c87b30cdd08862678220842319bc23287b318b1060627a80a78516029a0bdc59d1379029e098818c80b301640538599137903ae30d80dd87ea1f32053c9b9078601641cf89b7127a15b44de80a7136a081c3e483ff08e603744de835d136d03764d9803908560f7406e40a7801210f44d9405993720f0c4df8059136e21bc436870510d226f43bb8bad0fe224f405389b513362f842fe820718f62f0c2828b030c961f2c25383090faa028423a8293056600fc0a58211125224ac49682c508d21d7c1d38c0b02621d3206dc42114c501661e1805901b6256c1cf89bd0b3205ec24f80ea82f70f0c02c80db03ca256c4de85990a7503ae0f28a0481b70f0c02c817b136e26fc436877912aa253c4dc80a7060e1f2a053c731001226ca02cc93d078601640c0839f136626e401c8291137a07e42cc839b085610f450780db10ee03ac053418180b226cc148893d078626dc4df886910de2eb443689bd137210f443280390856021c43b83070302168c2a4850507de11d419a847910e2185c164840d063a049c03382b900a20f620c0c9bd0856288420886ef136a0d143fd85fd158606040c9865e8ba710ac510405980b226f41e189b9136e0d762cc839f109a0d742e9484d927a26d410385fd0ff61664208834502a622ec325822b10991f26437886d12ae254418387c880b30f0c4df89bd10da2eb4437893d136e00241838059137222ec2d18475127a1f2c10389b480b326dc4df83c3137a22644dc850510d221bc4368307175a24f41458131092226d460587fb18f61a4c02c48bb982a26f244cc3c3137e26f4436886f127a26dc44c859d0b460c1c46b891711e61b2c3e54899878626fc4de886d175a21bc49e89b71372302c20843c3878614144dc43c3937a22644d989b9078600e40b089aa913326dc44c8826917324642df870f0669226648280228cbf18dc196c6b70cbd02a64da8b5f0151088e111832c8e9b0164246451189f200e428844579ace115a3a5c2ab0a951a7e3aa8d068b8735a422b41638e0a2a0a0a6c163029911460f185c2887b26e4190843c8817102c228437399ce26e45a7818b1a1e34441b9880e8b870e0c2e144df96d2287a24ac74b0e9a272a090c9b50242125216ac4df14a60b5229eca530a7913fe46c869e81b726e427f80da90cf0adc37648499a3a0f1a29dc3910a750b561c485c2836336d46e08dd30f0e0b5420581b108a11f1e41a864b10921f1a432c039085621e220ec3250b550e6e4dc842b062e24fc1aa8357083a05ac1cd479985421e62430c76317d914ee2b6853a8f732d3c0c58865101e1ee462c4827936a17f43fd89f08bcf36d46e08dd30f0e0b54111832d036306c42f384bf1b9d097e60e8c250ece097a406cd591ad5073e5fa81cf17ed) (q (ReplayFast.packedGroup 6 0x26764dd886914c90f0e4df88750785260e15c8031062925fe4d9807908d1188e3bd86228c1726ec03e860a8b2b0c842ca84ee8bdf0d1420c45df8bbe17ba256c13b097a12b20a0ca9b02820ae21eec77d0fee0f724bec59d174925d64c685ad10a925c60c789b892df2f6c5378b8092db102c2d0822292d71b7c2aa47b5864a1062122c7b5048a26da459cd5f116635821cdc9bf10d20e6a4b4c4231379257617282be87db07541f647e191c20cd447187e092b72a6447648838e3e2bd2373c9ad16d91b2658686e689270ae41658079066a087424940bb93761b2444182eb017520964c3882492af235c304495597c620fc3c8420f8c1e0d7a0fac20f03ea1ce24a8c9b703ae091411b43f785160fda266c16d1805068e26681a3156d1f4629987d1057d1906320878289b70c9428384db0d09253e4be897f12be341a4a0cb35136924d659086ec8f2b17f43fd89f713e51aae32188c90d550fce1f98a1e8f232fac06c41638f221e5439940f581e203d407c877d02c501762ae805c8247117c091488f8fe2280243bc8771022223a0e5c9c5030a072c63d492d940e29820d4c45b035112be15082af1391036e21780da82e305c425784ad028a24b2498c877167e166a496c93d172d1e5e39b87970e71245661e862e8b9f26fc4cd85ce8dcb0c6437246118e8a184247ecc3f18a923e647c88fd139523de49c8b9687b70dfc1ed48f58eee216a0c6caf117f906261bf8391072a26ec4df899b12cd027e01b81b90311026604c809f031923964cd89be80b3266c02c48dd8042007409589c3147d22fe0dc8a3e869b0d941a6481b8db21caa400ca4b13691ee6171893e8f5f23944df47ad82622c3a3c4c12f17a914c62bc85308e271584287410d82620432036c50500da273c299803713f91b9e19a890e8dcb13cc567412382462cca345c875147517a62a883348a9b15842a685d88b1b26e421a8039136114be17487fc85db13cc00484ee85b70b6c176452d806e20020e8c2bf138600cc0e843d99a062d3c3dc8d10869b0b8c1a6429f8b1a0a7a1d9c3b3137503564da88c901a909a62b6852e832726d42fe8192823b027424f411590da237443788d7022a1c4c49189391229046e155849e822b21b443788dd0e26248c46b8115129e182208ac325137a2eb449685a3117e26f449685a3064a21b44378713175a1b644bc89b30fca18b426a89b5022a24b44d9862d0fca26d436c89071332265c49188d712f21ebc3d687b10a5a1b644d989070f5a1ebc4de892d0b462eb431687e5137226d4192886d10de1c4c49188d712f2195c2c4811b14d610c42f48423068a0f643458789023a0b1c40d88f504d21b1a296c6e5058e206c47a88f714fe1acc2964115936e075c08a8bad064a1b9a08ac587022a162435c814504720ac42e48577175522fe63789b88a5b22fc296492d90da21bc46e87131246235c30445e9937a10c4436886f0e26235c36c85e90d72046c08a89b9085628da495ca991749237636c89b90e6226cc3f2862d12f205ec4da892b09aa21b45d6886f14b2237439889b301e20b241d848dd9606237435c8b89028a26dc2bb81d7046622ec05185c9082124ae39889b310da21bc5e6876f05920ec2494c9b50bfa23243fd86430b6524160f18adc91f71ddc5bb488f967e20e44f24295852a223a472c8d711c922d64c187b1116a23ec44a43d785e60f8c1eb48f39376109c57f48f191e226fa1c1c3830d5112364df886d091923c646e88e592f2176246dc931126a29fa46cc335137d033619080cc91ab26f41908c6e854f0a2c15341b5836a04b40c848bb85621fec11b48998146190c119467196da19c22f7c5ef061121763e28afc846308c411747b9969e1ee442e8d0e8e470a3454c82828a8326fc46b872289ff20d427f453d937e14f42a0486b90d2235c51245ff8bfe2af21e9c57707a5185e4dc83210c2d00fe01f89b890cb19944da41a185320682430c02b057121364df8b0310a5211e0af8ac0901726dc00f801703ae1a62403c1d7051a2b8a3e1c2fb0f85129e5f48a2d094d1d965dc82eb068d04f6302861b136d02c609e8bf5061e0c445e88a1517ed02b605880ac87b31d941ec428186b60a023eec77717610b660ee8ad8852f0c3414b415585b205523e3c8470f8d138e07984e28e5f076c39746cf8eda1b3a30cc7dd0c3112663328498873f0e7c4d940d581aa26d23fcc86513650b5616a89be88a311444df4511864214423f5c7f310c117664df885b150e1aa218fc5d9137d0a7e14f831e884310844da47e7901626fa0fbc00f03ed038e07185268fa726e421189d08fa3020c1dc47c98036005c59e47c58042007459e47c38aee0f520d2c145034a1ce2378c6f90de11e4e4dd82e307c60eea01dc03b10f11e162bb861287b714cc1ed472f813a1cba3afc2eb090d1d361e189b68e0b04c428287c485ff0bfc1dd45cf8b9e26fa36dc97112d511ce23989be8dab028c2da46cf93362a7a0b1c6db0d9e058a346cdcf1c021a32340c9b50b6a18e40a744af8966282c25746598ff215620abc23f036a055a10cc1310aba086463842a5854a2fd43a48bf68ca3207c427885d10d5193e4da8659058e18e4350410f936a17dc3368680820f26ec174893681af043c06b81070c8d138622c859d065613821dac9bb084e01ec1da40c3906e) (ReplayFast.packedGroup 6 0xc744ec4a1799de1a6a1e3c9b719ce1edc1e38a0719dd28265848a0893632c241ce418b8f1a062a43fc57713611fa64f682b90fd204a443f490f8ada116c2a2469b8fa20f1a318c5790c621a6a274c4750e2213a44874a158a0a26e242ec76118b2339c4dc88af10ba0f224e4cbe3047a10944e44a1388c21a42505cbe316be26cc5a48ae9084a1a3a1acc9b7186618141ac4a099876281e3028c3686a30ba41a84a059026352c6a9438d871a26f249bc45b0c250fb65fa8bf7039e0fb459e47b38f663074307483d8246184c15f4635926e26ea218c431084618d221ec43d0b990e164ca883d058d0e061c28380869b0d344dc4a018ec229a452287cc93bf277c4df49f78506284c13f468f96122fdc5fa89b516be1a3c4e4459589f21652073cd4b01cd1b1636289b893eb0d744af811293e312f44f84955823e25545e849a9885626a24f8c13b095525164a289bc93df26e44d982990072141443b423d97c608f21e3c849078e257e4af8d028f5b0a2c3d6465f813a0e1432f49eb93720d94172834a84f30ac43fb827893af13844de49c996122b2c3954915866a2baa37dc2410c8e245230ac4f50c31047e37d80d9023e285c49a4215842a085c43c43798c2a0de24d7c9ad15e91ad64da88790196199435a8602846b08d449649ab893a26a601a89e492eb0e7461b879312d718142f64937884e24da4b2c9e316bd253e4da8b5f15d210924a2c43f062e137246fc15b0e950b9e4dd837f05cd0fc64e183eb07e22f02447c767161517b66188a68891f27245e985ec8917123c516848a904b26dc619860518760ffa11ec9e317d6047c4aa8bd110cd02d611e80b481c7002c3b389631616038a181c9e306050f1e68f83c68e2b347c38a41139a3e044a3f3cd1d0e291d563aa894e8fa31d5468447518ea2253a201cc5308051e4e6298a1e816302c46144783816230aa187c30f18511d9e1878c2a80170c3c005421f843e1d9a3b0c21f0f051cae10f8c268df72c843b046f3964225121d9c101076507463e889ba815f056c0e840ad815e02b21eec6fb07b91bb64ba89be82832db40a045ff864617fa36bc6f312d519ae0f189a887430e844de4667904a26fa271cb391371123607b848c85b3116c16c40f181e2138a301c6031369188e53c89be8b8b21bc31140f591be03d22cbc6b50195149e17582ec87672adc36b872a866f2c0c21642b79336268447d42858b4626f2107cce700a1066e51987a9138502d64b180b481db268441740e386be0cda05ac20f066d02a623a88d70f5101460288bd106220c3c142805117a20c4418780ed0a1a0ecc02880ed088e14340cd8c5d0152266c3b18bd106220c3c5908527185607043d9815d17c6038a054c05101da111c286819b18ba26fc0548527056e2d7a054c9bd17a20c441878c2b0fce1ecc05a876b17c61bb44de870b127226d40548ad316961e7c074839108210ece60e8c290c1e149c15b8b5e850b25942868b0b17a20c441878c2b0a4e0adc5af419b98ba0a4413b810c81db01445e88311061e26ac29382b716bd02d615b8b5e80a301441878945056e2d7a028c00b00a23074076828d183a02d4223850d18ba1f641d98c310f261cc4380888f135e26fc4cd85c50cce056c51989bd08d218740cd89b503fa26ec2cb828481db26dc4b284470a1a31741528c2b01da266c3358b2081db275c4de40519852258c223850d18ba183c4de80ed18ba27ac028894516be0ada028c05112a927ae4cd89be81db0a9407689bf13d6070c4da464d906e1932076c9eb13de166422d80ec93df26d45af8665056e25144aa8b9b0ed626da4f5cb21128a2554215803905222cfc4e9815b052200e421585050e3e28cc0da8af51061278e15b894493af26fc0eb859913ae0adc5af49c593761314083466b928a0a344aa89b502b600e437a876d0932280c336866b137a0cd42158505105a06d443b49af911e056c4de859916b6066c519405180a2056c5ad819b1465223e4aa8945056e2d7a3f3cc2b111d0ece05a844718ba26d44de87e7183a26f438087630fb2266c47d89a10cda0bbc1d98691109a1e8429b488f984e0702401c99b11ae200a05acc1d135602d44f181d713d626f44e2899b0ec61f6444786671642075c4a28955135e18744da8597137527ae4df89bd0b322c844eb49e383ae0a345af82b7128a2554155815b050519362fc864c93af25144d789548ccf266c3ec8763111e1c0458a866712d61f2a4e2c9bd060225544a28b5f056d0a964db8c330c0a23f2071c9b516be2a7c15b8b4b01c61bb461382a5015126c60a1830a8f6726dc61887b311f9259661989b7001618144b249ab801630ac4b145978cda19ac2cb48298a0a06d2402c5a515e51e4e6158c3f1545165e37a8599137e148c19a896b160502d661889b7001625944b187b3183a30a2059c0b5016621c217ac32305e912d6145859688c30bbc4de42b388c20aca17ac427063a00e425a409b93722eb4434880501350ace15982f48cff26e4174867e8ba7174c4de457593760dfc3c9407780ee023c1c581ed10f90fee2ba83fa8d8f007c00b828d0c5e01fc0eb882888371b1c218841a863f26fc434898d063d09a61c8826886370c6c5a749a983ca075c56489b6901f0c844dc43a18022003426283a083172d3c0c5895f101d041e4dd8435020d))))) (q (q (q (ReplayFast.packedGroup 6 0x35b2005c00b12c50b9e700893a859b38044a140ab9c0202aa15bc0870d4d003e0078bc6853f00342644105820a0eca130c15b090508c629789ba843f243c4df41fd935226e20edc4590dc906ce33483d681e30e1c4ec40d9941626d205cc231136d02be0ed865e8137006c10f405981e6123201ac83701e100ce2d180b88037047c3954017936a03644df899b006a00cc434885313420a4402c80170032006c4178a4880b3026c01980d9137e00d4434899b0a3a0e6c15583c312f619ac3c28630806726e428282cd0036006400b89b501b226fc01989a1105e02ba019c2cd13761414019801b0032005c4de8427013603644df899b056e26fc3b68059006a1534174815f053e11642888261096e06cc1ba81fc856f0adc05742cd937226ec02c82e90a0a26f406c809b006a26fc3b6899b084e0b3423a858306fe1e1404082be859b26ec4de84270a9a308417342b78e021824416862884c326fc3b685d90a0a239a04dc9b5006a03644db8b8b137626fc4de805904c226e404d812705220bd42c6409b971626ec4dc82e9084e26fc4c6899b0eda1f643808c77056e19b45e58af30a9a141440283b5059a2bd404d867f13d9033622c851701990af638f89c483fb12e415e41f99272216206cc2ef1379035618180d880b300d451289bd0ed626dc02c89b50cca125202cc035144a26f43b589b9136e00d414889bd144a10ac01c87f9042a07f42cc803500b228b451289bd072214f203ec4ed132101ae282835080b326f401a8a250b32016401a8a250ed626f202cc9b9137a00d406a8a2513760e2421389b70ec6105c5388345064601f44da87f30c8601ac02c898d08fa098443a88730f4e23c418687b10f560ff44ab85250d761eea035c9b9137a00d451289bb071229c421384170ada0f3c0fc806b11a22bd203ec9b913760e2401a856112f215b41e28545077201f44e643fd936a190c21040d5937a0c0406a43c3937e26341cd40d587fa26dc01a89b501aa26f423589b881ab0f0c2fc866d01a9125601a88f101a90ff64de859f101e0ff221ac2110a31098646486650aa21db43ed89b70ace263432187f30fba18ec21a887311c2208441a82c71146098440a447d8fea156221ac5f30d5e1aaa20ec9b908461ee201ac03508b226f401a8517019a26e21ebc6ff0bc1033627980cc879702144794247848e12721dec75b0eba17521cac2fb07a50e366a5892f066e355a1c1cd4b1326263c6ab83e91a6a285a19bc7e712be1c52140c69711660a02198cb750d822dca16fc39113790b66385893901410a0624a862084cf0c741334035806a26fc4de8599035909d667d885c84cf00e428282df10ad09961c88395133d07de2f7815283530c942c64035937226d413281f704ea1b3c4d98435137a0dfc01a808104ce06a201ac2e900e214144cd80350eda2c4450189a113d100d638b816d0aee00bc01a89ed05022a6c41e416f82de05b44f68a9c84eb26d40fb8265133626f4385827505b21fac155880a84eb0994367827485b3108c4d9803905222cfa13ac27513660a444d98039098227f213ac9c3141a15dc0a18a4f06fe15dc4e1819d0f0a0f5c22f809d099227b20fbc2650aee050c3b689bb066e07dc4da81c30556193413a8b030da2254448341f7866e26ec13281f7136a099c4dc42758c9a1db40e189bd04ea193419889c105b10cc629188b101460e0a133c99b0e021f643b689bd10de1c5c13389a1056e0cd431983830592027454d816d0fd1099e4de8461127226cc2158717133629cc20e883704ce0ef20fbc337137609944da89b90353266c4d9876d035226f438b899b0e021f643b689a1056e18cc1c180a3013a0cc40b6833505922a6c3f441a9937a10ac28e85770286214c21683910352107449e84b108fa07dc4d74383855615dc0a18230866f26d436786a484e70e341c1426584ca1b3c4da426584ca26e430e89ba84cb26d44d989b70eda266c4bd89bd0d4a1f643808c77056e19b45fe8a53137210ac38b849f04ee0994139816d083a104452c8149127a00d432383370a6e05141e588ec893f26cc14689b7136a26f4352899b0e021f6415b8609136626e4215850700721fe42418079110621da1e5c3cb09550cde4cd897b0eda2ff419b884d083a116c49b893d093d29664d9842b13361db44bd87d90e020adc5098c770cda022452c86d10a6e1e2c3c04a5985de2132529c391072a2c62352c9b3052226e401c89c68ad733c4681831a893f160415f4483852200e44144005800a1a9213ac97b0eda266c137859904ea148c287856b093d0f6e17983da883b107453943bd84ea0aac2bb81430fb21db44cd897b1426213416686d10a6e1e842958483013a0ef426a44c193661c5c01c84c102b1293e17984bb0955292e58186910da214dc523c78b120d09166248245188d28ee010801f0d890bc607d80fd05e128de081810505e128d600b80190d8928be6738a1691e317f44da43c3937e1db41e188f0944b26fc3b68a248bab2f6459e40e781ce17524abc99b12ad22d645a87ba877b021c1de4595937200e421a82e90b1a28d4639446b8a2e11ac2ca4a2d9336235c548459582be16524d7c9af082514a629482d880d701ac0fb439d873a281a512c99b0f5d287e3b689be941330cc50489b6943b26e418b836b135128665a7871493b3) (q (ReplayFast.packedGroup 6 0xa2c19384f5026207840ef832f09de16ac00481190df226e463d83410bd504660c38341137103ae38b8140815f25dc6878d11072e2bf440488630b0a23e40f988a9112902364de84510a2e235c04c8939136626d407582850b32163c2c984a313720a2c19c89b703ae10e42bb80af08a2145c49c80eb050a26cc4da88d7137202644de8599067226dc0eb84230bfa25dc43484ff0bb22324630851d130a023408c8332811b20b448b85051242228444f84dd0b6a213c1e782b10fde1a740468a29083902be0578533081a0c7426d8af516da049458783db13f114ce4db89bd1372108c299424399ce33ec5f182428a6726e42ae82e9157e0dc449f433991ae24e410385c512ce192c4368b6a81d726f44d9828b137203ac4de84230b562abc18e833881d726dc0eb85db01d6283c0b281610562131457a8411093620aa297c5ad1591146605285c5040e1f2a28bc55d13b626e225ccd73137a12fc6d882ef0a3111464dc85d70b3a26f206ecbe301b9086e6d884bf04350e2e19a86ec813302644dd89bd137e16644df856d08a1026604c838b137626cc25c870b13360b644dc89bd064a20d421189b50fee23dc0a2837f0832115c2e489b7014616ac2bb852a89d729d45cc825889cf0ffc1fa83ff0806186c3e68a68897326ec4dc84a5937a0dfc2ce84a4887729d45cc8467119a240c6a98b1b08410f2657483c886e733ec6738cef1a0626dc3028c33183a0dca210cdb5073636fc21085e6882f26dc3028c33183a2d244d9835918b22a5c3b08a0102061afa207c98b0a850ece5348acb0ec1037616280dd18b10d1e09e8c5885bb36d41cd81b085ab2c6c1cc84bf0771026604c89bf03c626ec4de859905a9090e1e48a9710b9071667d8d0306e505e62b58b4f18b20bc4079ca37156102664dc838b137626f4211828b068e168c2ce893911ae128c079840f155e20b426d8711026202644dd40f3871626e44d989bd068e16742d1893911ae128c2c9858f0b320a2c4dd84230aea0dfc26e85ef087605e44da80e908ae18f4079883516fa230c11588ef163105e64db81d70e5e07145b6850505ba05e20e2c1d7051604c40e2417f8cc205fa0e6c3b3082d07160e2818f13f2090c0e64347937226ec4de84b9155e0c741ce8346897326ec4de84230b550e7639783f6868f26f418e8aaf136626ec4db8339937a0fdc475882b014603a2199c7110e0e152c158817e82f30d1c199817881d726f421183a108260e1c1fb409b81d60f5c1ce8acb013502660e28b0f030e02642998339077505e60bc89f88947248c37c891688af26d449c84a301d1111667383c8888731f44da44219b7e269a0d8cdbf036106ce2fd81b288131bd43be877f14fa1f3c3e5868306690c9e145832687af281c075438b937226ec2ae89da867b26ec1c5860a85a735cc1fe42619322098215ec99116360d3c1ba42618886115c1eb40eb986230ec4db8c3701d625d212fc6f312a909666df82590841066e53a8d3f1732354c62f8b1b0335009e3c18b0a802f005c013815b0e95066e6e88db31b820e24346402793722c044de89b9004e12e44db825f057a1514148803904c2141421582d308ea14140ad8131067a066a169c9bf12f61da435489b50a2e21da15ec9bb004e163212fc027050a16ac21589b8844b049c57a4027937226f458082910a5e102401c82bd01120c8c25c89bf12f613ac2228325136e1da40ad802708ea27b42738a73124a1c94393878109aa01e455781311466236c11281b703760b4c2ac4027897226dc22282bd0a8a14bc191831d081a103c4df8b8b0ed2097c25c89bf11c6238400b815b067a009a12fc4b9137e25ec0ad8bfd0e3e28cc0a4825e8acf0dbc18945598aae152215ec2bd1371120e6a583e909050af64de8323057914be4de852f1371139e19289bf08ea139c48883cd0d5114be00b852e8a8b26fc08a8966888b11144dc43d79b7e0f5a222c017050a14bc4de43d79b6212fc1eb43fb888a164c1fd44a18d3e12c210dcdb31ba2086c1668655015625b21e6c7030dfa2c0a1dacdd907710ec64c88b4f069e0ed219ec4b9137e1c5c146871f00fe05241648afb066a17144da414995320ae41ad8148804f1c5c215871f0a8a009c3918a9908320ae42c9858f054610ec4768a63079a2a82013c71f051a10ac1918af5059601e44da83b110f2009c19e8339094115362e287e08187169444b80c2876b268c69f82e7101a0ed22a2c42b0b5614be5578aee8a4b136c438452380ee0afa28ec9890b6d14666778383071a0ff228bc64d1495120e4c78482876b088c5cc83b48a2302ac11144c98aa21f82260c3450fc512e600b8905137906c64d381b0818f031c5bc8b42896f2aa461a424b9bb21e1a123c24b048d12c65bd89f489070d3c24143798a0a0de2226c991101a110c22644219346108220bc2e7082d127e4c8880d07f9125618188cd0886170c1eb448d95561e421e1cd5305e2294206acaab01a90ee64d383c286eb36cc1d98375156a0b9c1dc43b598be0ed2241ca750899102e055840a88fb339c3a8446b8606354c1a782f5089b268c5cc842185ce317c20bc223076b37441da43fd869e2e641ebc9a318be0f0e1738dd10773102c1dac78701550ece22689a4873711346e24389945626921baca2b1b890d466ac8d6c8607355c4c942f59aae) (ReplayFast.packedGroup 6 0x183c1af869f1ae6265c4cc8dd9016e1c4437c89090e0e152c5e882b104ea05fc467838d057902de0468d35183a2f8c5a489b3015e0cc44db802503020a1404c8b5f084a31743028c3304be309461d8c37154e0d6467881c51a7e0bc4379830f0c1e0d7c5178d73132e26646ec80b508fa13b467d8ce7115e233c1a88b99016e26dc0eb89390e8a191450740b797a2112418280b700de36d4409839b1322119c0d840af937226dc0128285051602bc38885da815f023469a8c1d17c62d244d989b7004a06041428099136a2ba45af842518ba1814619825f184a30ec61b83b318b233c40e28d3f0bfa1bcc187860f06be28bc0eb8d73132e266400089391bb225dc05a847d09da33ec67380af11ae339c69a8d3f136e0a144de89b50bfa28bc0eb8d73127237644bb8cfb0de2193419288350232204c43488a7119226444068b991b7e119c1108869136a25dc4a982d103de0aec370820285a31054290422185aa233c4578d11147628d411041199a7e33c44db89b50bfa1a7c0eb8d4b071a354c08c87410c8a283a057cbd10486233c1a88b99016e204c43488a71192264458d846704e20b4454b81f10fde02bc18282dc857b26dc3028c33183a339c12180b684e326d416386390d9a16d205bcc1d04be30946198c3b136e181461b86f3061e02d4307835f08fa13b45f18d4b016d088634082b10d31080e312868a823326dc2bb81d703922c6c0ec88af1a2228ec51a8afd107618bc34c813b04660ac436a40b7816e23345fb806f0502076205bcb99183a11146a588cd00de076408c8d5f1ac222f405b41e7963607665cc8d4b189e04620c0c02503b2079c0b38939121a25bc4da87fb18f61d5c0c041d99372026400080250b4226f404681d909f207a419340dd868e03720f4c1df03c21c5c52082b883cf00942d08167136e0a2c2ed41d9936607642d081670516176a0ecc9b7121a1b4c4da85fd0ff6171455c89330bfa25dc49c88d71332265c485864d0e862c0c15d8819102e0e1208ccdb507360e0c23381b0816f352c67d8903096e0882012c9b3013200944de80011272235c05b89b5067217141038599160e12d2012c00111ae026400080b7137a25dc52989b302ce167419380250e5a07840ef8059065e115c2c440b7813200044bb808d1366046449c88d7016e0ac44da85fd03b221a445384ff119216d431f830717661a043e5884f03ce227443541d9823202644d989b7136a35cc0468d3516921bcc60e830f04be183c62e835f0c0a30946198c3b186e28bc5f180011272235c2518bd1126a339c67781c51a7e2ba45af82431372376405a847d09da33ec6a58383119e233403783511732119c21d84211abe3584554865b117a30d459e8304816f023400081191272235c2518bd1136e30cc04c89771bb226f42a5871102ca05843048d73016e21a469a89b30b1607644498c6083b32d243798c1d061e097c3078c5d06be18146128c3b186e28bc5f1893519ce33bc0e28d3f0132204c40680b508fa13b44c88b9908ce26cc29489b516be0f44574824303d102de0008119137a26dc2a58711127226e446b882d0a0a15dc25189b70a9605940b0835b0e2226e414581d7026203ac04e827f136a134c05c858f0b2617f41b881a50d261a6405b82e5080904664de89b703ae1674193407591ae128a000c0991366046449c8075050a0a2c09889b5137a16640ec87fb0b8a081c32583731172141c0e987110e1e0c1c4808b0300022c642b082611371076625f808d1a6a2d243798c1d061e097c3078c5d06be30946198c3b136e181461b8a2f00ea046404c89b3136a26f42cc8d7315d20a146ec8db1016a11f42768be316be10941d98c5919e2071469f81d9102636fc22641d392720a1432588b90a0e0dcc098828b18f61f2c3648335007e0b240c38185039626e40b0827103a61c5c054835b0572024415f41d9897e37646a58dbf08d5051e1bd8a3b146a0dd203acc5d183a2d2412f8c2517c626cc4da8ae900ea051c4d98ae918ba30745a4825f184a2f8c41f8975084a2d7a0a3cbd1126a026c5af40759372023469a8b490de63074187825f0c1e31741af8a2f016a11f427689b3013204644da8dd916be26f46b98be315d210941018075104e352c18185c505de24e4103864b17a212fc098828b1b6233ec2828b27024a30c41d98dbf07fa29d417a8d5f1ac2354c45e8d3f01ba15aa092c7fb0bfa26f407583930bb610443888345028d01d65e88be3169226cc57484250de63074187825f0c1e31741af8a2f097e04c41458d73137a36c405a847d09da026467d89b71866105c30289b90ad614145938d3f03b203ac30080751b7e049424f84450cb62cf20ecc45b03b214a2101ca2f127237646d88cfb107e339c15e8d3f04060f3c3fd85c5040e192c1b943cf983a26dc1ac81d712c222bc1bb837b147628d43178abf0ab60dd6257869886e724e437c8c7b06671c842df42bd99f6339c6778d0313721be441f8939183a0dcc5a781790ff6343c6888a3b146a29a463d8b6306fa30c43a4801d025e12f426b4203897e233c1a88b9905de080c40982bc8407352c1c188cd069e01bc1ba41ff8c8e080c0ff848a84c32c9c54c8c1a824b36fc6d888cf06a212546a5881304c104664de859d023226dc0eb8326823326cc4da8459137a167404c87fb02ce))) (q (ReplayFast.packedGroup 6 0x4964db89bd02620a2c000843f137226f438b841100860e4c0a041219692253c4d940ff8aba276a079c3e901fe26ea06ec35d13ea208c56f40358b8a210a012c50503d1001e4de8007137e153c1c8821e800f00040908001136600d44db89b50b8a1fec3e38373000200d44db89b50ff626cc2e287c715d230745a4825f184a30c461d89bd05de12fc6b98a3d1bb236c4379830f0c1e002c5f18bd1126a139c2258007137a10fc38586650eee245450a84a901c226e430c871715ae1042003cc5d07ae1d545af864101ba33c43e889f51b7e03cc6a58c1d17c60c0c01283fd169e29d46af8d61155203fc45e87cd000d04864dd8abb137103fe1228b910c4d00d60008a3d1bb230745a4825f184a1bcc187860f17c626cc4da8b5f15d210946df803518ba02d41af80ff107e25d4673875519de1f444fa84b9169e1e341ac85c50ff61f1c1b940ff937a000417d843f051604c44dc87170086050400883d2806b26d449c800113661c2c4cd86650fee2b4c01a85c511f61e7c3e386c90cea180a01ac9b50e1624e45698145183a2d2412f8c250de60c3c307882518662f842fe8887000236fc4d98ae916be18144de82ef097e35cc6a58db1142a03fc31381211a6a0dfc01a8a3882431bcc187825f0c1e002c2258c25187619042d887551bb213b44c783fd14ea339c50b41199336102424c40ff847e1832079ca2f09b226e2000c001137e03cc2cc89bc81e700040d640b7947628dc16740af936a2d7c5748640813333ec1af87b7145e212461b824515f901061ff896b080500d61d68c10804b352c1c6830307f900060008099136624e4385899b004a17d401a80410fe21ddc39986df160626d433280a502421e74509404193660004012803501fe03f44cd870b127226f4020847511c2238c2dc89b50c0e1fdc56984990756051452a8a15015d01be38b82b8808326cc00080250bea03fc07d80fd13361c2c49c8099136a181c33287f7110e2b4c3578c8102422f6c0a58145014616a4098829d12e201043bf877d075219242278694808326dc020826d017101062bc85710d2100964d9804100021ddc3f8899b0e1602644de806f11c2238c58a87d5026228544da84570b8a0cd414b864b059203844dc80250c32074c0b0829a815f192c4dc82cb0e2e07a45208b6d09c901be4d9804100021ddc3f8899b0e1624e404c89bd136a17f433288870b8a081c5828ac70c961f5c3ef82ef13e6246c34888c5052616ba020c0410002266c38588d7127202bc3bf877d0c96246c4da89b90f9613e44db81e501322b4c0a285fd110e1f042bb89e100dd02be4d98099000224e438589b50bfa1fdc4438ad3028a01044dc899b09321994582829d11ae284c2bc89bd105a02bc05082650a0a26dc0eb89bd148204c44b080eb0d260274496822f0a5618bc13684c3149e290c05340af937a16740b389b308b218542d5834105d901864db81d70f31010667d8c1d1692097c61286f3061e183c41289b70c0a30cc61d89b3136a2ba45af86410b621a7c005844b08fa12c404c8d73000224e43858be103922b4c0a287f70cca266c5f18db1097e01040f2877f02a2352c2bb89e1131e0d3c03084750fc225646df8bd11372339c0988a1501521c146778b3d1a6a340c1d78a2f0636066a030c9b70aee079449c870b136a2b4c0a289e113361c2c3be877f0c9624e448d85070f9617f444387c100dd010667d869f096226d46b989390e162b4c0a285fd110e19944db899b137a2c1424c81d7053a04c450a804108ea15dc4dc8b270d2603ac37d82048083126409889b703ae12fc6d8814500c215842ae85310a9e176469a8dbf1a9628bc4f0898f14ea0d3c5cc89a318be3744166822301561e1c6ec845902ce01043d68bb512ba26e2030c1d7093201843c489b90d262cb2037c9b30cca04c4390828b02ce029c0c3855f007e1ab42d440258516178a000c09919f630745a4825f184a1bcc187860f17c626cc62e80b506be11f40468d3509da00940c08dd9137a0a144cc89971ae602bc000800305e20cc455380b717a224d44ba869f145e26d45af88270ff60acc6a58cf10ad60c0c69f838d1aa62e6423381190e2236fc0798ce700dd04666ec8c7b19ce0a0445781e680df2e646a588af119a01bc1cc81d907722aa416b40f383c61dd205bc9390df225ba000c9b9030226d405787fb013226cc2e28939040e192c1b98bd119f62d243798c1d061e097c3078c5d06be30945af8ae917c6109404d869f104e352c1458025050a17f46b9800111ae376405a847d011a34d427680b70e221c3c1838b03102e04c4558818f0bb630c41d980dd19e215ac69f838d1aa61b7469a8c1d1692072458d8ce710ba076205bc9b3015e209c6a58b490de63074187825f18ba02d4307835f08fa023469a84ed184a2d7c4da8ae917c6109404d8a2f03021fec04c85c51272081c325837317a20a2c0128d73132e26641428001137a376467d8c7b19ce0a046778a751a0602dc4da85fd12721fec47b85c5040e192c14287a102c61e7c07480f316060b2409240f392ee2a4c1c88410816f30c41d980dd02f234fc6a98b1b03b2090c07988ae815f26e40468d35183a2f8c5a489b3015e0cc44db802503020a1404c8b5f084a31743028c3304be309461d8c37154e0d6467881c51a7e03f467d86f3061e) (q (ReplayFast.packedGroup 6 0x5b64248a17147628dc1678a0882af1bcc08f8767003607041af8a17109202dc0aa40e598662d245af801b01c904f65048aac827321241d8410391be2f8a07dc0fb020609c2079c8c70575039661d83f281330b14457408387d22032029c12b02ad01261fa813c8047001c4df81e3000e26fc4de8599000e26fc2a782df0a79001e0248007137206fc4de899b0e3e1c5c17780231366001c4dc89b5137a012406681188047237401280b902621414145815b170622fc0218a3f045215842ab855b0c8e0afc15c835b05ca0bcc054818d0046050c1558601013a082a011c1bb02b626dc011831f0956065415385930a920fc40294049800e26e44de871f00922934072800711be001c4da89b9137a012404182cb03b211d406689b70df21fec49c85fd0f961b7c30480990f7d039646e8025017204c4145815b170622fc51f84f70aae156c23b82bf0b262f0417983f10acd026638c873e8107001c46f89b9136626d40df81d90c9a012422d8475136e30c40bc808301fe34d2041cc1d1692001c4dc89b3136a2ba40df89bd0e3e04e46128c3b1a961bcc0bf8ce718ba111c187860f06be1d44024845d010605b415c8af5149a116c0668d731bb236c40e280e509da164c2c78099186e0c0c6238c4901e6096c1a7825714ea0b941798b9904b20dbc0f741c5800e26e40e285cc83df0fac189413981aa2d7a072ccef1b7e35cc0668dd9097e1d4450b84ed060611ac1a78d3f13460b9c11180ab0f0e374462f8b9914ea357c419868905e204e45a78d0319f6147c21f82fb061603941e0841883b3001c4de81d903c20a2c57b41d9800e26e44de82850e3e012422e8af5057205b42e681c5835e2af2072c43f172a013c19f4049800e26e44de871f0092237409885050f5222fc15f80b9851604c40218717004a0d6c04882b88093001c4dc89bd0e2e02e4003804911be30c2024c1bf000e26e44d989b5137a033432681d905de17143f0817916921bcc60e817f19ce31742238d731bb22ba46d881ef06be1d440248c5d183a04c4282828b02b61ea42968b5f04b60354072404999de1f4425880ff1a6a012205cc9b7028615dc0e282ab03ae08e405c809d02da020c0ff828283df080409885050516056c296404999de36fc6a584bf142e07bc2358a351a7e2d3c6818cfb0a3e10fc17d831706d6012204cc7170e3e0ae40b68c1d0516260c018882916be026406a8a5684031bcc60e830f11fa0fd412d86470a0a30f20f7ccef1b7e352c25f8383142e0d3c23589a31a7e0b9c11180ab0f0e374462f8b9914ea20cc34482f10b022d3c28f825082f323244348179131a190c2878821106a205443d88a283b3001c4dc89bd03b22abc1458af683b3001c14289bd03b207841458af683d3180404e82010475076600389b9137a1c7c38b85ab0852107c0b682b90b9a0ad41518a6303b206bc01441d986860d0424841bf937603fc4dc40838e3e05b457a8860805726ec174855d0ffa0f941f080830e2e052c38f816d15ea0ae401586470ffe04e4097848709f614040ec85930a9206fc12941e7936e0aac0eb870883a326ec2ae82b907020b6c0e8414b93760ba40a541dd937608c41e281ac83b3063c21e41d3850a0b4a010c0210e92135a0e2c57703ae0aac0a1824116b106c60ad8317009e2af20d6c4231529063e1478432827b04f41de41819aa628d452840839376157404183e706fe0eda003c007030226fc2cc89bc830326d44dc8007000226cc4de8505030229040d689b7017626e407f89b3000e26d400089bd030206b44db81d70a0a29044dd813110d2021a05dc18f002203aa043c505062e10fc075839311a6027420c83df010e0e9405d41ad81fe26ec1458505026216742cc828512721fec10385c50e2e074c388870f04c22c0c3894181936a26cc4dc800101fe26ec6b98d35000e0a144de859d1bb2166425f882319ce1bcc60e817f061e097c307850d184a36c408c864d0df231740cd8dbf06be26dc61987510c0a30ec2768c3719de285c0d689b3000e00044da89b9050a26f42ce811918ba307412f8c250c9a03fc4dd86f9033630cc61d89b70c0a30dc379830f0c1e0d7c6738cef0fa234d40bf850d0ea213b42cc84bf17c636c40c08120835b352c2358d3f169e1e3462c80ae833724e42fe86c31606066a0c0c6f902323174326883f1bb2208c60e886903360d643c68b4f0301066e49c8518831f10fc38b83948303204c6df8d7310461f9c2268d3f128a34d20bfc30f001500de1b5803682f321a42e2838a82c7212c39e406988be01a20a8c3370906249c235414b88460cf2092c12503b5001e00389d700010496195843f13f6162206ec81f04ba07e2003c1ad1366001c4138c1d186626dc302825f184a30ec06e85b1015f2d2405789b281bb26f44db80dd03ba153c134406b969204944d94037806e01aa092c9b516be0f2206ec9b901ba26ec55d800081bb000460e825f184a1bcc187860f104a339c67787d11372208c0a58c5d024a20fc5f1812106b21e345a78337000226e406e8abb1a69037600089b91046339c677814b18ba049441f8c1d17c604841ac878d169e34fc60e80011bb2097c61286f3061e183c4128ce70016112c3aa8cef0fa203746b984bf000e204c6d88dbf093d052e4d98125023226d205dcbb9017622142b08a4d0ebd) (ReplayFast.packedGroup 6 0x357c6b08aa9117a1f3461a8098827f26d44df87fb12ee2a4c3d088f70e22176a092c9bf11ae01645b540c5822a176a046c02b136a10fc4dc87fb062e0234062828b004a09ec08ac16502c206fa062c9b9128a26fc3b4897713661be408a87e50db2087c54983a30f561e2c0d181630e7502364df876904ca1622004c9bd001200ac2ce828b024a0a2c0b389b909f20c842ce89bf0046235c4da89b30ff602340b3859d03b5023600085fd127204fc423846d0e5a02344cd8665160a06240e1870b081e1a443ef8201130e0d140748a670f3a1acc39f8759018904964db812502ce26e42ce81da824b310c00040c5826228fa046c27d176e06bc14f4009937a26d44d989bf0d9e05344dc84590b3a00ac19089b302ce0bb417289b5137e04946b9808d1a6a2d2437980cd04be1d9c5748b5f1392070400586cf18ba0d7c225847d09da13cc49c8cfb17c625ec3b487fb040e339c06289b5137e26cc3268b03001103165e8818f018a26d42e2864b0ff617f45d6886d160607bc37083070bbe06b2062ca93018a1e8447b418f8f6e063c25f8db1136626d45748b5f011a34d40158d4b1b7e26e45a48c3109be33bc1c1834f1346084469f838d1aa62e6462f821b1636039c6af8d61155222f459e8434829b05344db4205936a17f437c87430c9a26fc4bd87690ff6081c2a6859112662c0c354885f0f3a265c2da88c50b5d04962ce81251371068e3a389bf022a1b644bd862d0416241c54989971332068c154851483ff10441a28442831f00ac046818f03fe26dc4da89b3137e26f4367814c83ff26d44d989bf0b8a26e44de83210b3a1b3c0b381ff02ce26e427c82f7136a26cc2e2864b0ff626f4190859d12721b3c2fe8bad10da2c0c0f783070dc20b242ef81ad08da2eda0ffc00908da1054609881915c20b245db400982ce26e427c89b3137a0c842ce84ef0012105453241ad936a26f42ce897b0c5a2b04277845703e2002420c82c705d610dc127841b04c611520c7c9b5011a00ac4d989bf0d9e063c4db814d1379063e4d989bf0b8a26e418c89bd0b3a06b42ce846f082a171c0c781be835b0c6429d418f98260b2440c8ae0811b26e44de859d0bad01b62828582805726fc015899b011a26d401589bb137e06b44d989bf005626d43328b9b011a063c000806d137106b62fe87f7136619944dc81ad094a26e20d6c6cf0e1624e44b480230236028440e89bd064a0dfc2f7411b936e00040eb811a831f26cc4da8777153d02364dd8945137100ae0158205137100ae4de81ff1bb226ec1f48d4b1a6e31745a486f30056097c3b38b5f136626d457489c903820d7c005844b17c60484046809b0eaa13b44c789b71b7e26e4211837f035a0a146b9894519f628bc0ec81c5185a339c6778d03169e0dec51d8a3503ae1a64174818f05420abc17f41ff937a26ec4dc8423064216742d5409b986630ec4db8a09186e026c3e48aa7049906b65af89b3136a2ba45a4802b139202346198c3b136e26fc46b86f304be1d9c0e0800b18ba0d7c2258be3024226ec1f48d371a9636fc0d68dd903fe26ec4a289b883ff33ec23e893909da128c6b98ce7131e2f443db83f302da33bc0ec8d03026e30b42b58b4f016e114a0d6c9b9137616742eb414d83ae05e2053c59d0dd1026e60e89b3136a2ba45af8b490135023601589bb137e029c04689451371029e4dc89bf014e26f44dd802b029a0c8c18e8dbf18ba0a1455d8d7308460dfc49c81ff1bb2235c0d686f117a208a454d839c845326ec1f48d4b1a6e2d24379825f0ece2d7c4d989b515d227240e0800b06be112c23e84ed131e33ec5f184df145e07640e28c2d19ce08420d6c9bd137226cc192883508ae06b20ffc9b90642195a053c9bd137e15044c3898b137625e43b488d704e6277c4da87fb16921bcc015825f0ece2d7c4d98ae9139207040058c5d06be112c5f183e91a6e352c6df89b91ae6251467d847d0bfa24e4276898f03fe0c9419084db105a1bc451389191bb21c446738bd112421edc0ab81d9026e30b410887a30f4216d439a88c513961d4c0534211936626d45748b5f13722d2461884df19de15ac6818211169e1f1419441ff9372251421189b5136606b42f7845704921ca2015c02b13760a144dc89bd02b6053418e8323176d05364de837f1372108c32b411d95360472015c14d137200ac4de414d829a08a44de89b913760dfc211815b03fd08a64df88d71272128a0a6c14d137907463a285e5103505364dc89bb06fe2b9a09fc46f027e077c0a6406d8a0a29040ad89dd0516271c46e871f137601b4174855d07020eec3b9833b13da07420f4c4f70aee050c15581e90999088667d84a0809f0bec28f843f155e07840ef8a99009e16ac19f8314843f26fc3b489b3137a2a344bc87e50db204541d1885f0f1614dc11089b30db2248c08a89bd050a26e455789b50b8a193457288e9043d08861458af6843f1054609420b937e235c08a89de840b03fc4dd42038fca26fc4bd86910d522ff458186d10a6e0e8c0a2878b136e0aac4a842018b3a16220ffc2e9051601b41dd41c5897e07120f7c9b50ff618dc2e4858882a3352c0a841e39692047c4d984010d1d07666a583e914e904de25f81c480a704dc02941cd8d5e247c30841c59732119c1cc83b9050a07320dfc9bd087e17420bcc59d064d)))) (q (q (ReplayFast.packedGroup 6 0xc5c4bd862d10d21f2c32583070d0a20840fc854706da0a1c043834b086e2ee401f88a50b0e0ab42dd40c3800a26fc0048869133e0d8c4c289890ee2079429c80c2806f108c18b803705d21f4c49f84c508320d541a989f0818726d446b89b3119213fc32580c3180e1b842ce8167123a248435982791281030e2be8b6a801300244de40ab8aa203ca01bc50508460c5c16184e3006e148c04fc9d10281026e2f881cc81172eb4573408796d6208451181f9062e1772004c9b91376002400289b3104e26dc46f89450001002600489bf136a26cc0028551137626e42fe893901162514043408b805626cc4dd89b909921be4416855d03b9021e49c89bf0f5e235c3b7864b0186288c44f8622809f1c5c4db82ab023900264d98827000b26f449c89b9000a027c4db89bf0012266c14285770e2e001c4da85fd029900264d989bf000a001c00486cf1369002649c89bf000a001c04f89b9136a17f4004802b936e15dc282828b02620094520804f17ae0d6c04e887d0122039c10682170e2208cc597808a8013317404f8b490de62d7c4d989b515d20354447835f137e0024673808719f61edc0718751005635cc2fe8939137200144db857718661c5c25f80071b6237646a58dbf01fe053446f81d71a6a163c2c98be301b213b40908c3b01360f1c677838302a2340c1a78b4f06ee28ec51a82f10d3220cc15084ea810f027c5a486f318ba2d7c4d989b515d20354071888f06be26fc0048ce70ea21be40158d73127203144dc8005136e12fc6d88dd91a9636fc43f894517c6036469a812109da026c1c18a17069e268c173822301561e1c6e88c5f173229d46af8d61117a22dc55b86450262075c2a58165010d03160048939137e00ac436886f060e2eb404f8005000e26e44d989b50bfa0314073c9b70aee0094027809d10fa083411a40c5927221b44378307136e25ec31687e50fc219343e58609179a14dc3688721028a075c26a86450471027e00289bf000e26cc04f86cf1369027e5a486f316be26cc4da8ae901aa1d9c0158009137e0014003809f151a039c5e881e30382002c62e835f0896031423e8cfb050a26e42828717097e36c46ec8d4b1b7e03fc520811f1a6a2f8c2768ce70f6e055c18181d314ea0bd46af8d611552354c45e8c350f9a34fc0aa82c081cf17f449c89bf0b8a1fec3b4897b0df2193436b8b030c962a4c2df87210e4a291c39f40c5805600144df800713721c5c04f80c5050a0c5c08a850514822eda062c939137e26cc4dc820503620a2c54c8af6813f26cc4da802b137e17143fd8005000e00244dc89390bfa031407388e111c60cd4183864b0dc21b2445c87ed158e027a073c9b3137e17f449c85c50ff61da44bd89b9163221b45b58307106e192c0cd86df0d961cfc09981bd147d031649c89b5137e1da4102854d0c9a080a04fc505051604c44e3862b030a31ec0b080b90abd00164de8004813321bc59b404f8a0a29040754005936626d44df8009009e1b3c015897711ae266c0c687f70cca1c2c4dc8aeb0bfa04641458837106a14142dc847304ca216c4378b0301ce03d44db81d7013209dc13780c502360004051809f000a18c204cc9b3136a26fc004804f0d9e235c4dc899b0e1600ac575883712ee20d4239886f01ce26dc2dc882d0132057400040c585f610fc42284d0809f031408189b7137e002402788df00020a1446b893909460492081c9b3136a013c4df8285001200ac4dc85c512ce21b418380e78ff6235c49c85fd027e1f2c36f820702621cfc0de8a3e818b013c2c9858f137e0a1462e8b4916be26cc4da8ae901aa002446b8dd90056352c6df89b90de6058c67d8939018a128c6b98ce7136e30cc44780e317a20d7c072847d0f6e0884677838301ce26cc4da802b001226fc0278285018a235c49c84a3136e06244dc40e79a6a02dc1c68d3f026e354c0738b1b1abe3584554865b117a0fb461a88af0206114a05bcc5d020602da0c4c50514821cbc07540b79a0602dc1ec411d823a03aa06ac0d504bd058e4df804f050a26cc4da800911ae00ac49c84a3018a26dc092c43f05f626e40eb87170a0a2f5c52083d2818b26fc2e2876905ee192c092404f809e26dc0628163136a17f449c804f136e15dc4dc87170299058e46f8000829b26dc0eb828b07ee283c2ed809d072621f41588711041a24b205bcb4f016e2602062c9b9009e26dc145808d862e0312027c08d136a00ac4d989bf0b8a00244dc804f000204fc38b85051482047a09fc939027d013e4dc8317137e013c08a872c809f0a2c4da8009127226e418b802b136626fc2e287fb11ae026408a804f0f8e1bc4012827a827f1be4369864b0e19013e38b804f15ed047e0ad8bb6813310fc1328588811b00ac00489b3011a02644df89b50b8a1da417b864b024a266449c85fd0ff60a2c46f813f10da252c58186e1060e2ecc2ef85650f2a16fc0f8879f058e231435888b4813300ac00489b5136626fc2e28769011a0bdc325812511ae24e43788bd10ff631744bb8dd91b7e26e41458717004a14145208af70132047c4da89b30b8a24e44dc886d0e9e23aa08fca93176e1c4447b879d01d223aa04ccbe30de6047c3b381e303820d7c005844b08fa137c1108cfb0d3e30c46b98d4b137234d45178ce7060633bc1088d3f071a354c0e28b1b01ce) (q (ReplayFast.packedGroup 6 0x2824212803916ea29144ff821506f1027604e879a816f17f449c87fb0dd627cc52f863703260cb2057c7450f1d02b66a58d35137629d417a81811065029e69a89bb14ea0bd41e181c8804320345028350803b025c3e14019825e007400c86470041027e4d88a070bda1e4a04dc71f00dd02361a7808c8133091c11b4091813226fa01bc9bd0646104a019c13d14a100ae0158be7006500d662f8389006a00dc288408d94ea268c5cc803518be00dc205408b92722f82043c147136d000e001868880d70ac43fb8a0e800326f417780008043006400e802080c7179404d404f87260784048403f8a360abc1fd400f802a0584007403b8de6123412f40379ba2092a01acdd905cd00ce0898302806313b4181402b82262642014c03b1365008e01a89be803714bc4df400b807e26e2004c1eb17ad001e13389b8800b0d7c05a847c800326fc003899b137a26cc4df80050012008c00089bb10d20d8c003899f0efa1dfc4bb89bb1136224c4508995021e2d42000c009004600040038005136626d43fb86650e1626fc46b82d90cb2255c2fe88c9106a20dc48e84070b721b6c2ec4001800a002c0038009000226e4011801b01161d3200dc15f0b3a2fca005c0a71371002600389bf13661b3c4da400780d626fc0048285000a018c4348031136a00140318007137a26e45c585fd127200ac014800500c6204c62e8b490de62d7c4d989b515d203543b3800717a2006c0e0835f00d6002c225847d137e002414288691716039411080331a6a28bc4c8808d1bb224e461989b712f615446b98999132e33ec6df84ff114e0c1c6738cef013e02dc01b40318046000414589770cd613da014c00500c6001c0048285171626e428289b7137a056c043804f006200a40cf88aa806726cc4da806b137e0024142800500c62e2c4db8551137a26e421180ad06fe16ac0198323144602bc4108306815f26e42118939136a17f446489b30e2e0dfc54d8033141e288c42882b1103e1a02056c00500120a1403189bd1372108c5c589b702b6021c2d5408d80d626d44df8009050a00140318869127217f44bd89b30c5a26f45468999132e23244dc890d12160c840b380cd08b2288c428808d05da207c410868105d61fbc21889951152222c514853f13ca198c070409f97a233ec4df81d717c626d42fe88c913662ba45af8c5d169202bc22988af1a1e3444178839710c61a0413887ef03ea07cc3de85850331018e4de89b3000a209c4db89b9137600fc17485050846052c2ae814113da169c1c380f100c602b2046c9b91366209c4db89b508460a14485832108b2288c1d082fd01e2027a043c31d0646140a003c9b5018626fc06e800712f626cc31687e5000a1544434808d03ae01ac4648009151a26f4326808700120a1406289b8810f1be42fe8087106a192c29f8bcd0aaa1b442bc80d8810f26d42fe89390df21f944648a23010e2dc440f876f0aaa1b4434084d50af6051445d40dd818626fc4bb808d03ae001403589b5119200244d98a8d0c9a13fc06e8009137a023414280c51371037600086f90bfa15443f286d90c5a14fc5e685790d72036626a8145113222ec2da40c583ae1c5c0f440c3937626e407f89bb011a075c4d9806b00120a1400289b9137a248c21180c311be0232061c0010df224e417480c3029626cc3f289b50bfa23244dc850517ae2bd42788651020a09c2061c7e503a102364db8005104e26ca035c06b136e00244dc89bd050a0a2c04640af952e03ec10440379a7e233c406803680d700144df806b015e2e2c00340af937226f418b806b137e25dc0028869131a00241428a930e5a05940b081be80d726e44a289ba806f2c6c0e24009937a00dc0358001001226fc011800510d2259c46f89b680d700dc0048023000a26fc4348967136e25dc33589b902f237640618bd100d625144dc406b9a6a14145eb8a4119ce317401b89b70c0a30cc60e8b4916be26cc4da8ae901aa309461d8c3711be02bc62c8cf10de60c3c152835f0d3600140048813031634fc40689610fa205fc225875513ea26445f1828b1b7e26e46b981371636233c035808d06b62fd45fb81cf0b2628840ea8ba6818700dc0028009137e008c4bb88690cd605e446b89230df21822043ca23104202aa03bc765110100fe19187d2806f00dc67d89b9018614140048005171630cc4db89bf10d214e425f8db1102631746df8b490de626cc4da8b5f15d2154446480d50c9635cc44780e306be11f449c85fd1186312c17e881f10421b8418382bb01561b8c07085df05922f44673864f01ca1edc6778101044202dc19b803f08ea01dc4bd8869137226cc2ce832102ce185c17682eb133a265433b888d0d4101de6ec844d1a7e34d421182e901e221c40a08077098d00fe4df897b136618b400288691372188c3e5882d111616740b384590c2e149c440403798ba2d243798009000a2e2c4d989b515d22d7c06a80e3111e0d7c4df803719ce1d44434853911c21b842a88307066a35cc06184e11bb226e418b88230a0a30cc4db84bf1b6225ec409864b0fc203845e889eb01ca33bc3e8835d007e237c4db403f97c6307c4d98ae9000a36fc5a48d3502721e3422980dd059d00de0048005171626d44df88690a7213844dc8505136e25ec31185d90ade26244c281e517ae00dc4d985511372) (ReplayFast.packedGroup 6 0x30dc2128245099d00de60e83ff00920102018c39f167e20e2013c2ef1379005e146800d12b601e405186b4801726f401b8599137e26e4215806712f60a4401c808900160c5c00e801717161da417d843f154a16542828077004e26f44dc800b062e00dc2cc89bf0856019c00e8285002e00e44f28a1d12f61da455282fb163211d40648647012628c41ab813502d60d6c510402787f20f5402b8055019500765d68a20802f26e414880170df21c440864017936a005c4db89b9137a002c18b80390522019c215850513ca11e400e80bb05f615dc021816b08fe11ec1ab84b2803b0a444de89b9085600e40448595006e16644df83170a0a11e41758c0f136e007401382cb03da0cd42fb8031167e01cc047867d0ce6032c40080650562134a00ec291137a26e421580390112165401b8599137e0c5c282847905d6303c4bd807713ca26dc2c9858f085a31842bb81e51112224400e8b3f0cfa19cc2e54031937200e4215831713ca14144db82910b26163c064801d025a15a40e38184803b26dc24e813b012a09ac04c4017936a26dc0338037050a26f42cc85391372002c18b8291085600e404489bf12f603842ca850513ca01dc23c82eb181e0bec21f8577002e11d447084ad0192017c1fc80970fca018c34387c30a1202ac47f8104802f15dc4de800b087e0bec4dc803908560c5c4f283690a0a00dc2cc89bf00ce25ec14880890b2a01dc2c9858f085a31840f28893017605940b5828306ae0a844f88177003a0322005c067001626d44de80370b3226fc00b8939052226e401c859d050a1fec2fe8207006201c4437886d0c960c1c06780df18f6049c02c40719372005c01b8285137a16642ce8939040e00c428289bf0ed20a442158039011225ec58c884108ea238403885fd0ff624e437c859118f61e2c38e871b0f0101c603887110e1e0c1c04a850f0596089443b407b8b7e033c3908a6f0e7101c609387fb00720a4463d80598a0a04c405c87a9039630e2018c9bf0ed2259c46b805910de0c1c018400b937a26dc00589b9000e00ce14886e7021900c604887ca804f26e428289bd000e00e4148842b006e16644df822502822db440882c90bd224c2005c9b50522019c4dc89bd006e16644df859d050a005c2fe800b004e1db43b7807a804f26dc2bb8037050a26f42ce8599137e24e437c8291085600e4044897b004e238c36889170aaa1c9c39081450f0219144a8402796060b244d680ea80172d7c0338037137a005c142859d0b3226fc4dc82910bfa14e4070807b085a31744db80811ae6352c49c8075001634d40038db10df220fc67d820f19ce2f8c11e802706be1d44019803119f6005c4de80370b32038462e8be3047a009c1af87b7137e10b44708475050a14e42fe859d127201d437c883f136e10ac4248a2f1a2228ec51a8a3701861f8437081d70c3e01c434c403180620d3c0668b9914ea357c6b0865b117a22dc2448ab7084a19145a587e105962db429a40718562053a005c0710015020600b85fd006e0a144dc89bd0b3226fc2828291085600e4044897b0b3a21a4060853901c201ec420889f1126288c192807680f724e437c89b703ca1dc403d864b059216fc06780eb0e420ac404e81a5050501ee3b78771066a1f2a001ccfb0f6e34d46a58aad145e00ac1a780cd173229d400180ac80cf019c4da406d88ca212406a4067937626e44a280170bfa24e44dd89bd06fe26e401c8291085600dc2cc89bf0b3a0a1407187fb016e163428282e918e606a404080cf044a01ec2e080cb07c601b403340e3937626f44db8071001501b62cd84e900d9033e37c83330e6d02de00b8939040e00dc14289bd0b3226fc3fd876913760dfc4dc8039052210ac2ce88d700ea277c0718711016e136c04a8187166226ec4dc82e918e6121406740b78bfa17bc0a980b70c96230a071c5fd06fe20b43e581f6801726e400580ea818316544de80370b3226fc4dc82e90df200e4148842b0b3a0a1449c85fd0a0a01d423c8b11105a037c54088e111c6160c05580c080bf26e402f80c8806f00dc26589b8819326e42158039062e31d2035c9b50e1624e407188c3178608b41d3403788c203b401b89b90e1601aa05bc22b02a60c1a01bc291137200dc03586f90e220432035c9bf00d6005c4da87fb0e6217f449c8207052226f42158039137602244bd80e70b7e31ec39081270b560c8c1ad8411068a286c46189f30426095405b839e806f26f41bf80e7137200e4215806b002e24e41488c6f082200dc18e89b5068a286c461825501921c4449540ed937200e4073806b002e24e414889b50bfa1304461885104aa032437c8711021903264da85fd0ff624e437589f30d7a05f405b80c880d726dc0eb806a81c726d43fb844280d726fc07689b9136a251c03589bd0856039c00b893915b616ac57580e306462684093835b03fd03b64de89b7000e26b4338408d88ca0232073c3250cba16aa072cdbf1b6212fc62f83b481c303844df40e381da2baa070c76d1336280c4d0847081bb2aa44d5868881b3119450b80d5869e29d406a40338f6e34d46a58be3006628240b682f1155a00c405680d88067352c013835f0f6e2124018803301b30d3c06acb99019900ce6a58a7505ea2aa432d8d53167a00ca066cdbf097e00d2062c2eb034d030e5a5825f17c6))) (q (q (ReplayFast.packedGroup 6 0x26fa031c063137d02764ab89be81371f844df4099900626fa04bc4a9137d02562b989be812726844df4091838626fa047caeb137d022657b89be810323844df407b92e626fa03bc779137d01ce3bd89be80e3235c4df406b91c626fa02ec55d05d201741df402d859618f415b802c80cf0bbc4de405f93ce013600087110df20432025c5b9137d011625d80d7018d010e27e89be8053011402580ca804f009c4378029066a0b2400089bd1372026c58089b50c9a25fa014c86f08c2010c0148285009a21b4542806b106e2daa026c027137a00a41428043000221bc43689b7009a26b419a82c9013626e2026c9b5000226dc0f3830716d61f2c192865d13722c0446f83dd13dd009e4de80290b1e164c142804300020a340058461150a21bc436830700be26e42158939009a00044de8939059220dc2fd87170572009c004807b136d013619a8067122e01ac4168507136e201c4da804d13720c1c19a8939122e1c5c4db85fd12722db439088870c8a22b2026c039069220440c3818506e209ac026823880d7005c035405f937a00044d689b703c226d43fd8bad11da028c03c886d10de0c1c4dc842b12fe00e402f89390a2617f437086a280d716b442d4029800226f44368bad005201c403589ad136e26e44de841108ae25fa035c043175a0004014806b137226f46378059063a19c2038c001099626e2035c06b0002132c4dc406b933600045d686ef13d2238c4dc8411068a01aa014c04310da21bc038830d133600044de828d175a1bbc4f48915059226e404d842b160226d403c89a1005101c60008aef00b226e2032c1d90159010e0008bad02f623544dc401f9372010c000801f00ca01c44df82ef137901c6142899b17490196000801f050a0162021c001003e0a1402c8165008626fc17789bc80870004146801f050a266c4de842b04fe16ac158831d07ee00e44e983930822126c4ad401f8002007c1458043137a20fc09889b9007204342158064808720fc098828b1372010c09389bd000e0522032c9b90a0a1f145fa8b3d10620b941928c73017a24e4274401f937a020400f83a500ca2eb43da843f00e101960398077003e0e940408325137e235c3e28bf5137200e4032883f13720a2c388810c80cb0224032807712ce26dc4df88d700ce002c62640899062142c304401f937214140328077003e01c44b389b7137e26e401c80810cba0c9446b806700161f145fa8c4d106101c6555807300ee26fc49c89b90072020432e8837106a0c9403281cf17ee2fd40ea8a970f8a1f245d6886f10d22c0c3da8413060e0d14220858f07de14144da80bf10620d2428985fd06fa26dc42782fd1811007e00f8bad0ba626e200fc06500ee259c4db8081064a26fc46b806712ee002c4dc8039085602244dc8bf717ea007c1b280710abe031449f4089989a2cf2040c073051626e441f893901421c44086407785de26f2039c83f02ce0a2c08689b880cb000403289bc80e326e41a682e306ca1492017c9b908560ae457a802f1021019e4df81e503ae1a4400b89b680cb1f143e483cb1375017e146859710f1015e1a28410809f002c3378b6c809310bc14a4037936200da014c8370bf606cc0148308808f011c4df40058c1e0012023c01711e900b654c8b4705710096012866f004f0a345b6810c802f011c0008017004e26ec4de837f1376109c042815b051a04c424085c100ae273c0168190804f017c00b892311ae01240138a7b009e011c00089bd051a0a1457b80591371013e30483cd133d005e4de8001002e011c032816b005a15e402789b90002002c098815b051a20a4519842b037606dc0ce8197149e0afc03f80cb165604242ac85aa80cb01944de8717137101964de800100162a64023871f057219bc2bc801702b60524032850513710196032847708f101960008613138628cc4dc404f8002056c0dc8a331371005e00b8001008e056c0dc8a331371005e00b80ff1371005e1928001008e1c7c02f815b00920a342bc80170002011c14689bd15ee2abc4dc401780ca2eb44a689bd14e624f44dc8039105228cc2828aaf08562bd402782bf002e02cc0ca828280cb26ec4de89b90002002c023871f00be29ec5578af50cde25fc10e80631369005e4da80130fe6005a02fc001008e2c044dc4059937a10ac1134047800226f44dc893900920a3438b85050262011c02c805f008e000449c80490df201942fe89b480cb1e5c03d872101ce0a14304405f821a00940938b2516da0d6c165807910fa028c4da80e9040e10441428b0680b324e4146897f16da28cc08687490df21e5c2fe89b4808f000409889b90a0a00e44de8717085624e41468a7b08ea25244a688d70152016437c8047129a252423a89b9137a1c5c0008939009229ec37c806500ce0b2c0778b6d14661d243cb85ff00be1c8c00782b106c1019e37c88e31272192c19a807b022e1bda023c97f0ff20e7c5e28b6d14661d24023879706f20afc2fd85ff03f6048c02f405991ae25344a48475000204c44dc8505007226f438b8939051a29ec0868127164a1c4402f85fb0f2e26d43fd805880cb2c545cd40039a6a339c00080510ea210ac6a580d900060c5c06e40638c9a029202fc00b1532124a02bc00b137618d40d082e1153101562de8c7a8093000439889b880832d7c4da8c1d013e) (ReplayFast.packedGroup 6 0xc4d6857705f20082002c005050a006a002c005001d008600089bd0006118c06d81708037000c00089bd03ae26b44dc8aed0856125a007c001000626f44dc8717006500160168005047a2d7a002c9bd004600740008003001635cc01782c9137224e403a8049097e02dc6738aad1b620a3437c80b31b7e34d44dd81d7015a3174002860f06be1a7c517802b00420d3c51d8a350d8a003c02d812f173215842ab802700ca006c043402f800226f400189b90e2e26b40a0402d91be000a012c6050005008e0058c1c803b33ec00bc003000226f42bb82fb00160a340eb80b7007e26e450e842b062e132c024801d0c8e0a1400b801315f212741b48367025e04ec5b78789091e11d42b0809100c1005e03480028027000400189ad00dd0036001800103ae26b40554003937a000c69a80bd136e005c053800d00fa011c07f89b8800726e400089b7002e029c006807d0ac210ac0018285015202ec0118323155e013c4954003800200bc05e89b7002e029c006807d008e012421589b50ac20a3401c8475010201ac25380130dc2000c19185ab0b260114098848a800700040178d73018202f44db8017014e003403e80470ac2002c01c8475094e26d400980a518ba020403586e11696007c6188c1d16be08f452b8be30076278c18787b306be10ac6d8828d004a0dfc1ad8129091612ec020892900050096000800b183a2d7c4f1830f005e08f43d980a7136a03044db8013014a31741af80b5003e30c452b8be3002e003401c808100d61b845a5803b0eaa02f403e80470ac211d42538d73051a013421587fb1b6201dc38b85d3153233ec3298c7b0a861a7c362828100da352c49489ff06f1008e14285aa8027000400580bd136e005c053800d00fa0a3402689b50ff601dc2b080970e2e00940098001136e005c053800d007202f44da828d059201ec011863d0069004e01680430bee004c000800b136e005c053800d00fa158405e8047051a0134012803908ea129c21589b50ff601dc04b8129091612ec02a806300822502009c35b0572004c02a8a10806b0adc57d402f937200040178593017a26dc00b80a7001a01f4023856100fe00e423a84a700922c0421589b5051a018c0228131091500be00089b7002e029c006807f007201ac04080bd0e3e2c0421589b5051a16ac02c832515ea2bbc165807900c61c0401e400f9b62026c14280a0801b003438b89b8801b26dc006807103ca003c14283f6801f0304006800f000226dc03980670c960a3402f89b8801f26dc03389b508ea020403d82c905721c7c3fd830711ee0514007400d800200bc4db807103ca02fc1428947136a1fec00683930026028c03c806700e60a3432585fd127226e4265841100ae17242d989f30d6e1e92017c001018226dc0398067136a1fec00683930026028c14689b9009a25fc00080b31272192c4da802f0dc219e4301402f805e1b244df4021817a28640628a51069e008401a40c180021cc44dc4035973200d2024c0010ab6140402440bb800226f41c7831d18dd02ce07c80f701021f2a00ac001051a02ea008c001002200540ef80aa80ff0004146828500fd023625f8dbf15fa0724424806d050a0232053c0bd0262009a03fc05900fd00f601e88c080cb019407e80a6808300040858040800f00bc003408f805e023a054c02f11c901ae017806a810300bc04040a5805e02a203ac02f00e90276017809c804f00bc0134043805e010a00bc02f002d018e017806280db00bc0364003805e000a046c02f0119028601780cc813700bc0724035805e00d2011c02f0045006e017801a813300bc04c4097805e199a04ac02f012d024e0178472812300bc58c4089805e024a041c02f012101fe017808880fb00bc549404b805e012a03dc02f11b101de017807a80e700bc03b4071805e15fa033c02f00e5014e0178070808f00bc5ce403990aa00be17789bc805700ac03e40218042020c4dd4007818226f40338001005e00e450a80070596026c4da40398182011c0c18038808f019c4de8001000e00044de807908d226e201cc02f00d603044de8067000226e450a842b000e0b2c4e988d90c9606ca017c13100020a64060802f11ca26e438086090a0e056c296402f8002019c4de88e501821c043048507000e01e44dc803902620a6405e8647005e014c04a89b7002e1a42017c9bd0002239406089b908561c04304850700ce191c15f8b2f05ca158458880a1008e24f44db8577028602ca003c9b90072001c098829902b206d45b28647057e30f422f802e80cf019c000807f03ca029203fc0bd018e26dc00b89bd000226e4215807f026215840138a92818f02dc00040a5943e15fc62689b680ff0004052829900fe26e401c81311656032a062ca190055029e6a581d9014d015646288cb00a9030e00380328183000458089b880fb34dc4dd83e900f902fe000828515dd02f64dd80bd06fe26f205ec001020e26e204ec70b0139028648980a101be0342012c717004902ee0b3810c810f0ddc04340138026256a045c70b011500b6005802c8083031c4d9403b80760102011c017004501d603a89be8093163c02440b9851a2c9205bc00b0d8d02b60058c1d061e259201bcc1d006d02a600b80a8815705cc4be40a98126173a005c00b000102960058000804f009c4df4017802e)) (q (ReplayFast.packedGroup 4 0x3400a80068033197400040178e16001200ac0a90009004e004800301320012003c00701260012008c04b0009003e3fb8004801b014c001400b85320002004c00f1371001e00180470179000e0028009000e26f40018001060200260058a15000600044de8131001202e400989b88017000c0008005127200344da808b0bfa221c00c811116be002c0128023000a20fc5f180b1047a183c01b83ff084a295c5a58083186500364da8003000a1c2c49c808b0bfa1fdc44380af0032003400789b8801b000400e80bd1ae600446a58db11372339c00680510f6e1d4469a808c8023001400a80070e1600140008003137a02a44da80110fee31ec30489b90e42030a00ac001000626f4002828d060216740b389b513aa1c2c63d801500021d2451989b8802b00544dc4011802e001403589b50112154a007c731000100164de8001000626b42bb80050556050c45681ab02dd00160008003137a24e44d680050df226e438b800100062db44568a330e921912002c02317c6001400f8c5d17a20c443c8809f10ce2d7a002c0010016000c0028085051a0862006c003001626f4000828d03ae021406989ad084e26e402e8af5005207f2002c9bd000600040eb828d135a0014008859d12fa27dc0b48175001a0cbc4da828905620abc2d58001137a) (ReplayFast.packedGroup 2 0xc0068017002a0c9400c8837000e00445d6800110ca0012000c9b50012003c2f789410cf60002004c0950009000e0068003002e26e419280190a0e006c1a48811136a003c004812b0016004c0e54009801600c44de40038012001404e8002802b005400480b2801b0024006808f0009006e2b18000800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840040090000000800000000000000000a0008000000820200044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840040090000000800000000000000000a0008000000820200044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840040090000000800000000000000000a0008000000820200044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 45, 53, 59, 87, 101, 103, 175, 204, 207, 218, 230, 235] 0x840040090000000800000000000000000a0008000000820200044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
