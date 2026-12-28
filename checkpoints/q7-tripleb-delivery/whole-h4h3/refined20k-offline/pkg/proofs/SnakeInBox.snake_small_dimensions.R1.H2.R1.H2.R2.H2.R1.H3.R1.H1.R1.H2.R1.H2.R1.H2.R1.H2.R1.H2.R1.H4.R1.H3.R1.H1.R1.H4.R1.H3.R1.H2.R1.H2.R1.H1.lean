import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0x10615d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23a472869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd619c31843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15623445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3344684d)) (.fork (leaf 0x10aa13) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239452865)) (.fork (leaf 0xee1d439833) (leaf 0x139842))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x124818)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ca19431825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10813d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc7d8830e)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43282d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394568a5)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x146685508))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc758db)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d2394718c5)) (.fork (leaf 0x10c16f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11a804)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ce19c23827) (leaf 0x105603262))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x123816)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1a432863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc4581300)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744688b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdfdb836e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xce19431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x87)) (.fork (leaf 0x1422644a889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21a433849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12589a)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ca1d432845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde13c1780f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xcbd9031e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3946a8c5)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x128820)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c668cb)) (.fork (leaf 0xc217c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10e1e9)) (.fork (leaf 0x1021f43a86d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd1d9c244)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b6354698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62744d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1d239c63867)) (.fork (leaf 0x1ea1d439855) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc2d7e23c)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x134838))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x15629451883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x10d1ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10218428821) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c460881)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca31452865)) (.fork (leaf 0xee1cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd8daa248)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc9d8c240)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x148689288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1a23346284d)) (.fork (leaf 0xbe15c2781f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021c436851) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x17a2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63bc7586b)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd55a3246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1181d3)) (.fork (leaf 0xda19431845) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d88d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc658523e)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4688b1)) (.fork (leaf 0x19a2b44888d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c234466851)) (.fork (leaf 0xd619431823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f636c6989b)) (.fork (leaf 0x1d21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b23542c855)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdc5b124a)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c69857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21bc2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5388)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2d84f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x112a23)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb0d5a2b2)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1ce1a433827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239454869)) (.fork (leaf 0x102a03) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe619c31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3a473867)) (.fork (leaf 0xea1cc32855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11e80c)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12681c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021842e851) (leaf 0x12b826))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0xea1cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c4c859)) (.fork (leaf 0xd219c32849) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd7da8248)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c4a855)) (.fork (leaf 0xda1a432845) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x106a0b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xbe16c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021c437851) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611421803) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x140850))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd45a1246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e636c69893)) (.fork (leaf 0xd219431825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11f80e)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023c4748d1)) (.fork (leaf 0x15a2744888d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233464851)) (.fork (leaf 0xe61ac32863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x4f01e)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1d21e434867) (leaf 0x133836))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea15422815) (leaf 0x121892)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x202384688a1)) (.fork (leaf 0xe21bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668cb)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe5dc4250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xc217c2781f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d639c71863)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb2d5e2ba)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x131832))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda19416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd259d338)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635469893)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d81b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13c848))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc357f2fc)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b736c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd619c32863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe618c29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbbd702de)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a899)) (.fork (leaf 0xe21a433829) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15424845) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba35462895)) (.fork (leaf 0x1ca1d436865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfa1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcad8e240)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1101df)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ba354668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3945a875)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b235c6a859)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x2022043f841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd5da4346)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235469855)) (.fork (leaf 0xca18c22825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10213d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e895) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc758723e)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c4e89b)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63d479873)) (.fork (leaf 0x15a2744680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12789e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e234466851)) (.fork (leaf 0xe619431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5d03a)) (.fork (leaf 0x13e2744d893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3946686d)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdcdb224a)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a472869)) (.fork (leaf 0x1f61ec3983b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe6dc638a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c15d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1111f7)) (.fork (leaf 0x1a625449883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d6394718c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f63cc758e3)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae34c63857)) (.fork (leaf 0xd219c31827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe619c31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x72064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdd5b3364)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021842f851) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3b472865)) (.fork (leaf 0xf61d439863) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb8569236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63ac6586b)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x124898)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1b434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10a13d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x144858))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6584b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021c437869) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021fc3783f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b635c69893)) (.fork (leaf 0xd219431845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c63867)) (.fork (leaf 0xf21dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023c4778b1)) (.fork (leaf 0x19a2b44688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe05b924c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e2344668c9)) (.fork (leaf 0xce19431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x4e01c)) (.fork (leaf 0x1722644a889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbd5732e4)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1f63746d85b)) (.fork (leaf 0xf21a433829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35462855)) (.fork (leaf 0x1ca1d432825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba1540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121812)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10a16d) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee39c6b8c7)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1288a0)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b63346588b)) (.fork (leaf 0xc217c2b81f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d639c718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb255d2b8)) (leaf 0x3542e8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021f43a83d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd1d9c336)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe61ac31823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1d432855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1121ef)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdf5b724c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x5)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba56d236)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b235464859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd95ab248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3646a855)) (.fork (leaf 0xd219422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xca58d240)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1da1b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a2334648c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x11318f) (leaf 0x148689510))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba3346284d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x117195) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021c436831) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1622b41882d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f861) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xd5da4246)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d88d) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12781e)) (leaf 0x19a32462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0xe619431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5a034)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x20238440861)) (.fork (leaf 0x1422744c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da394668ad)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdc5b1360)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4781f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1f61ec3985b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe6dc6250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2644a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb155b2b4)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10b13f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x104a07) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae35469893)) (.fork (leaf 0x1c61cc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x14e29451883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x15626c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842e821) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea39462865)) (.fork (leaf 0xf61dc39863) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb956b236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a899)) (.fork (leaf 0xd219c32829) (leaf 0x10960b414))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd85a9248)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b869) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120890)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x147e88288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23346288d)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2744a815) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1da3a472865)) (.fork (leaf 0x1021c437831) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x2022043f87d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd4da2246)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ca1a432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12620c09803)) (.fork (leaf 0x1422744d895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f88e)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2744888d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba24c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c234466891)) (.fork (leaf 0xd619431843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5602c)) (.fork (leaf 0x1722844c889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1d21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdbdb035e)) (leaf 0x37c3f8600bf1742b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c64869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63ac6d8cb)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe65c5250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e63ac71863)) (.fork (leaf 0x108a0f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xb355f2bc)) (leaf 0x1131ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x15a29416825)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635469853)) (.fork (leaf 0x103163) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf21dc39867) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc3d802fe)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023c4778e9)) (.fork (leaf 0x15a2744688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdfdb824c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7)) (.fork (leaf 0x1b22644b889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbc5712e0)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21c434867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12581a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca1b432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xcb58f240)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1141df)) (.fork (leaf 0x1da1b42682d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394668c5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe45c1380)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3746684d)) (.fork (leaf 0xfe17c2781f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239462865)) (.fork (leaf 0xee1d439863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x132834))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x2022043e841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd65a5348)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ca19431845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10613d) (leaf 0x1322240c809)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2744680d) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233448851)) (.fork (leaf 0xe61ac33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6604c)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439865) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1101b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1d21a432849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da3945686d)) (.fork (leaf 0x13623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdcdb2362)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da3ac728e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xe75c7250)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 12 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x241407e4271823e1c1451e426d93da28ea135c6711465033e06780d101e50996225844901e5098e41a883f0201098635e86bf14a5097e4b3896312c2259408086b70d72294a129ce5712d23962116c8ab115e0402090ca3d04e6066c0f2411d869e08b202ac7330e72294a014ca39148208e427f8223065207cc02a803f01fd009640280fc804700940118029023a094c090425d9216242407e425b900e209212bc32d1481095663e8c928243048451a422f885e08ba129ca350832290211ec23d1479092e51c81fd15260782088ce8902223a2a123cde307723792122c34f0a6d02be0578a34847f36e46e542379c3e0434710422b9d5208da08eca39045600a40118025142e28f451a8273023908ee55a85388473290427f832c822b04547594237822a3ac211ac96312c2294a119c41b148108c64048824845f151429d422d8a8a14d2115ca77146908961c08aa90705088e51c84ff03c1087e4518a52822b3ab408a8eae8433191c3354213947a08840f841fd83fa28e20fcc23f147907c611d8a3c83df0cc452041ed822a15a20f5c7d1104907a617282df01e5075617781d483cf041c36887010d9507961228a9f047d078e1db83b301fd07860fb8a3883bf1e2439987be83bb28f42bb8227036e08ea0edc66f1465076644c889b0201075e3398a3283ab0ba407941d3824e04a407f41d18a62073e1b0835f01e507361ac835701e5072e19b833d01fd07267658eda82b3056469641c782b234aa0e2c1591a51070e0ac8d26837f05646924113822630fa0dec113187906860898c3a833b044c61c4199822630da09dc13b1861065e09d8c2e832b04ec6164193827630aa0c8c13b185104fe09f8c12831f04fc608418d827e303a0c5c13f1819062609f8c0a830f002c6014185829a2eaa0c1c14d175106060a68ba682ff05345d2417d81122e220a3c14716f105e60a38b76829305245b5414f82922da209ecb5b029e04f45a6416f829e2d22049ca2b012505b651a80ad02d7106408c403d807a03ca0b4c1050c1a21343024167823a28d20b2cd3f1a82058e1658a4082b334840008d2282af07cc51c415584e628e20a9ca3900da29020a5ca370e4a2b2c391414597022e0c0a1c617147504fe6038107181104ee6128c270dd104de60a8a8f182d04c66208c43023f06cc51c41139866042c61a40e18c9a038451e408f97e62fc45e28a89178d002e0058bed17b9002e0a9808f029a2eb40a08b9f02962e3c0a38b7f022604c409b813b027e047c0058ed91dae2c3a005c00b1639047e08f8b2a827f050c59a413b827e2d0a09bc13b16a504c60988b62822705145b8408f829a0504044814702922f045e18baf17622eac5cd8b9d17222e2c5bc8b6b022604f409b8b4b169a2d1c59d808f1671044e5ad8b55022628d20a9c14d028202245eb8bd9178a2f1c0a88bbd17562e745c48b8114ea2e0a0a8cbc7178a2ebc5408bb0829f053c59b81031671053e09b8b3a829b2e840848ba2828302240a58b8c811305340a78141027a04dc5ae8b5f16ae2d2c5a68b471676022459c414f82922db20a6c14716f5052e0a58149028a2dba0a5c14716f905265b2800316cd051e5b9810516e90516098814116c104c609d813116a104ee09f813b168104fe0a1813f1665050e0a181451dae3b54586414580162c6a0a1c11f16510506098813d169d04c609d8131167d04ee09f813b166104fe09f81411daa3b4c585414180162c6209fc11f164d04f60988137167904c609d8131165d04ee09d813d1da63b44584413d80162c5a09dc11f164904de0988b2d026e04ec7678ecd160904ee0058b12826f047c5904131826204dc7688ecf160d04de0058b1482632c8c08fca2f163d002e5158b1080130024564800a822f0024563800a822b0024562800a82230024561800a821b002455d800a800f0024551800a800b001453180068217001453080068213001452f80068007001452e80068003000452d8002820f000452c8002820b000452b80028207000452a8002820328c45168a4e81ff28bc5158a4c81fb28b45188a4a81e728ac5178a4881e3289c00540ef93ae002a076c9d3001503a63ff800681b31ff400340d58ff6001a069c7f7000d031637d800681871be400340c18dee001a05fc6f5000d02f63198006817718c400340b98c5e001a05bc5ff000d02d62fe8006816717ec00340b18bf2001a055c5f7000d02862fa8006813717cc00340998be2001a04bc5ed000d02562e08002811f16fc00140898b7a000a042c0070b720012041c0070b6e001203fc0030b5e000203ec0030b5a000203dc0030b56000203cc0030b52000203bc0030b4e000203ac0090b42002a039c0090b3a002a038c0090b36002a02fc0090b32002a02dc0090b2e002a02cc5190011015e213800880ab0b3c002405385320002025c1950009011e0c78004808b0634002403f8316001201ec157000100ee0aa80008073054c000403782a20002019c0c1000900c605d8004805f02e4002402d81060002015c07f000900a603a8004804f00cc0004025805a0002011c02b000100860028029000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x339a0e4c199065e33420ccc197065a32ea0cbc1970532329a0cbc191052a32520c8c189033231fa0c4c131032231aa098c1890262315a01ac00f001a040c03481e90069001e3cd800703bd0276144809c827b04f40cb4145827a2f840a2828f17f1062609e818903922f8a088c111052d0ce619c829686f7395473243799ca639921bbce351c890dd671a8e4286e7380c0e143719bbe37ca1b7cde11be10db66ef8df086d736e46e643699b22369a1b3cd931b510d960ce8d7a82b333c40ac436399e605621aeccc719b50d466628cda868b331c66e433d993632c2005c00b191506f60058c88832f2f840c4413d832e04f45db419797662f320c2ceb50309063e75a8eb8828f051c639414f828e31c2005c147001631d20a4c14f18b1051e19e818f037a065c0a4814718410cf60a78c5c8677053c62d41859d6e061208aceab02290a5e74c8296859f3a5416741119ce6044219cce710221071673781c4853b39b40e241c39c22070a0d0ce0f034108de7068237053a386211bc2371c490ace6c182a782ca35b20cecd3d0339065669d8194832734e40c9429f9a6a062a0b2c19f053e0a9c69981651a850a9e1538d50853f0a7c6af41599a0605620bfcd0102fd05e667f8178837f33ec0b7419f866606fc1598cf9033e3422159c2b31a2d0cce6718331999a0cbe65b832d99460a66648829598f6066663381918262314a0c4cbf7028904c614781310332064460c8bf5031104c60988c44851f2f7c0e4cbb3179101be5a3806e838f2d140374185838e061414a8ec0830b061476441c78392071c14a8ebe838f0614763411182223a1c14c8e7c8223044474841c5838a3a1414c8e7a838b044474741c383860a7470e41c3846e38a20d0c1a1053a386a0d0c2371c4d06760ce81a102ca352a0d0c2a71ab1067614f8d66832b06540ce81651a9106761538d56832b0a7c6b24193832606540b28d46832b0a9c6aa4193853e358a0c5c18b032605946a24193854e354a0c5c29f1ac105660ac818b033e34420c5c2b31a3d05fe0e3817f033e343a0bfc2b31a3905e60e28179033e34320bcc2b31a3505be0e1816f033e342a0b7c2b31a31053e0a781a1029230740ca414f826231220a2c145033a064c0c58c1a828b04c4623406f82fe0a3c0a28179029e05bc037432b8dbe28ea145c5dd009a28ca0e8ca470ab60742130c00105150476523834f0a8a047454f853a84bf25844b1826104bd056e08381ab02f6056a194c3ad14ee0e9a193ca3b0eba2b543ad4323948e14ec54f8534864314e4523431d8a62291a18dc53b148d0c663ac8a3a862f1d5c51d4315800e1efa189c0010f91045e08b858c862319ac519430f8cd228ca186c66d14650426084863a8537000414d400380061802086c10d11ed0c2e4168a3e861320ac51f4307820e056a082c10b0dfd021e08280868603040c01a42dd800a0b720fac1f514710206001808085ff041c36542f586562902176c31d147d0bae38e8a3685d31c9451b42e7904628fa16dc71f146d0b664128a3e85af0ca452042438eaa28ea08dc11b1469046608c8a34848314cc52341e5848228f20c6c243147906060f28a3c809f0414302400980121652026c04f009a28fc2f08a36829306340c08bfb17e62fc416b818117f6023c5fe8a3517ba2f845e58149175e03845d842d7946604bc51a418183022f7216ac2f305f203ca169c43901e50b4645388ad14a501be0378b58830306045f24297852e3a8a167c2971d4105160a28b84851f0a3c5ca42cd9476184c16342cb904e28fa163ca3b0f021d6215cc50109ee294215bce7f138a3a0215acd95067e365a141ccc90f0a332a0fdca3b0efe1b543ae419f9a0e0504682418799ae33245508cca83070abc1be417d83f628e20a8c4ff033e132a0a6c7010e0e03f20a0ca35050628e209fc229044e03ca09dca3f014202d4411413794761d74571875882471b943bf87748227213442480fc821f28d40b38a770245039e1da83b114a102266ca83491b2d002e09b82b5022604ec0a38c23027e060c0be800b011205040a68c03180a05440878bb1175e2fcc5f88b811706039c32b8a32821f2e245ce8187175e2fc45c8810f1469061e5d58b9917522efc5e98bdd17d105f60be8bb9030e023c5e74183830e023c0c18bd317d6002c60242b58262313209bcc6118be0ad4627813718a10ad60a38c1f032e06f40c7c1311895051e0c782b503022fac0a3818317a90ad6600818117ca2f720c0c14717a22f3c0a88149827a2ed20a3c13d02fa2eea09ec181056a0adc0a3814900de04f215bc145170d0ad61478b9680df290451c8b5700de2d52159cd13000e3452153cd4d000a353a14fcd5b1026357214ece130466385214cc2991cee26f473a4299947e0a6473a89bf1ced0a6651b8e7509de39da14bce9f04da3a7214acebb022e3af20c2cec300123b120c1c17d177e06141478141173505f60c18295028a05f214ac28f173105165c08b83028a02445194131988204c451e870918850a4e36d8754852328e4102806103c10a3e5c880af172507de5f88bf30d821aec08041f3947e202c46985d1104900fe51c81f3007e07da146ca3f11a628fc2ed880510490a2e16082f305350a1e307875e850b1d6c51d42819366269a13fc7531475029e05380fe84f714dc52342779206)) (q (ReplayFast.packedGroup 6 0x70e0e181c68327070c1ba417982f2064a0a3c147190d071e20681c6833b10347204195832a0f3c0ce8d7c88a306546bc41a1832a35da072ce010341038e07180e4889f142c51c441d819a28d212cc0cd146900ae0158a3b0f520964519402b946e1e9451d4029805600a21c5c7e907150e7603e841c85a70b5407982d3073910ce46c843280bb017451d41f98f2e07e2204c07f08110a8622182a0886f10dc1a682a504c10f5e1eb8a3c823f03bc08f879103e1024e0488092833f01bc0cf444d846a097c3ce81da888f204440780fc888326d4069443f8fbe26c416c44338c2a10ca21cc5d7061110ce3ef89eb10ed10c63ef8a3e885b37fc0d0442b80d60c02214ca3f136a176c16c40e581ca03ca1b2ca370b9e0d9217fc6d305fd109e4b287eb12b1109620480fc84ff10ec21e80f2848728ec13f8242884710541ec440980f601dc3a1840881c3035c06d80f2819b03340708a3286770cec1ba442186860d1c528440f9bda08de2078dfb046d04ce0998a34818b0314080441f97e62fc40998a34868f36541a38d9687170e2c3e78312883b09dc3ea83128687365c6ca834314810d1e1a38a408837294427c820703c1009640580248643291c1208ab70641104e2be8a1d147904be09786bb1465013e323860b0e8a013a208c1a3034a03ca13fcae904fd0ff665a8283197a334a1eeca370bb60f721abce61053907ee51d87a103f50b7e428885301f9013e4298627009d0a861ab82a105be0ff20c3ccd9030e32d465e43d7831a29fc0f843c5871225721cec2c1069a0cc21c0c0db0601033e07980cf0601087606b838083070acc46988cf030628fa10dc21b043a29421c0c0a9010d0dde2068e3e86530b2419442b1954a0e02156c2ad0471046608c8a7d0235095e15887e1147d08e61c28a7306fd050e20c8a4080cb01b411c402b948228e403284ff04ae00ac11140918122050a185c7ed06250846402821082cf02b408d403182ce00c408c40cd819a28d206cca3f0fbe26c418583a701b204021b9c4cd073904b620c80ad074904ae095812d14a10d9651b86db13660b6a15bc2b707890cee1eb8372846f0f5c11b406f80de0cea0dfc3cf037d064e1e78192832b0f3c0ca4131879e0d92026c04d00de04c20a3c06f028d065e037804d032d0666037804d03310596026806f079e05946d8418b809a01bc0c5418980de01340c4408f80de0134047433d80160cf219cc2b70671044615b8110838b0adc0e2429d856e0a720e3c1c706ed0dd60e3837483430f5c0d041c387ae38140e1440f838e38c2206c1c71c6506e60d581af01e506de0db81b901e504de3c0813687e336ec12383f087bb1e8416d4191809a01bc6328190837b0ad46c48d691ae5053e6cf8da1056a35a414a40ef8e9228ea076c0ed01de25720a4c7d51259002e03781bd029e318c19581490015053e0a7800a86570fac62741c79c562434716406f982a0cac60b404d809a01bc14581c6809b28dc1ee806f009a28cc2ef81c687bb28fc0e3805100dd0f3e1e783dd147d0f5e7048e0707ae0fdc51941498292051a01cca470ab600e2126ca3d0192093215fc2bf07660ca2205cbf3025e2fc2204c0fd04ba1b9c0f3439581f203d41be40e9947e04041ca87d901d20c2a202cad1061901762008ad10719008e011805d06010e3651d877f0719100651d877f0db20a12069c2cb01a60b6218cc5df0bb60c040d28a3683f328f43d487a103f2066c51b40bf848602fc18c43fd85860a6a1fbc8db07ee28fa1fdc043060102d605a80b1061d0fe61398a3486830d0407f43f59c9a397210bcc77042e31e209eca3b0f02184c09e43f19b8605166eb8dec827b28ec18b8adf0631023e09e808f028901360e3804d00dd0fbe6b98d8887db31dc3978c7887d731dc1048c7887d33284654422d9bc608b46f243e78fbe26c406043df85ee0bc4079426984d207e21eecd2f0fc234c21ebce0707f638221e9c77d07a50e5e3bf839687ab28d4139811887a71e0c52943d19bb637ba1e7cd2f056234c21e6ca3d04e606c40f842c5858a0a6a109c26f042502ae16d80ab05d10f267278e60878b0ce414e8115059e063c1158184849b28f4126812087871e0408043c184ea29421dfc2f705e204fa1decca919790eee39b82ea875728cc51f85d705960e6c05a8ad104d5030649680c11269079651e81f1152e07921d3ca3f13621f7c16c80b106150c6e4d888f906350e7e26b8150873b13d4265439b816a02c418640bd848602f4142431b87120e52059c45f08e20c6a050c9330712028405982ea872f1b943bc4395926a24cc3ec86d90201035649980d512590e3636c8316871723f447f80fc84231f4c189420b841608440f1438992ca0cce4b381008287050c51942d3886e0b4a117c2a1053500e61178a46806f00e401b831c86630a9414d432f840208140f1432d888a110c07942fd8402081407f42fb85f60bf407942b387ee235451f42a7848e37ba14fc835067e28fa14ccdbf1bb10a5e6cd8db0852b35bc6c2428f9ade362a0dfc1bf053d0a266678ce4832f065c65c41df994a32e20e4cca5197d06460c88c92826304c4637419f98aa31ba0c5c13118d105be62a8c6882cb05941598d9c82cb05941538d8682cb05940b7818b033e34da0b2c1651ae105be0e4816f066633f20e4c1c90662) (q (ReplayFast.packedGroup 6 0x8e01180f2856728cc1fb83fe84c3004416741ad835a0ba2061c0c3146d04ee09d8a3e80ff01fc1a4415b91fa0aca007c00f02b5054617181508477291c11d831c80fb0d7c1304053801e01f201ec021003e057a013c053004e00f21a4ca37029a26d41a442c7858e28ea148ca3904e60a421a4c6d107b90b1e30782c683ff07fc10eca9503e90236046821c864f2904282806d064e114a18fca3d027e03841e642ed802e00440e7855f074909062098a1104810ace3e9830a81d70acc176831f11a603ac519412d8abe04b21a0ca41079e054c16b8327955e0bd2118ca3f136208c2130c44904c10c060cd8a3885f703cc0f482cf837210aa158c2b106fd061e6548cc3030d006600f8019014a078c1d4427194761e84167417384e205ca065c3e501950bc646c841685d303cc17d80dc842f28ec306831082bf31dc63c8a39042e057a0d2c461034a03f215eca3f137610c2149c293057a0bd214bc73700050a4e1a4834083ff05040ff40c7818e0c02133c35b05e1083e11f836c82e3099c1e040c394761b5417480c3064d04e630a8292818b031449940a3946a028c09c415f841e03fa0adc15f02e2056a0d6c1b5035907fe3748156823328d4036827d023105de0bb81fe832b065414b44a98aae2942004c5570011054626e8150823328d420c8118835b06b407944a792be2b944ad4139827203fa252c8ff0dce25720c4ca33178e0622251cda3060d065e51d8197050606fa218c43105b10bc6178829a894328f411480d703c911ce002811a87fb32a41fe43ad82c621fc1d640e59bda0392211c9b912c224d2065c0cb0845119e2288d8c81130224131422b84ca08aa20bc611113621da09dca330bae04ec13541858da624b208ac11503090f0e1fe817885c30b84211439d806a0a8409f438b811e05ba1b5cda304910d8e6b48294868b37746f74295851e119c0cacd810529056e00b8013068901f6113801302b501e603c807d071505660ac819482630d8c098418f82b204c208ac115031d0c1e183836a85ff0c1c6e44249860e371a0a3c147082d05fe677817e848b320c1e141c7838e291a11ac2491465084e12c821283af091452341a580f20e72049c8ff05fd00be0eb8a32805b00bc0168092806b069401a410d84be043411a413388e6395a051ca350266028a24fc6e70e861dd224ec6470c9203f224dc545064107660ec843284ab09540e4444d889a28ca24ccaf71185125e446888b08ad125643f888108ad05160a280e488cf36842334493947231941f5816486c32fcc09c8bf0856f10641b0403581b600d2085c9eb056d02260858088890726c447c832c8233046451a447f8dd225721a5c19d1c9d0bfe3a182fe833328e463283eb033104ae0958a3481cf0d2c07383ac88fb33b40bf447b99020f0a1b0c36108f50cde6cf846685bb0cdc16e447b81520e92239c4731cb1041637289670db21dfc082447984aa32aa23bc25503bd029e0f180a688eb35d46c4445f9b3e119c6e1414f829e119a1e4c7df08bd029e1d683a90576029a0bccce902f10a6e160829a84170de41bb83c9041511ce25f84c101fd11c62eb82ca85ff1b9c17f446f93d60c6a236c6d5064d08ae11580f2823302b408c446b856a35a2234c7430e8a03f2232c7dd126d0d4e08c8a34852728ec4f5829286230c4451d412b8256043a188c9eb059f1b6c12142138c96084c51a42b7874e0c6a0a7cd81148235d46c4814e831b063451e425d84ba03f2124c6490ba20c420c6c24904ce0632134ca3d049209a2115c1cf04c10646167822a819b119406681908417082c15b429786a60a5a1b5c35306d508fe1a9823e809b03340264197819a11940cb4199819a11940cc418b819a062a047c0cd011d09562328254867b119419e400b88ca002c64d8cb2822b082c08a422b841608aa233c3531b69105e2328c988787119464b430786a636da12ec25d0dce255208dc77f078500d602180348147028c08d420d82c20c1a0b2c46506a603346c0816482e726cc1964009882e00220aec17302ba0c1a105cea513fa3a9a032c0651481076e105820d01cd075e0ed8acd03ad119664680ef191d0a7e6ca829f1b2d1176523845d06390a2e14e819d07910a261bb8e4e837f0a240df40518516014451b438783c60d3c1c34189819a28d45ee840b03110c4e07e82df0625116e22d80cd975e2ec40668a34848b157c122446383423632230c807101a03f222fc9b11269117655e827a88b7023c5ee432d95ee269a0adc32d02b51036164856102590fc60bc8cd319d10df63c38104846f0fc411b40bf858e02fa019c37d00660e120bcc40d02f106fe20681be82ff10340bf4363881a0d8a0acc40d02b105962068164870703fc0f182a90705037606e80670601045e2a1811687d301ac18c418799ae061c14183e888b328d4036810e818b02ac06282e888af255457e8956811336546cb808906811156048831684c736541318d9688a72904282806d05ad113e5088a46881b33dc0158cf4828f051c6328c6c86a736b41a98daa879f113c520437592562bf4496435d948201b420a82d6868b04fc13f83068427084c51e40bf817e040210fc89f043d08560a98156841b083410a81e2847b28f411e8a8303190c361ae83451992332c6608aa11969071e13f8545064502ee18680bb0621) (ReplayFast.packedGroup 6 0x3e407a839304490d4e50b8a35147a09cc2098a4100da06bc0d581cd070608a41a981c687070d4c22e437186f20dc21b3c34b06cd05de17e817701fd0d4e51a841907460d4a1bdc32b07ed0dde0c88114809b023c195804c84170db41e8833b04150dc619b83679cc20d9c08a435786ae06421b3c29d032106760ce8e5086a30ddc1bd43399bb60dc2005c00b06a10c36005830c866f3a4c19c41119d2604420c8ce930321085606b8214817b151405e42ff883628e20bec1e902f900de01b8a4685f32844523409b813628fa0d1c34f0855017e1ff8a3880b7017c02d415b8dae0bfa066c0e9019901060d1815a801b003402041bd837a2902074c19f075d0136026847a8183030407441b5847e0dba063c06d036a0be40634201946e17641dd40b7816e0baa0bec20102d9019e033817c818702ac0614125883201b4092416b815205aa189c809147e012c520422b84ae08aa085c10b147d0bfe3728366854f05ac51a41eb9b9e0a9c0f58dda853f373c123836c83d707ac17f419797e61b045f84089996a053c19b829f032e020c044415d888a0572030c0610495008e1ef802285df0e0c51f428f9ad20d8c14782fe8113107c044413d827a0c4a105c42d1d26082a05ec26d06ea100405e82ee83b321040ec4053946e313c1f6838a806f00dc029421587e6085204dc44115de026a1cbc9fb072d026e04d84388883026c238428782360a1c080442f866e0bfa14fca41066e053c14f842e887f0f9437481fe837b119c0de43e19ae60f82218c48b091e055a0fdc1fb02010b9622382e5020109ee23c82548133150413d40978132025c175442f83ee065a133c43b04cd0f861d9835a848b28dc36d8244830b27ac426811304ee0612108c04f04210c9e52082c908320c9a197c48d09220872170ca3903360cbc125424986aa0f8417041bd86d606f4124402d847200b41bf415f883e057a215c5510a820c8a20bc2ad1942061a108c0fd05be1fb41084405946a09cc22c43fd84da27841a0430f947a15e41fe412f946604bc307830e87ff14141f941418eee05043ba426384c628fc15a8a40860f07ac183438b871611da1adc24903d736046c4416d808203ca034ca3500d205b2012ca3f004a07ac07e429b8aee10d42654245946e26ec14d4129946a04a41ad40518bbe01420cfc19f048a319409343fd947a037c13981f0843b087451c40c3818602f41c4c101071211921f9ca3900da09cc01f427d88ee0cac0ef4167946a09f40b340d181a228fa15bc55b05920ada0b5c06d02d50df651d861513d609c21b3c9670e560df2165ca3f0bb6234c165408f811e0914632838a85c70ebc23c82e3189d0cf619e836682b3002c0e4830d055a0562026c34d009909266d2824885ff369417f43079b4a0c1a16dc45105b50ece2288d8e8343068416d4147828e32b20e4c147195d002e0a3800a819b03340e441df819a077a1d7c0cd1955067e22d819e80df116c037408f811e067a189c9bb075d0b9618980fc80e315e41fe405b80b601c20d4c1e9035104e609c8a3a84d70ffc51c41eb83d628fa0adc43d02b50106172804084b7096c51f411784d628ca03fc3f3022d01ee03d807e801f06ac00743af8db60e243ef89eb126d0d9e186836682b311f40ac436786ce05621a6c08f00dd0ab665a8283075d08061a68200842b021c07f41ff82a60f3c51c81f5152a08520a0ca3902821ba40ff402187660ab200ec021003905264f58148862328ec3098310880728cc2ed80ba85c70fac51c425984b2192c0f8404381e6010c17d422f91ba08ba140c8f90501012e17181b100950ffe036822284d7101413543fd882a037c1aa83d8856314b429282b0829728dc4d9814a843b08740ab43699b02290416d836908d6068200ec01d0576073a1fdc43f147d0bce52082c105e60b5a1b3c18708f905d651c819b02e9096e4d887d304b50c865088a4685db09b44f08320802f157c00b41d18a12002200bc34f014d004600b8011148e110c0e84117849e15b42768116811b0d3c079813f01190b6e1b38d811b19032e1ef80ca82df106405682c105d9049e22d816e824b049c0528124841b1f644b282da82f328f4670820d02f10fde636847a82ff11f40bf820d19bd052647e814887cb25645808956878328fc2ed8440823b291c2ad842f02390c4e3f387cf06250ebe6608cd68683291c2ad834f064500e6523834f00710c76243831c8287050c1a043a98712129a117c8c909310806160822e82eb05d4100807286bf0d7c51c429b853628da1d2c6e512ce23e44ac417b947201b451c817b06bf14140ab409f81fa009404f42ef8fb2040216dc93515c624c210ac3cf042907ae46c81ea857f183c01742bd93761b6c1ee42a38936291a025c4d509fe132a023c04b008e01ca133c2a504cd0a6e2ed82da84c3174421f41e38a8a0abc4b48480839f0d3c0f183ae835309fc07981cf05460a6a0bec1a905de0fea068c5d305790106068804104c101ce51c817d14e207f2038c07300e20ae4004420d844228ec64f83fc818b28dc36d89b301aa0534062415b844e083204fc2df02b5022e2ad834f057d021e045809f010d0d6e030810e86132bbc184409d813a100a1a4ce471281035636d89b301a90c76244815685d3188c10f889481970d54065405180a228fa167c5510951)))) (q (q (ReplayFast.packedGroup 6 0x104c51d841d01b6035c097826505da0c6c30782c7046a00bc234825f0fa624d2004c275001100fe07c8132803b28fc4d888d307f61f7c2e881848017002c51d8a33147e234c51b87a10bb604a4095400b8826002c00e854503ad007651c8a41001628f451f89b10602104c51a826f047a00ac5198a3b15ee234c10983ab02ea01b451981d70abe02b420c816704da007405182bf063500de4fd8a3f0fb2109c0f986e70421002e51c800b08260d3c151843d007e28d4008c0f71479002e51c83eb002202644fd8a3d028a28fc4d888f9060200dc6dd8a3b041a38dc6708d69196a2f1403782830016063c57b8a3311a637d45208e69082628d45ee8273047a09640158c9f025e03d40a383a5055a07dc0808c6508fa013409281a11952314411f8088813328e41a782471b9e28f40a28011060200dc6dd82531c8e38dc6708d69196a01bc51d82830016063c6fa8d81148239a4209818d146a09cc11e81d1049e327c0a382ad08fa0684231823f04160dac1a1834708420b3c04c4037947e26c45078a0d15ee28cc469841314760fec3ef83a70ba2061409e825902aa28d2008ca39082628f4008855b069e00dc07b8a3480f7210403d41459472051451d8a3d147e28cc08781b3061e28d20a2ca3d060228d41878a38827b23e4519861513d60f24219846f114e1132012ca33146e1e8451f85db11a604a430a8235004901860cd806081ef038413981e48183373c123814480f728fc46c89eb0fbe26c41d380f705e20302012ca3f146e01ec2ed89b5004904be51f812f146502266c08d69147e2f1451983c31ae60f846c480f9011204ce19d8dc3001e03ec216412f8bae0eac1cd8308825728fc51b85db0f42091412d814c825328cc305821882330d3c2ad8118824b28cc2ed87a1146a100c097841d0809046651c806d04e60b841944111878207da087c2bd146d03ee123834481f3091c1b740f7947e2364481890501fa118413040f59116220c24c4021885a0dbc0e18379004103a6723825307e902c651f88d310120b62029cc4f178a28cc02980b08187101c06140dd947e20244da82ca80632904018829301fd03460e080dc809715dc02540cf948e03241d1839904fe0c8a065c1a9019328d413980d702d5012e21a804a80d3036c03440c7828e0c32062c257012221d41bf40c387b60f6205ec0df049102de71e819d016e0cdc08a825306ad003e723800e816f0d4412940b183ee077a054c17104450186102827300c100360068a11148d023e139817a811b2844523407d86f6067a02cce69053900fe2a2843b048100560e28014807b0b541cf402788ee057c13e401582220dda007c28904a60dc2006c413142e28d41268a37002a003451e80c9147e232c4048273001e060401583d701de009c51f89b50db627ac47c83a706220e22007ca17146a0934520800d147a03241398a37002a28fc40488cb054e02a40dc8001147e27ac47c80d1074e11a409e400d946a290450b8a3d019209cc15380a9002a093451b803d0aee00fc0c0802b00fa285c51a824d148228f413980c9146e0a9c054800d007a15dc01f818108b203d407c81290352003c0e982ab00b101f636d89eb136623e418882170292031202cc545070d00fe0dc82c1028623e40b9403d942e28f4520800d146a032413982a7015200541268a37007e06a40b6800105821b6c4f589b311f2050c1ba825700fa05cc1968181023e00ac01e403f947a06ac11383d6807b28dc10b814d146e1b6c4f588f91366030a013c77f08d9008619b840f06cd00565088015142e28f451a80c904e607742bb83cd045206c40c08a4105aa28d403684ff04a215dc0d88273019211640e8841901ee031c06782650582132c0d1833500b204aa00fc0b1016d005650880150232290200aca17146a093451b80150db638dc6dd8bdd069a313c04781c9147a09cc064840b19c232d41568159050611f4520824702521164153801f146a285c51e80c904e60a9c054841900da23e41298ce117ba0d341268c4f011e0724156847d0506056465a8a3713661b6c71b8e69081606cc0d5817303720f3c1608d8106d2050c16b823f147e35a41ef802707ba104c6fa8bc701d2327c1e181df037a35cc0df836f06c60cec6e18345085a0d4419b811503220a7473082891c8e0d241fe8932803f060407a80f901f6327c5e38ca903be0f0c0df82db1aea08fc1d9835b06de286451e82730192060401580a9024a0d3c0368253049a28dc4d98e6907ae03bc11380cb1bea0cec00f8227048e36ec1e883451b9e370c1c98363056205f200fc42d06a20cdc08a8191053a39841448e470a0a00fc177831d04960d0410080bc8037007c16e40159422005408c8a40802b285c6708bdd069a28d41268c4f011e0724156847d0506056465a803d069e15140108a3d04e6032409482471b9e36ec00a8181193e32a41e182db047e2904036812508b20a9c07f839501ee03ec054800f055e0a9406781891ad2023417b83e11bea006a00ac34f147a28d413980c90a8a06ac0d7808d002a0a940e38239071e0a9c520403d94220d3c087401f878e0f2c528401b87a20ce421681c31cd2338451e801b003e00f402f813308ee286472381bf06f2053c19b8dc3022a375c0c8840f0515043e50b8a3d146a09cc064835303022904036810f054e) (q (ReplayFast.packedGroup 6 0x37d46708a3900de319403e81c9082e11f400581791ad235cc1d9830d031e06841838a9f196a005473483eb003a28f40048a11023900767238003147628446e78c9f050633845198615147e236400580ef1ad22f1412989eb06fa0e341d38c51045a049c23b81bf06c60a3c0f580211bae3714035808503ee05945ee4019800628f41908009001628e45198a3f11b21f7c1188267077e089c07183e9027d003e30a8a3f11b227ac1c683a703b100266708d6900de28e4632807d03920c340c7841708fa068451d8283196a005473483eb147a28cc0018615147e236400580ef1c6e27ac3ef89b1089e05e454f8d73193e0df41c683b3060e31440938477037e0d8c00c8df5001208c440481f3053e07ac00e834f067610b421983b901b20b343c080b90cb60c5c0b48a1111861b4c0078233034a156c1d64019946628ec0018a3f13621f7c30a88d9118222ec5078a0d027604f200aca3909fe28f40cd800b003208a411382d5002a28ec5198003147e23644f587df13620dd436980230f3a1e9c0f98113086628fc3ef89eb133e268c507842305a2042a011ca3f00061f7c51d89eb1466185446c800b01de022405f85d7016a0b9a00cca11148d005626b829a801328fc404804f00f5000e50b8003001628f454f8a11148d000e50b8a3b1466006400a8003147228f401e8a35005a28cc51f89b1147a002c01e8227045228d400c8a3b001223e401b80031422151451c80231012234c13980ef083a036c07083ab039a071c152811b005d00b6090824f147a00f451a8019142215140118a3904e60d3c22c82a707460e4c0598385005a015c04e82b2805f23e44fd80f5072202b41bf892112361152004c003142200e2001ca3907d6008c6fa8009147e28f4005803d101228cc46980191b7633846b48bc500de327c063818f147608840a382ad08fa068411f8c6500fa05e41f08d73050632d473480ef1c6e28445ee803f147a002c01e8221147628e451a819b147e202451988d300da09cc077805f00c2092c1048003147228d40368a3d04e6066c00c806100be141451d800b007a089c1108a3f1362008c4048a3311a603bc20e80e107560b0c01784190089000e001801913f5000e282806d147e0b2420c8459008a175c360809b0062000a01fc03f13f623e414a81bf08ee049c0c580a918a22fcc5f88197010601743728397020a056c50686c5078a279407880ed14a501162ad81cf015e02940a0847302ed00be442888d0931008e00c8a3b1466005400c8a3d007a0d5400580230a8a28e451a80df147609cc51981f9077e105403683d51422013c51f88d307260e8c06780b302060c641bf809f0462024436989270485008e51e8a39146a037c01e8121001628ec20a806d0032088407783d5015e008c4fd8123146628fc00489b1147a002c01e8221003228ec47c803717ba284471b8a3907d620244698dbb19c235a40378c9f018e063c0a382ad08fa068411f8c6500fa05e41f080f91ae60a0c65a8e69015211dc0df83631b8603ec0c9800f03ee2f7451c8dbb147635a451f8bc5048e039414c849300d6049462840239472066c1df806d04e602ec12580d1027d006651d8a3f1466234c0178a11001228fc51e800b007a28d451988d319c228ec110806f193e051c156847d1ad236ec51c8c6500fa05e41f080d3018e063c0d0823f01f235cc1418cb51cd20fac08c80191bea10b405881c3052a06fc23b812718a2008a017ca370bb61e84094812a804728cc51f8809085226d451d87a10bb639a400580ef0146003c3248e37005e249c02e4019947a28e40cd827303a21064036834f044e08a41df80df00e2030c13483e305fe01d42a08551076a039c00c82bb05820bf401181fd01fe011c02281ec8163034c07c8dbb1b8603040e18dcf1bae091c11b80b71c6e04741298e47004102a65e28a33024e062c0888c5080d735a41318194807b284452340098012285c51e4015947e234c027812a801303dc004800b044e08a451f89b1147628cc027810f013e2694049400981ee005401e8a37147e002c54f822704520b5421b81b7136a28ec51987a10bb610d41b982d30a8a0d3c46980ef147213fc004831300d602c414d80dd0782134c05480c5024a02d40fd4015947e28cc4698a3b002a28dc2ed87a1025204aa054ca3907620ed40ed80a8807b002c1148227153e10d401e8a38802b03dc5088a3f001628cc4698227045226c40878253002a046451a4015802a028c62840159476002c07b822100de327c0a382ad1472319403e817f1ad236ec50b817907c2034c71b82471b9e031c09881a1047e0db40c98e4706f235cc6708a9f09fe00241f581a7069e0a0c113822905aa32d40938477037e0d8c6e180c10512398400a80e91c7a08dc6fa8a3501be01c4139806d01860484134826b07c60bfc0e081a3089206b2051ca3b147e28cc2ed87a1014604a4212410f820608ac0f940f79422291a069cdcf048e0f4201fcdbb007d02ee28282c306b902b621f84a6814728fc4dd87d3051902661fc82588017002c5088a468017285c005402f81a600ba044c9b1133e0832017c0bb07560402005ca11005e28ec51f8a3300162694087402f805e002c21a8413054500be209800b147a069c51a823d005600bc1e68a38805f283c506899f134626445198a3f11a6) (ReplayFast.packedGroup 6 0x1e400083cf1382270c0a9800700060c9c51c4007874a265c02280ab0202183c0038a33123209c2003c007124e09c2003c6db13660f9449986e913ca07d402a873311ba0ba2000ca33000a013c0058a370812111c00782df084a01e447c830b0fda1e8450686db136628d451e8a3904e627ec14081731432283c0038a371466013c007842500021e845088a3d147209cc0468a4100da00f4218831d01c208ec08f822900120082003c3a512be115c4b0891f04be24643748a4100e60044080811b0086183c31187690212001c10f4011946e007c04b85d5052d002e0028a11146a002c00888f9147a28e413989fb10a2203c3f6830b123e04740564011801628e451e819b142223e451a808d000600441e78291148200d400b8a9f002a004c1ac801c802f28d4002808d1482000c51e8035147209cc0ff8a110942006a008ca1900210056139802e8023000c00582af000a284447c8a35147a28e4139808d1466013c4fd84a1023a290401a827f002207a40e680f3058a09743248a0d141e0014046800b146a000c51e803504fe28e403684e90a8a0abc0cd88f904e627ec51980ad08ae245c0f1825f0dd20cb40b08073043a02540f481cd01e606ec08b81830662048419280ea8023000c27481610082078c23f400b800a23e451a8a3d147209cc04689fb0006290401a800b00220004428880f0fda0c2c09f80ad1232247450c8a35000a02345208003147a00b451c8035033628441398a330942026411e8a0d045e00ac00a801b03fd005647c8a35147a28e41398005011a002c4fd80ad12c625840cd8a3308ae283c374825f14a60f4c039828504121da418a4011943228d4002808d1482000c51e8a39006a284413984a10022006c0ff4011946a00140468a3d147209cc2508e371482002c7238003005a37d403682b519c201bc63280390392327c0c3847d067a066c1f58a1104a628cc02789fb05062bdc6c0836900220534628812704f60fc42338a0d141e005c00a8077020e09740f4816313f61294373808d000628cc20c80f5092a125c44981ef04260cfc24f877d021900565198253000a284471b800314820ad40468a3d146a00b46fa800b1c8e3604670806f18ca00e40e48c9f030e11f419e8369050628e41f5804f15ee00440a68c51024e09ec1f88467002e283c50680fd093a025447c8a3301ea005408b401d879e000c0a182c105760854079401b8006050c16083a1027e03cc01d823a802f233c4698dbb1ad60dac1f7803e802b097c25340119c8e37d4670806f18ca00e40e4818708fa001450888f904a60a0c519809309060cb4140849d1ad626bc5078c5108c6049c13d83f107de10bc01f8dbb0c2a233c42080f5045e1134253400b947201b40018a3d006a066c03f8273073a0a8401e801500be0094197835f0496004407081cd010e03fc2428203040e15cc00d400585f223e40028a3d148228e40648ce105060fc45ee8a35193e2f146328039147210641a78a33077a007465a8bf317e2065c1b0840d02de04b400b86bb0372058c02683f2800b28440378c9f028e000c51e8a35148200b46fa82b5069e28cc0118bdd048e373c1418ce104a60df451c8c651b7609cc0648039067a061c23e82db041e002c08e8e47005e36040de80d3085a070c1bc8031008e064401b834b081e375c22f800508e9002e1238dcf004628cc1be8dbb19c201bc64f814718ca00e419e818708fa0b6c1078a391422000c51e8a35148200b46fa8e370676009a002c1bf000a32d42af800b038d00be08e834f000613a401a81c704fe06a44fe804102c200ba013c0031b020c9c0de8e47004d00166328bc5189e049c0028a388047008c5088a46804728d41418ce1147a290401183f1193e28dc20c834f178a31440cf8bdd019a0ef41b08cb504de157c0ba80a6804728d40018a3d146e290401a8a11069e008c274811d147209cc06480cb04fe071c020816111f227f4017c6e903c602b44ae81630285008e6708bc500de31440cf81c9193e0cf40c3847d05b6000c51e8a35148200b46fa82b5142228dc5ee82471b9e0a0c5198e3711f2360401184671c8e00bc19d8049085a034c1b5842f1b7611d41f789eb037e35ac4d8820d07ce07dc0cc404d879e0ea2013c0d30099008e2ad8a4100fe0d3c1ce80270045013621680499c6e094c1a88289006200dc0c8804794320452022c6db029500fe22f804501f600fa021c7a10db6010a022c247036900fe19d8379007d010e06a8286807f00c42168115051200dc0c8403d947206ac047403980de01f451c40379cc20162018ce69066d00be251836c804f15cc0134009801228ea016c5790179007600e8c6503160b8c51c825506560332013c27900b500960308a388047290401a82a101160adc19484190592104407983b707620ed40ae81cb01fe086c031804901020bd409a82b8804309dc51b86db14661e8407089b3000628e4139850503720bec0f0815700a21ba417581e70e6e1cbc17240158542005200dc2a90035003e51b87a1001d00760268a388033036c03340159472066c04780e10085003e38383648007000c52040098c1e04da002c053000a009a001c0090006009451d4009942e0022005c069146900260048a3d0016088419040099466002c0778a3b000628fc404800f147a0c8451f80191012))) (q (ReplayFast.packedGroup 3 0x4e4114822703aa001c1a7800f04da0194179813f07020c0c18280330051003e47c8a3b0db628cc3d0800f00010016003800b14761b6c51987a1000228e450b8a3d036215dc51a8273000a0f3406d826505da09c43078a41136623e4007c00f01420044135400f91f228ec36d8a3304e20354499860f0665001e0008a39142e28f42bb8003146a001c0a88a408017000c51b8a390002285c51e8a350aee001c0a88a40800f00042258449147a15dc0018019063d000651d8a170001001651e822901ae07c2000ca35147a28e413980051466013c4fd88f9001628dc00787a1081226cc36d8425141a111c16f87ed0616) (q (ReplayFast.packedGroup 1 0x284452340018002000c51c8a17147a00140258a40800b000451d8a39142e28f400581b1148226cc51a841900da13fc001827314661e8400280ef0012) (ReplayFast.packedGroup 0 0xa3b0002003451c40018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80008a00800400000804000400000000000000000a000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80008a00800400000804000400000000000000000a000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80008a00800400000804000400000000000000000a000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 85, 87, 158, 174, 183, 206, 219, 229, 231, 235, 251] 0x80008a00800400000804000400000000000000000a000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
