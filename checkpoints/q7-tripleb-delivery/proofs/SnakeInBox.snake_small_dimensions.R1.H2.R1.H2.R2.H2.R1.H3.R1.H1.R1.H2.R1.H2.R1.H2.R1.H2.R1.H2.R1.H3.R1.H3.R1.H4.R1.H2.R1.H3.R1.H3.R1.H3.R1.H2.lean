import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61cc29833) (leaf 0x144858))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdfdb824c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2bc4f88f)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11161b268)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5702e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xfadee25c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xc357f2fc)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13d84a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeadce252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11ee36270)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1422741081d)) (.fork (leaf 0x13a2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x105e04262)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd259d338)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d4d8)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63cc71873)) (.fork (leaf 0x108175) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x128820)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11762726c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15222414809)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xffdf83ee)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcad8e240)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x110a1f)) (.fork (leaf 0x20220430841) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf25dd256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbbd702de)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x126645274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xde19c27847)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10c611266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd9dac248)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14167b284)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe2dbe24e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c5d89b)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11462126a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12f82e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xc758723e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x132e5e27c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f43685d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x108153) (leaf 0x10960b414)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd5da4346)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1418d2)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x148860))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11ae2e26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xea1541a815)) (.fork (leaf 0x1a224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x102dfe3fa)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xced96242)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e6827e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023c470881)) (.fork (leaf 0x15224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xbfd782ee)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12a64d276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd219c32863)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdcdb224a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1438d6)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe0dba24c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f897)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11f80e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13065927a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xecdd2254)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1398c2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x107607262)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b66f4dc)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c668cb)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc214427849) (leaf 0x101dfc260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x121892)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x136e6627e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf45e1258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbdd742e6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128649276)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c2884f)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10d613424)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xdbdb024a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe3dc024e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1622bc568ab)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11562326a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14620c11803)) (.fork (leaf 0x15e27c4888f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfedf63ea)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x120810)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x133e604be)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf05d9256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb8d6a236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x124e42274)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x20230440841)) (.fork (leaf 0x13e2644b893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10a60d418)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xd7da8248)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13e675282)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e43b839) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1298a2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xe619431823) (leaf 0x138840)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4207c0e81b)) (.fork (leaf 0x12e25449883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x103e003fe)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140850)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf8dea25a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11e80c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e440879)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x110619268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12689c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x145e84286)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4748d1)) (.fork (leaf 0xf21d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe05b924c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c5788f)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c268)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x6d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc4581300)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12f65727a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14a864))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12a824)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11fe38270)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x106605262)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x123816)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e4da)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe5dc4250)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da394668c5)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x117e2826c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x130830)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xcbd9031e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x107169) (leaf 0x13f8ce)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12c8a8)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbcd722e2)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b846)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xda1ac2684b)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12589a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x141e7c284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63dc798d3)) (.fork (leaf 0xfa1d42a835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x10815d) (leaf 0x114e2226a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44680d) (leaf 0x151872))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfe5f525e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13365f4bc)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12b826)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb7d68236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13a844)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x109e0c416)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x124818)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe7dc838e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc6d8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11be3026e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1035ff3fc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x122814)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13866927e)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x20238460881)) (.fork (leaf 0x15226444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde1ac33863)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdd5b324a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x145683286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d432835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12781e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c4e89b)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2026a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc658523e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13165b27a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xeddd4254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa25449815) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x108e0a264)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be704de)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c678cb)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1025fd3f8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xcdd94242)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13766727e)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023f478881)) (.fork (leaf 0x18628c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf55e3258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11d88a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12964b276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xee1cc2b853)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10de14426)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdc5b124a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x142e7e284)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14685c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe45c124e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc5a8b3)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13683c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xff5f73ec)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc9d8c240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1346614c0)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043c861) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf15db256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xb9d6c236)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x125643484)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xea1942a845)) (.fork (leaf 0x16e27c4c897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10ae0e41a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd8daa248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13f677282)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x1498e2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe9dcc252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb1d5c2b6)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1318b2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd1d9c244)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x139e6c280)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12e82c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc4087f)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110e1a268)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xdf5b724c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x146685286)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdfdb836e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c4f88f)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x6704e)) (.fork (leaf 0x15a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xfb5ef25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc3d802fe)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13d8ca)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca15426845) (leaf 0xeb5cf252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11f637270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x105e04406)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd2d9e33a)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e280)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1288a0)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba354668c5)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1005f93f0)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcb58f240)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13f84e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12c828)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xbc5712e0)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xee19c2b847)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10ce12266)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12581a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14167b4f4)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63dc798e3)) (.fork (leaf 0xfa1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe2dbe37a)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da394568a5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x114621440)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2744680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12f8ae)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc758730c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13365f27c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11b806)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x109e0c264)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xd65a5348)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13d673282)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee19c2b837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe7dc8250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11b62f26e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1035ff260)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xcf597242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c460881)) (.fork (leaf 0x19224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf75e725a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc05792f0)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xda1ac32863)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x134838)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xdcdb2362)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x144e82286)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe0dba372)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee35c5b897)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11f88e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x102a03) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xed5d3254)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12163b272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1328b4)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13be70280)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1025fd260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcd593242)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x136e664ca)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023fc60881)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf4de2258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x11d80a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128e4a276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb215c2a853)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10de14266)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdbdb035e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x14267d4f8)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14d693524))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe3dc037e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x115623444)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xff5f725e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x120890)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2022043e841) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf0dda256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb956b236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x125643274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xda19426845)) (.fork (leaf 0x16e2644b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd85a9248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13ee76282)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x149862))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe95cb252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb155b2b4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x131832)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd159b244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1408d0)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10114b) (leaf 0xf95eb25a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f44087d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xdedb624c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x145e84506)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xea1cc32855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3545a895)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x111e1c436)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x72064)) (.fork (leaf 0x19a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc4d82302)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x102145) (leaf 0x12a8a4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x139842)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15a29416825)) (.fork (leaf 0x16a2744a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106e06262)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x123896)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b66f280)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe65c5250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c678c7)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4780f) (leaf 0x153876))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1308b0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x121812)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13666527e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc78881)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf3de0258)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbd5732e4)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b8c6)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde1ac2784b)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdb5af24a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1942a835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe35bf37c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2dc578a7)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114e22442)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12620c09803)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfedf625e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc8589310)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x133e6027c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021fc3b83f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12b8a6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13a8c4)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f195) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10a60d264)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x124898)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13de744e6)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 40 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x129822)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11c63126e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xee15c1b817)) (.fork (leaf 0x340580a012223846010) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x103e00260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x122894)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1386694d0)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf85e925a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc157b2f4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c440871)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdd5b3364)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x145683504)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d4798b3)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe25bd24e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4f89b)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x113e2043e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc6d8623e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13e84c)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021f43a86d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee5d5254)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12263d272)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x101153) (leaf 0x10960b264)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd5da4246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x141852)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13a2540e815)) (.fork (leaf 0x16224446889) (leaf 0x154878))) (.fork (.fork (leaf 0xc214427811) (leaf 0x102dfe260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xce595242)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1376674cc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e478881)) (.fork (leaf 0x13224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf5de4258)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xbf57723a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129e4c276)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10e615266)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xdc5b1360)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x108a0f) (leaf 0x142e7e4fa)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 4 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x102175) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c1380)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3cc5b8b3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x116e2626c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xffdf825e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xca58d240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x2022043c841) (leaf 0x14c868))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf1ddc256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba56d236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x125e44274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x133836)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd95ab248)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x142854)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea5cd252)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb255d2b8)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x185703604))) (.fork (.fork (leaf 0x107151) (leaf 0x105603262)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd1d9c336)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13a66d280)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5602c)) (.fork (leaf 0x15626c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12e8ac)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc357f23c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12de54278)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3345688d)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110e1a432)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x146685508)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29b274ece5714d53a6e72b8a689d33395c5334e3f9c7e298274bce3f14bd3a5671f8a5c9d2738fc52d4e919c7e2962721ce4314853a3e7218a409d1b390c51f4e8b9c8628f2744ce4314753a1e72c8a329d0b39144ef4e839c8a2772740ce4513b539fe72289d89cfb39444de4e4b9c9626b273dce4b13553936726899e9c8339344ce4d9d931e367472089809cf336744be4e7790f2135273ac87b025d39ce43d80909ce321ec0294e6f90ee00ea736c799110939ae4428783125a1e1a734c84309a61852733c26b076d399644085cd120a172a731c88307b609541484e618b9e15dc2dc4e5f8ab615744494e5d809a012402585410cde220271ecb471c422d2271bc6330c6a18dc31c8e191c731c6438e88929c8f05cc4404e43946e387c51c4e3f94aa295c71dc585025a2202724ca45118e291a72bca631c4e299272dca23144223044fc4e4f819a283272cce59143a28347278e591ca6391450e8e5b139e277c4f88e591c8a394450e8e5b143e281450389f913da277472b89cc9c9f278c45f89e49cb728344e288b5138d396672c8e5b1c8a278472989d31c9e270c72589b31c9238ec71f8e431c8e38e471b8cdf19ba250a71bce3712a138e671c895e9c8f391c4b44e439c8625da71fce3f130d38ee71d89969c9339244d24e5b9c8a394c7288e4b1c9a27d44fb89e513be273c4e889c7137e26b44cf8e5b1c8238f44bf898112f625bc6cf896c9cb7263c29d898a9cb339147298e511412282c4fc8e5513e2277c4e88e57937a26d445789b69cab27e44f188bb13c936766ce896b1c3625b26cece3d12dd39164ea8e2513ad394e7288e4f138139467288e531c8a390471e89911326262c4bf898112f625bc6ce896c9ca739344d04e519c9626ba727ce4f1c9a39244d14e4f9c9626c2726c9991c46266a725c9a71c3a26a2724ce3b1c8a265271dce3f1c76261271fce431c7e25d2721ce471c86259a723ce471c92337466d89409c9338dc4a74e479c722572722ce3b1c82260a71dce3f1c7625ca71fce431c7e2592721ce431c8a336c66c893e9c8b38dc4a64e439c72256a720ce3b1c7a25c271dce3f1c76258a71fce3f1c82336466b893c9c8338dc4a54e3f9c72256271ece3b12c238f471f8cd519a624e271fce37128d38f671c89549c7738ec71e8cd719aa24ea71ece37129138ee4ab8e3990f6254a71bc877128938d600488fd001538ce00488fb001538c600488f9001538be00488f7001538b600488ef001538ae00488d9001538a600288a3000d389e00288a1000d3896002889f000d388e002889d000d3886000889b0005387e00088990005387600088970005386e00088950005386643e8879111d385e43d88771119385643c887d1115384e43b887b1111384600588750011383e00588730011383600588710011382e005886f00113826005886d0011381e005886b0011381600588690011380e00588670011380642a800a9bff214c0054dfd900a002a6fdc7c1001537e63df800a9bef1abc0034df58d5a001a6f9c6ab000d37c635480069bdf1a9c0034ded8d4a001a6f5c6a3000d37a635080069bcf1a7c0034de58d02000a6f1c67f0005378633e80029bbf19ec0014ddd8cf2000a6edc593000d37662c880069baf163c0034dd58b1a001a6e9c58b000d37462c480069b9f161c0034dcd8ada000a6e5c56b000537262b480029b8f159c0014dc589f2001a6e1c4f7000d370627a80069b7f13cc0034dbd89e2001a6ddc4ef000d36e627680069b6f13ac0034db5897a000a6d9c4bb000536c625c80029b5f12d40034dad8966001a6d5c4b1000d36a625780069b4f12b40034da58956001a6d1c4a9000d368623f80029b3f11f40014d9d88f6000a6cdc00708f200126ccc00708ee00126cbc00708ea00126cac00708e600126c9c00708e200126c8c00708de00126c7c00308da00026c6c00308d600026c5c00308d200026c4c00308ce00026c3c00308ca00026c2c00308c600026c1c00908c2002a6c0c00908be002a6bfc00908ba002a6bec00908b6002a6bdc457001135e622a80089aef11440044d75889e00226b9c44d001135c621e80089adf10ec0044d6d887200226b5c3f5001135a61f980089acf0fc40044d65864e00226b1c3250011358619180089abf09940024d5d84c600126adc2610009356612f80049aaf09740024d5584b600126a9c2330001354611880009a9f08bc0004d4d845a00026a5c2290011352611380089a8f05140024d45828600126a1c1410009350609f80049a7f04f40024d3d8276001269dc139000934e609b80049a6f04d40024d3582660012699c105000134c608180009a5f04040004d2d814e0012695c0a5000934a605180049a4f02840024d25813e0012691c09d0009348604d80049a3f02640024d1d812e001268dc0950009346603780009a2f01b40004d1580d60002689c0690001344603380049a1f01940024d0d80c60012685c0610009342602f80049a0f01740024d0580b60012681c0590009340602b800499ff00a40004cfd804e000267dc025000133e60028023000d33de0028021000d33d6002801f000d33ce002801d000d33c6002801b000d33be0028019000d33b60008017000533ae0008015000533a600080130005339e000801100053396000800f0005338e000800d0005) (ReplayFast.packedGroup 6 0x1c145dd50218ed2224a80fc0c31172030280ec25506f9406e19f83dd20293f8675f8fe11c3140660bb8880a02f3c644498837105540561da88e50759404e4428eb91f3940464438243082e0d926cec75f0eb6224a743c0c9114a031a727c4e71db539561f183b89c8b122436e4e53835e06b47094e5189ce15026d3cda71b5a1b6a72cc4a3094a3a0e14b88829f9b0f9c7e64e859c361202774c11d1dd221fa721c72d0e52385271fc2f905ea224272bcbb9056e2eea724c8850f0a24bc3c0500da01a392472b8e3f1d1e294c7218e851d0639647288e531c8a28cc5108a3513c6395472789e3144202ec4da4e4f937a274472789e5144614d44e34e4f93be27344ee89f3140a393c50c4e839d0627b47438e5b14013a167438e5b1d0a281450d8e59146939265388a7aa01b2a3c546900d14fa392453f500d9d1e293c74b8e9f1c9b29c453c4e8f9d1e39347258a1b201a3a145034e4d9462392c50a8a0d145e288c4618a209c9740345018a011caa403e74089e8a01b3a0474189ee9d033a04806900f1c9639348058d9ca01f3ff44dd500d9fe6272a805d00b1312129c4c5500b9106402c4c584a51311402e440898b00a22622804cb391c562cea803cb731c522dd2802c88517023e945c15003984e3cec6145001a002221c63c87f918ed400663b83c718f139f66608e3319853ffe6648e3519953a1674189f31d0a3fcc72989ce9d073a0c7ff8ffd1cf93ffe7f989cc9ffb26d404189b69ff72d9c12c8b649ff322147788e150d761e027fbc88706523b827facaf303fa2bd27f9c9c509d2271a7f8cbb3178e2f245dc8bbb175a23a45d14fef80f201c27f6c885104a1e0c35c8f169fd720b441787391e2d3fa63ce8f1e9fcf38647128e169fcb1e7424886b70db93f8e127827304693f8634686e49fbf1e8c3d088929fbb18dc31a8ebe9fb71c1c3868e189fb313742a18dc30c5936be62f838f18c1373e44085c91b9e36bc70c4fd79b7637142a14dcf91023e4c6e785c89fab220433785831f253f4e600876f18053f4641289311059399e1ed8e669f9f21044434fcd84aa0dca7e5c87f079a05427e4c5b510fd3f1e441831d1f8b01241484fc38e5e22127e0c5451b723efe2a88e189f7b0ef41e488909f7722c40e64fb983ca04540e74fb79d66385c01a80ca9f6b221c1e2833306c93ece1c283871c2d3ec605880b31c253ebe1a483471c253eb61df83cb11213eae4418f3b05353ea638b87211c313e9e34987930e5620f43a44fa58d7e09dc4414db98a8a36e42a04fa39a72351c1bc4fa1880e0cc42014f9f8fae221a7cec78711093e6e0f38e169f3302040614f978ed61dc470c4f95910a1e24488878a9e0b045c7824f938b8a22027c8c887070e045c1b44f8f876a239c1d74f8d84423b3a7c5c24d070a3e261be88cb06ed3e1e3d487b311253e16126830305d53e0e57981ed15e93e062f785eb11253dfe2f685f311253d0644088831e820f8c794829102e635547becd371c2d3bc639d8ef09ef71adc70a4f79910a1ce435b87829eef2214281873b0f053dd664f884519413dce321863d11253d9e1ed8f669ee30f6c1d94f6f8c8e224a7b6c29511053dae5558ac09ed32bcc0f48af49ecf095414e4f6589ba18b27b1c33b1ec30f6c1d64f5f87ba0eb27aec5830c4d3c664258f189eb7130477c4f598ae615ba7abc3ad11e60ec2799c3db1e653d566458e2f19193d16442879d1e893d4e46982089ea31acc3c44f4f98020bf46014f4d9096213c7854f4b97ba2fb27a4cc311c5a30ca79fccab1e7d3d1e34988869e8b221428086b30f123d0e49a8f109e83220c1f182949c6338c465a4f3f9c6232ca79ec6b311053cee3de831f11053ce642c88649e6b3cd42a34f379be237d436d4f3592021522799c32907593cc644183db052d3cbe27e84be9e5b220c1f182969e570fbc0984f2991020f8c7644f278ba217544494f2598be0e246304f2390060eb2790c6fb120a1be278fc6dd12521b6a718ccaf1c6232c278ec449110a1e743598f109e37183c3068e149c033c4c3138e011e33213c4494f178c16182470a4f15910a1acc77a4f138c62247c3144f11910a1404787c7b50f093c362e289190b8d3c2e37f870111253c2643f85b3123216c2783c69b0de53c161b488dd06d53c0e6fb8e189e032bcc0f58af49dff1fdc3fe8ee5110d3bf6349883d0fad3bee34486dc9df31cec3058503097d3bde1bc88e306f53bd644287350f5e1e2a779c7f7110d3bc639c8e149ddf220c77688e105293bb614c88829dd738c421f4ee9823e15fc4434ee784420842772c32907653b8e13682691c253b86443836506da35041c28e169dbf220409583dd1c8d3ad61388eb49dbb21fc24785d30b753b6e42886269db3387c30085710add3b5e3008ed59086209a769c075018d3b460cb82109d9f084446a820a9d9b0bec17b8e169d970be421382ec9d9305d44404ec790ae20ec3fd88629d8b197433088929d8720b449a88289d8302040634ebf8e061bf470c4ebd891e1c0c3704ebb8656100a75bc75d1d6d3ae63ca878f11253ade3b08e189d6b09bc7094eb381ce03a470b4eb185960b247094eaf8dee220a756c30d00ee030a755c29f054a385a754ccd119c138f671e8b529d4f38f45a84ea59c7a2d3a751ce3d16993a8671e8b4a9caf395c5374e9f9cae)) (q (ReplayFast.packedGroup 6 0x43b475190ef164543b687590ed161d43ae87490eb15f543a687290e915c9439687290e715a1439674490e515853a267488e8915593a468058e911531402e74c900b15093b8e6728ce31c360124771802aa26338740588077035201c27f3c2bb0e161c4415c8fe6a05317740c590289eb7387426d8f5aa25f21843ba512d87de0e9287bc3ef057d3dd61f780549cfb0fbc01e50018896107a740c44b048d3a3e7478e809fe73a3c5088ff3200228a274cce8f1d3239f45095003a0063dd27aacf5521ed44ae80190f6a2533174635512798b631aa892cc5d18d1448e62d8c68a243310c628511f9886313a88ecc191cf5446e5ff8c0ea2332ff4607511797fe303288acbfd1819444e5ee8beea2232ed45e5510f976e2f2a886cbb51799442e5db8bcca2133a2c5cf4e3d963238f2883cb1b1c7944165788b04a2072bbc582510195e22c1a87fcac915b540368068ab8a1fb403455b4e8194223a62747ce8f1d0227aa747c9e713fd3aa665c8ea89d1b32dc7544e97997232f274fccb7197943ee87d8aa09c9b43ec54f500da1f640345514e9b9d362a1a87dd0fb1c9a3a7c74b8e8d1d1e294287dce9b151543e674d8a889d5332ec7544e31995a38c27bacc9d1ee943de64d8f74a08f326482350f5992e411a7aacc751ea9400e6398f549cf331c473c4e4198de390273dcc251cf53ff66118ffc9e9330847a4900318553d267a48c34a1e72f4c878cbbd204f2e9c7fdd00517213a2e5b18e8a9d272d847494e9596be3a52803cb5b1d3940167509005200e2d647fd8b68a00f401c5bb5005a00a2e1271ecb291c793a9e5938ea69d4b2c94752500996423a8a750d0ef1d42402458f9027165d40268048b3ca1df2c2c876caf721d72b84874cacd21cf2afc872caa91d132a54748d00b15013a665138ff2a01740048058e991d2229245128e88a01729c45395001941e39f64f389fa9cff25ec73f4fff92f239fa754cea91ffe39f46634fff9ffe333a754cea9200239f466250019ffe33327aacf551912400463f4f559eaa324a73cce79190e400463e4e799eaa3242720ce41190a400463d4e419eaa323a73dce7b200630ba73dcf4918713ff67fe900318593ff67a48c369d173a2c7fe8ffb16e13ff68038b7e9d1740145c64e939d263a2c7fd8b6e9d17401c5be4e93a00a2e2a74ace951d263fec5b64e93a00e2dea74ad00517113a7674e8e951ff62daa74ad00716f13a768028b869c7b38f474e9027166d3a768048b449d4f3a9c74e902716693a768048b429d4b3a9474e902716653a768048b409d473a8c74e902716613a768048b3e9d373a6c74e8e8d149a3a5274dca7114ed3fce7f98e9b1d263a2c5254ff394e229d273fce7f1fe63ff473d8e411cf2402a871cc8107be320a870c7c70aea180484050df90be0ec2810cc0118063f4c81050dd9c3a131425f50db9c3a133425f50d9885640727f1ce211fc53ee670f832f0222041a7ddc1e5022a3eec7dc4f599c3e3d62782c887070e3c1286bce2104720cb411a50d59c5a1d9c3e14f379c3a01dc16280709e73387c09381069e5f38747974ef99c3a3be271ace351e713986730887ea0bb20fc3e288269be337c46fa905d1e6d434e2ee818b144628842ac80f52051434617788e305e13fbe05b8e1d01160b140ce8feea19f349c68d82ec9a57347469582eca19b0bcc45982eca19722143c1890f0f15432633a8e3510021eec4324f219e42220a863ce25015143162e48880a187173444050c19c5619da85fc5cb110142f62dd887ea17738843414e2f9c5e201a85cc7d9110d42de3798882a16b38cc22950b39c4a13ea73ace3b1ce939ce2748e72a163388411a50af9c4612da856ce2d0f8542ae37d8882a1531be444150a78dea220a852c78b1109428e3c18884a1430d94443509f9c3e041a84ece270b29426e70e8070a133386c01550978f12221284ace2904cd424e1b68886a1230d8c443508f86d2221a846c367110d422e1b58886a113389c0a3508782aa21fa842c15110fd420e0a9887ea103387c2b7507f9c5608aa83ec781110941ee1498882a0f31f6c44350778fba221a83ac5b710fd41ce2dc887ea0e316cc43f506f8fbe221a836c29b110541ae1488882a0d31f5444350679c3a12fa832ce3508b1418e1c583911121418631a8f12a0bb24ac370500f910e1fdc4208f9e9c9700e424a887e9d1b3a347258a2b145a288c5108e5b01de283450889fd201e41164f189e520bf145c4424e4b9c96283482f904520ba403c4ff89e71cfe3fcc7fe8e7b1c82402c73c8979114e25ea82fce4b141a41144fc89fd201e41764f180af13c9416e0a7887ea0b309cc13a8e12a0af10cc0958fcca0ab17c475b5053910a1e044958f9ca0a32a942eb8aa69dfb3bf4443504f91061ed435986f8a09b0cd4709504b9c6a111422c50498ece1db4449500ba0162632725ce4b14293dd67ba8ca4a08f3dd465150459c96285a7fecffd13713fce7f989c8a0871a4c3d38748a083171c440503f9106095c1f38faaa07b072c46481cea0771a4c3a8503997720a9c5dd503795e618ec57a5035878a0f7c19483b4a06730043b18c02a0632bcc3208af4a05f22143ce8f790f061ae470a502d8dca1b8c3fb803910fd40ae7d28782a05317940c98e191c52385a813cb2d0ce62caa812cb0115e6235c57a50239772) (ReplayFast.packedGroup 6 0x483620b920ca54b086c10852a3974a220c5e38bc9254340e45d68b8f172d4a7e552921f0bda21fa947ce3121ea3cfc947529d8c52246c313529b8cd6181472d52998d621ad470a4e5d9cba4262806c5170a02451a946cf3b0f6a41aa94bc887107a1a2c7cf50fda52243f494b8a91252a4a3480652979c9a403294ad21f14f94a4e61d834118794a465228ee9148d4a3e65f8ea8a51b3a6c87d528b8a1a138c8335289815a08841055287815a496a942c3db07714a0e288849f22fd4a06059802f018549fe8288a7ea4fb095493dc3db06e549e643f802f078a046c82d5277910216042ee90bea4eb0b5c16980c2a4e7010c0169098a4e31fbc3f68e18a4df0c241878890a4db1e7c865526b8a1a138c2a54f8d815a3e328bdd17b23e9433e8678d2b019149a627484e705d9499e79d87b105e5466e8cd8886a4cb288c0778a20a4c7012c3da8882a4c3221c34786e51bea41a26cfc6891f3d36ce6d98d9f1c29497e05a90a2a4bb14342888e14a4b7012492cc02f2131368e2a38da30a81495e4438e1922e21a3c6fa86e4a4ab214421a82f2a37313748dc4def9be637bc3a54fc19c32126c7e05253805a010484c52518dc61b94249924b20b5493e2718f2ea49b0884105524b8ff2492a784c87f0fee15f4784524b878e221a924c6df1bde1b72923c881009622041f3812b1c8d3c3678688809f033e0485752459f663bda84dc0852135490e2ab8555112547766de91dca4830f141d7523f884a3baa91ec37306f6093491dcd451c2d48e644085cf0b0239928f0cebf23c147365ec8beb17f2473291bc3c5110d477e8ef86e4a46b0f7c85351f18e0647c285ec2ad1c2d398643f85cf0aee398447f90bca4670eec44852318b9e3862917c5d1218936de70f8e14a41b02049064dbd9b7a36dc2a1522d954a060c553522b82460e1c77b522995e6191457a4ff3a0a22a4c8794f659d7e3f747b24e5b89c6189a747ce8f1cb63fca73fce4b0922030a7ffcfff1c9639fa913cb971759489655285e9154d39a62bb865f1cd1341e06380c31a56341c70b522398be1fbc6305221818e341c061521f954a05f4553521d98020c1c601521b8066463a90cc37711c20dea90bcc4918a9485603d81f12079484e55285e5154d48465658ad29baf22042c090bf1bae18c2907c8810b0218bc6eb90bea41b046c0e4520b8812100a904c2210415481690286309b87370c31f8f0b21aa224a903caf30c922bd27cbcc011f2e300a902cdbb1b6e1d32901c11b211537463168dd10c4d48063a88dc10e9147fe34390baa3fb0fac44051fb843208948e451f9834e06a470951f78432082a8fac19b033a384a8f9c883214e249c75751f1891e1ff48de51ef954a177455351ed98a63c948918c5718ca472a8f5cc1d0f4e307a8f4cb550d2a2d5a8e4c3832391479e34987e0a3cb21442738e4f1ba218b28e6d11b229e447460a911f1ffa47328eac63323a9478e34686e51be61d428f0ce191fc21a348efc8ff0dc547767eb874ca3b7288c51080f501f6385a8ecd0811c293ade70c8eb723af1a643ac51d58c72224a8e9cbf91811426e039909a9cdf302460a4e7d9cfa39ba8e8cd671121473e4418ebf1c321a648554da9a0e236a483951cda24631048e58c4b18ae31928e5d12b1cf238c487a8e9f1e7e3a328e4c3811121471e6d28dad0a85471631b8e18a387088c44851c18b2e166c70a51bf95a62b9a8dec6df12461b828ddc3dd075946e631b862ca36f13443a951b58f72139c2518540a367131c83351b19f3e375483751af8b0218d431751ad9bb6374c31751ab8d2636ae36e8dab0dc946a61e28f8e9cab0f1472a51a78d26211c3a451a589221fdc36e51a387c60eb2807c8870d2615f480751a18cb646527e7c41b1f9d45ce2689172a087211c8215183a306194a8cfce1523123a128cec62f0c5a160426e8ebea33715ec3f79068a33310ac21a8824a32f195c8cac5990ca5464e01980fb018946461ef83b0a31f21fc84288c5210d46361ef83db216d455675f864322a9462e07f80fd112146262d185a11c29461e34286972175461644087ff0baa43126e7d0b7214e37a46e751838b3e167470a51818b5216ac7cf517f89123a128bec32f065a384a8bdc02f1f3145e60879177824e427a854c12b0866415c85490a704b20fac1b951758996211c8b9c693229945c6443906f20ee1a3c2bd8e18a2df1a2485d5161a2c2101c415516d89b243728b5c34106520cec4439169907e209a826c333209942c611b90b0a2cf094c8585165847642c28b1c3450686384a8b0c8410832221a8afc87f22bb043c82d515b806242628acc50b20cd455e3e287c71c294556785863d1d7d454e3e291518d3642ea8a7cc0918163d3c5fa8bdf17c945363c98748a2970f0c1948e66a2930e0c212837c9d8f1e6c71986611d8d451e06488ad018945161e1826b0765450e219812906e5450607a807d018d43c68788bf6a27f2f845fb513d97c22fca89dcbbf17a944e68028ba8a26f2e4c5d4500797262eba804d009200d44d657c8b0ca2672be458950e7a1ca2b8a877cacf15c53a865678ae89d133a24560500ba0162a7274eca8315393a8e8058a96a1e72a0c54b50f1a1e243cc5f150f1a04e43c45eb50279ff6409c5e04ffba00a3fec5d55005a00a3a8c74e8ea116b940168028b949d47))) (q (q (ReplayFast.packedGroup 6 0x1cdc8a951598bfa132c8ac515b84e2456a8b2c32d04a645929e6cfcf083942c6137833d21614c9639c9324a6ab317c6308daf26a93f8e19982c104763f8a8bbc33f22ed4f2e1f08223209539de0418e76a7931a5443b8244a53f4a7c5534e9da1f23a7277cc4c909ca3be27cec8850f2e14047ce53c7889220aa9e2c84310554f0e19e833f1c254f062ff8826a77f462432953bd867e0d0419e83290676384c4438e1b107a3c5c41453bb891a1b8a9dcd1571051468628386690c0e46829dbc8851f4a1e4c84b53b5a12e3e5405a820aa7673ad41e183aea76330547fe53af809642629d6c3370672384a9d5c6930ea54ea605b80b91c254e9e34991a4a713447488f5391a7224e2444853a59d224bbc7b5921f152147368e684a51101346e68d8d1f03954e8e03d8e869e933014976d2ed18263d229d0c7e718c14e7e3c9902aa73b2a947bf8aa6a7372a940c28aa69a53349c69681ca9a47348c69481caa463174c9185399830241fa82acaa5154e489482a53978e861d147cf4dd99bb238629caccf719ea476a9c9cbf91cdf39bc7fe538997724e245dd539197762ee4158938fa046220a9c6cbb911d22eea9c5c2b1056a22429c4c705056a220a9c3c2e717e13dee35c8f7aa70b220c3da84a3214d4e0e3da8540a4cb18b448b862aa0bf417c28489e51d1e02b4506505f93f2417c4f29264a393472407980f91f654e0641088232195356e6ad8e16a6ff3ecc692c1c91a4a07329becadf206e2b9c57e507190fe1244838537b87ba0de447193489e3b411478e92a393f249927f8cff125453c067808884a643221428493209e034294486907c9f073e0c78088909f3707947cd5379815a3b029bbc40b0805355e1b98d5706f54dd644385791f3d4dce272860b1db54dc65798af52062192c449536f815a03648a3536d99c609c4018935a9fef221c20b82411fed4dae07580ed20c63aca9b4c8850a264d8a919c3c124654096581902515be2b9a9b3c88304d6398a9b2c8850f261cac9578f791c293e86161842f1f414d8e44287350f62414a9b0c8831d06237c7b6535f849e0b048b2535d81724262956c8850e564ab28b3c33d22cd4d6e7098fb121314d66250859b090a3a129abd229240e38629aac39511214c9e442932720f9342e6858d0f01814d4e0c6819111214d461858890a69f4bac6254f1b910a3de485186b91e354d360408fa6a28b0f8c8a2534b87ba0dca9a4c3dd06f54d1e28d85191c294d16040808322994d0e7749068a6830f6c8a2533f85de237c176533d8482385a99ad335110d3ca64418881008a0f8c7b68d111e514cee1e290a0a66321fc1e69330a67349c47118e16a66f3e747358faaa66b42e4489906ea667388c1818e16a66300dc82d532f824e0dca996c11303914cae345883d0ea14ca68a983db11054c9e35e8ff8a64b1f148b75323821e0722990c79d214545be35b916ea63f0acc448531d831a064471f531b8d3a0df298cc0351c2d367e4438e1522ae367a98bc6730c5d4c56075907ea627048484f53119106408c5e14df38dca36ac6f98e18a61f1e9c3d280c4a61b030c69180c4a45f2204333922ea6172a94553818b0326385a7dfc54f1f7d4c2682d8d3d21094c1e2a289090a914c160e48d3f03954c0e71d8376a603128c2a252ff81d603b444852fd82164bee090909ea1630b0412990b0a5f3357c70b51978cda465a8e6c051094e220a949c449088e209a744c88707864042932ce8f1d3249945064ea38f6a144c83e4fff8f3e3cec85251cb9c4e3862961c8830ffe1c048f950e3a1c6316489492c323954a469488a911ffe27e475188811ed649fc74451eba1c647ac9498bc917b62f0c8e64e9ba5222a4c440887f14fe487c74d8a9b155d47b687191eca5ef438c8e55003a1c6400a88ed1eb223939068718e409e9347ac7a450f9a52243e2804d1e92011401694891e91ffe40145d74e95a3d23a52875d2911ffe43ac5894e93a3d23a4a884d1e9221139369488e4ca5eb4a4474d500b9ffe4a4480550fba52243ea7fdd29123d23ffc7fd51399ffe4a448f49138a1cf4a447ff90e6a1d34a447ff90e8a04f3ffc94891e9204e2f52979cfff25223a8a876d2911ffe43b2978cfff252243ac58652efa5223ffc7444e91a5223ffc7484e99a5223ffc74c4e8fa5223ffc74750e5a5223ffc8728ae8a1ff43f487f50f1a52247a47ff90f0a257438c8954f55a1c63d5273cd0e31cf144869499120a23f4a4c88f4ffda3d63ff273dd1eb183639ea976d293187d4bae9498c40a5d304a484f52e7843a3b42972c8850a1a1cec83e52e3910e385c7d982412119342682d8d0921054b8670a92db0d0e1d2296fcf3b0f6a1ec4441825505d14b763a589230e994b6e39887331c293f9e5dc8fe717754b661f183aca5af00c406152d595e607ec57a52d38c0e214441251998c0e4662968ca230aa62882967cee90afa073a966c0f301e23ef2965c8810cda430a964d1571c2a1a2c3f052c788923e7294bd157252e3852962c21b041d4b0e6338c5318a941c632f9070a583317c9388c60a57f0874056820ca57b3ffc9488e911ed63a248288a92a5771e5c28290a2a5730f3495bc3af11ea0ec295ac79f212d4ace15082a311214ac604080830e914abe35c92ad8f26428a955c49709063a12954c3cd07654a9e01b830d1f31) (ReplayFast.packedGroup 6 0x4012875d045294a43aa889cfc322253d2e7e18f4aa01741148055139a08a529489c50e7a08a529487350e9a08a529487452f3a08a4bca876d045294a43b2978d045294a4bc2977d045294a4bba748d0451d213a3e8228e8e9ed752947b550e5a94a411487250ffa94a43fa87ed4a521fa2b2456e50f19f8652948228b1d21e138c6a558e309e7f52ac79f54df9f862f62a6ed4a5158d536ea528ac4a9b33f0c5ed51a78f4a469a813c03f2131471631a91c4a3a3046c20490a0a11f423c8e890a11ade423a7fdd4a51f8641147fd913b295a409a947d4ab1eaa4a3aa59cf6915bd533ea1f8e2524e152de442885d296e533c10385152965535e57f8acb21dd535629786dca9a350fc1ba54278866509aa67d4cf110a1caca6854d38aea4f92a68c88511061ed428a9052a99f217444254cd894636e46e754cb83e62242a64d0591e65531e2188f8aa26744cc75254c58f6a3e52a61c8850d663a8a9e0c83f2781530679d87b105d552fe1e8905aa883044ca2054bd84a60bb2980c7b5260152ee6af8d471c2d419618d9064a973138ca4e54b7867e0cf47d854b59a8a350484354b3910a4ab47d28f60a9631a4ca4254af8e564f12a56cba3271a2e92a55cca7086a32a2a54caed2049529e0fd81f71c2d529655d81a11579528e1e683aea943424c464908e9a1b343470b549fa69e315aa4ec6bb0d7a3852a4dceb90ea152663cb8752a92f44dca4ad135201144c604682c52261524e10491a9066a3ec29acc5050d7a4d62a48d04d075d523e17888b705e552365118a210ac61584449548ba4960ec2951c6b31f4a468c44152d1a08a4b44951543795aa2b9ca1b5489a7ae2ec2901c887078a480a74cc44729054b469688e98a90f0cc422391a8a90b1e4c3a852838d724a0aa41c3cd076152064418249063641b2a3fd16304aa4cbaa3ecee902363e7aa3dc19f041151e643f802f20b5472e181876b239551de72580370dc551d60749458a67b4cf47668e171f664252a39c08f281151c67528afd162151be8578e18a8db10041fd8208a8d70b04709540985d223ac1755463a8c62092753c0c501921e7c9584ea5963a3a9271ecb1d220a2bb471e8b0122122c548888ea71e964f5c88a8bb127122f1c8918bdb28124bda804cb1d201151a658e8ea6a20f2c748835467963a38f27fdcb1d1ff544e658e9138a04f2c748135091910e105c08d909111e24282a32c2551e41518e48e882ea8c314043ce878ca397472c70b523587b648d2a2fc25521b234ec1b9545d91061ed46e7545b833e4fa2a2cc033228d43862c190e09ab73cec9338d211ab54da69b48884a8af0ca4a2ac3c507654d2e71d858326962202690c2f31a420ba2a29c49110fd3d1644287b51e895146421872710513fc65d98ff09dab1cac76a544f823647d403c81c8a89b21fc01b905aa89713fc32c8652a89340cc5f852119602409481b9210a62f082c7a99316a88f48747cb8e231f655116303885b109e20aaa21cebf1fc2123c8de4dc19b821d0439f8df2a883105c0e4543f872e0e6470b543d8f3e1cac851520f879a0eba6ebcdd71216483aa1dcaa50be22a9aa1ccbb90e222eeaa1bcf6915f941ce6228c489bb3492c1e19068a6730e6499c4da99b52376483951b58cde46d27cac8850f261acc7ca50bd97722eec72b90bca17f430c85f91cd07be41aaa1ac88524ba385435c9096a84b22143c99424a86738a470c519790ba17fc8cb5339872e4ce2a18cd23274550be7ba8092a85b49ec1ed942b9a760df2a14ce3b24f550666c38d8b0b2e15cc2c194189e5b220c7558f2ca84f04ac9a5536990ba4da2a12c8850f5e3d42741c88320da22a474154238c02180c70a542197723ea45dd541f8aee18d42e7909ca83b220c1f3804f20d543ee07393a2a6a30c449a85121a24243eca0d8a9aa1f743ec559541b954a2a9c54988d115213f0e5e88fc3179d50668ab91d8a82f15642af8e18a82b1c141568882a827066419f92e8a823392c843540f8f261b9283bc6730cd6082a85cc8872172249483b540d8a16143c70a50c79a4634a468d90c6a8173f341f3825511e20dd29d6ce53275a427aa04cbe918ca2fe462b8c0927624d3aa03ca7f1d3a21fc5578ab1243e2a448794f539ea6082aa02d1f50411500e3438e4321755006339821b0c594ffe27f8652a7fb4bb49fdcc05180e40cc5f8913ca7f33ec410453f790fe173c2bc9072a7eb02040e453f38e5622129f8c1cd1162073a880c72b22014fbe03f8e16a7db2bcc0fb8af4a7d7105485a53e9841222f410753e7910e440641e93dca20b44148808af315ea2bac46b8adea7cb221c41f8f9ea7c70b1c82953e18f261cac3c653df833e084a9eec827123e20ba9edc44910ba0822745c1131e713a5650690451d1d4bae5dc871f1775370e3238dc2a23b44749754e7b9cf64baa88fce7b223d3a967528e949c9b39345595121a1f62ad2975d2eb224147a69758c4c9d273a4c8f48e8b17414f667498b9ca7af3a4c5cd4ffd982e3ff29eacf970bc6177c81051fd87d2220c40191fca653377499452c9907a4b227a0cf291e814dfe1a7835326fd3c6e4908f1aa7a747d4106535fa0b2384c826935ea52f4a5c44353d18bfe4172989c10926253a8e7518884a507166c941525b8156496a9e7c80306520eda957d2af11094aee95d8884a2a7)) (q (ReplayFast.packedGroup 6 0x3afc8e7849d23e556c643f86c728fa4cc28ecd18923b1549e1ed88830d66111c3c995270f6a3e52ad7d24b079a0f148378f9f1baa37caad6ce2b1125457643f8eb505064572ad5cfa90db53a4e5d2888317323a4c5d68b8f2072551aa93d47b1d1b145c74654fb8a0253ea746c7b5212d3a7e74f8e8ca97352e49c1502594fe4bd48908acb15ae2b4c57690252aae4f5c5d890fd220a44248888f4b10fe47ac7e18bad243a3f045cb930b2a4d56a62648748ab4f160470c55a59446505c51055a38bb2176c44955a19d1e43caacfcbb12a9f2f1ca6e5527a51e3dacacb5561aac2549c57e8f6b1c52553aaaccbb1178e536488a9558ab3b288c8c58a20a89717d4a255559975a5374aa38bf92ab1566e89f93fc9abf357c12482eaa087032406291470106410aaccc519268e4624870559795962b4c7509560ab2b2fec6045113954a063c5534e93a00e551ca6f9023174a44da978cacb21d25254a5992f0a90b1e4ca4289070e9d532e5798af51fea532a755ceab1ddd40a68148aa4a653317c99c8c60a8df1264862547f99d23394a3f53ad99da33a49d64dfb8eca37e43b38dfb28dd513e6758ce3289d500e35b8d8f280537866f08737265150666c7860928313a2e197819b1d154db66738ce526d9441e8838e92a8cf519c7495109a20e442274bd467221138c67188e969d3f38c474f54d9a9b2444aac9d4d917d55376a6c8be89c9b3934a6e5121a2425372a34cb1728d1536e55894daa17f399485f4d5b8f62356a8a8c72522a13d1e1e6924b078a3d1c78f51978a26465aac8c34108920ed27fbccf719e63fdaac7cfa504f1552639695489c7b131c71e5073a0e62212a83c0ab2a0d4df68e6867301a61512989c33f262545961609164a97734b4a5d5437a86e4df2804c075039155b65118a212ada476a978d2f12011544ea898c5eab1b17d432952dd95fa44ca737cbfb1cdd3a9677481c8a1d743ac7524dbf9b7e4b72ac5c4df216556267b58ea0a5ef43bca8c8f6aa25344a497b5587a8ea3b3274dce9b29b5501ea0394daa9bf2f14a6f5585a3363afaac1d03715f93a569448e94ab033afc9c2557f8932152aabecd2d05d5434e7b590d3154d499e9339096aa7f288c510953f23b555ee8ee87771b7155e6346876b2909424e4439093118a4232abbc4d10ee24b728acc4e322b155d624e90aeaae71a3437e86e2aae3389c85e50d394fe434c43f5135a26a4022ab7d18f2ad6211c443556d9c52505aab5d18f210e3ba47cf4d139a26030a8f4d1e918ad55a65dc870f177544d6a959134a5ef319497b4da19b423852ab3ca7f10fe2204549921f2a754c467d88208a71b537c9c69310aacb2eb4aa35563910e046c1e78413214155869be8f6915f9557e6008c032abb0bfc1828890a97f21fc01b94be9bdb37d46f6555b81ee4722869cf6b294a434c552555998122f949d88bf51cf63d24a555557962a51a2aaac77723b9554e62f943f18c1472e18391caaaa32abca6d554fa4264d5aaa6c087060e0baa814d029154d552e04481e2aa93132ca9855479786537aaa2c8430c06209aaa1c0372109550603d81c6aa7f389ca0b50dd89b64372a9ec8850f264d1c735553ba1e63daaa9cc1a3034a384aa9bcd1f1a5a4cfaa9ac793219554ce72580370db93e967d28884aa6317e494552e7815a4b9a9a9cc01180653d418282ff26a5425614f9094aa5f18149275513aa263182a96cf6b15a954ae7b590eeaa532ee45dd92eb0e36224aa93d37d15fa3dac96a930a9e7f3004601921d2395411e8238f3ea92f525c89d552597322eb28e5c771239549463d28ebf1c321a349285523a1de5252a90cbf52a3f2f0ca6f8be4aa3b2ee41568bbaaa3753bc7149356aa332a94553930b1c4a53caa6bcbf115d6484458a946927ae2b9c57e910f17622c445e38ea529b22e5c8898bad23d54df656a8adf26fa2b9ca6b551797ea3d22947cb111d49453e7b58ad515cd4be61798d2125f1446ea6c8beb22262fe488d914f27124ec4891934f18ae319473c928eaa2b508c76a4e71a39a39c2876d0ed2011544e1cf83a11c2d5446349883d2401543e62f94cf18c154361649166a08b2f9c5fa93fb208a3012a85c1b7037642828adc0470156456aa84d39920e9541e0188ee2aa0b00c484c5139a2723fec89d9503a0722e3a8e8d1d1110d481631b92049bcf44dc89d4deb9bd6379c3a855018bee17e470a54ffa9d2221a840c58321015286a508886a9fb085c107527f952249fc44054fb8f6a425aa7cc1a10c0e082293fd2f324fd3a162508e84a2a31a2c8a851a789a6469aa7bc197258953d690e8e171f8330041818c02a4ff3dac93f94a49b2b36547e04eafa4023afa999cc01180648749998f96a49f13249274ded9bda3abaa79c5dd0bca3862a09c10f2825454e3459152a9e310dc216882ea9df2bcca538af4a9db043c84f54eb9c4a3862a74c11b21c5409e0169026a9cf085410754e5a27244eaa71cc0105fe300a7eac88109463f52757c8831d5e240c8554e3d8bf2493a9d2c217041541167a78bdea1eb43d479f50738f2e1c8c28091ed8f62425a871cfcf107a4282a55d4ab23d2438c8f69072a94b529482293a49f873f0ca558e3ca3d73f0ca5591eaa5234114a529290a57b529482292bca9c352ac8f652f7a9564bda89dcfc322754016a529045163a) (ReplayFast.packedGroup 6 0x1ec863519da55638526edcdd31bb618a27f8ce931fe144a60e09088aa3310ac93e504388524192928d1cd009e15027adc7931ef6425a7f9ce9d2aa23fcca6d547f885651faa6bc7ab2025352e02282a526c150e63958884a21b2e8c4419111221a2ee45dd943917621c2c9eb93572ac32bf4a3454a78c8a50cca5354d58f4a5352acfd3d72b3d57262a980caaba32fd45cc95d09a63139c3164f9587ba3e52a26cbc729b144f65ef913c9c57525481b92f0a1cf4bc487390372929474634991d09deb21fc1e28ef510fd550eaa1887eaa5354a471593909b431a4c36e53738d261b9a6ebc331235136fe056820aa3fb1acc37786e4a9ff220c5d190231bcd53a610481ad035e56ea77ac11b210553e690392d520514b4e85e8e252841446e43f83c50236416a7f8cff122353e567ca872b110956ee75a920ea42b42f490a9390aa4f220c5d290392ac93e564428f9510fe549cadd92d2aa4f3e5443f952729f2111c77a52d390ba181c42892d310560d0441e8887078a53a277ac851110a0f6c47a83a711061e4c77a86bd0d763c5c9e3883d29fd53e6add952710fe22147ca888110a20f6c47a88832b8a53e4415883d110e0f14a745527910a217ca93888710fe47f44428f95110256ec1ed88f5078a220ca7488510f5e571492094f91f4a20a4a12887f041619cca7c8851110e0f1444090911f2236fc71091cf0b02375c9b98dcb1b41549e4428f951102549c428885f107a0f6c44195c529f220a43e287c7110a220c92e9424ab8714148ab55b58fea56d2a55d15722013e567ca888507b6220c22487930d66432a7c8d27928093e5643f8f9507b6220c47a8f9129560f3495c95c3110a1e4c141887f079a513474682091a623ad47a28eaca9573e441ed888318da21fc7ca83d92b7622143c994ab24960f2c1d483c51e8e221c6228883110a1acc3c986931b561b9437e935718222fc47a7902317462c245c78a7f25ea448487e8a911536572487994db15b2441474b911115be2bac908955727ae2ec45e394d9222a4e2443f8c95110254cc629956110fe221435987931d1a53e410582090dfa4d5c5848b8f14fe4bd489090fd15b2441474b8c1120462b7c0dc90871a96535c7ee883d110a1acc3c984870a3e14bc29490970c2a1ba42ba857b264a38547ad9250a9af27e48a392751f3235948b39355280a535c82190d315a955865658ad315ce535cab08c5f18c24a3c1cb8b972a322eb47b5954721de564c89454ab9f2231b443f909107b6220c7a295bb10fe3e541ed8883110a1acc3c98e8d18a6082c5f88f4f20462e8c5848b8f14fe4bd489090fd15222a6cae490f329b62b648828e9722222b7c57592112aae4f5c5d88bc729b2445460883d907a632541ef888113f252ac1ef83db1f2a22143c988830d6621fc74694f9041619cc3498209037251e482d9083280a40b4a998e210fea3f7438086ff110a1e4c44084a30f6a55248ce94351e32160c82054ab95962b4c5739561251e2e5c5d695472b262fe460493b11cf652ac9769045227644dc8bd82c12452038c06f80d921a20b649bc517b90fe082c1048b0914fe4bd489090fd15b2441474b8adf22f650141878309005e49e4a659085188a352c9aa94d6aab347d49fc543781ae4342914c8830d662b7c869938521de1bf43819357292941062f090409f230f6c441887f1f2a23d47c883cd2572570c9145025a3ea4fa2914c8850f2609bc1388e8d28093e465c78bdf07b6220c8118c6d1f2a2c245d195bb192a2fc453f92f515222a6c4408adf224243f443f8f9124960f144438c45107a1a4c4428c110f261accade95c9244648a48f790f32206554462990251d2e2b64a1b4f9190fe3e545c783db110631b45848ba311ea56ec53f92f515222a6cae188851822572487994db1f2221fcae1888520462e3c53f92f5224243f45488a9b2b9243cca6d8ad9220a3a5c8888adf15d630445ef8c9517e2220441e955910fe570c44287932a223e9c3498db310ae216408d905b210654cca3b87d10f9e1bf48aa94f29b671a4c41e88850f264f7495687c70f8a1f2c6d986dcaab33114a1b8acb2ab13e467c883db1106408c5d183d911ea32545f88bdf14fe4bd489090fd15b2441474b91111e962b7c57592112aae4f5c5d88bc729ba2fe488c8c472712221c43f94e1269e4ec4ab1921b181157362519382a9e73afca7995cc9d1b3a3444255d1975a547a7cac3db110622143da8f94ab9f0f1408d841706dd47ae8ab93dc9c474d5c71194eeaab33d2c6298adf29b62b4c9088ae72aae55849eb928f176255645cb8c01180648745d68771265247aaae6c581213944a65fc9495181244dc9d8913b295641149765437a22240dc56f8aeb1602555c5ef8c5317e24f5caac8c01243a3f04abb930b1ed62b5499494d6aab32ec45e394dd17f23d2c6299115271255645cb928f286e30247b593b1154a2a9c909934f0326315ca8791289d53137431850d3941a434a718ce311d51572e343914cab934b444fc95c78f2e53eaae2c517015a46d268acd15267d570e7d283aea43721fca7a93532435570681b9132ab7f128c6dc4dbf89c21d846df862cab7b48046f98750ab77549c44255b9980a3ff2adbd3d9176155c6ab89420ab6b1fc478c5043805e42640699042ab670a0c140901ea36f1d848db51cf9106)))) (q (q (q (ReplayFast.packedGroup 6 0x34248414d05a0da34148355651910e046c1e89010ac9f0f0c1d9564d904e0d047b04ffd904e58ae1a08f5ea27743e47f9913b2c5629f454d8a9107c6520a9fdd3fb1ff949fe93f953aac9724dc41256499f4a58b2b23d6471f4a0f8c1d656478d66220a7dac887082e221c11d8fb4ac8b0df44668378a7d70f2c9f5555b8e0642ba849c2412125573e1948e171f660904ae74f6b93f228347b592bd154a2a9c912960f2ad948ee2ff883f10593426684923a9d93011476451c9a392556c0788fb29db718243398221043a3b6c2c18880a0e321fc2b89070ac8747d4107564184764232723d0191a06391ab1fc8850a2658f63da8e48a1af094c86b563b8a8203bc2a6554390fe0f34aa156399e76414ab1bd13b280d58d641f8828ac6720f4b0256319c26012c0bc562f879a4ada781c8851f4a09aca7d8882a6eb4dd4781906e9f77065c7dd4eed91063cec7d588ab1dd958b692583aeac5755448289406ab03220c3599580ac530d1c1a483ff262154ee548888110fe29f4828953aa85750ac1b9562787a60f6497f53f58816067c9fa56258c164a2a794c2e51e51530ea618e16ac470954a164ee1910e385c11f8ee0ac4300d407480c49be71e4c443883d0fee52c4a888df2ac3f4b549854f078f5e3c1a976cc0725d93ca67948ecc9efb0c34018901e9a2334447be561d8e563e72b0dc57d27c9586603e80c6abe34164af85615a17241bc9259614a5530f8c13592a8ac2f20fc8ab8830ac2b3ba42be9082a8ab0f8ca2a51d98bfe38548ab857523b1526e92583b29b3b3674a4d4e3787ba4aa27dac88702363ed29f0c6b327c1462e8c592ff260d510e3599442abdb57b43898e36ac2701f418480f301813b3e7d88ecea27743e44408a93153644eab08cad315da4842b07c5d702fe22028bfce1524ba45fa866c2c104a64332b06d1cd0946398aac1c447278d486e90d8884aba71034ae950e5a5a243e454d955115aa4394ac19596ac17094c19e9426ac13492c77e56078e562212b02c85d0e56209aad6c87f02f600ccab5555d8ed255743b795acac070f5c1df83b0ac030f5c1d84ff1a2da38628a8d29922a137567cf906f1baa3f8294dc33d1ebd4eee38193baab8343a4ae051998f72137c3ac521580ea57fa9ffc88706523ecc9014e7d87ba3bfa86dc63f22a9577619483dd076953fe5c794fea45b220c83d88e71dd945d63969174a6172a94553930b10fe4144440922d2bb954be3038824a31f463c9848d0ca66f06842ff8208a267067410454b383420822875c1b927d14afe0cb92beab2f4b4487c8a9b2aa243cc7b59597159643a487594b322653c6e9f6956cabdb475438a8e36ab1b144cac655efabde3e94af68f1b255945663fb8da09e37144c44255efabde3c6c32b95ed287256348ac859d26c9530e7d9824b06f93c6e2898884a9570c7473155fb907a57eaaf7d5ef065257b4a55859d110a144caf7914526ca387439590531e761e4c78d83e30766530c1e083bb28aa3d5c12a8e6322924cdca0e91cd008a012c335952f09c649ac22282071d16436c8c5935f018e03246b183131c9639f2a55d5ef06520f8caf695ef2956221439585132456415c9ff90531e7609543da941d141a4a340228ba50f622fc47d58adf159627e496890f922422b5c57590ff220a45247928c531822325495791a318da45141d99455088208142228b8f077629f4ace92152bfa4dfc7f992bd16024dec1be959721de442471d816b02b610d48cc94692266444494d8a93154a455c9eb8b9721da311c7f84f7f8f563dfaaffc11b039157f6a6582a9263d57ee8ab8826abf31e4c7bd90caa95757bc19894aaabef0e6c1ce92fe9cfb39f418a4d55823207dc0e34f6d9eda355483553798ce64de284cc0ab21315636335958ca957111c8d155f38096384a9ffc66b0c0e4ffaaf7c8872bde57b4af9834122022212af9c8850e56144caf995ed07c60ecc12a88850f260a1c99b55ef888e57ba72bc29f1cad57be19d95eea08b3d2c88a55ef87c60eb2afac6471c3157ce44395f3107a57b4afa95ef0682209c44287930a263c6aaf7d5f5110e57cc41e95ef0fee1a4caf683e3110a1e4c72293450a26415c12a90452956181c335915909c645b44158205258e10d4946927d06fa47340228e3b24d618c46d394a7299e4d0c0e755f58e562212af9c4472bdd4116027831d208957c692d8e12a63f2bcc57a8ff529de07cc157931eabdf221caf688852bde468c1a09100abdf0cec8d154c5a98a2212af6c85d1109470e10b91c29caf0924836551d910a1c8c3d88f5a9d27551c749951d1cae53bca4a55eb9446158451055e98ba641d27e1cba51f8537ce349883d1b4237cc244915726e94e9e3d293a6abcf1fdc2be8efcabcb17fc42e8ed4a18f3e6c8638e16abc71e942488f1ea3d720f48f553ff8cb64ffaaf0c04505660a72aefc8870fee15cc3e38efca69304ac9a455dd82fe385aaedc0451ed9576607c8e16abaf0e541c78890a78b17fc9e24e458d723912aeacd41038d574e8bd81c6a36f1c8c8db521b8f6a527472454e19ef637caa79d24b076536ce835829d0d661c148ef53799c761704723522985120a2c062517b83f207d470b513b9fe64a54aa8545f8856517a73ccc6d1cf14116835829d0d661c1437253a1a742317a820c07b019146967bd91a4a18f) (ReplayFast.packedGroup 6 0x158c5104f478f4e031ab33d3791101395672a9666a64702049915411a8223d1c8415453a4960f14a298f1e9ab33564684573ba44a50ec8f05641ac82221a6accd5921415ce667b8cef1f3601ec0cb903cae6f0f74a41573586820cec88057338a2621749f04edd8a264f82730c87f2462166432b8e611c32123c76e8fc91dd2492c8505731a4960f0c372524d815a49326d2cda5216d5cbe44186b3239d4e3662f8c610fda0e5c5528aa72cae53aca87887f0bca487c4405527aa4e4e34aa34fa1888e3e82b96d1b12b795cae71d923cadb710d42158828ac17582cb6d572990ba217ca7b57279c2a15c48405725888e0eb2b91c40b226f111c19d8402a9bf551ca6f94ad226d5c86a4a971facae50eca8d571d8cde160c727571b8a1a138cae64e518f623942b8cc03701861cac73690caa49f182c92753bb8f4a4eea7a8c8850f6a3d4274ad1211c9a43e474a8a90ae2f1b1436890a6a5af020418692d6ae2b3dc4b1957138676111c9bb5711a09a46a2a8cc33b2a313fa62498fe8ae1f04941c38376a6ef067c9bb570da78649f2b5dd6bb11055c2e74f84491c613b662c18ed8ae1330043b48c02ab87140cae1537785864ddab83cba51106442c888950327ad5c160ce819b1f625c0e7099059005e4eba698c8511a613d7e1a08f5ea9f73a3cb7b8a0c9e8722147a194faae03220c18e804f049e0f8c139906aadff220454890512de15bf6b089556a0cf14ac83351998ec24662972c7b525c93dde3ce8f76a94b1ceca52527fa4fe43ba6a5c26b1a955bee16b82d50391443e6828e16a5f34be41be54d3a9a6221a780c24b070a59127ffcf3b110a3ffc78080c6a217442c88794ad17614efe3ce850710ba3de47bb93bea2ab0f8cb504f6fa5a243ca86dc7010dfe436c7b79154adf30f341d956f781ce021c07256b7ad6e40b2b7ad3bb0e061234b5b56c38d125b0ab79c1b920b55bc654d9550ad875b0c44356efa5a214044fc501987be0eb28cac6692329391e723923d2031425667c8cf321295bb60d592c49dd72244aeb8eeaadd758ec063534d81064d32b74c215043e2242b73d2d12dcb3d144fc56e38342181c10756e18b32515c43f56df832a175c43f56dd832e0832a2cce3f1d9a03dca2c56dba826384aa3fc3e728fd5b6633784e725395b5e5758b00adab341497c56d38cce19d4449541f8b02507aa91d27f2a4555964418ba320465592b68c287171d39463378e50a6874d0c44356cf86820ebaa47c31705ea523aa75d43b29d536566c88d949ed743cc7b556cd8f2e134c2994cffa78633fc76f56cb898e58926cacd931b29565e549888110fe29fcacb4d119a224d82b64c3e304d6520a84acecd047a4252b0ed61d110941e618d8890a6ef10ac9bb53439dd24d0c49b9078a1571cb49274d3f9a7e350c8414da59b4a42aab63c17d0bd221faac5c4cf2b155b164418ba5217a4442b61d06f122a41e2acbd21f2b2d5b061a5834d039152fe43f811b297d5afe2038ebaa5f7043497d4ec9910205ec76456bda94e18ba787c8850d663c3aac5c54f0ec2562ab5dc24f1dd94ba608992e8ad1b0cecb46536ba6d60e341c992fead7319b428995ccad6f249436f4dad9b7215146d68e18a103470484056b5863a2832b59c26b11065ac67d28ea29dcb0f0c77256afa2b628327b8c3411ee15ab61e983812c89463e43f8cef19e600cc8c79458a7d70c3c9f54f078d763c1ab55c3db0676436275dc42b1d75457e8af887e9faf128c7eb4f3d9f4a0ecc1ed8f3d11095aa60938ef6ad4f12248ac56a5a0b2468a859c4d1216534366a28d0cad4713843b08758ad4341641d6569f816600c49d754eba44a53ac985569d89461ee433784e70a855a6e04192db20cd5a667298402a087110c8214f079e0e220ab4bd06f24960ec2a30c7b50d665182b4ac6730cd2082ab49d24b07be0ed2b48d15727815a361e6968cad1f492c7c7568d84d64a12b45c51311095a26a0c8e14ad0f0934a0455998a3614648ab95990e724f02b42c2c3104d5a0e39895faacb3455c41f9658ad03144c442567f82b248f2b3ec7f72c35412e190904aacf70f14aee56798e5657eaa0ec883063a0954a0e56778f263682756cead1d69519612c9464a48b0ca492251ff91061ee47905299a53247fab39c1a12ce5586eb0d8886aceb47d4108567387fe2092849c8871c2e3ecc84956719c7604ac313566f8f4a12443fb9372acdb3e541da566b9f2a0eb296cc27525b159a61ee833b0769474634a91d0accf57bc43f5665867e0eb29f0c7b527c13c1644383c51e09586675996191c2d529626184d920cd450e12a9142a4ff4b4493f52bda57a529443f56639b32365cad256618a021ec479a519f9c2a127c8cf565f9ef62212726ce4d154a448497a8a7f14fa233c55350e5910a1cbc1664dd59b563752b0ad615110d56c636195b0a2ff3dec8bf55c1ab82565a8aec8e522b94bbe97790e4abf357e44424e939d26220a7adcf5b110944ee89d9406ac130f14b0450db9c0e436ab2ec88510ba4ab272bce57110552aea558882acb70f74a2b4d4b9a96220aa7dd4fb1109512e335944aa75b33949d65659905a24cc41356258e765892a53c649294d496e13a925aa8073624a014ff39fe6501aa73c1ab29cd595e6798cef2615595667c8cf52615457e01b915eaca7392c0614d09a116)) (q (ReplayFast.packedGroup 6 0x2f24a6e55939792564aa6ccbc929b1442e5e39592a7b34f6488555c1a7b22eca9ebd3d72215467e9eb8bb2a8d32bfca34528f95fe4a3a726ce4d15ad5c9e7268ad8a1fb393487e5121a2422b5a701d12115b13a8689090fca57b4af475050efa57a43ba74ed2bd15a94b469688e9ca1f34b4487c4e8f9d1e3a72b4dcd852d3538267048e031c1e3c2c35991deae6b2174b9a5501aa025c9a94ccd8f25315036a06919ea5df4bbcae052a98b32198c32a8652a8a70f0ca294ed98b2e3b6297dc33525f5529628694a49eef3ddc44252e5a5ca2212974c19925d15afe16196bea0970894825567dacfa221ab41cd8d2d055a7e136969eac6f02e413890269d37473433980e10a89493e399924eabcb19cc27480df0a9542561249094ace70d04b3955cb851a030a721d2831c86572c70a4e95868246eab9fd73f0652221c74a95e51d365cfc1a086932cf95796b9f833b110a5cfc1a095e4ae7f3a54440973f110a21742899637255257bc43f5637a7c2220ab9fc8851d2a2204b9f96371d1e5b9c82f8a0d1106088413594faae7f3a544408e9b16122a4c726973f15b2519caab97412e8e086c76892e72ace02c40598f451ed6582c53e5567a0ae220a7b5c9f925a23daa74dca931c9a3a6c56c973f1612519caab97472e82559c74792e714193a564428e95141a3a3c87c91211f96342456f8ff31dba3f2c74a8a0d1d1e43e48908d0915be501c76e8fcb0bf63a545068e8f21f244846848adf232e2c24a33955724225bfcaa296c9088e468476a5407a80e48448839557161209ac1e68f71006e446c443883f10ba19bc99881c3296e56c4b8a97189fe721fc53e91971fe62c24b46554590be5b2276ece95141a3a3c87c91211f96342456f888309461ed476e91971612519caab92111fe65bfc53e8037079a551442f913b1f1a1b5c36c971707be40d4ac8961aa277217c9ed913b04155516359872b0f26432a76ece95141a3a3c87c91211f96342456f94072422441caab8b0910ba3b7289dc1b902c6055a7e5cfcb2276111c22493f32a8a3b5cafc56fda20a5bf289dc8852276220cb1788852276220c3da84a3016602c47c6971707be4f0c80a562f9ea6465c43f885d2c5e1cacb584f8d8a2e1acc74689351e1d44ee74a8a0d1d1e43e4890826b22765cfc7c694b71612519caab97472572065c97392c5141a3a3ca9d4f8d910a3a545068e8f1f1a09ac442920f1ea64cdc19d97429f1b21fc8cb8f8c9f973a545068e8f110a3f2c9a0919716120d0487c9121234229f47f9973f28ce555cba390572a753f2e44288830d663f2c42e963e9f973a544418f4513f20d045068e8f21f244845848fcb110a220c3da86b309460d049419309110a3a5494188830f6a1acc2518341141a4a4444186b310be24d4b778e8d1ea54a469729157110a1acc7a292910a2e4ab2948cb091d1e43e48908f8d252238dcba292a4a5235bfcb9f94672aae5d1c9488a2314424e54b8c80fb038a4ffa984c8870f8a1f1c8ab925d1de24b947a8885f0da248d480a4fcb90fe29fca038037079a5cfc7e5930928ce555cba390d3257a43cc8ed8a9102ca05742198d56a34309ac1a083cd07b60eca9a0c26b10fe0f347b856ef87861b4491a83b4ae8b09c413791f89f1b2c2487c912114fa3fccb9f94672aae5d1ca9d821b1da13a5674a8f8d2e8a02b4224844508822214b7793411f4a239413f82810506468406292ad0682146c28c915726d652829a0d6ef268222147c683412e7a146c28c9157110e0f741e183b2ae7b5d1474a84492dde195c2ff9194addf4d048ad82212e8a3e3474a84492dde43e48908341015a2c24b9e94672aae4b9c56f92111fe629f4b3a80371dce0f3413781b902ae0594b7c5341ae8a3e3474a84492dde43e45488e4d268222148cb9744a6832c24b9e94672aae5bfc56c92e72e815bbe44292d12dde5b9c4fc888325061e747bc942326821cec8d9853f20a54d061a091572682221a8d0d1a111093a564428f8d1d2a0d041ee90149d2b5d1474a9745232e0f347c68341015a082c070936d280a09bc1d74e9594fa4bd4b7f91971d2a2c24b9f8ad928ce555c95f9740ae97555ca3356fdadfa519a7c6d7451f1a465c4424f8dae8a3e34ba588849f1b4b9c2fd8adf16125d1487c91212e7a519caab92112dfe3e34944888510be3b52ba5d2d113f217ec05696ef2e964a0c3ce97271c424d7442f8f78a6bb082c10480d901c206f48fa803126ba0a04065568da8ce4844aab5745ae8a5a34a038f1d10fe00dc05683cd2662446cb7993e90386221c1088449107e036444295b101965bbca1e4f1d90fe00dc1e696f327d23c74441826b1ee15a36ba28b0914fe4bd4890973f15b2519caab92e72e815d16ba2888510ba1accb1f57158bfe19649df5745910a21fc01b97452236221aba2c88310fe0f3413585ff2e8a111cb8a574584d621fc1e697452d9e5a34880574ba5a25b2c4fc57499d1e43e2ba3cad915aa52a2ba2c85d1109502e095940aae87465c43f803704d60f3488d9715110d5d0656f90372dad5cfe87e8ad92209484656c8aeb242153ee4418e8f141a2204027831d29f63d02b9ec0ad1a1208747684d0995be43f48819105206e2b2c56b4f0186523c029a9d353030e0624aaf4e2b8e5622127dcc1271f7143a68748e2aa1db43b4a7f4f1f9446) (ReplayFast.packedGroup 6 0xb0416297029e733ce472a88832e66221272ace551f4a5a04b2e508386c2420a79ccf39273e112422393f3110a4f049e885ff0f8e4d1ca864f39910a5ccc79c887f2bde220a79ccf392cf53a8e1dd83d707693ce679c8449110a1acc3958ea29e734e7c102844708920f7479c883f110a08042fa888304aa19acb388449040a080433588850a26220c2fa865928963ddc1ee922b296e0f147dc8f3d277e3b227bbc87f0b3a3ddab38d67107ba48aca5b83c51f723b248cb918eace321fc32b958d0b3e167491d8ef1086a5a447c48e1d06aa41641d94f39ad520d6479c509b8782104418790b49e6f1a548464f77910a3ddc35c8f7b1de238f27bbc6570bfe19ac7bb56f7863a013cb7b4fb99f720f747f19703058a3cdc84d84e92986491421a9670a77f19a49df56bf9ca65afa9cfc88510ba1cac9cf95ef11061acc751539f90ba1cacb40939f0f2639aa9cfc87f2d022174395888711064e7ca2a50a98786492ca21530da05a4c329a4c4332692220c09583dd1dbe391c8548e250d9a1b24ac24f818bfe1cacb19905d0f8e54f2b84d75f2ad9435692190d49fa73f4cb848f3f091e1c0c7c053a1a7424cdc72f9756ab3f2e3c4418ba32046567a834c57b235b46b483452f99c2e093497c538784aa10d492a93871f99516612a916b105610d492a942d28b1510e3c994429a5b34b4a4a5767972e5592bb2cc5f18c2488c1cc956c9dbf47342518edea26b2b7c89a540b93f2439aaf0c8870fee16742cf8d9ea8674894a1d9432a8b309541f394592bc23b32885d10b2816564a9eacfd32e124f52bb1d53f1d215d863b5953f21d14f56ad193d4aeb32e8c44195b72eb15aa619796a8a1b30cac86c5685a7e65a12a93cb99175a549aa72d02329c95d7e57a864515e55d7667c8cf72179366e6c88d93284136666cc8d9b28415d6e6778cf121795d66811954eaa1b22148ba872b255e59e2717ce2f0fca5432a19d43326155d5e62f8c6127424b043f592429d5318dc7545755a30e3862ba9d6552ad95d468588e12ae9f49a46d1574d8a2658e28b8d27122e150f69218546ae1f21fc53e92252e1d3c765d69288a307136c70a4f77910a1e7442e8f771ef2460a9aed4df17c9468654d91a0ad5f5abc7475289aa8e564aac4d5b729b95ab65cb96acaa5b54b4ac44d1395a6344ab56d5c12d5939065f89392ad6354acb5854a39d6a528a823d04718da390291dd23b10561cec8ab51b3a8aa220ab7cd2791c255cf64438fb329b54dae60893b0a9bb553c95094dc9aaf3da4a38504181ce4102879d03317e22fd2869cce919ca5c42ba2c3dd24895bbe74380c91e8e392c6d04fc591060f6c7e252919f4a3cec83e5309ae822b2cb08534187c60eb28cfcb97233d34469cf8884a147428c7358fa51ec6220a681c2eb11da0bc27e1c8850a024d8a7c6c0830a5a3d1a907d24b2bb93aee3fb8d9ea00f2e648034eb19d623aea9c3c12728d70b14a35516786820f7480a55d59a8e5752904c0ad241154363f18e18accf18b493296670c554cde62f87eb18c14e3e8d4938e9f070f6c1d950bda17a4e3a8a1d2d12dfe29faa39c25508660c74a395011910e384c8be811320213c06828970fab4254aab73ca912dcd34b6a75952aad5b553ca6e940ba95a2eb2ba1c74517bd5a7eb4f8e12ad634b7491355a98e6656a2b22c12506fd40ae442902b04aa0ca4b2296b11f660f6c3c9872b2e8610cca058a91063a2834b73972707b60ca412a96ad22920c5c18d8f3b110a34b43c98bdf182240acb8796b1217a3c0498596451f6643f48a18f2518a631b4b2783b3171e0f141e0835106aa29f47c196e9188e5684a9693372a1a459c64a82e3270e300490794b70a2e3e3458492c71f85483e12a83292c8a40ac1ed8f3b076610cc78096b11f665ab48a48317063648cc1e096e9239222143c9927d075a483c22481d3219641fc3598d031a215d0e68286b32196217c79953379e763ec493991f9241f22149ed82110a26414a696d02b04aa0ca4b2296b11f660f6c8a18fe322623ec4939935ea0570f6c194914320b202c4219832924fa0774442827304ea3e94395902b0f26432c42f93d29a4f555ca44502b910a2174289939ead63221404484332816220412a83292c8a5ac43c988850a260ca41ed872b10ba40ac82983b329820f141a783531a4e34b443f9197038d5ac621996b104aa0ca4b228353069e49f40eb81db00f60742a9dc2751ec53e860d58fa0ad6310cc19483db24fa0ecc1398275110a1cac1d98fa522863ec43c990cb10be47e40ee820cac9f0ca41ed826b2c9d58be79d90a49daf220c150961b862e41b2b8bce571c2d44ee2d090e0a9b7221c19494a0a5a34b44aa894db28363dbab46ca932b415c66a4a930b2a555c56ac49471251e56c67b494faa343554494a8e8ea42354ac94a90eea80f0cf4128927aac8b0f6cb224eddaa8634f499851e78fee479a7f9c88320b25072684c8470e9554e6161842b2a725c8a7e5c79323553f1612a831d1f893daeaab97069f8b220c82c8fc51c25559e7b7952aae8f1a4c3c986e4ae5f220c3d7972ea9f72b7ca95505fa116236c8464d1395ce55828a8d1511c29346668c8d129d1f3a3caa894db28365682b73d7491536536cb7f8a7f2b415bf687f96fcae973a8470191052e825d2a9dfd3bf1109402eba4900aa9bb))) (q (q (ReplayFast.packedGroup 6 0x9ac1ed831d2cca0ec49d48e1300923b8c1428f66ab3309ac1e692b91ee24a4a7fcc4a31ff15d1667a8cf102465d127fcc8850f6a1404337941926b23bc47fc95991cd55dd619f9774ab8722143cb872b2b855dd6093819b29d9391e1ee83292029552e44084330256552c7234f1d972e3c72bb9c3c506c2416abb8c83f22ae3b0a77fc3db1dfd5dbe22493eeaa0345bca804d3384ea34cc82c576d97e23d3c8e94d339a665c32b26c1a1033e0814b2656978d2620f4b4b5757aeae2092b25c73510a21124b259542aed7471c70c56e187b65b82810d02123a557d69948d9121c1383e5dc8bbb25d6383c7b995f511255da61948c449f9b4f0c8dd4fe58fee1a247f25757926e20aa81dc83d20754fbe19491a8a2f75d74bad939122f6103c9f881cb022a4fba99bd75d22f5561612a8d04a8ab358caeb518f9d3a2b9a9dfc43304ea4164094970c9f7309541f383749eef40cc7a4544b87c65a5a92bc33b2d2536ae6d59256ace3138431b9264a26f10142119136a68f0f541dd83b2add35ba410953d19e4a31129e0d3570e264dc2ba7c4e90c514bc67b18882a3b34b548ec522594fa21fc5c791391bce595491292d2ae432b2c53e8adf21de21fcb9092f0a2f75d6c8bd93909d93044c0cd909ead23221c1948e88aab7126caad545986524512aa5c433032e086c09581e72a955c5644383c32e794af65658a7d25a22b4c43f92bd1d225c52b18d1c32c6138f68359470ae2b51c496a8acb2e2a51c48ecd2072865525e9699496ae070f8c8ca549b97ea5d6ca8f4e3995e62bd481893570c9638e29cdcacb1d1e2b4c74892bd2e2a51c49cd94ca9cab3db470b4f399e724ec2885c3db28ad3a4e4408acb21f244848a1961115be2b4c573887f152229fc7b7940d174a5224a7c8b97175a3a4c885502f910a361c6c28505205d465682c8f56a6bf3fbc9af5387aace5252b8ec6092e394bde5658de72eba5d6c85e94ef25ed3ca6aa794dd2eba5d6ca779470aacf2a44ab38880a5ef4e547fd5719959648747e0906b2e3153e6565914315a62a44440887f14fe3dbca7c4e939d264bdcaa3506baebe4fb4999523b87864f3aa34cacb271a54ac96e920725aa4ca297bd75d1b324bdaaf0c7252bc156c6ab095b128d1424616e9090aacf21fc53e90512acd578634d9298aa4f549c5f2550d910a1caca8695c6ab8739acae19100aa1b493ca4e5689ad1252748a9558d8d261fdcaf15599ac4a138c291854ca81b558496a956128d2481c814952aa193213c86450e195964e34960952b240e52528c4cf271cc947ce95c827104de4092a72cba329ca220aa66c881299a220a807cc53224d5a269ac9688a62f436c98b54f995be2b9ca3894f92e29450e87c9142a67b4cf470b505d8e724172aa1c73510a24f1ab33c8512ccd51464289450a97b384ca3594bcaccf1c9c41556e5adca4b4291ecbdf2b3d59a6b728f6ea9475b9487c5767a1ea5c2a99ec24d2679549ea939766a6f30f9c74586111c2618b4315804b26f15bb62c09316a6330cec22393192546221298cd39f263221fcb7685fb108638aca51842b2cd259ec1ee924b110e221434987931b5654cc9c090cb2b5a495cab788171c4a137431b923d02b6599aa51c87f2946550c107816120295a6633795ccac030ef4b00515584ea4ebaa3fc665218141961f69064a63310ac442931928fe111c19d96ab2cd245548dd92d919d60b2c7d287932d324e041a7900ea6332214395819f273e220c223833b23763e943c98e8d04114e8e06293a32631419611190649d9f397c70c5295a52a4b42a1ec4dd28794d6e332867111254c6e3f0838926353a6692e9052a94706bc0d6844729463ad474c8037068e4d6c0b68ecea6974d2c92e4f659eca47ca9a4ce4b0181467692e919c9e733cfc8e9539fa6d24e7aa13d5ed23bd4a5694a96f0a1032fd46cd951ea0173a3c94a900a9c0f312470351259746220c8119110aacb2e3cab2534fa69e4492703d34f18b138265fd8c0aa2332fe488c510397f2302a750cea1220543f687e9102a1ff43fc88151059d424412b4dd0fd220944ae64a912a9eab32547aa50f5992a43d28b8d171110d534621a94d09b17362cb4d4e0b9c163822707ce0f1c0e1c6c31f8f731f51363e6c58d8f21014a666c69298a137110484d527384ea49ca82fd05f110d4af674e92bca94b180ca5252e9865e4ba2b41cd892d055626ac497589d3b4b4474e5551851e0312805d00b2aa1495e8d892569f033d2c88b5767971e5d9ab2ec341075955965cb956517c94e7e442939f067617fc42e83411da94e7e9cf8884ac8f492c1da539fa73e591cb40965ca34f1cac8d3539f910a4e7c7c0942704b24c9482b88830d6620fc10084491e725a0476f87b51e1e4b9482793490d9e4624870940c9f030f749cf8447107e17fc442820108923ce47c086570afa5664289958d2a1a57842cf8e1d0e7648ec82984351e761ed4441825524fa50b4a04812720b241ac794804b270d566632b85ff2b3246527c0d39f088e11244428f81088e17fc9cf844910fe5a04a8683dd107e22141038441088a080479c888304aa19ac72a8fa50d725074a4d923b086a49f4a168f891c76049c754970323b21cecba68e3d28b147662ff883f0d7248ec21a86b70cd6455c8ec969122e23b243bc8ecd2e9d3956b40965cae07) (ReplayFast.packedGroup 6 0x542296cd77f2a6e21fc44186b32bbe4b62bbfd53711061accbbf84492a695dfe43f977f0afa1fdc98c883f2a6e3b1c44186b30bf60f7480a95dd06aa4dec71d872b0f265524a9a86932d4e4564ba38f511c162164bb891571c963f7437e86ff10963c648f3900d26b63b142b08ea91b521694860577fa73e2c24bd38a0d2e9229f47478e032612555ca9b8ba3291240dc56f8ea12efe4c644418f4513f2408c35987b51e9e30441ee8c53110e311c84d8f2524561cac3c9953508923a8ca6383dd202a220c7468ba3204627e453e90372f4e2834ba48adf1d424e7c5848e8f1c064c24aab977f110e311c9158f25291221fc7a793190bf6314c42884e72db22a4c82a88871d460f7480a8ba313f229f481b97a7141a5d2456f8ea1273e2c247478e032612555cbbf8c4724563c9484d948910fe220c7a78c53263210c4212959d231e51c491392892f064e247aa93b12b2a551ca7f90e7154a2a9cb9d81811c4a105c104926f25c541567c591db231e51c491392892f064e247aa93b12b2a551ca7f90e720aa475ca7554c797e244549c48f5527625db4944922728e2463c8ed94c7049a4522a9bd5372ea64c64b548887107e09542fd83dd273e4de49a08341067e0cf47618fb10e561e4caa486932d924a4ca25948b0416534cad686731ef636ac7128ea91c7653429a0d7532d52221c98c85fb2682112439595491daa1f1cafc5379aa6e4c64b5488872ea64de441f85fb273e580c2249508ac070f748dd92b71ebe5994b01929b079605347618fb126224ebc21a93a5278651ac8328e3f1a2954deb54887f2a6e1124a84c72b2bbe5524afc5537ad52221c43f857d2ea639f48dd83411df94de62fd87352c6a592c1a091baaea75d4c82c97752ea6416470f826b1f4a5aa443f92d9910e15f43fb87932a925a9c94b5753aea63e94a9a5797910e20fc50697491c065e5c7478a9314fe15f47b2c8870fee50649418d9eaea702c49cf844922655c3e5068a7d2b425c3cba956a9ad520f7412a83291fc6426c98c85fb1eca3d5c1d9965b0892111492592d927e65524a5782d705a657e421a8e1f1b960df47d890712392031a96cd3191fc64b641ee8f651eae596c84d8329245609548a483b307764de4925844508925aa42fd872b2a9252bca9a95f9086a1acc70f8dc71b963e2c1be96d51f62384c8e4831724a64ebc91991c31c2e392ca9b9508a6f317ec42884e726f2550a7b2d2d91d16416296cd39f25b2596c1ee832907660eec9258f5708920b1403b80b11c3a5aa412a91492456426c98c85fb1eca4b641ee8f5708924c64bbb4f658e5652bca9a95f9086a1acc6e58f8b06fa5b5483883172386341c10882d91a294b667d2939f2a6a02c42249132a98f476ca63959cad535aa498c85fb1daa0ca47f1844925b247d2b54d3190bf65aa42248ed4ad530f7412a83292292426c98c939f041e0ed475182170446470c71f83172d5217ec162925510863b0ab54d1952d520d4c8bb4e85a5ca38548e08e84a76b112449a93b4aa6b1caca9a52118d6e4972ba9ca0d2a565d4c90857a7af4e2212b6cc8832db2128c33785c30b023d928b4c83f0afa4a0c3fb8ef122d2367ab1ac8512c694b8e04081b924424b8abd4c6b325ca4a0c70a4ff3a4ba486abd2d25d1ea15e9ebd397a5015a08849cf820aaf4f02b4110939f041617ec421872b2b064c64421872b08924f741a084352f4e49f412a831d024e502404587931fe61acc86557a78f26220c39584492f455e9698c84492eed5e4e9139792af471acc865578ba92a5e2ab8ccbdf2e315b2688084492d913d56a4f934f1ea95e865d195b72f215e56b568f4b2712448c8958e9f21ea4464bca949ea2d3180c8b4576784e209bc8fa4d2daeba3664b588d2caf3b4ec4a8f979ca9cf3d24a734d839e96489c9c4951f22462fd48958e092762360cb854f55a2323d54bb3579fa762545cb7454e7a3d2449c89594e71c615e765fa8f491cf65ba2bcdd11921e95ba68f4912722563a7ca73d0f51b03446473c93d1242d360eae890f4ae3f51c4b8f8d569afb35f46c18d8129ce52dcb745799a7625746a4f9118ae33474c88197192ba15a6e726969aaf2f4684b9354fbaabe474a6abd52d1aae53ec94756b1aeba5d6ca7756a38e4e5a8c75b5029a3a6440c6008c03243a2fd43b890292d62547abcad3b123a6440cb8c978aaf274a2480257919106408c88a578f9746220ca929788a6bb401c9ae54d9a22e5124a6c578d97ea549e5d19526aaff1544abf504387ca087c821578ba00e4d745fa5789a0464a22bc3d0232a8d5e16811951eaf073d3c88b5593aa5a56c286bc2c921ad4016bb693b0a5df4bbc8748b992009383e6cd8d991c1d4a5687c929522854686b739749234139e66338e789eab31947aa511998ca39e2ae0cb992b8144ae636912aa00731b4801544da89a4462a6cd4d922313d2e7a59118a22b513488a54a9a9b2445288bd4d9222d3a7674e94a8a9bf537cac95781a9be2f9aaa3d54717cd3cde7e787d31e6d44e689c94e4ad2f5a5c4435773aee621faae3d5c711094846908927eaeff441c892577dadfa4492bbdc833109220c2684c68b1a1139a62fd86351cd15de62e9955aad13506477c9688a7533fbc85893a8ac6b17ecb1a5777908617ecb3351538d76454a771c1a92549402e8059142a753)) (q (ReplayFast.packedGroup 6 0x5c2c8238c63242e3d245fa951f244e51c49cf945b1419511e1c4941f288d4dde2249377110e3c946298b8f2a6e2a4481b8adf21fa29f497a888110fe4144b788e0326124424442885d1612555c9eb8c4718223d3ca138bf12f26509c5f88f4f110e3c94629888506522e3ca9b8a91206e2b7c87e8a7d25ea220443f90512de2380c984910910ba2c24aab93d70bf624d43c98c47182209548c780ad0a2e28347a89071273e2e94a389489244e44549449004a31f09544438fe3284e2fc47a78f2518a622141948b8f2a6e2a4481b8adf21fa29f497a888110fe4144b788e032612442442e8b092aae4f5c2fd8c471822463c4438885065221fc12a85fb126a1124a9b88812a9219bc25194f30bf622042c09239235e3c348e088130de24a62a79d4f323723aa421a9428a9e7221c8548f8ea31f2e94a44918f273e53cc506518fa8e2489ca5495e727625db48389288af27220c5d190232cd252248a7911528e25e4caf3537786764dda838c3db0cde41c4a1092d3237210d4a165071a35e507c21a838906f9509ea9b888110fe221442c8857126a50d6442954910a217ec44287932e3a1ec42738f7b286a509c93254f39fde3f140cd93daa84f1a1ca1357a393f24e1aa8bcbf11e9e545aaa1c6b31ea61e4c74651e3a5d24fe293dc1d903ae49ea869d1a921a63d4c1998fb0a6332a44440887f14fa4144b34952aaa773f8ca9d96bea00b4014af3539fadce2a44440887f14fa4144ad0914ea9cf4ec4a735509a762579e9c48f54aa6f54dc2fd8843110a1cacaf388832b3221fca84939f2632478ca9b94592efe220aa84d39f0892542444255e7a6324e7cbbf91e2a73f478c1ee9537273e459c723901520360cf49fc81b92bce4cc28f1c8850e5654dc4438329228a220ca6dc887078622141ee8e471d163b94224844508823e9475a963d00ea571c8658e870f3e4724061827d29b554dea9b88850e5617ec42191e308924a4caa191750f8e57e2aa1d3190bf654dc42188850e56478cac1884b109e10d4aa18bf1089245ac9498441088a0f743c98bdf273e2c244438c472e8a3e2cbd191db110609548a490cb1f4a596c43f8ec72a5217ec442888320562b7c5d28f2518a61cac8b583dd0f2630445c790372a92432cafc8fa51b9653ccb2d941d20e229f450689f925ea3a3c8c78e032e964c24a3891112aae5ab46c151e3910a478c7af93192a6e3e9c30988430e5652c48d38693269a4e7caa483dd0f2617ec6f987f71d8e3a2c19495dd1c8a4a8c751835b0782455cb3c90692e625bbc8ac96db0fc221649d2820b041237f473f8223036a55746b28eea9ebf478c34988852a920f743c9872b10fe59ecbba8f5f2a6a53dc05880b3278641a2a7bc3dd2a6e1a4c43f939f2a9259ec7af8fa70c26210c39594b122e653dc3c985fb20ee44cc10495af278606e41a0960928f1478e9cf924d141a5d24a7b83dd110a1e4c3958b09110e311c74583291e4a5774b3d92a31d460f0443f8a7d1d1e380c984955720d22e3c9cf8b09206e53dc56f924d141a5d247508e9727ae54dc98c88850e56210c3c9924b23c630442fd8bdf274a082c83b913304465a84aaf88832b3e47c47c08c53238a4e246988e411ea941a60588e8d2d42220abbfc8850bf65dfa7afcfa51ef6522c7af94d2ab5f1a4c42183b52c8e56bcade881320d137ce39595df1ef637cab1ec8850a2e58f2879d59521e63822bd1c8850f261cacbd151ed910a145c8f65537aa6e2212b6ec83f26c6144428696590c02367aa9bd39f2a6e5b74771821b1da202ccb0556dd90fe5b7498c85fb2a6e086c9cf972b0fee15f498c883f0bf604ac10d83dd2f4e44c4219902b20ae0954b8693bf1f720d0470d80b3009649cc9238ec321723b646cf928d0cde1894a67850d1b455cae44191312e56112482e97a92a9633fc768554b87ba086caa5572ba73e065c96256dd910e54dc10d939f2056220c359872b0f2654d474684492db93b8e0588ee2aeff5524395883f08924a4c82e87c71fe554dea9b88831e8a5dfcb95833f067a3ec496c92a7171d4b6698c85fb25b220fcb9583411d86212c4278851067a0cfc7d88e952efe487cbd3953711063d1435987b517463d3c608939f16121cac3c995492a6a4a4c9da979710ae4e94ba09557291259f401b8ead2e6d59f66228bf11106408c5d190372f4e2834ba48adf1d424e7c5848e97222244549c493190d2659f453f82230ce620fc4fc8c53298e2a4c25181632c2a5b6462f92231b5e4e841ca854324de13749948ebf26195b667aa93b12eda4a249139471231e598ca4687f11ba9531e5f88ba32e923a8474b9111222a4e2474795a1229e51c491392892eda4ec4b748f551e925d945fa90e729fe551ab95ce9526324b6441f977f2a6e220c35987b50bf60f7439587932a9254d43498f51276a11242888673202a591cbb891572a66375421a967d2b5a3894754972b2add36a6337971b1ec93a56bbf953711061accb3d84492a695ea6a0c97a8a5b35dfca9b88830d66221cb3d84492a695dfea9b83dd10fe5dfc5c792d92efe2e3c858939f04e23a541d5833f27863ec48994e95aefe2e3ca9b88830d660f7480a84492a694b6673e8ee5110e15f496c84491d2a3bf296cc8830d6654d2bbfc87f2efe0d04194967d0d26221abbfc87f07ba5dfc96c90150892) (ReplayFast.packedGroup 6 0x2e8c5c788852e26217458495371522418453f88832dca5c9c98495572912408c81b8adf21fa3a5c88896690d6650d462985fb126a21fc2248c11110242cc91191ef0af637d48a7881328e2489ca908c450f26582419492411d1a0ed47ca8d4d1f2142ce7e588832a6e221442e9061286a112444090b3015a36fc7ee924b1b760cf48754dbba86a54dc440888520c23f2c44190b3015a112442e8dbf1fba492c6d590eba1d651e48124fdd88925a5435985fb107e216442b893510fe1e4c34991ab2e8e54cc7f08fdd0e0213443a987711b7637148249265102655bc2f090c129aa451c93a80cf286d42ce7e588832a6e221442e90610d6650d449a844911023d143c98e8d04124d340ce81b92166492ca3c9405278636aa859c7930f6a19bc35991ab2e8e5bbc7f08fdd0ab213747eb90b29b57591cb16978b9a9a3e529c6d38923a64ec4af396e9271a3d24a95978a9f9722147e5885d067a112419f931107b636aca52948b04ea47d2a52c885294a54dc440906110fe1124a1a833d067e3ec4b4a85fb1d52160c12a883f126a0d04b6d83db1c760dd4712885d26224fbc8fa8e1b24e63854a1f96c29b572214830887f089250d47e5834127de0f6c6d58fa52916556a6d5c88510ba418443f94351f960cf4224833f26220d0444293ef07b620fc6d5827523e936aea458daaaab71a4caa4955a9b571e4c3498daa9f972214a1a825520c221fc22493ef07b617ec41f89352a6e2204b4783ad1f4a3f2ca1a88130892418443f888507b60eb413982751f4a5a3ca9b885d0bf6216442b88810cde47d498894ed1c7618bcaf697469f9719bcb6d837d06e638ec7548fcb22e136a691395209ca33944b8e925c9beb54dc440866f235d556ea698f7aa0c34184a1a857d08922214a9b888110ba20fcaad9061205637d4441555baab636a489883db277e59948f393c301663d4a6d4c883110a4b9c6d451e787b65a826fad5371102128c44286b3250650d441f885910ae24d442e90611bea1fdc2be84490f261a4c86997471ea2382c37f850d22ae479c6e987e91d8a5b4c9fb8f0d23821bac9925061aa6e37d44429435107e24d4440857d20c254dc41f85fb1102507c44283290f925b6ca8050618b0219bc7b290611b6254c280ec3db2039540644094191b26365ca0f92710b024a0c337906109c63deca80825906fa0f7c1ed93851e1a1bb44414df59bea2214a1a883f259215f4a9b953b110137d6442893510ba37d4224902b2a86220a964c885286a4b2475e955a9e330f6cb50555ba2ea37ca75ed2c91bea44c4a1a883f110a21742be84492a6e22047a980ad016636a4ac0d3c311063d869df8f60a59350d44428df50fee510c8158882abd3123caf44df59bea2214a9b8881286a15f441f953b286a2214a9b888106524b226fad537110a2204a1a9419107e24d43fb8df529c154eea528f64a59350642fd883f0fee15f4941866f294a385475491b922ae4c94344843504b21f841c49302a9c345d4a5887930d2653826fad4351bea54dc44092c9110a50d442b87f7089254ec2e9848f0bf620fc3fb92832b020ca41ed82551f1e0d541be8ef7086a38ec72d9770ab03220cac086b31d7a556c3ff87cd0aba156c78c8ec2a6ef0f6c12a8e829beb54dc440883f0afa2214aa48f64aa771124a9d944311054b26a9b8881110a50d43fb8e190d1e50643c98e450fee15f4aa492c91ef637d4ba34e5b8cde396a850c19d033646528dbc8470f261a4c8db5239910219bc91c5435910a21742248887286a221449a87932056220c3598e8d1ea5434e3c98f5321a6220c35990a09e7353645f895212bce5d6c79c4d0d9102128c38191f1246a0ed2850c72b1d195e96bd288849c07314c8158f252a422e8c9134e4390861344a528e42a3533414a615435889222143c98887286a0f1442e89352352220c3598e8d06524adc1da8e03089250d444383c5110a24d495b8329108646a444187930d663a349ed8e8d110e54dc440811b033a066c0df81bd2142422c34a8d4d070a0e248ef8e13283e00bc75f81571c4a480468690909c073e546a68f90a1234244065552197e24a24a2695e727625db48818bdf2a4146a619491a8a86b54dc442888110fe24d442b8859286a221c1948c53171e54dc548903715be43f453e92f5110221fc82896f11c064c24884888510ba2c24aab93d7108624d49bb8bdf08921e4c6088bf1269e408c35996691d1a453ca3896ad1e9655dc6008fc1288e55e473493b122062fd4a8f935d244e2e8c1ed82551dee0df471d8435281628343378f510a7a4a72a05cadf1e8a54fca055577910e3c946238c11110a474c9d895772bcd39a64438f2518a6311c60888852bce55de0cf93daa69f2fc44438f2518a62e3ca9b8a91206e2b7c87e8a7d25ea220443f90512de2380c98491091612555c9eb85fb10862f7c6238c11110a220c5d282552912400c7a5934f18024874abc95772ae2511cb5595e72762440c5fa951f244e51c48a78f6f13f2140473484910cbe3efa9a7cbf127262e3ca9b8a91206e2b7c87e8a7d25ea220443f90512de2380c98491091612555c9eb8bf1208a220c1ed8ba5110e3c941948c53188e4d3caf390d928be0e24a0f92d29f7f3efcb6650038652220443f90712a9d4d3e62388871e4a4e249a78bf11612527caf391192006))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52129b2d77726ca428ca9b8881232e22129b2d48710fd5dde8518885286a220c359963ea1475604a1a888521461cacbbb888722ea4d9435b86b9284657ea9b2d435110a1cac3c990caaeef5ddc8159435110a1e4c39588830d66432a851d777110a56043c994352146221c8ba86930e56111c19d8f530a2e497c9b2964929a5428ebbb90a3110a50d43599534a14740ac4415777aeee428ca1a9071110d3ce679c8d9b2a415ddeac090a3286a22142fd872b10864f741a09777295e10d49b48883203a0e2412a942d174a314c5c78b092a6e2a4481b8adf21fa3a5c5f8879317be30444409447110a428c395943510864f741a083c51e7a54d2a23c87f14fa4144a23941f25ea5bc4969972726124444aab90452912400c8e993b1214254443e587c729c14da644294350d6654d2a3dcbdf2d5a489c840cbdf23a6440c8408f96a147221439584470f2650d4851851728f55ddea1a9777286a45a444183db0676111c9b48fa507594da644294352a69480ead08d569ab3221c1e2811b1ab2480aac0d58126d217eca9b8881286a56044428fa120864d8c28b8f5328c60ca41e28f3d22de111c39a926d1f86143428896591e0a5a749739042ad3b2144b4e91612282464c849516f910a50d4821958126c6145c7a994632056220aa31d4352b02111c44293630a1a144439a88872cb2455ca1194630eaa45ba7d0c8852b021cd4a1a9537110221fc76393631f86145c7d094f10d663c54251926d0f224b0cac09435110a54dc440904310fe3e8494196dd2056221a961d2c3219247547608de10bf6405a6f0c65d0ba21584a3f54f1aa6e2204a1a9581208621fc7d0888525065b74443902b11055b7644293630a1a1cd441f857d0fee455cb2c96dd29e2508c19493250d12378498d4fa1a86a5604a9b888120863e8444293630a1a21fc9418735110e20fc2be87f722ae367c7cf86012c2e5dec4268f5911061acc78a84a30f221b549618ec51e113d6630085971eb238eca8c5043aa6e2204ac088850e6a50d49b1971d0a1a57e2af4d5e910fd4bc67d286b325e13a6644287b11d3145a644287af0d661e4c39190a4ab035604a1a888511061acca9a5581ab0250d4442916922624efc821902b110e20fca9b88810bf64174a3987c70e56209aa39d4730cde44c49df904308664974b4283db04aa44c49df843306823dc493e927b075a50b41df83cb03ba078422294091e7658e49f18ef1267e3b2c24f8ecd263a38fc8c5907ead0b209cb42882d1de2189470d849f2e1a4b7c2a0510f9aba443a8b4d5372b0244c4a1a8885110221fc8b483db277e0cecb925169a056221c2be9283107e095421994191eca45a4778850d068258e493e81e12811410e0d582c30676111c8219137291e4a141df8d7d1f594b7e0f092dead974ec4850c887188e3c94af35581ae2650d4ac0888720e32214a9a872b2a921ae48f55581ab0250d444283c506523cf4a9a5581aa6e2214440887f232e56042239537286a41c444090a110fd41c65c79537161256042239435110e311c548903715be43f453e92f5110221fc82896f12e4e4c24884955727ae2214941907128e24e7c8a78a0d2cd23dbc7f7888313f23f8c3ce96cb0a023f147bc8db6ab0354dc440888510fe465cb899537110221fcac09435214317ec442905d28324a0caa48e14ab032e3ca9b8a91206e2b7c87e8a7d25ea220443f90512de25c9c98491091612555c9eb9435110e311cb899581152229f497a888110fe4144b78939f229e2834b34888307b642849f45581a8e241c26d4cb8f11062e8c8118da8a0e30ca47928c530bf63044442919f2a6a1acc4418ba504aa489c8389520a86b50d422488850f26217449a8f530162145c0598f512b013f2ea448da8ab7f1ed4adf548f84aa523aa1ad43508922214a9b88811f96211c83091b70e4658d439191b7089254dc44093ef0bf6205c6fa53efa7de492c92b844906763e3a92bd2572e5d58d6b1a85fb10a20d043e38df529c25a3caad5061a86a3f2c34988850f26211c5ef906110fe54dc548903715be43f453f92f508922e3c608888128ee364c91191ef0af65bc4b9393092212469ca9b9061110251dc31a94350af63f2c34988850f26211c43f84491bae220c359919b2106492c43f844911020cec95b96931b56591c7ca93c91d0209ecac780b3005e5a5484292770c9e51ea8cdc44910fe211c3499533233620848d851a790ba24d442b88590bf6469c6298b09296237d44fc95571bfe204c7b793d72c12453c95b94711f4a467cb5693e52de6160431a857b0d261e4c19487cf2ee642748168df92b455bce6228f39244e2e945d18e8d04ea09cca0253e590fe582495b8fa52a664f941949772aab75a4cb9753ef8d261e4c42395bd1f4a1acc7b18882a107492c2c083310f9e591c84e8f950bba420a8cdc3312ee721fc1e297732cd9375e6eb919b06765a3a8cdd19b2d5551dea1a8fcb0d2622143c9884720c221fc49a951128ee2214a1a83db20c221fc22493ef126a2174aad968f29160cfc19e82751f625012aadc7932a221a4c42395bd29c21f1caad547791061acc7468ebf2b7a4f6ca3b924b2de5534e3e394d2a16711240d0864d04113f2ea9b9435089222144409713126a17ec7e588830d6642cc42896712c6a37d4b978ebf06825a4cba350b39f96) (ReplayFast.packedGroup 6 0x5e8485093b12eda5e3c39595c713f2439cb488ff70232476ab5fc26f04e2111cb5f56519fde40429bec55326f944eebbb8885227659444418d19088e5dfa68cd7772572221444187b52a6e2204251872b2eee0f34737830d1f4a571c68c833f202a0f7c8c692351bd24ba40568517110219bc6d685811e1a457a974d77704de09c4a0254e7a9ce22127a8c7931ea1594644397771cde0ca4b2854e78d6654d2737d7771cde21fc1e6915f1cde21fca7384492eee4ae413782711f62501268cc26f006e3ad468c9310a9cf5ddc737887f110a44eca7397771cde21fc442872b1086220c97483cd088e53a4b1483af1f4a58f2974d3dd110622143e387c52a923fcaa73d7771cde52fc4434e0997be3d2c9c4951f20662fd49118e092666539a737d53711022214737977725d2593c94195df22e940ce5ef954f20654ff65ef913f1c124ec488e93fd2dd139bebbb92e92c9e221a819d4d92a3e5484af390331cdd399e1a08e669ba722049188e191ba63992974c88325d2111cbbf888511064ba422484472a6e220425193c50e56210cbbb8887078643247d286bb0d7a5454a1183412b060ecc1ef91c8a193220c9748449278a58f48648ed0a393220433786231e1943264438449110a1cac44187b5214a1e54b1e821d0ce60ca42208445089254dc44084a3108617ec86481dd03be560c42586250c46150c78683df0ffe3bdc1b992431cbe0e248e49465283e3e346f78e18a5d32214441953711024f1439588432a924ba42be94192b7e3d94a9b8885278a220444184a32a924ba4a0c949d2eee19bc8f1923928ba40d48b955bf8cde4b9cadf52e9910654dc440866f110a55242fd87b509464f1439588432eee221c97491e3230a37ac26e92e72aaa47742a194af21921e548fc4debaa6e5ddc4438883110a210c9e2888109461ed42fd95490cde478c97483c31bd651bc2e993cf21863e9431086230b0646747618de31e424b9c8e34debaa6e220c91c88851102128c39588431c321e4c75f8deb209d47e64259242a3c70ca41e1888123820ebc8f18e2104e247e2974d777278a06ac97490d727f1478e44091c11c42478a9e2d7772a6e4f149d688810afa2214aa488432c9e3d929d6d3c511064eb4223977ea75b54dc44093c5110a55242be88431eca54dc4408885278a220c2519549283252749d6872b0cde56fcbbb87b506525dc4a9b8881110a4f14441954928325274bbb87b51ca55dc6bb8923928ba40d48b9577191025064a4e85fb0b36470480a91572ee2461c1ef92351e1a160430f976aab7f1ed42518dbd2b7e3f5c684925ca75b54dc44093c5110a55242be8843275a3d928bfc3df202945cea4e84a30afa1cac42187f7250645cc8bf95e922ae5d529d6c3292eee0f0c1d7827104de47d49f44e53910219bc251832907860ebc80a827104de0f7c8c68e5308563c3412c8e3b26060d641ab93ad1d614f16bbb88872c9e5ddc44383c32a6e2204337903715be2c24b9f88851522220c2518c5306524f1453e92f52dfe5c9cba09557224a453ca2d80ad2b8a28349cf94712922390c8c28f0313f2485aa2dd53715222c244408adf206e17ecbbb8887078619bc44184a318a60ca49e28a7d25ea5bfcb9397412aae5cfc892914f110a1ed4395945b141a4e7ca3896712eee221c1e18329229e0ebc138826f1ca60822b38ce432472461478189f92ce2485aa48d537110222140598517016202b419487b509465ddc1e1866f2a9217ec86b8fb12922387c80a8fa52436463491a88171bd246bc6d65217974656dc5ef975911062b7c8288c11110a2fc490b8f4b21ce428476386b32a6a57ac9d88859204159c672884e710a259c434d86bb1d6e471c8ff514f88923aeaa2dd7772e7e2c24a9b8a91278a29f497a96ff224a220433788830946314c44287b52a9217ec828872b1086516c7219239230a453cb8e84e710a234c4b3894512cce527475b86330c72215c42c919d1bbe36728a7cbdf17e25c9cba09557110640dc56f88850e5630443c98ec70d6654d4b348f5110b2453c29b94712eb23d2c85093b123a64ccc6788fd29e070f0c442872b11021e5ca868f03279e3f52721d7772a6e221c440866f1106128c19488850f6a55242cb9015293a0f7c91a8f0d0b02390c75f53c5910a220c3da95371102128c443866f2a9217ec39588432eee4f1405685172b9a429c22492932b064b1c86493271096187c3c787951b9646229e2d777110e0ca41e193c508923aea9e2d2b904e209bca0250a791060ca44409015206a1acc8c690a726cb3c346f485811b593aee4428f3d2a6945d62be884322ea3aea89dc72b108617ecacc543598a6428290bcc47110e3c945d1952518a63ce2a2dc44728b553a6b1494e8a93701249b64f0190fe29f4780546f9102174ca375555ab7e1df4aaa4f11910a450c4fc87971e21440e5f88bdf23a6440ca4d8f3e9cf339e46299216a14727e4ab350d784de435aa74c44729d156062479372aeef2214a9b88812eee221cac0872b22ea428ca1a913b2bf15ddebbb902b21462214a1a88830d6658fabbbd0a30bfe5604442872b10861e4ca1a9537110219a4bbb9365278a5114194843510960f6c80e927d2e9a095471d92052bf63e941d996e1217e0f141aa834f06a221fc7308ec7290a3c9aafdc885286a54d2a42c68d0eca)) (q (ReplayFast.packedGroup 6 0x1a2c7538d0126da44f68fa93daa553536c4409419110a5aac48f968324ba4aa2976d2ed2a2e44f2977d52525de2e8cacc8a7ca553221439587931cd55ace442969909c63fca717c7ff0fe638baa9ec8850e562174a6d96ab123e58cc3e387c52a79536e442872b109e212c48f888729b62174b5988810cd2166425187b50a2646149549012ad670f0c19483dd2d660ecaa6dc8850e56536ca34914313f21accae35469910a1caca6d888120a251a42248b0922d62b2c442872b29b62a4472688872c9e5844bbe955707860ca4b55885117e2314c3c986b31d1a5d9c53e96692a5a5b2c7a78081061a3fdcaa18adf2f4253bc7a29220ad97221439587930d663a34584916b2d5621445f88c532d963d4c56f56cb97be2a4453e966920462b2c72696112efa555c5d18c1126324a3cbac8f4b2e325b2aa34c8850d6654d2a06ca7d2ecf4904bb38208ab63221440486b32a694766565956123b256c2757ceaf23bd5cb644386932e5944365c7910d17462b2ca06959f1e9651a483596bf266551a6acf8ba32f3a474ca349508a41f483c77953c1a0462e3c8b58acb1d1e46fcad08ba318a61bfc380870327824e74a46952b25ba489c944976d276239eca1a96e92b1a545c4fc90ed2a8d564e565974922425b9cb088a91110221fc53e90512b42564ab5cca0d2e92448444096e72c22555c58496b90c4a186c56f8af51a2556d68af8eb4a82f545cb7453e7ad560d0419493e6ae6b0eb47ab9735110d40de96891bf22d62b2abcdcf3f2a1e5e6a750cea1220a40dc56591209c5331144438cf119de2f7c5d18bf12232488c9949333240e51c4bce55cf9d9a20f434984351c2e573c714824d24d2150c2b094172b6a46c2921c7ff24855e765c791112f3944665c78ba317e22f7cacf8f4b2712448c8958e9f21ea4464a4f93b123a638f4a3d4f4d9e9a1fdca074fc1a33e2f7c5f8922725125134a3d951f27622fd49fe8e7b2dd2379c7a48c0118063f049ea8aa72ec15aaeb5588832e461acc442562f910e21fc7da96f8ae47205ca9a8884ad570f6c4428817103a5aac7d297230f2658bab91c43504aa22148b597232d5651b440b880d103a348419d887f00663e948e894611a1e145c99080c11a16340483d88850d661ed483e4d0f806651846874d21910a3484428880d103610d419d8e1722d609541be94c325f20e5c20083f92171474643f934d268a221c1e291d0a8c33e943cf90ca9a1f032c0618d0f1a02518483d546d90fe50ac08a946d07ee0ffc0e691631a8633f484350b9910e42e49a68ea4ad57111c7b1546d834a01d4a1583f726095c8eb91946d110e1fdc16188851a42203440d881d2d561e4c99c546dae460b0c1658885102e203440e96ab0f260f6c1fe83f907f645ac0cf8f63076a46549788d1106a6387c92f81c928da020c28d851925c14ce699c8886ae4710d440d880d110a067c690881d2e46111cb55833b2416221c3fb879326731a4ca889338a43334e490c5723833e5c8a99cd33920dd3486442885104aa205c40e843522d601ec690840107f60fe46918d291a36340c9488f629a4301ec12a8d211a564a442238f62a5233e9494885171ffd540ea929502a95b5624a56954eaa074a24a8194dea543445495094a89e032a4478088809c635db4a3d4f779eee545abcdd1d322464ec4895949f2f363a7e74f84491c6151ee9138bf128f552e67368e6aa62b086498a4e6faa4a4d74a81951e9ecb4974b4c554999f6032a767c88320462e3c5d191092ac24444acf8f4b1d9d5e76913888320464114acf91d32f395afe91190292a115dde01793c2aa6f0ef41e983b6a2d744ec2ff888510ba1cac8b595372eee0f3475d4ecfa3a6465e9d89434aa6f2214a9b88812276465c43f5243a4863b3aa3dd47b1b26440a89dd13b10fe5ddcb5f964f110e15f441f953711022214aa48f64ad7f221444196bf015a1ed4a9b8881094602cc28b80b1227621fc73797770cde4f0c8588fb11c3e52e49b295372eee220c44080ad094622143da85170cde42c47d88e1f297211247245365a02a0f7c8c6936524695afeb5f97131cdd5afe73796bf2a6e44ec440887f1daa5ea482e8ed51ea654dc440913b10fe221ca0c88830cde128c2fd97771cde0c347fc8884a0bb4174bbb924b2a6e220443f8887283215f441f88830cde22143da85fb0e56552494b8d89293a166c28892ab212e4e5c3a183411026376479191b91bda374abd4ced52a6e44ec43f96bf11024adc82ec8870bf6220c442844920ba5ea27fcc4491ff2417492e808125ce594ca5c8e849dab220ca9b913b10fe220433784a30bf65afcbbb83c306520ecc1ef8f0d0b063b5422483ae9dab22143da95491daa3fcca4e8de32319362644292971b123fca783cf0711054286a4a978eaf432e8c4418c1128e256dcbd090a12762474cbc7931929293d0eb2985311e855afebbb82712d7e09bc8fa93db11095afebbb9537110244ec43f96bf110617ec4428e6f2e4e09bc1389538ae4f4174bd456bfaeee39bc44396bf110a17ecb93873510a2210c4155727910e44ecbbb8e6f2d7e09bc13888e516125c9c8989010ae4f3d3c5f888832a6e21fc6299037110e5ddc4728fa517462a4453e92f511024144b7897272e7e30444428adf2e82555c892939f04de09c44729650a73f28349cf94712b6e) (ReplayFast.packedGroup 6 0x4e9489994a3159644848828b8f16123a5c7a289f91026215c50695b1110a5ca4a7355b195be408cad88c112d5621445f88c53109e212c349934d22b25d1c7058f4d2dde594c37f90db291a4dc42b0900b2dae46fcaab947127ae467c8c0832929925774b3d8ea317460d546bb8a7d2abe4decbce911502d22f7c54993c0a3033bf48c085ad28fd3a764438c471e4a0ca4ba28f8b299259ec8ed8ba314fa4af491391111d3a349ca905209910a1acc90488850f261cac42e90caa413482422494e6aa7b2214a9e92ef1c8e2b7c97381970c4a187410d8edf254a145c9c14e47a5de0f74a9e8b0922d62b2c72397371c8e2214ad894db2a7a4bbc3da8b090e5645ac56596ab109e212c48f844925265a0c9f395c30f8e3fcc92e89f92516138c9728e6b2972020c7d2878f0f2a38dc9ce8a7d25a240dc6ab94711ede2bd4549861709465acc05696eaae6f406c9269015141a0cf49fc8fb123ea082c138936d2e6e05bc0af8a7d15262a94b5792029c8f4bbca9e8e47141a4aa49044e47910a536ca9e92ef0f6a0f745848c1122d62b2cb55885117e2314cba491212552391c80d924d202a311419e93f91f6206748fa820b20ee4e9475a969f24a64db41119737256e58045d1816f02be29f41e4955f15262a9474795a12c2246fc8ec952b2efa56dcbc893892b9614046ca951b21425e6aae5c031269a572a954c44929cd4bbe977884b109e2214a6d953d1102506495488572d322b7c717844920a22a4458495b122d62b2ca8689f9228646fc6ab947125e639dc425884f110a1caca6d888128324aa442b88132ebe2bd430c861b0c2e461c05690311ed21124a9e95b1123e1ed4251950d1e1a58843ff951b1cbe38042e9854d0e1a49748578e4b27a54bbe425884f110a536ca9e888128324aa442b969915be38bc2248b0922d62b2c97784a32a1a3cfc4fc91f31a0228348259522a5df536c440941925de54344fc4f3fa2d654f45848a9129b62204a0c884b109e221495488571c5e5a6479f8adf089256c456584a32a1a4ad44fc904b270d3cfe506950d13f25c82b4cc44911024b9c31296990a2e3d4a977c84b109e536c44292a910ae38bc409916b15962a447268881283254f458495b10e56450c68096112dfa555c9ec95c125de4aa4409844929b62204a0c95b1110a1cac60896ab10a2314c48f8a0d0cde128ca8680ad21f65884aa98f3f015a588487d8881094619bc44287b50892247c21a83291f6645fc7868e3b0c3e4c0c9228259231a1dfca4e8d8b2dd53cfe6228f3f0f6a1dfca4e928b09c6477279fcf3f2a4a2e8c9d487930d264d3481d95110fee39fc9ba870326e54bbe9778af52ebe4b549f686190c36185c8c380ad20961274a8d935719e658843488eb91f6d4bbea9e8b0922d62b2c5488e4d22865844aab95c11a025bf49ec92a90892220482895b1110a1cac60896ab10a2314c48f92ef2f125364a0692a91026221442b844929b62204a0c9051152254f43958c1122d62b2cb55885117e2314c4278c5f18c24f4491187ed07324e247f3933323a64ec4b748f4917ea547caa38bdf01024c0458491f327525e7a980c7b50cde128c9d0971b2602150ca4e851724ba187c26e8f430d1642ec78692c124621bac857540d9e723114194964f281a45ac56584172eda4ec473d96e92a2e5e1ca728a7d289e48340cd95baa81b2f7ca9393fd0f261acca728e8d28193ae63cb92b0a097212c42788850e56536c44094192552215c409975f15ea186430d8617230e02b457981f32062481c7fa8f69089256c448f84351e1a0f7c3ff904b1c023ae47c38e2d1fb63ef485688810eca48c470c8dfb0916594c0d893daa15b42b4077949907be15948c88ed3202a09c49e15499aa364d5cb1086910a4a52628c3c8812d323d943da84a30efe461c78692430a8538be4408a231442598c33784a3291a157c3ff85d51c5e1c24ad38f0c9e7f5e2479c51dd81065baabcfca7d29c93406a9e8b0922d62b2c5488e4d22865844aab96fd27b24aa422494db1102506482895b1110a1cac60896ab10a22fc4629891f061a2f7c6808c5f18c24f4491187ed072e0e648ed8e231fce4ccc82293891cee49fca4a95c125de52b4a8f90812f3d34061868bdf2a7a2c248b58acb152239348a196112aae5bf49ec92a908923044b55885117e2314c68091dd23e6559c79f8e6d29b6221435995809e7f546c79f9495208a5704a5691d3276239ecaf396e9188a3d24b27978c9cef283425192b4ab031fdc3819580a56b02b445288850e56247c3da866f2a1a4f4c92e92b5293a4a2c27180832c7603229e9c0ad1c421a2c75380d501b24db49e951dd9a0222941868e6d2a7a2c248b58acb152239348a196112aae5bf49ec92a91026221422494db1102506482895b10e563044b558c531096214448f8a0d0f6a19bc251950d23ba5c6ca4e8e8d212e4974345918721764cac3a48ea71cee135c89791cb1b26366c2af95a50a8649fc30d861f15ea3c34a4a83df2b824bbc80a97692a41472e44084a30cde2a4472691432c22555cb7e93d92a3638648e585810ee63c34ab48f1f07be1bc493f90151746525419495b72a4a3114a904d01914a39b495494db11025064ad888850e563404a6d88812832221405680e92a1a4d347434d018f6a19bca86971b293a3a3484b925d1c42))) (q (q (ReplayFast.packedGroup 6 0x3e2421a953d11060d04b118e1700f63894143924b203a35ac44288132a6a1ae46f287931016206412a96ab123e4dfc44387c723d652c4349925d21560c1c82994c11a3e347468d81cf1ade35d49a193cd0fde10847d490f7057a1b6c6b193489a5f45ac03d940905aa0b4c1608d1f1a3a071c68d8d2f23ea3ec4aa4522d9cc63e94a9a4f89868254f44418435203a3e24428881910260d04a9e8435070a221c3e387c5245a58e492e8884a45b220c93e83db1aba33dc67c8cf304aa48b483692f91abe037413a8d1703c239cca178e709f13206440983412a7a220c12a843507ce3e247c58d5d110e1f1c3e288851e9a3e947d5925d20a53d36a9a8884ac3f4484b0896d72c3e5bc2991d16b03364c8aa9ed6ab10a22fc421a88852a7a21fc53f8f4d19e233d4b2a93ed1dba1accb728ef522d621fc76e8b8f14fe4bd45659121220a5844884811527da33d46788c5301023eec56f9553237e55849eb9775188a36a412a83db2c460cf4a5a802f23ea073c69c8d4706e93bd65ef939b227a3bd48b5887f1dba408c5c78a7f25ea2b2c89091052dca58448848ba3222222143c9872b17be1acc08a93ed1c4e30440ce819715be46fcab0959f29125134a3c825328560f747ca888115221a54b349029276250d47d3903b2a22370475f924b205a416aa3cc19d03361e4c39596f923ea221ca3c8fa72076492c6e04ef59dea1e4c395887f22d60454713934d1f4e40ec0e78dc1249634fa77ac88727fe3bd4209977722d62b2c97a91212dca58448828c1107ba0f6454896692a5a4d4c76757779a6e4912a15c87f28565ddca5a513d8e5621fc08a843504aa0f6cb1194b5067a4f9c017913ca96b52d48438d3706e936a65c78c11110a2e8ca448da928e22c2442e968b2559495642884352812345c92a577590fe045420b8ef51a87350c0e34f4d9e9a2e3ca9e8a7f25ea45ac5659121220a5b94b0891092eea2a44b3488850d66408c440887f18225aac4288c53109e10d43da8f4513f23f047a2953d10fe2214428843501025ae40569587219a3c3ca3a879f1e8e586406880db2d0d3c3e39580ad1e8a22143da86b31e1e432c22493b5280a00bc9b756b990a23d347a289f92eea2204251866f110a1ed45c7953d14fe4bd48b58acb22424414b72961122122a44b34902310fe3044b558c53141a5ae49eb92810f3e3c3c5848e8d19de33ccb2b803323b6355c874911b233e401c4438c452a424ca47eb8dbd0e5620f49d54e8d9e9a2214940879f2eea220433787b50d663b34a73844910ae2054746909727b6066c0ce900d2a7a58bc787887f1ea622143598851109e10d4725802f2d6e50149e194bd21b6388412984e926963c4a806d00d2a7a45ac94080bf2236311444380bd1e9a2e3c53f92f51596448488296e52c224424bba88852d724f5c7a289f90d663044b55885118a610d4a7382d32e6642ec16e8449161206740cb8f9529f2467c6ea9647291634cc3498c5f2a1e554c1b893bb219d34ce6998da89bab3d34a7388132a7a4a0405f911b110e1a4c41e82d3110a1e7cbba8881094619bc3da86b310fe5d1c6ea86ff1c4a573a7e0cbdf0e56539c9cd973321761e4c22488571012204c9da8b09033606740cb955715be53e49eb91bf1f822b7c5f880df01c657c4129833d05d2353c6a8966a9f8328347e08ba307b65dbc699948b218157c65c78a7f25ea45ac5659121220a442443f8f912be2221c622910c9e1f221442e85131e1d4a0644280811e9a3d14a9e86b310fe4a047cc8e4b29ce42ec224819b033a065c8fa962f278636acb3b4f99910a3d149cd8f989e9b3d3422494e69e9b54f443f83cd110a1acc95c95b504e209bc058819d280a4f6cb1f5775a2d62b2ca9e8a7f25ea448443f8c11110a5aac4288c532eea42ec0ce819715be408cb729611237e3d34224885d249a59ec5848a0d110e5bf4aab8f45269a27e4ad6833d27863ec4b82802f25024e94105977d01923594b84915d25715c261118ba310fe59ec622888714fe45ac5f88b8f29125c241e593eb210a2f7c714911902c653d4bb295972f395c268b593551b525c24a3855ad910a54f47a687b510fe1124b3d88871026202435983dd086a4054b2387930d264ed4ad68dd52a6655ac712967ea1831e4cb964f4d910a1acca9a50bb910a1acca9a93db27371acc39587931d195c26b84939aa2b311049f5524d88922174926532f87ba0cfc99754c586523e2a952c197254955d65068acb1aae51c49798f1baebe3c6aa8dd75f240e546c75f848f0ba655d2904c19b288154f6442884f10961caca9e87930d663a349048881298a56343fb8693269a4564ba394192dde1bfca9a866f09465e9442b881321763c9c7a690db0dd6158486085a7245d5316a9e92092d56214444383291e4a311c5c794a322d62b2c89091052dfe5844884888120a22a4444286b30f26408c3958c1118a653143da95351e8a2c2422489f92aae34349eb8e9d1c062c248b58acb28e2355c8df8f6f15be434c53e4e03a33e380ca908da915be401cbb793869d3b5d7c90391e0a41354f4a51916b1596448488288850e561acc3c98e8d20462e3c60896ab10a2314c21a9209141a5314a9a8f45161211249ed89f91d2e44cc0cd8e9d110a48243da953d0d661e4c8b59535276a088c3958e8d27b6066c224920f298a) (ReplayFast.packedGroup 6 0xc5c17a8e6324aa57ca98fc88519d60cf48b296a5110e1124880529baa7a476c86084351106095499788851f125aacb2d88872536112488055fdabfa0aac98f4eed9e763bb494692631a0a51ac6ad529ba5365c149fc50c1aa7a220c1ed8b0922d62b2c8ed8c11110a3e244288255174a5aac5f88c53123e10d45488e4d2182220489d8a7d2a7a220c1ed91db28ae221c4428f892d56247c880883d0e561124acc9665075a4adca45833d2c121a4c3c98fb10af216bc99a86db0dba5014b4a8df10efe1dec92d9259239a36b2860c87f14fe515c4438c4521823d3c04094091d1e5844b7e9101107a1cacaab84492b325c1cb3283ad29162e3c19e869329123ec48d88f53280a082c89e927324b200bc76692d3239a44549c48e5d0f262e3c3bf8501235627e4749979a9cbb39747d58d5b29820b4c93a95c92bc9397672e8e9b24d20b4cae49274a18354f444183db23b6515c44388851f125aac48f9101107a1cac22495992cca0eb4a45833d0d261e4c86094b11f6241bc90091b10efe1deca02820b1bee496470c8da71d3544ee58491db182222147c4953d2d56214421a913b1fea4404443540991060954506831d29560374a044ff5a2d62b2c5488e4d25ea5bfcb7e96112aae5c1c44183db04aa2e946298f2520560ca4b278adf2c4640741d98b8f237e0e141a7835506a652246238ff5244e341ca908d2d217a5684b5a95409feb2b2c441920328e22834a77831d1a0944eea9e888323b61124799888523b654f444183db22d644ec0ce90df032e2b7c224966515962c245488e4d25ea5bfcb7e96112aae5c1c44090511822214412a8ba52d56314c21a8c451fea3114443916b2276065c56f819d10122054224953d15962c245488e4d25ea5bfcb7e96112aae5c1c440905123b630444428ba511065aac6298851086a5c6444183db2cca095418e8e831f8e34146ae970d1a765b5470b946b2a9a52c2b8cca0d24065684adb952b2e3233c467a93ed2aa652546835719a0a245ac565819715be54aca9e8ba52b6e492c62291db11061124442885710122c246088f892d5621445f88c53109e5c647a792a127124ccc6ae96d1244e221c349933523621fb49698e2325125254bb68de72762505a999cba5110656dc337924b188a221c1ed84492cca09545dc8f311f563964999808121620c348fa8fb119f64b5c065820b0a024df2999cb8f0f261a4c91393352a424e842a1854509ba1dfc8d59270ae3319bc9258c45110e221442b8809102a1124a9e888307b645ac8ed8c1110a209545d296ab17e2314c4278bdf2b123d2c9c497191e9631144438acb1aba5b44bca8c6124461fb49998e2327195c665dc906d1f563964b8c831b2af64ec47aa8c6127424ca41ca854524d601ec3bf85170a0237cc96696ee9feb317c80e833d27863ec47e292730416283490195a12b6e54ac6838d2d292a54845798ff529de489c6a48b8f2da23b5ca408fbc9a0f5494a818f38a82f551ca0b513ba27654f48ed844911060cf41ed83aca277476ca9e888307b61124b3293f8a3b722147c488512a7a220c21a8fa523b6112440a880910ba44ec135827504e647d46a39623203a341ca9e8883110a476c21a8851089209cc42e913b04ea47d46a3901d04d62e3c5658b0918220954b558bf118a63c94bb7902b070a21fc53e8adf25ea3a8474b9311110609d413991f50102510482c8fb122654c465ef9311265e2a44b7f93e91f1e587c8df8a0d06aa555c78095a1188e5c1c9479794a623220c13990591f6244ca683c887269a5a3c8608d07227647d4442888304aa08249888517021e499c9914d079a0e21fa6b5c0ad0411341e44290c1110e220c12a8efd0d264e9c774933503925bec1cb926705be145c68352039d1e220454890512405499e44287932df60b6c93351db9f4a54d4442557daa6a22126a3c33f27f135068b581231f7235046a381ceaa83550468fcd1f2af93d1e3ce8f469f1310d4428953d1f1222148b58acb11060d04b1191db203a0f6c40c8813174a5aac6b5831d06360c5cb1c974d141a3044288850d0a022c24ba4915713f24484443900b07025844b7e95572e0e43941d98fa52a6935ae21a88512a7a204c7c488830682588c80e888522d60f6c12a95351f4a34141d98e1700f635ac93e8353038e347ca5d82eaa4fb35ac8b58acb1f1254f444183db10a2095421a888510265aac1a08819101649f4b11901d245a54d47d28d0529de41b41d996d51c2e34bc68d819715be43fc5ef807b2da2492c35c8de51822476c5d28bf118a6247c4438c450f8e47aca5886932c9a4974855954d060e2c2482989f9141a530474b90f92016347c8909611237e071caab947126865c1ca4492272b121fbc9698e08a1cb221cb278b8f22d62b2cba4912123b6402cb089557291240ac56f8f25188e314c1e083c5299629f495e90ef244e5254a818f389ad710d442896ab2a7a0d04409881910163e24442888324fa588c80e922d07b60954a9a8fa520da34141d996d51c2e34bc68d8d6b07b60ecc8b58ce319ca339c02590e5075a0b441678d731e56400473a81972056431c6b793cc9ad701ec6b586b91bca247c6b78d75069e06cc9e6888708421f1c8f594b11eea44b492e90ab2a9a0c1c73883a320a653049e5815b02ce3ff468e907f040651540634d1ba2d6)) (q (ReplayFast.packedGroup 6 0x21fc44195ef1612555c5d292a515be46fca3895b728762a9c55296c71f2e0604b0e89f92e425494a8191171dce08440af81591e82220c1f1916b286209ac7e793612f2a4acc1a08d6f26f53d06912953520a61ae428691ea9dcf45ac5658e4d23425844aab8adf237e51c4adb961d13f25c84a81952523b60684b399757110e4514912552f844202b4a9794e72dee220aa97d52f243e21fc0568ee7033a066c110905129ce220c0279059063a3d02a97d21f10fe57bca738882a96f2a9490f887f1b6a4fcca5b83412a5e440405980b1209a221aa5bd4b7232e468aa5bd4e71105465e7d295349b6b4fcc223819f1b6a465c0cf8447068e0d249fc95ef2b79465e8cb84472bde220ca5b963f27be3e94aca5197841e058468883acab2b05841d65225ac3a27e46088b8f244a5e04aca9196ad57145c82950a58f261acc852565fa3b6597a75dd21f10fe20e441a8f7f954e2a943db8f7eab23181c8ed882aacbf3c5c4155079862e41e2a97d1db104a54bca595795a3b620ba748c15f042157668b58acb141a46848df9575251e487cb8751058fee510a7b9c5811ee618a292fcacb24bd33ae3d8849909ce1532b76d0db2dd933b62248ced19d6339c69a9104ac270c24b0995d90181441644186b30f6a441422489352166476c92088872b7a3a44286851122ae20f47614e919ea2220a920c333248144163c98517220943be94794711e3643babafcce319d65562882c935212d3d8628b8513041159de28b865104113d467a88884ab7b220c0cf90ba9f1319cc335820ea52719cc336820e9b6b145c2898208a4bf547c6968e6ea823504443f51ad910e15e48d64f5d9b9a3d72755c88301a6039c7554d7b87be0eb26b6d2dd2b1135266a48d6d1af62242a97d1db2a5d4ee628b8513042154f61ed9664ac0f581c441819b21753fce8ed88850e5620ac3058ff2ac0f066cb038ced1c3e0f6ca9e83db0336581c442872b18222c2441e8bdf19d2492c34987931f4e4ee41a08c5324be2214395883d1c3e11246da92931f125d5a92fd66527d2350c104820f1f4a283428b867324be47b484b95bd2cee2fc472585291ec227e45c7974922d62b2c89091051d2e5d7c56f96d72aae4f5c8ed9223103e3744271853922ae288cb53900b14fe446c8df8e91188a51c4bca53b9910a1cac41e8e1f277211246da9292a77345ac0cd9607110a08249cd8517269a4ee441e924b0d2646c41ed88850f261a4c925872b107a387c8ed88290c16597c7ad95bd1e7609ac143825520d954f6a9e83412b223aeaa9ed53d0892351c7c7553d910a1cac41e8db5104d4ee66768ce519d20d6c99652db907a4b6c9dc56338c0e476c395885d2ead581eb038607110a2174b198f892ead36d67d38db52bf1457e43f83cd22bd350e1a083db202934d69e18f189a7334e469a81c69a7b34f46a151dba3b622147c4953d11065aac48f90c12c66221cb0282051e6558167c48885123e5aac86096051f9e58cc443872b10ba45ac8ed88512a7a220c12a84352e6a0cb4ba683db203a34147d9807b1a3e072ab9ac4352a7a220c8b597352d56430448f88851f1258cc44396051f9e4864395885d23b65d348be95ff10fe46a48b597352d56430448f88851f1258cc44396051f9e10d4a9e91db10ba220c90c872b2e9a45f49968e1d2bfe21fc0e48ee91b1e3decabe51a9abde22028bec8871106095403d807522fa0f6c8d45219a60a0e1c08c8075039a45f490c5735aa7a220c86094b724e60f6c442885d22d6476c7c496ab123e10d4b19872b2e6a4f9c4438205203a4dfc1d9532da3ea4cb470950c1a3b622147c4953d1106095448f843507b64304997929b10fe4194a45843510a254f444190c120ca45ac5658b0923b65074506974922424a6c53e8e8f2dfa5844aab970707b630444428f8904aa2e94b558bf118a6213c425891f0892110498f8bdf0e564f9c880929320ae221c623883915be3c948a4964f237e2e3ca9494892a42553c913944d28e250d48359392a9170eb4799948b067a3ec49fc913323ea5a7c9d7804b1c963cc4ad5931f010254f48ed90c1283a4a6c43f84351106095499783db110a3e24427884b1c66110484d8415061e42d41d6948b110e0f2419e8fb127f241dc73f91f500963cc4946872b0f263bf434996772d2e15e436d8dfd1f5250f43bf93e6ab57221c6f9872b0f263bf4349850d22da15e4ad55065a0ca35e49e5531faa7a45ac5658b0910a2476c860941d141a5d24890929b14fa3a3cb7e96112aae5c1c21a888304aa4cbc1ed8c11110a2e94b558c53263e2bcc57a975f2d624b549f695fd0c36185c0f9956d1dda3cc48369251008a0c5c280933d29de532c9aa89f9188a0e2c84a92bd171e3f2a98fc0812a7a476c86084351106095499783db1f125aac98f92551f3a048c6a08fb9033a0e4c6a2838d2c613e7621a88512a7a220c12a888523b60f6c860932f283a3bb4b558f891612283494d8a7d263e3ec48b58acb2e92448474796fd2c22555cb838c11174a314c7ce844927b63ccc95b820b274a47d4622935524e6012cb948ecd1e622b7c6b491bf28e25b448e195b7244e103ca909697266e3baa7cec8850e562144a9e91db283a283444183db18223e245d296ab086a44049f38f9d110e0ecc4fc9347298a439292ac4352a7a220c12a932f23b6) (ReplayFast.packedGroup 6 0x5746ae88e9e9c2346fcb8f5799af323a7a702ce051c2238326a9cd530756351abafcce92ebd3a7e74f8f6322555a8e8ed96a29d57035c7555295a52a55d2675c66f19d540268b590089fd7476c7f555b591ca56d2bbad16b2ee942968528884acef1124b3b5535aa6a2212904d16b24114bee0cd92faa89f45aca275503aa065e3a737ce6f2a4d5ce68b597389c9339244424f6bac225bf47b5520394fa480a74fce9f1ec643d27d9c3db04aa3eccb2254d7910a144c3958d109dc3039c0748ee09c1b3834a6b4dad82960ed2b89ce4b0922451a6accd5910fd3d8e7b19713110a1acc4414e2b9102128c337971b1e1a160ca4e4f63ae263e942238f62ae275c4c442819f1c56111c3c995352cee425ab89d16b110a0cec7158447121e1ed444197131b5a1e4c956938110223d8c139827524165a3cb96520b88565c4c442819f0676111c204920b290e3ac4165887f1c3e3a2c996888101064a0cb1292e09b5b22143da888304d6111c7b153fb87be405289fd13f27f5497e913925ea70b220c25187b5270a42dc6f48dacab0b220c1ed9584a0130d7c1b0823923ea40247094d4b91060f8c6a55103aeda440a88ac88320462e8c5c78bf129124454a268f4f247950ce442943310ba42ec440905110fe50cc49a94eb22d611245528793243e42ec440905110fe50cc9f9844924f20f14b88904d075e0ed4441939b1ea65e2c7c8521f910e487c41e95bd067620847c7968f02924fd4978972ca43f50cc9f989350892221c90f91130f8a1f1c40f88132dbe42ec440905110fe50cc909916b0892595c552939b11063e3c78c81490336581c84f941325264fc471d96bcadbf08240cd8f1911061e4cbd25113a43e221c41e879321762204828887f28664fcc49a9113154e2a94b6f921322d61124b2b8ec32736220c7c78f1928260f6c0a483cb0336581c84f966526464a4c9f896fb1c763e9420782db23b6529c8f690792e9e434290fc887107a4fcc1a08ec301664f0a761d4332166476c76150bba866112485d921f1f5e068410480b301624f0a90fc88510ba50ca7d7cfaf110a42ec1a0921f10fe4a7ca75943308922a940cf819b033a217442b8859126a476c414883d110e5c0c19988831f623f7c0b0820a9f5f50cc2248209016202cc44290bb068241347d791db110e20f47614fdf954a2a9c2f9883d106a221c4498fdf1e163d5c3d690d51f4a5cea85dd4332176217444250bb910a50cc22490bb19ca339c9fc91db0166082c55281610342487c43f94eb154e5b1c9f985f310ae2164b5283b51106492c3da87931b86510a85dd0bb03362a94a198449041e056484f8ee9110a4a8c8af921f10fe50ccb2b943b29d62a9c55296c70336221449a8e1f110e1fdc3c9883d1dfa533cb538d9f103e3864262928aa1772214a1984492ab238848af93f3243e21fc49a96a511061e4caef97a4a2bf4fcc8af90bb286611248ed81a122be5414552816127e62a9c90f887f0be650ecb6394eb2e060ed41d6888324963e94442885710b21ed43c98dc31fc142eea1984492e0642ec4414dc39b861374a005505a86611249f9820b110a5c0c9cd8882a2bf50cc2248aa503363b240ac820ea9d750cc22494eb22be414480d8880a9d750cc442885d27e6112475a94eb2a0a3f32a75d4330892220482892b910fd4fcea19844919d25d7aa82d43308922a94059950502be082aa19d4332b7a22149f994eb2866220c6da888120a221fc8b591ef2426595c6e6888724f20f14359911b0682413490a8fcf27b9373641e93f32866220c44291db220220ac6e687c51fe5446e442887f110e506c88d94bf1c961e4cab98e191c4a35647e792010d2a5cf2a75d433110636d44409051154e2a942f085e729d6067c8ed81a127e64f1c4428839106a3e1c85254eba9d61cac44254eb833e476ca758341033a066c0d0887f2caa20ac443811b078a5be48718d4d248150ce6da888120a221fca19819b033a4164a1c96552216221aa19d433110a111cb628f611a223d8aa19d6c51b6a2204828887f22d62214a1991db2d8a221441e882f0f8a54d435c965ea867221c08d927928663f3c90a8d252a5d50cea9a86b70d72597ab62c72b110954be8268d58acab067cb2a541b810245ac43f88871f6a105c904944f2df13fae8ab8feaacab06848ed97569c931ed492e8e48a9d706848ed8fd0a96f145c289820aa99f221c3478127067e45dc9bd94cf268536d6442921f10fe2a949f98db5296e53ac8ed93dd2b06373430595f8a9d753ac67b965529ce506ca978a0d234245ac5658e4d243e21fc44195ef16125bf4b6296112aae2e94a199207154e2a94b63956d1b6a4fcca1d8f97107a20e441a8f7f2d56587495289f915be5c8495e95c12a4a540c88b922504923b9c1358e911e5953aea7393f329d6145c82993f3296e487c552887f1b6a3aecbca91db2b06373430595f8a9d72e9490f887f29d63664a0d952f141a46848b58acb1c9a220caf78b092dfa4444985965729de2a9c55296c72caa55b4a5b8445088236d49f991db1e8250c444193f322d62a9490f887f1b6a52dc2208445154e5b1cb2a956d2a5e2834985965729de2e94a758d99283646845658e4d2bde2c24b7e91111e82243c6888f3b02be398aa18c2110342560c41c88351efd3d068b58acb283639348d09611243e)))) (q (q (q (ReplayFast.packedGroup 6 0x5ccc58494ef28e256247085091910a02b4840879321220884023924d2d9e432c4418fa524e60c741f196f71ca942465c788852e662c2456f909114fa4bd47508e9722d62b2c8908f332b1a221c93c8c4729ae3044b7f91bf2612555c9eb911920464c64947919f299144666738ce519c63f127b3c449256d53266728ce318a63c94a909227200e2e8ca4a827500920c74a648f67088257f2848d16b1e665634443927924b6220ca5196cf2dfe2e8c8118b8f110a5ccc5848adf1d423a5c8888acb224200bc1e28c11015a311c4438c531e4a424488c56cf910a4934a735119a2d62b2c56f91bf2612555c88c509181024242ac6c8852e66339c6728e1b19c602b484091db107a4f841108881152247ac22493db034258346c08c5306823f1478c958d089220f40568271006244d4b679551261e1a4cad4558d8d664d34ac6887f14fe49e40178c45110a5ccc584916b15963934a1992f52de24c24aab977d1746220c41e8c1121022b7c5c7911520464c3c34986b32cd252249c48ea72dea4b749139289220654849d890e12f0e47a2ac6d58d0fee5bba8f5c83d210247ac6c6965e9e673ccca4d8275250e21fc02490991c96339470d8ce32102476c44293171dfe0f6c9de94ab2c965a82a55c275009233946718887295645a422494c89dff1e4c34386b71dfd4c5e3c986090c163c5c7bd86871dff3bfc36e560da102476c41e92db0f8e3602799c8831e66220405688852c1a13843ab931722d2338c4419153015a11249ed885710b235ec0d091ceac1b338c4418f332c1a22148a98edb276e220c71a844922d138d6441960d1db622143d797330ce63ccc4408ce719ca386c8ed93f91af606849328dd118a638d477c8e15293a1a6c6d24e35910645a44429733161245ac5658f33152239344fc91432612555cbbe8adf237e476c44187af2c1a19cc4408d7b1c6a339467393f9015a409c112821910ae4adc1d6962d07a646f401890fb1d0e0f240628e17037606c4185935120c60c0491f51bd910a5ccc5848c111746220c8408b8f20465094b9786b321b652249039747237a51c44438c47228e5a8a8e7c8830f5e5ccc8ed86b3239e5bb47905317910622143d7973323b63e9479091691d7e11249ed885710b216040d09316a2a742048ed93bd0652454c44353b7910a220c3d78881015a42048ed8fa5276e45a49ed885710b2068493290db1e421a6c92e56a3a44e3c948194da59b4a5a8ab06c0ad110a5ccc105844922d13cce7998047044202b418e827524e60f8cb7b8e172c1a3db2799c8832c1b221492691689df750643fb8efb1c295d360cd8208a28f392c28f9146ab233c5cbab4fd1a102476cb2a967329413e0e1948f82a7c34204108820b08925952a6bc0ad088a0894105551183424f6a840c72b1109519e4429733161245ac565969b28ce50ccb8393d921cf3d144fc92949e37525478d90e6ac671d1c39e8d80aef3123cbbc533b910e046c99d4f7d9efa5d42b99d7332c66221a881d1031b264202ac0c8870fee20f43c991b12b02544470c4fab91060f6c12a8faaae675ccc42e94d706524f841e2888307b60eca9f0c51310ba4f847e8888110fe1664289885d0e56564441a883922d60ca44418d1107b60ecc3c9974d2c1a561479992c7040a38143db937f1e4e3bdc71d92ca9e67217439585131106344479955efaeae3dba9afd20926bd3f467e895ef2d013f46b998882ad035a0443f860723b6217439596331fa21e4c9568887068239ac7d291b299ef33dc6798887047e5c5295fc44910ba4afabc2d7852b8252b48794e9f9e964092706d28929b13d8e7b18e0cac673d8cb1955919ec656427f5cf631fd5581e7b19606a5b73d8c96d565f9ec6597abcdcf632f3544667b19118a7fb3d8c9fe50339ec640caaf3cf632bcd5ba67b196e89eab3d8c7aa4f399ec63ce2a90cf632a415d5e7b19756ac973d8cb2551eb9ec647aa9e3cf63278d4f767b193dca2033d8c8804fed9ec63de48ed8fec9fa33d8c7e84d819ec620a2893cf631049532e7b1882aac37220cafe961b299559b66a6966c9cf74ec473d91e9a3d2449c6c08e9ea5bb2b2c8df92dd1aae2bcc57a96572426529a7a5c27319d9564e5d28acb15225a6c5f895931e02441cb8390451e9641ac6b64d279a4e3ca2a96d489159654b46ab8f291c61381e703900f1cf23a7a9bbd37711055c7e56591bf2e3e497a696cacb251234b4a6f5721ae924484b0896d71e36402a968d16b15964b42887d10f20d95c3e56f8acb2e1e5c82af1cb8f10fe489c8038ba5292a578c8515203a40621fab90ca0d292a3c6cb904fb3865210cc7d952c5832e112496255db9e76576cb8b50419c9612448205571aae2553a895cbf129ea474a7c0d6ad1f01351e94494d8a1032fc4bb69080ab17562c4fc54499e9651247c05551851a554289ac081061a032a976c88710fe4bb4224967aa5db221c43f95351f4a596abc3cbf1110653fcbc38bf525d93c765d195b71822220c5c7902322d23c72708d1d31edf4ec488e9123988e221c6298f2522453c7678e9798a5a329f443f92d11ede38427cdcacb29de3e6c89a50678a42419aaedc883054a576ab7ed6fd1ed6408c8884e0da41a06848ed9756a5bb4b74a19952aaba334e4aea8ef6af332e8c5c791151c624e24bcc5123a2465742bccd1232f31) (ReplayFast.packedGroup 6 0x46484481ef19e233e4ae99305033a066cbba84490652426c0409733015a3a24845908d24960eec34a94d725fe49bc06580c71fd23c644415775a2d6361c04095d51a7a34e408c908903de33c467c95d32eea426c98281a12e6602b484091db2ce6532c744908b1e6e590492583bb23ea535c97f923324de3d1c06580c72e2633ec67e8fe90db6220c9c583191ddd451603a9304a203559487952bb8c12182ca4e908121664aeaa88c83d2102476c6c0951122013cce056822127c1361e6c38f33228a58747558ee1110e20f436586c10da61b4437e9331110e20f44429733110202b4865935923d61124ba68d6b22ae3874ba895a89ad75ccc84091db1b0206846b550cbabbe2214443934d2e6602b484090cb220256042248fef2e9a3df2998c87f266251f43e390ca9dc3220c153826b26ed432e84087c52f493aae75584492102361cb0e86c10da2432a755cd87110a5ccc056974d0652525ebaf93b2ac3b2214b99961d292e3aac7708eab1b0e525ca5f88852c3a1acc3c99733015a42048b581a10c12182c108832919ee1a4c9a687f72cde440481e95b30dce5bbc22484891cfe03b475980d7019e54dc78b9151061a0c446a48f85265533dea4b961d1b0e02b419488852e6633dc7598f4524523a1a770cf4523b642046c0883d1f9e361c1e180ad065248a47708e869d57361cb0e94971d560d0444297331ee248a47a2961ca4530f0c0568cf71d6648a49d194a106160c448fd950b04213dc6b0e8eab1e8a361c0568e8719ee3aca755c8850f2642043e387c52f49525e442961d0f26420444394970f8e1f14bd25497910a221c41e80ad2102476c6c090b322015876442961d292e361c441826b015a3aac7b8964f110d3dc6304860b1ef609ac840883d269a3a1cb37887f079a42cc7b893dcac3b525c6c3888304d62214056908123b658746c3964f11055876443883d269a560c6c08e671d560a3414780caa92f2214b9980ad1b0e220c9f0964f110d45166c380ad2102476c11088852e66493410893e12ce6221c8a28885249a539a8a2d14511055ba662996e8a40f45ac1ae835b0391365e5d28883171e365c90394969b0f3ccc6c391f52c3a112444297331ad5361e6c3888706662214b999701015a58747c88f3327d2311c22494d70416086481288852e66221c1998b09171e45ac5658a912d363a5c7268f9114fa4bd4b7f93092aae4f5c56f91bf0f2630447d282731aa235344418ba320464c64b349489251e489c6a38d2d1ace47c474e949529fe5e048798f6e9acf220c8118449110e311c60883b52942314c6b38f25070640cc0408417213638fc93782e0a04b3d5c1d79025110a5ccc5848b8f22d62b2c548969b1d2e393453e92f52dfe4c24aab93d715be46fc3c98c110d66408c98c91f1251e3a748cf9495200e314c7929165206540961ed8882a7d3221c05688852e6611245848b8f22d62b2c548969b1d2e39346088adf27d240948fb8e9f078a046ca6b8fb519da0ccc4418ba3076a2f7c6a6938f2946558c99d91112dfe423c0d991bf2612538c579956128e2567cab28f8121e63dba7c8c4492e6621fc7c883c519da0cccb364d87ac3a112444287932e663ccc056908123b620f46c39701110219bc41e80ad110a5cccb0e84492e9a1e4c84091db28324a0c86e87f7269a1a4c3c99733015a06843058211234a3dec06c96eea1bb3604b0687c51c3a143472d8e3b21ba5e94840883d23b636041a087f70d2602b4441831d04aa0f6c82c906d07663bdc1aa910f20821b6c8d68fa89b0f21fc85990251d3e360471088830f8e5e9274fc4492e663a7ab0ed0812c3a47ac6c38d852bf1587644388852e662c2456f916b15965c04b0e91bf2b0a51c48358b8f15225a6c74b8e4d2612555c9eb8f33243a221c4429733161245ac565970115223934b0e93092aae2b7c8df8b8f1e66539c4418ba526be52245ef8f28a43b487444288810f26484290ecbf123a6487488a8fed289148766088f6ea423221484090cb26c65c749085585ab0a48746778b8f110a5ccc584916b15965c045488e4d2c3a4c24aab919f110e5a6c74b93d715be46fc440879318223ccc84094e72196220c5d286b726be2f7c7c08f291ede44acb8e8e98ab0b2e3c4429733161245ac565970115223934b0e93092aae467c62388872d363a5c9eb8c111e6642f4a73958511062e94a89935f244e314c8194feda6be2f7aac2c8850f264204a7390cb11063e9418e9584ac3b220444287932102476c8a189f90cde493cb0e85012bf214fc7ae8feca6bf02049af5701910a4934a738f33110a5ccc05682212e0259d2799cf331d6633940238f6d110a4934a734f6d910609d41f1831d1ed933966738ce519c63f148b58acb15225a6c7998eb32bee2e3c442973316123a5ca6b86b31c9a220407390bd01de03a470d8adf1fa211248f58f11110e311c8df930924f2544caab951b27ae51c48cf916924b6314c78e5169a2d6386c8f58887188e30448b48b8f15962b7c98c94c89fa32214b998f33015a036410555f7a6da034cafb9733110957de05694d7041608449f084490882221cafb83c3047e3f42799c0ad1e66563444392792122456ca839637006244d45ef8bf129ea45ac5658a911c9a2214b998b091746220ca5196ff2dfa4114984955715be46fc6088cf729ea)) (q (ReplayFast.packedGroup 6 0x221c7928c53188e532c5c78a9115be45ac5658a0d2dce46fcb998b092e924484984955728ce304453e92032b42467c9ae974329ce48445d292271a5a3ce29aeca911b0e283453e95a12102476cbab8b8f110a5ccc584916b15965d2489096e72612555c56f91bf182250cc9ae89f91e8a3f0c4418ba52b2654b47b7535d971e361c506916b15962214b998b0924065d2489096e72612555cb56919f15be3c0453e8a91237e519c608970f26ba401c87994d91edd4d766c38a0d22d650cc56f92951e364d72805d16b15962b7c6c38a0d2e422e944418d272aae402ca4493952cc655c2693cba5110645ac5658d87141a5d248908adf237e4c2469353dbae1e5492b15cf572c56221a922d60d110d597684091db2cba3602b15d08123b620f4b158d809b0f2214b9980ad1b0e42048ed92451f9e4f6c35c86b71e2e560c10453db815a361c9ed95349b0f2b7c8b58acb1b0e4fb487f973316125c545c78e97248a3f3c67a8cf1210250cc8ed81a1299636049268a911c9a5b5caab93d726d6220c5d1902329123044a5196f1237e51c491392891c4e105c4438c452aa61f143e38c532f324974a124e279b0e33c467a924521023f3c8ed81a12e2a2e3c56f916b15964fb487f973316123a5ca65924d15223934b6b955727ae4dac441902317465224608943329465bc48df9471244e4a2470686b32b06389c5ef87932aca43cc9d8911d2dd2566ca7f94952a564c64b348a7f1d5e1a5434992372e794dae8ed9081248a3f3c0d08d810682560c0ce819b1e31447e879911f26d63d52b8ad7332e2a220c135949b1b0e02b41ed9367042206748fa93c304a23a0c1509622a6cf5c5407180e126cd5c569228fcf2e66361c67a8cf12102476cb8a97331b0e02b4a8883412baa4f84b998b0922d6361c9f68adf15963ccc5488e4d2dae555c87f9107015a544476e8cf119ea554c1a087c50f8e450c8f584491a864494922840f17be47cc53e92f52dfe46fca389759289222049fd8d71180210346228d7f18a6389c60895e72f364ec46c891d32e5e2fc29f0d3e1079211041d7975f1d694f866c380ad2a220d04b9993e104323ccc4408edd29ae3a1c056973327c20864a6b93911b0e3b749228fcf2102476c1ef83db07a6589c9a88fbd1b0e02b4a8883412baa5ccc9f086730f8e1f1479988811dba491408c8357278e166c25093591f2643140638e3b2c1e44a29e3d1eb1c2a112470e93b29f7b31147de91f3006e11249e380c5257647aa7decba32e662c248b58d8727da2b7c5658f3315223934b6b955714fa4bd4b7f91bf28e256dc87f9107224a22046788cf52aa6314c6088fbd2d125484ba295249f7b02b49a680c69d0f405422491eb26b2361c1a095d5015a3a1c0768fbd07663ad403a95b2ae2b221cb8a841725f60ca434a949708924f1c304860b293a45341458289255a4d1428e901eaf375ccc584916b1b0e4fb456f8acb1e6629f497a96ff237e51c44408cf119ea554c62993892bce5e6c9d88bf12a4e5a24bd15143a48a45ac2078bdf081a31146c38d7f15be2b2c9f690ff15223934b6b97331612555c883888118a61af49ac89f9228646fca3893d91822588cbac94492bce4ec4a9394952ace47cc2248e48aa4f43ccb1195269d0f4d347435745a6325252922c0ad248a0d041949511110d491692297331b0e389c840916b23b65d144438f33110234f46c38edd22d6361cba2888721024c1456f916b1596361c9f690ff2e665d144438f3315223934b6b8b092aae441c4408cf119ea554c6228c53248a451405684492e9a47cc53e92f52dfe46fca3893d92822386c9ac8e1313f242c4608956717be5254ae094ad2892579c9d890f32a4e0f6c9a695d0a8235ccc584916b1b0e4fb456f8acb2e8a221c799844923e629f497a96ff237e51c4440941928224414b9980ad26da03849f0510587925ccc584916b1b0e4fb456f8acb2e8a221c7998a911c9a5b5caab90ff220e4f648a280ad2e9a3ad4a9b91f319e233d4aa98c4518a6384c71090b1182238545ef910507b60f64bac93e128920864af3955f276243cc8e9952717e2525477c90a2a20b361cba28887269a5742a08d7331b0e11248a280ad2e9a3ad495b5305acaa4d349824d3d8f261a4c359934d260a34f40d0965510b2215ca0891052d4e477cb0690db09b64992aeac19b25f9504643f811528215d166c3914502325d141c392fb110257546aa83c31d6a0dbc8048e1b1ece47aa6aac83d248a361c71380ad210245ac8ed87930d664d349828d55034259549328d811f221f143e391052d4e460aaeacadf22d62b2c6c393ed21fe2a4472696d72e662c24aab9107070e04649228cf519e2389c84091db188e57549ff8d5920be42348458bdf171e1a5492590a90f26408c9eb94531b2227e47cb92d12ace578c7c094952a3e5e1488f9123227e56e4a7f8bf523fa46645f852459b0e451467a8cf1015a220c1ed8255248a361c0568d370682544269bc88307b64d34ae85245910e4ffc08c92452c9e0e1c97d832910fe34dc1be9059211a422c8a48d390f2610c49bb93470d2a492c1e0923325fe4e2c6b186db1c96124406255d1a2d657428a2d16b033a4512b11c26b04aa0f6cb1183b31f4610942188fbd262a351469b8ef6a1bf0f6c86f4d3983de4c52aead16b1b0e0204aea8d3d1a72) (ReplayFast.packedGroup 6 0x3e4471090b31e2e520c941887ea1673e445488d87141a520c53e916b15962214b998b09240621fc859883d17be539c9ae826b2072112456f96e7237e5d2489093092aae519c440866f18224204a1991db1b02314c1a08e672c9e0f6c12895370792311496d924f2e36396c4fc8ba51c765c3cadb95892a4a39bca03944920664ff421897652c3644e296dd1db11025064442928325b53e4641e94e726ba09ac22483db1f220684b2e4f91910a539c85996072e6611249fc5483a9ce4d74135844907b6520a859d35d110a539c13590b303421124b9983db2cca42c49fc50b3a6ba09ac1ed94e7089220f4b2e54e7a48a221c9ae94e72c9e220a9aeca9115be45ac5658d87141a5b9c8df88852e662c24ba491212612555ca338881182250cc5c7935d10fe29fcad090b31f22220c3c9941b1f22220c9ae887f110a5ccc41e9279110a45ac9a68f9111064d7443f908125ba3d8c20b92091e96513cb7c52dd988a22143c98d87141a5b9c440916b15be5ccc5848a9126ba29fcad092dd171e42cc9138acb2e9244849849557233e50cca9591bf28ce19bc60891db18a638345dc8bbb2eba5d6c6cd8d992d624bac38d953f2a1e5254a8194d91e72579c27392112762216442b90f31ee6383cbc094212b1644e2706cc531b0e2834b73888122d62b7c442973316122a449ae8a7f2b424b745c790b3244e2b2cba491212612555c8cf94332a5646fca338c111c1a525478d92d513f257d4280924f2a425c74a8e4e0d9822361c50696e7110245ac56f88852e662c24548935d14fe568496e8b8f2166489c565974922424c24aab919f237e519c70693892512314c3c994331bce5e0487993b123d2579ca8b8f7718be3184bb284e724220e5c3f6885910ae388c9d090f12cc227e293cd607248a11247a5975f27f241640d083db2cb9506e443941b24f22f7cb888d2728921124908952d1edd491644295350d7247aab88d75f2e213e466c38881110a4d74337971b1f2142ce4428d8711024d743378ba52e363e46442908129ce4e6c7a88f9121661444922535d91022214941935d0f265dbc304860b1e2e207c7bd86872806477c6f48ba50dde2e8a6f4c8852e662c248b58acb1b0e2834ba491212dce4c24aab8b8f15be46fc9ae88570f265dbc304860b1ef622049418f170d0e477c40f94031bd2216471c9471233e363462388871522519c60892272bc22214b998b0915be45ac5658d87141a5b9c8df935d10ae1e4cbb786090c163dec44092831e2e1a1c8ef881f280637a442c8e3928e22e3c913974922424c24aab919f1b1a221c0d09081101e4ac481e82591c4211245489467292629f478095a1292a34b4a6c8887110a5ccc5848c111b0e28348b5943315be3dbc19483db21e6440c7d1978120e627e497b55e19106408caf08c5325123c9479c576faede4404442935d08925ccc9cd8208aedf220c5d291011b1a221c9ae8449171e2a4456f916b1596361c50696e7237e2214b998b092e924484984955728ce3044a44976f14fa480cad092271a5a53647b790f32e3e2f7c7f19194a9272214b999492a32b2214b99808124124fe2880cd8d110e4d7422491011b1a311c44388850f264d742248d8711022e3c5488adf22d62b2c50696e7237e5ccc584974922424c24aab94670cde3044a1991db232a220c5d187b50d663d14a4489f918a63c942519023252a489ca908fd923ca364c8f0510197be46545488adf22d62b2c6c38a0d2dce46fc442973316125d2489093092aae519c69394491b1a3044a1988831e8a27e47b792952201364e44286b32102361c7a887930cde476c6c9848f1d7e5de437185350d0e58cc7ae8f64a32b06740cd83db23293636442879326ba112444092832102476c41e94191b1a3c5c70a97a51b02387444183411e5e066c78c4f2fa102361c4409419110a1e4c6c697a511064a0c78b8255107a476c6c083411c2a396c71d83db06f25ccc584916b15962834ba491212dce4c24aab8b8f1e5e467c5d292270cde138c6e8925d22da50849448a9115be46fca338e0d249e27e4629934d0fee4d7442b88590892304484f82731e960eccb8792071c0d427e840883d23b636041a08885269a1a4c3c997332cba4fe47d29607213e48248d592712685381e6f38c452f024e2487993fd2762579c70393a1258233aca8b4d8d910222149ae844925065ccc6c68e212c1a0684989888526ba215c99287f70d6e5d1c6f488591c72361c44092831b1a58340d08fe513f21e4c8d587c51c425ccc584916b15962834ba491212dce4c24aab8b8f1e5e467c349883d08922a4456f91bf28ce30448d88e192b4a49fc9799495200e34b4a6c8c531cf62214b998b09292a2e3c6c38a0d22d62b2ca198adf29fe3fec3778d969cf75e048798e7b110a1adc3c98c112102545c8f690b2a627581c9fc4d979b2e29f498993f8a36302044429733236248249fc4f2f910250643fb935d1b0e22149418adf22d62b2c50696e7237e19bc548973316124204a199471252a27e47f284910f3a140478b8e1509c63cbcabf852526ae3cd43bd92489a4f2e3c4429733161245ac5658d87141a5d2489096e72612555c56f91bf152250cc69390e72d594d76840935d0c12182cafc535da102476c89397570682221c9ae83c51e7a54d29aecd871102221484091db2eae))) (q (q (ReplayFast.packedGroup 6 0x43bc441972113f2540ca199155110a5c844fc9757089243bc4418f912e663d2cb829559021e45da6abd2092c0d50ce442879d1f225ccc5848d87141a42048b58acb2866476c56f887f14fa1fdc2488e8f237e355ca3895a125aa4fb454994190c16138c72d90670b7a16fc7e45419a83222149418f9111060f8ca5b90811ef63bec84b826b2bb5540eb9089f92eae43bc441950322aa43bc4418f91110a5ccc2248f4b2e0a55640879176aa075c844fc9757089222143ce8f9121de220c1f18ba522d64d34a5b973316122b2c6c38a0d2e924484840943323b621fc53e87f71d1e4c24aab95b72a0620f4349924f2bbe3dec8d28f5b2cde459c1358f3b054e36047cf8d4b26c2395c0d096e3259e3e6c0b7968caeaf22143ce94b72102476cbab902f1ef23c5ab90d0ef174a220c44297331612361c506916b15962b7cb9095572bb256dcac48bdf248a5c3c8aa9158ae1f2214b998b0922d62b2c56f8d87141a5c84aab90ef174a57649228449107a56dca818f9111060f8ca5b908123b621fcb8795df15264a0c9448b8f22ce09ac6c083b10c163c5cb688f5b207e4c92944ca7d10fe2214b998b0922d62b2c56f8d87141a5c84aab95b7244e4a24696975d1b325d8a8acc4491f222214b99916b22b255147a58b8f2e0a590c91394fd044645ec94455d9a1de220c7c888852e662c246c38adf2bb240dc5498a7d14fe4a0c8aa8dad089247aa6d6c8852e663e44baf8d87206e29fc5848adf2bb22a4c9418a7d21de220c1f193c323d63d2c69a8dad2e0a45da8aacf91016600bc8aa50efa96e42047a85037910a5ccc5848d87141a45ac5658adf206e43baa5bc8852e66145c2868511296e08242248ea1110e20f47f54ea19f222214b998517296e08242248adf1b0e2834ba48ea122d62b2c28089f92e422c24aab9107121e1434608908123b648345ef95f9214a54d430488832e0e3e9477293b9088a11041949127268e2e3c33982171b92402c727944917e253ecaf74ee59f223e941ee8ee4a41b2214b998b0922d62b2c56f8d87141a14044fc97212aae5d247509107296e483453e903721de4f64040903d1f22145c10484490a2247ac6238f25121e1434608908123b657e4852860911062e949dc84450882449c62994592b6e19cc10b8dc9171e4cdc7279521a44e5482a5bd4b724a63e94a9a5253910a145c7c88d870a1a06848ed9081296e066c0ce9253110a5ccc584916b15962b7c6c38a0d0a0227e4b909557033606740d091db210252dcb2a88871f220f7475a8b8f28ae29f481b90ef233e5d24750910727ae3c946298c47224e532c4878c111c4249746e48835107242945d2922722ca40ca929ce1324a65ccc584916b15962b7c506850113f25c84aab9655110e0f7475a8b8f28ae29f481b90ef233e59cc1d983bb075a07fc220844525da39f4ba48ea1220e4f5c7928c53188e449ca65890f0f263c7441a95f91072429402593af1b9637246e38ba51c96489c83a94ad0e8e09546d986db26c248ac8a48d61282a385c44880f103e24e62a56cc1120672f7c81994ad17722eec9758f390e364d6c7274eb59d6a3b92a5bc1a1110a14442868449296e44947ab960d110d449689288852e662c248b58acb15be361c506850113f25c84aab97491d42441c7c89077152657649ec8449034230445c79023233e3dbc2248f91033a066c1f181a120b258aa7b7cba3244e4a24a6c8f6f110a1444286960c9edf221c7b788852e662c248b58acb15be361c506850113f25c84aab8f912bb22e3c8cf90231746489c94490f32a8e53fcb3d970e9eaf066c0ce8eb51f223d5c9d9816d26da4132892cf91089206740cd81a1110641641f1962aa0ef11244428f91296e06740cd81a102e241dc44190592c5541de2248d87110a3e44a5b81710a2e41dc0ce819b03422b7c50697491d4245ac565850113f25c84b998b092aae441c60884a3224a22140d085110a1a5832892c887188e5c0c7ab8ba3224a3ad45c7902329125e64224967b1f215e6653e903721de489c9448f2518a65e647278e510b863c1a7c8c8851b0e22043378f9111065c6c8c28887293a1444a7381a12c19539ea4e94e72cee2212a4ed185188a221ca4e8f9117462214b998b0922d62b2c6c38a0d2e924484b7393092aae539c9ae8449110647048fa92b9240656dc43f923918a61ed444084a310ae21645488adf237e519c3378c11210236e498391b5212e508429393a113f24f6ca905185a93a3e4444191c11b0e2204251866f110a539c9ae844923ea4ae443f91850f6a215c42c908123b60f0c9e794cd245e373c7ea90b70eee49748248fd91b7a37744078752a93b2214a73935d08923e444418d8723ea4ae443f88810cde5c6ca4e8e2b283248ec44351f5910a5ccca73935d04de112413891f527f22214a7397331f22220c6c391c126ba09bc13891f51aa63e943da8449110219bcba6851727f653328e0cd8711023e4444184a3110a539c224935d0cde5cccbaf91c11f4a3ad4ada819b067e59dc9fd8f0ca3832214a738d87110219bc7c888832e36128c224935d2e664ae443f8597238252747109019110222146c3866f1f22220cb8d94e726ba112495c887f256e0f0c443859b0342583280cd67727f20cfc80c8f0d9e1a16049c24f91a9ce11249ae8f912296221a7c8c8851102) (ReplayFast.packedGroup 5 0xa3c14395a91b6203047d58e590cde58eab32d39b110654d49fc826b08920f6cb3290b11f614ae69cd88832a6a4fe4135844925714fe6a5b93f919d24e6c44193bf2a794fe6a5b939b110654f49fc913120b14fe69fc953d110e52dcb9995350892065c9cd8883041e09d48b581d503ba40f403a9059209a3b229fcd4b72736220ca9a953d04e65ccc22481972c0e4fe2a9ed5352736220c224953d296e4824a9a91311f624e6c4418ce7089234d2904d209110e581c676887f2736220c44395352c0e37cc70e8fb119ce112469a4fb1a96e54d422497331f623d4a676d4b72a6a1124b99819719d94826904939b1f06220a904d39b11064824a5b939b110654d41ed96c1188e3c945c78ba52e6645ac95f8a0d258a2b2c58483c52406489c5488e4d23425844aab94891ed62f7ca6e94492e72547c629911eae7352dc9cd88832e7233c485e539ba96e5ccca9a844927363d4a904d4b72e66020490495350892065c7f193f899db33b49fc51dba96e54d4b9984490a2e3d4aa9ad5350e561acc8ed4cf1a96e33c47d951dba96e476c443902b1105476e35c86b723b65642b60d34d296e065c8b596c1240e0ecaa5bd4b721023d446ab88871f222214b998e8b1b0e1124baf97029b0f355c44394b71b0e4d8c7c883e3065209548a488852102414c3da8ba50f6e3c946298c472e662c24608916b15962834ba4912115be1e4c68892af28b246ec7bc965b1f562e3c22284412cbe29f4afe883510723a3cb6b9529237e3dacaab94712a413d467a88882aa435224a904d579f2252dc44297332102355caac9323248a220c2248fcf107a52caaacd607107a3d44922888308920f8ca59975f2ab241647a583b12c5621fc304860b1be63d6c14396ba9f9f4c8c5d288852e662c248b58acb1b0e2834ba49121248a3f3c441915514fa3a3c9849557206e56dc7b5887f0fee3e44224975f1aae43bca5b90811a6a4f0c70f819b22ee406c9518f891dd22e3c91394d918a63bf44428c45182245ac8ed92232bce4ec4bb684e723ca376c40f880f21713bf641e86930f263bf48d58e4524c2207c7f89296a06f49147e793231106455453e9037286627e2991d4b721023d428aac8852e661124baf91551e964c8c7094fcfa96e42047a8924508923f3c44194b31f220f8c20a88852e665d7c6ab934d278634d495190152c8e066c8bb917925fa049c10794fd10fe088c3498793274e36849bd93431c960e5cb0995d6a9673e441f188852e6602cc13a94b32cb9355e9228885269a355c7c894b72e664204224975f2e063d4444150ef910a4d347c8973321de220cb90924508925d7c6ab9702ae43)) (q (ReplayFast.packedGroup 1 0x3e9cb999607257221fc962888125064d349fc939b1106593caef8fb1296e4e6c44182552a6a0f6c3c993f904d65ccc96288811c42437c8ed8e15051a) (ReplayFast.packedGroup 0 0x110a4fe49cd8883296e593c44354b7a96e54d4b328693107a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8044000202000008000008000000000000880048000001820040020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8044000202000008000008000000000000880048000001820040020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8044000202000008000008000000000000880048000001820040020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 53, 59, 60, 87, 90, 103, 107, 159, 183, 205, 213, 230, 234, 243] 0x8044000202000008000008000000000000880048000001820040020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
