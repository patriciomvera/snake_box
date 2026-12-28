import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1b62744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x13683c)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe3dc037e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x149e8c288)) (leaf 0x1f63cc718b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xc9d8c240)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13466127c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xff5f725e)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1646c1580)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb9d6c236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x125643274)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf0dda256)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1576a7290)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13ee76282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10ae0e264)) (leaf 0x1a23346584d)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1736df2a0)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 4 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1388c0)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x14f69752c)) (leaf 0x1fa3d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd1d9c244)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x1408d0)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x131832)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14e86c)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xc2d7e23c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12ce52278)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf95eb25a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15e6b5294)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x144e82502)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x110619430)) (leaf 0x1a233c4784f)) (.fork (.fork (leaf 0x117197) (leaf 0x17d6f32a6)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨⟨(bitC h 10 1 5 (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c678cb)) (.fork (leaf 0x1422744d895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13783e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe6dc6250)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14ce9228a)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcdd94242)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd619431823) (leaf 0x136e664ca)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1025fd260)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d8ea)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x11d88a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x128e4a276)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x15aeae292)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdc5b124a)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x10de14266)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)) (leaf 0xd219c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb5d64234)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12163b272)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xed5d3254)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x15369f28e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xd55a3246)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13be70280)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1328b4)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x16eed629e)) (leaf 0x1622bc1882f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc658523e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x130e5a27a)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xfc5f13e0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb296)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12781e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1448d8)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x15587a)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 54 4 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11762744c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1288a0)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14be9028a)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcbd9031e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13f84e)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f93f0)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x1656c3584)) (leaf 0x7a0d40e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x126e46274)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x12c828)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x1596ab292)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12589a)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x140e7a284)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10ce12266)) (leaf 0x1ba3446684d)) (.fork (.fork (leaf 0x1aa2744a815) (leaf 0x1766e55c8)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 51 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩,⟨⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 5 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11a804)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11f637270)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14785e)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x123816)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13ae6e280)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x105e04406)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x16c6d129c)) (leaf 0x7e0ec1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc4581300)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d8ca)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xfb5ef25c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14b866)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe05b924c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x145e84506)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11161b434)) (leaf 0x1de37c6784f)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x1548f8)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x17a2744d81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11b62f26e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe7dc8250)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14685c)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x122814)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x137e684ce)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1035ff260)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x168eca29a)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc0d7a2f2)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13c848)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xf75e725a)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15d6b3294)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdd5b324a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x142e7e4fa)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x134838)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x17a6ed2a4)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xb7d68236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12363f272)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xeedd63aa)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x1488e0)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x124818)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x109e0c264)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x150870)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc7d8830e)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13365f27c)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x12f8ae)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd296)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe2dbe37a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x148e8a288)) (leaf 0x1ea3cc71873))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x114e2226a)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1857032aa)) (leaf 0x1de39c578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 6 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba354668c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x116e2626c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe45c1380)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14585a)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xcad8e240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x134e6227c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xffdf825e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x164ec2582)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbbd702de)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125e44274)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xf1ddc256)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x149862)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xd9dac248)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x142854)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x133836)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x151872)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 51 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11e635270)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x15069928c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd259d338)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13a66d280)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x105603262)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x16b6cf29c)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc357f2fc)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12de54278)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12e8ac)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15eeb6294)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdfdb824c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x145683504)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110e1a432)) (leaf 0x1be33c6384f)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x17e6f52a6)) (leaf 0x1de33c5788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 53 4 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe75c7250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xced96242)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1376674cc)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x102dfe260)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1686c929a)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbfd782ee)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x129e4c276)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf5de4258)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x14a8e4)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdcdb224a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x14267d4f8)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10e615266)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xb6d66234)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12263d272)) (leaf 0x1ea3544a855))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee5d5254)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x1546a128e)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xd5da4346)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x141852)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x10960b264)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16fed829e)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xc758723e)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13e84c)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfcdf23e2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xe25bd24e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x148689288)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x113e2043e)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x184f022aa)) (leaf 0x1be36c4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 21 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c668cb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11862926c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xe65c5250)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x14c69128a)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x121892)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13666527e)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1308b0)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x165ec4586)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xbdd742e6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13b8c6)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf3de0258)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x159eac556)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdbdb024a)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14167b4f4)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x176ee65ca)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(prev h 51 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 48 4 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xb4d62234)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x139842)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x15269d28e)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd45a1246)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b66f280)) (leaf 0x1181df))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x106e06262)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14f86e)) (leaf 0xf61ac1d82b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x11f80e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12fe5827a)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfbdf025c)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x160eba296)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe0dba24c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x146685508)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x1816fb2a8)) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 3 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 50 4 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x63e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11c63126e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x129822)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x14ee9628c)) (leaf 0x1f23d4798d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd0d9a244)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1386694d0)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x103e00260)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1696cb29a)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x11e80c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12be50278)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf85e925a)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19224444809) (leaf 0x15deb4294)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12681c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x144681286)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x10fe18268)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x153876)) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb8d6a236)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12b8a6)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1566a5290)) (leaf 0x2023e47a8b9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13de744e6)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10a60d264)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1726dd2a0)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x120810)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfedf625e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14c868)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe35bf37c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x14968b288)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0x11562326a)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x15687c)) (leaf 0x1622bc568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 4 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1368bc)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe45c124e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x149e8c516)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xca58d240)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1346614c0)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xff5f73ec)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x164ec2298)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xba56d236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x125643484)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf15db256)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x157ea8290)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd95ab248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13f677282)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ae0e41a)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x173ee02a0)) (leaf 0xbe15c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11de34270)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x14fe9828c)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd1d9c336)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xd219431825) (leaf 0x139e6c280)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1318b2)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14e8ec)) (leaf 0xea1941a825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xc357f23c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12d653278)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x12e82c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15e6b5568)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdf5b736c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x145683286)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x110e1a268)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x17def42a6)) (leaf 0x17e2bc4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1422744d81d) (leaf 0x2b7))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe6dc638a)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14ce92522)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xce595242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13766727e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1025fd3f8)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x167ec829a)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xbf57723a)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12964b276)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xf55e3258)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15b6af292)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdc5b1360)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14267d284)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10de14426)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)) (leaf 0xda1ac32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 52 4 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb6565234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x121e3c272)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeddd4254)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x153ea028e)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xd5da4246)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13be704de)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x108e0a264)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x16f6d729e)) (leaf 0x720dc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc6d8623e)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13165b27a)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xfcdf225c)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1616bb574)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12789e)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x147e88288)) (leaf 0x1f63d4798b3))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x113e2026a)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x1558fa)) (leaf 0x1ba36c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 50 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 43 3 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 28 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xae15429843) (leaf 0x117e2826c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe5dc4250)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14be9051e)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x121812)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13f8ce)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x130830)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x165ec4298)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbd5732e4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13b846)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12c8a8)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac292)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xdb5af24a)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0x10ce12422)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x176ee62a2)) (leaf 0xb215c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [41, 42, 43, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb4561234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11fe38270)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1478de)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x123896)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13ae6e4da)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x106605262)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x16ced229c)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc4d82302)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12f65727a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1606b9296)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe05b9370)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x146685286)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x111e1c268)) (leaf 0x1be33c4784f)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x180efa2a8)) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 3 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 5 (by decide))⟩,(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2844e895) (leaf 0x2bf))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11be3026e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xe7dc838e)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1468dc)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x122894)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13866927e)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x1035ff3fc)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x14224447889) (leaf 0x168eca592)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc157b2f4)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13c8c8)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf7de825a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15d6b3564)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdd5b3364)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1438d6)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x1348b8)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x17aeee2a4)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 4 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb8569236)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x13a844)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12b826)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x155ea4290)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x124898)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x109e0c416)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1508f0)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc8589310)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfe5f525e)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1626bd578)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe35bf24e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148e8a512)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x114e22442)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x185703604)) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 47 3 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c678c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11762726c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x128820)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14b68f28a)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcb58f240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134e624c2)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xffdf83ee)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1656c3298)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbc5712e0)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x126645274)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xf25dd256)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1498e2)) (leaf 0x1f63cc6d87b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12581a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1428d4)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10c611266)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1518f2)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [121, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11ee36270)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x150e9a28c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13a66d4d8)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x105e04262)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x16bed029c)) (leaf 0xda1ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc3d802fe)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13d84a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfadee25c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15eeb656a)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdfdb836e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x145e84286)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11161b268)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x154878)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x13a26c4681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11ae2e26e)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe75c738c)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xcf597242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x137e6827e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x102dfe3fa)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1686c9590)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xc05792f0)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a64d276)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x12d8aa)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15ceb2294)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xdcdb2362)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x142e7e284)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10e615428)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x179eec2a4)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 3 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11b806)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xee5d53a8)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x148860)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd65a5348)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1418d2)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10960b414)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1706d929e)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc758730c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x132e5e27c)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12f82e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x161ebc576)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe2dbe24e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x148689510)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x184f02602)) (leaf 0x17e2dc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 6 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 37 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(prev h 60 6 (by decide))⟩,(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b3))) (.fork (.fork (leaf 0xae15429813) (leaf 0x118e2a26c)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xe65c5388)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14c691520)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xcd593242)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x136e6627e)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x101dfc260)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x14d86a)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x11d80a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x128649276)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf45e1258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdbdb035e)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x141e7c284)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x10d613424)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb5563234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1398c2)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xecdd2254)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xd4da2246)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b66f4dc)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x107607262)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x14f8ee)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11f88e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13065927a)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xfbdf03de)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x160eba572)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xe0dba372)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x144858)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1358ba)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x181efc2a8)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(prev h 50 4 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x138840)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1298a2)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14f69728c)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xd159b244)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x140850)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x103e003fe)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1696cb594)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x11e88c)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12c651278)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf8dea25a)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15deb4566)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xdedb624c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x144e82286)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110619268)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1538f6)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb956b236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x124e42274)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf05d9256)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x156ea6290)) (leaf 0x2023e4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xd85a9248)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13e675282)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10a60d418)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x172ede2a0)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x120890)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x133e604be)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfedf63ea)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14c8e8)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe3dc024e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14968b514)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x115623444)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x1568fc)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 22 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c2e843e188861fc422243df8a1a142c0e843d78802107a1e8c5b307390f2e29688030a490f261fe83c58d4a19d21d9c4d90ffa136a1d8c5fd0bfe1dca0a2c14503a90ebe3ae83ab08fa11fc0e881d50b6e16042e743ab8eba12ec3fe84b88753164c2f643a785621f0415943a5836e07521d1c5ef101a17b21d0c35904cd0e7e319850d08020ed21cec6290d3a19ea1cdc63103a10e662d881bf8b0a173a0ddc1bf0376073a1c9c1d506ae16342fa436f855a0ad402c82c303a50d3e0e1834e86db1cd4291436b83ca141423e847886d305b4084816686cf1d7c24684d886cb095412881d2869b12a41a643638e821c8c370874a86c300243a186e70e5a1d3a1afc7670e3e1ca41ad435d8be220242fa435b8ece1c5c40c871286b31acc35a81d086af18042fd81d486ab0a1c18443538d2e1a7c3b943518c9e194c0ea434f8382073a1a6c48d0d6a11e21a4c75f09c61fe426e40a7814a029c0e942158432085c0e741a58ec618e40d2863c8427085410981ce8677303460e4225844a28e219cc225146d0cde1128a3486630894519430d844a28c20f9c1f312a90bfe0f9895285fb07cc4a842f983e6253a17bc1f3129907de0fb894685eb07dc4a242f383ee250a173c1f712810b560fb893e83f707ec49442cd83f6249a165c1fb12490aa60fd8922854b07ec49042a380162462150c22711850a0e11388c08503089c45f427f844e22f213cc0c31141081e103889084eb081c44742098412220a116c209110107f6439822d03fa2192139c22d10c109be33988110ced09b639283c70a41099e39885990d8109963ad806104ee025a131c1bd05b5092e314869d0ce109263af84e30fca1382123c48709c108fe272847f098108de22f84610ee500e601c81ce846b076c1df861f076908ce04d875a8453292c526859a844b28b40008a2e840b14c429985350a6e0754305860f0ee500863ad809700420272101c041007507fe44c889b009f0f24027876283f724740f2891e83ef24ec249893c83eb24ac3d0892c81db255c072c0e501da1d74257875e83e725240f4894a81232424483879d11b9022e478808b11e5002e005890311e223cc066800b0402089c48180911166230c46a800b044e030c4818091120a23a447588dd11a2230411988b0819b231c3cd88c8812323cc47888a90f2622aa005c2350122089c4628201116e08944538207112e03340fa81f703f607fc0f9800b18363064413400b801620d20f9c1f3108507fe101884c83f707fc42d41f783f621aa0fac1f510f5033610288888123089c10080c3040e082446c88db118e232446188b3116a22a445588a31122220c04881fd03ee218c432885f10a60334428409190e621b44378091045108d61138201018623b447788dd0462235446188b50467228444c878d113508c646e88c70f2e2322116c22d109e0764428422d83ee214a114c4330eb5089e45c81e71175080606182251149030e1138229040207f40fb887510ee21bc431886510be214c0618850845308244424227840e224a112c225041208144434225840e2252104c87d000621fa103c88b03b62232102c1f5040221e20fac1fb03ea21a20fdc1ff03f621620ffc20303fe212a101c203040a306460b8824840b002c419420383e62102100c1f503fa219a0fac1fb03ea215a0fdc1ff03f621220ffc1ff0402305c60a88228403002c41841ff83e620fa0fec1f503ee21520fac1fb03ea211a0fdc1fb03fa3054609882083fb002c41741fb83e620f20fbc1f5108a07dc0fd8c11181e20720fdc00b105507de0f9883883eb07d40fb8c131822207a0fbc00b105907d641d81f38eae20da005c7531051002600487db001507c600487d9001507be00487d7001507b600487d5001507ae00487cf0015001e00487bb001500160028783000d07a60028781000d079e002877f000d000e002877d000d0006000877b0005079600087790005076e0008777000507660008775000507563ac87550edd074e3ab87530ed907463aa87590ed5073e3a987570ed1073600587510011072639f800a83731cec00541b78b5e001a0d8c5ab000d06a62d48006834b169c003419b8b4a001a0c5c5a3000d061e2d0800682fb167c00341758b3a001a0b0c5790005056e2bb800a82ab129400341538936001a0a7c497000d052e24a8006829311cc001414787ea001a0a2c3f3000d05061f7800682770fb4003413387d6001a097c3e9000d049e1f3800682470f94003411f87c6001a08ec3b10005040e1d7800281b30eac00340d78752001a06ac3a5000d034e1d0800681a30e7c00340cf86d6000a066c3670005030e1b280028183001c1b08004817f001c1af8004812b001c1ae80048127001c1ad8004811f001c1ac8004811b000c1ab8000810b000c1aa800080df000c1a9800080db000c1a8800080d7000c1a7800080d3000c1a6800080cf062c000406581b2001202cc0d50009014e0698004809b03440024045819e001201cc0c3000100de0378004806b01b4002403380d60012018c069000900be0338004805b0194002402580720002010c0310009007e0028021000d0076002801f000d006e002801d000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9f6354827d0eb505c60b6816b02e215243ae40398eca1d1c16d80f1007109865778af109a209822e0c0010b7616542bf43b583b60ee41da451b8ebe139428d453f83b600fc01d451f800214fa183c75d09d2147a181c767041a0c3c18187b7060d06360008197051206320f5c1eb0cc21ac21b3c3670ebd0fbe00083ee87ef076c1fb439f83b60e7a11fc23f0eb90d360f2834c8a9f01fc0ed805d041e041c2a745af8ce61fd433d45ad8f52059a04dc09b013d10ee35a843a80e3079c03844dd89ba1d7a271c4e30ebd0c16182876689bf137c3af44e189c21d7a261c4c30eb9087610e87628b5700042bf434783e20d1a2d4c63f0ec5169e31d876286c31a8c1b045a5800206322d1c63d0ec50eb600183ac8437086c3b1421f843e1d8a110c2210ec5088e1118762894f07a4253447983b600ea0c4c1e508f1001e00381888b430b6c3b244bf897e1d72260c4c10eb912ee25d875c8b3f1c4c3b3459d8e1e1d9a28bc7190ecd111e38a876688871c443b3409981321d6a04bc0970eb50c0618087668597076c1da428188861d6a104c4470eb501e61658079122202444838909122611643ad88f311ee238410488c701062322066c8c7081e232203cc517050223cc47880cd050223c428b80790412238c465827f09b607fc13a822d0ae209cc42e878510bd033646e88e1019a082203cc8c700f2232224acaef092a2bc22bec687080a09ba2bdc1c5038e073a074c0e90ebd0d2e4c584ed13190a4614881ce8013002419f834a813b02743ad42478ebe1394123414f8ebe0d240a784e903a915c62bd887085030a0447d456586262f6a29cc31317b1145e14088fc83ff07fc44e44db8aca22b2251c4db0ebd10ae09887a3026907e654f81f9154110464ec853913b50e56577865515e10dc6345849d0ce616e40e842a39426060c508428393ce27643dc89da84f32a7c3018aa084c3198c3b9402b80560e543ad425386ae145c0ea424f83420c74156423187b60db2113c3790b9d060e0c185710eb5045e08c8117039d08063af8491094507ee13086550ec507de14682e1055907d60ec837083e7122429985268187187c30d81d081431d6c11987910141022e129824f0ee1022633a88130ce1002e0fa857d03e607dc103893903f60a0c13c800b018608041138919120e246c46382310112232448484111135022645088b5011623244638909120e22a4455808908561d6a045c8c31162230446b88e9011623fa13cc27911a20a8c04888e485070a8c048828311d22404005891a8afb03b44b041f592ea25cc2be896303ea25922bec207126a0bd417f82cd81da257a103c2cd0afa0a044808207050623aa2bec917050223ec47888f3122a24243cf89068503081c47388e5046208260fe88cc840f07f413c88d283fb0a042be859d040e08242bd81fc8b3b07fc44f457d8aca22ba2bdc57b0eb621b41ca886e8af721b4015886e8af3287c0038a208aef29640028a5a8aeb299c2df8a688ae715cc3ad8b2b04fa2ca22b9cb290d522caa18fcba105ca2e8a189c31f17aa0c4c5e9431f863e1d9a2b7cbfd03e22ffa150cc050012301a141c27911ae0a842b28201116509e6141856f03fe09e22b7c8b10acb22a403188aa8abf241c484846d08ce07522a7c043007515261ba841e8a8b079c0e9453f835a07140c6451f86f6130a28dc48709bd145e2c385d68a270f0429042c996fa0b245bf44fb8ebe13740a780d903a913e63b184d9102a18fa26cc6370ec5053e3af84a3029e137226bc75f0ad6122c25144d195de2bc412b86690ec512f63b3870f102a1c5a131c76505e2098a1cbc4bd0eb9021e22981d48047029c0e98023010d00ae1cb802b0ebd132e171828f05590b0e16182c503a50a7e03d807d039d0a7614f829d039d131e3ad84470246110a25cc6390ec512be187828d061104fe09f81d2894b199433581d485cb0b943b244a389b21d7a181c20d0605128634c86a30ee50fce19683f2873718cc1cd449f8b6e074224ec6310b6e19ca24dc4010c6619ca18fcbd317aa0c7c393876289330d5c0ea85810ba9125e27087e309bd125632e865903a9124e2a287728837163c20d86cf0daa1dca23bc991134d050e4ec814313b50d9e2548366886f115422b8436813f027c3ad44758c821d8a239c5990dd60e8a1f2c56b07aa14341f2446b880218cc33c44698eba1394254847b097d0ede1db839e888b1a2c22242cf859e1dc2231c6c510121b220f6cbb903da2eea224c68b08910e9609783a488bf16cc33c425795de095c578445d96fa2dfc36d86dd03a90f76050875a81371d6c3c7809a80c7018c1ee875a88b72b0c56b444d966e07ac59c443f97c610fa225c28d060111261fe85b30cf20f2640c83c8888b10143a285b30ce911060f78bee887f07bc5f6443b895212341b544378e5a1ca43b944358eba131c26584bc8867106c36086d70e5a1dca217c58f0352106e361881b0d8d0fde1fb83b486070c3c181441989ce138220bc4e709d61dca17dc1ed05f5104e5be82c716fd0bee16e82bf05d60bea1fcc75d0992133425e431f97a60c7c5ea43f58bee1f942fa43f382020c221f8c65b0ee507be5f381ef17d10fbe2db86310b0215fa1f6c4910d810fae2b583e487c30f843ad43e9868a1a2c2d983c887cf0d6438743e58e66124429143e38bfe)) (q (ReplayFast.packedGroup 6 0x1d7206ac0d701aa10721f0c75b07b60f821d9c3b30ebd0c8e3af84e5090e128a0c5c18b0d810c2e191830b06111d3e071876487130e2c1c4875f02fe1d6a3a6c75f09ca1214124470586ae1c123a5c73309111bf637e85d68e8f1d74272847f047e1f84261473f89ca075239ecb871712104c5b48b708b07160c2d540f7931603dc4c6473b93b2150c4ed422d959e2b8c57c41fd87aa148a048c1fd012208b2397ca7d15251cb623f826d8ab609b2079c98b01e6263212fcaef04be2bc2395cb5d16e11ca63ad8061012d151e2a381d48e4f0b3417f44f7931613dc4c64723936226e238cc31106111c5e4ec854713b5129657784a515e11c560a3813b0b45050623a814109711c4e2c285aa8e23044408981ce8e1f041408381ce8e1717c440385f28e1328ec0d18a3c8dcf28ec2c48a3c85830b04373447b88f60622379c5310de51c160ea82530b0e1bf63f085d48df70e443ad44898a661222379c5370ee5138e5738afc81b3036406884e28ddf2bf4588458d86ae07542c685f683f707ec0e946e7857e1dc2371c53503a91b860bd875a8dab12a425681d08d9f26e44e645d38ba220142e946c7872211ca35fc53507a614a235dc3bb05951ac63d2816686e70dcc0fa46af890a14cc29546ad82aa054c29546ab8b9e03542eb46a986fa114c21246a381c61d9234fc69307021a3e1e3855b083d1a2607587648d0312441ed87370a4515062ab853a89131224295453b8956154227dc3570a8214ea227c3cf08a2113a259c75f0dd60802258c4b30962074206fc0df039d05f62f685f102fa13ea1bcc37903e90a2e1458289039d19de0ea83570b1e17da336c3cf0a6a14b43fd85288c6b16142e04291851e0a42155c0c905d2068412787d1055506560ca85a48c1b06642d2460b80960872304c30f061114ee1d8853b06ad157657e8aff04ae2b8c5628ace86c71d8c34184b884c70b843b2828504c507c634481f10aba0d8a301cb5916e517d65ac8b6c86632d2c58f83308bdf2bd458445eb95962b922f4cacb15bd17765528aba845308a454745d994f22a3a2baca7915290c3618685748b9b277c4f942d585aa27222e5c9b5139117264da89ce8b8f25a44c140ed81da25f22e1c96912f915fe2bc8b810c1a2daa2bcc5730c1a2dba2b9c5730af2182c5a645738ae62d6a2bcc5770662182459045778aee180c585457785ce17d457b42e785ce17bc57042e785ce17ac56642e7854617a455e42a384ea15e45534275845215dc5484229845209d417382a3148508a61148a7a84eb15fc13a85dd141115fe2b885d913e915c62b785cd13c115be16a85cb13950b5616a85c9136d0b5616a85c713510bde00085950bee17142bf42d585aa0bdc4c942d581da0b544bf420383b60044109820281db0a94076896a8077076c03d8041022600ea1dbc1db079a0eda0fec1fd0c6908b60fe88f7045a170c48742a583fa0a942b788f88acb15c42b246198ae21862309c6130c3119a65bc8b8c8ccf2dec5c5466196f22e2a32fcb5316cd19765a98b648cb72c5419c465995d62c0a32acaed160119465758b008c9f2b0c56c464d95362ac2323ca9d1561191654e8ab28c870bf4542422593fa0892320c9ff044918fe4eb89ea8c7b27544f5463b93ae27b231cc9af1381002e005899e8c6f002c4ce463591ee0a920fec63503fa233a31ac8cb11c518b65f9862c85ff2fc431642f597e62fe2166cbf117f101e603c898684e701e44c2400b80f2002c4c4420784e625b203cc635059a0bfc17a8079040e24da31ac27312e118be139896e8c5b2fd4150444197ca11022b2cbd10ac918665e785648a732f3429c4617979614e22b8cb9f0ae1184e5ce85708a932e6c2a446119732152226dcb9709b5183e5ca84da8c1b2d5c2b9c60b16910ce65938338866f2c9419b444d964611342b98b30889b113459f460b8c12182c58e85731659182e2268b3a8c132c1c301caf30beb2b742f7cac90bd72ae42f4caa30af32a342bbc22914ed0bf652482fc85f3291c17c42f3948a0bca2baca4105cd08a615185750aee28fc1148a4e8aef15dc52e45758aea29aa112ca0f04490aa650682a884ff282c13f430d940e09d2151c5dd061a15e450282a3142915e62bc8a228bbb27c42ecc9dd0b9b271c2e5c9b30b9326942e3c98f05ef25ec16ac0ed12cd0a96486822c81db170c07682f705aa24bc48582a481db03b44ac45c391ea15be46588de83ff217c0ff433b90ba07fa150c33b054215bc60142a18542302a19dc33b0b8615bc60045c3854230222b8c571176e0c7c5d5457183da2f0a2a4c549176a0c7c5d4454983da2f0226dc4db17660c7c5d344db83da2efa19cc3390ae62cd219cc44d16850cde19b857316650cde2268b4086630cc42b98b2e8663113459e42fd85fa0cc41148a56866315dc53242fd8aea29ca17cc2f905fa08a452a42fd8aee298a17cc57514e10bce17982f90452294a17cc57714c10bce2ba8a6e85cf0b9c179822914a10bce2bb8a5e85cf15d45364225844a0b9c1518a1c85cf15e451542a986720aa41518a1a855315e4514427f866e09fc1518a1884ff15e45134275866209d41518a1684eb15e4512427384e60bf403c893305e509ce076895c845b08b417c82e7055224c2116c0ed12b507fe13f84db03fe09d411682730ae10b6e5d686ed175d) (q (ReplayFast.packedGroup 6 0x94c1bf85d28f8b0c74096429385261d923dcc75f07161f123d9c5bd071e17b23d8c2b716d113ae35084ea8beb2e145aa85f484072df45bf86dd040513ae35481d10b7219e21b6c18306d9130626187e10981139e341845e891b12341d044dd871613a426e435389ce13ac1a942bd85e20af23cbc059056908060c1820088bf1a7422f42358a0e08d23c0c47f0a66139425346b18306159c1b44621891e0622232c6e10d6107ae23281ea8b13280c0bb8a0080f3162403c82cb130101e603c89988597262c4c689790f6225da108cab7156a0844310876284072df43cb8b7e827b16e41b9403380ea080a018c3bd059500b60e9813d009200c4019802d00e119ce06186728e271ccc28184890dc614aa32dc75f0722196a32fc2390caf2be457d839515b617a21f8c65707e11976108861d0ec5196e3af856b04010f863ad86a707c118fe4ec814d13b518ee3b383110601108631f863b13b2276c4e887b9138904ce2108133083d0d9e3af86eb06cd15de32d857686730ce42bb42f38672197213fc27f05e509ce13989988b1301e44cd45778b12197a226c58916c50cc62268af5161d0bf619886e703fe0cec2bb42f985f21b9c17e8a868ac30be454144f585f22a02226c44d0f010cde589833689e7095c3b184a509ea13cc13043ff81060ffc3ad440f8106103c3ad417782ee15843ae463582da1c3c0b3460b8af6073c14887b28b231d8c18e860a87df1acc2c883ee881712b420545b18b621c4a30dc61b0c690a2614481b30c19080e00682028faf070414d81948f2f0b4c3cb477d851e082c0cc851e8b8f1df43b2426384c61d921ecc62f0b8d0e7e1de83d9073d1f56105824c8fa7111c3e8c3450ec91e663988516813f1d6c04f879901311f3e3928446896312c42a847cd853a16923e4c4050ace14242a047c796220cda3e2c4e909bd1206240847a826304240b68130852b0a5414b81ce8f0f01fc04081ce87bb196c32e402f8eb602743c383dc805b00b401781308f872be411cc781161a113201bc0af08b21d6a01ac23915b500ce0198037026100c6018803502611f0621187dd08491cfe274873e8f7b242448380af0ed61d6a377c6ef066d17be54f87c91541127e2f78330860b16e424f43018ece0c043e683048be31a941c885f08f2303ac3af42818eb61a9414045298a521fdc29340e18eb605ec04e40dd88020eec28087bc817b037407081ce81730b0405c80bd058512ee3ae838109751d46352875a880f101c3c8467b84961fcc1ce46718cf61fcc338413f8e4a1d4209ec13d027d18ae18a830886db0f64286836c8c4f189c31581d08f7b18ac1ec82ca850727a414189c5139903662e8819b01b207523ddc6830c3a1d6424e81d08f6f083419684ae8f6706b4105860c8f57156c3d047098c3a1c223d4c38f03eb12b41ba81f48f4f09f435280208f4b1cec38b81d48f431a2c1c084208ce71a1c339479f80fe1e7a167cb7d16fe0b24167479f80ba11e203ac07300ea073a3cbc2d103a61b6c3cb47958b122d82110c7bd04410f0e1e181d48f171d8c0cf82228d97025c3ca809884471d8c111878b043d1b1636587f90d891e76001825b03a51e6e062812c8f2f000c0ea47938d3a11ca3c8c68b0ce51aae06282ac8baf1bac13345ab83a20d642cb85b70b55001e0548006836309e455440fb8bae1aac0d881d481f3262c4c680f901f6074a043c451010d1e3e2d9868b0ce9014e096805302611e3605480ab0ee1065610581b30329112e3b3830f08951e26170824e87cf03843ae421d8ece1ccc1f3421b8ec6087410d476f8ec6012c3b7831d043b1f2c10e47858ec6083418a821c8f0707a40ea47538ec61c943a945b5834616d42d545798d2a0e0c0ff86e7067615e232dc6950cb50cc61c186950661183e16d860e8ae70cec1c1869503fe1b9c2b98b72889b1a54226462f867618ba186c6e706190bce37382f285f31b9c17c46438dce190a139c33b04e5081e19d820680f30cec03c427586761b9c0ff8274845307fc19d86e704510b5619d81ff05a915be19d81ff0add0b9e0ff86e706760b9a151c1ff06761b9c1518aba81db07fc19d80ec8ae307fc19d857113e50a9619d81ff0549024619d81ff012118e600586388c270b6c309456585b6159230cc2db0c31152616d85488c230b6c308465f8706197a32ec3830cb90cde34a833686731a5458b83388f030e0c5a7458987062d420d1c58903461d8a3bcc76303a21de42c284b88eff03bc07881ce8efb1eb42d0477b81c61d72389c5950e251de6311862503a11d4634387508eef0e4437585ec8eeb27640a889da8edf1d8c025831d043516b60b685ac8edb1ccc248852a8ed7242422c8906845b1d8c5638257045912ee2ad84ba8ed305ec03b81668ec31a1c20186728eb316e4384c6830ce518de0fc8a9314ea29f2292c5250ffe148a2dac5b10b6a0742005c33b0c6e1c244bb80f30eb2002a384c273001503ce079896287071d945a28293168d0cee49580cb125907fe0ff838306751b9e37387090ec51a5658d869516311d6610380788eaf10241ea82ca8817102c1c683788b0316042c585aa8317062c36446a98812102c0e8445388a60df435487558fce108222ac45508ae1dca3a9c7630b121d461e384b887ef0f541fb45cf8b321b320cdc5d10336173a251c38101c2) (ReplayFast.packedGroup 6 0x2b142f448418b9a104401942d580660b5420885cc907f0d0430e87668d93148c364852a8bbb2a2413c85dc8d93049c364818b0d5a075237dc0e30eb90a0637d82808ea301dc3a842f585ea18b21b1c58506c52096196821506111c2e1ab870a8d8f209448446a78d4e1b1a41ec391098d0cde57c8336907708b419b4809821e074239dc73b0abd1fd63af875b0ad21a943fa47ef8ac22a5a385c38b0be513c6242853309e1147e14e851e8b1b0d5c2c6838b0e1514b63f7852c87e70c5410683f28ea3103c3a8442387fa108a3a8c7510cf10b3616682fe900f121c36143d58eb60f5414044b9877a12e2278c52d0fde1aba277c4ef09e21dca402c0910b851fe654b8673955a1f6a1f0c75b072215ac1f0465f96be2dc45c486110aca0bd4316882f0c1e104c5c1430d94ea0c32321c5eb0cbd10fe5748afc861b15d41e6827882d72e0c21f4033936215bc2e6880506190036009800d02d50046008801300650be60348672844b089417c46418c82190a371c2250c850bd622082f4859b1104166464f8dc6193a3f3c6e315a91f6e3718ad284e709cc404407980f22022154c9fb05511a464cb88068a0b200428246578b66101a2dac2e10fcd1206042808d0b690efe30f83be85770aec5b443f787760fda0f5c69103d501ce03987da832306443fc438589521202144c20b051108b632b822c86e70e141b9457180b6025a01ec05100790c362b8830c901f203c5be40558da62dfa01bc75b006e015241cc56709fa1542377cae90ddd17e6200840303a10c0618783008b9318041c585f888ef11dc2e447278c22183c39345258c2210fa1edc73707b615ac248852490172aac40545f186ae17c229cc9090162241a21fc5650c1e110429c82f5087e18b2339c06f0ce517562c385fb0ba9209648380b3104920de5be8b7f0dba157a336c66d091207522a2c7eb03e506160c2875a85a32df45bf845d05a60b442a24835889a2dd2368c5950eed1156368845481a7034c20f41b1901606c212eca93079909665778af104b209743b8463b8c761d9a05dc0bb01711ec64fc82a885771ec415d82b08eaf265440343bf877e1d5a1e6caa9101506160c28264821f0f341da410d821a043c0e745af8d0616ba339c4010ce520ce5678ae28eaf14043ab480f901e2dfa418c4771375172e23b85ca84b72bbc578825f04b520be29c843e905b29fc549425b8cd6096a415cae3102f2aa44058ace800b205c00287a490532b8c3e1427f93ee09fa413c4771376273201ec03d08f1209605a8770835b06b42d2480f85a20b4c0e944dd89ba1d7a32bcad115c6195c4078af88a3f147c0e7482380560282410c2150e3104f61c2813c8d570c4435541f983f229d22eec5d90bb913fe27f850103a11b2e365875a86cf1d7c1c883668b17146c0ea45838b16160a0c4c48b0311053e123875f03aa0e1c0a7481f894219e240ec75d09d20dec1cb44238d4a19e2069c0d308451c9e2b285390e4d05060a083568f3b2bbc578825f0f3a129240bc9d902a2276a38ac1a50e2a075240ac6930ef1141628285070ef108a611485dc86ef100c1bb841e87ef14041fb48138db60752408c6150d3a19e2407c25715891c9e220843f0e4d147e10a851e8beb2da45b885f48c2f185c21f46a187fa1a8433c480d86420ab217ec21101061e8c17e45798f46020c10885890af1136e10887a30106162416d833b07061a5437381ff0afe136a2b9c2110f46020c2c485728bbb08442ee464f8422193a22dc21108b508a604187a304510b5604187a305a915be04187a30add0b9e10887a30106162417340ed810603b22b8c0830f4615c2048c083012111de3d184768c731e8c31c400b8f46002c4d789c288831ea4220443f8f5210fa405c211157d20263d189ac900f1e8c4d546e384222b02151c5330dc5015602a809884eb1e8c108808304ea17742f782a2900b050c4e247c5818a1f121eac3d50b751fd626387f48f9f1d9c30e87ce8fbf03243e245ef951217ba3d4cbdd0e722f7a141c9d30505109e21187df084d05460a8814d03a518ee084863a8f47268408589a285630ad43d182b08b7b1e545ba45bb8b7616f40e841b78db60b840db455988aa15643d041f7834207da06fc0e701bd17362e6830c86df06841b7403b80be083c01d435386a6130a1b7c30f05690a9620185bd0f5106de18781a1051a0ad20c3c187036e1b120d4c26906dd03361528083918e232406680830eb505d60ba81a90d89200e35285f88fff13d454b476b8922062c37545a7851a18ea26cc76309b2204c2d342a5854a02443b588f2881716e420547fd8eca0b8414685c68f07013c02585a68d0315ac340436f8ec606843b7425b84b619943c1419f83a6067c1b747fb84fe278c4fb47cb8416073a121c2430f96091228bc5170b3904fe09f876284ff162413f42fd8b120bf2186c58906190aa62c482a88c83162432042258b12089213ac58904e908a62c482288547162415145179002145a3c1c78303a51fe610581a7834e16923fac6a502f91fce2b58491079e14923f6c59b035a1dda3f4c75b00c203823f3c2e505c6066c1c0875c8fc70e6c0f2860a8ceb19d43eec8190cf11126352844882d703240b5870f008604b23edc10f0432017429f47d9818e0b141594723872a2b6a2e9c9e705061044391425386ae)))) (q (q (ReplayFast.packedGroup 6 0x84c195810106111e0634e87808063100401842b3938a172a157c2b30f7e0aba3e4c8150ec51f0635287ec898f1d6c20684c6812302443ab8691059620123dbc55313021a4424d89651009123631c848c8f672abc3ed47af955e1f9a327caaf0c9d170e55687e68ac315842e147998ac22a6227ac4f50b851e5e27a8a9885532794154427f93ca09fa0e6c1cd137918be0e689be80170734005407980f226f227fc079137d0f6603c800a819b03341ec44fb819a18ba048c09107b10ade15b8764809301243b14295852a1d9a18ac4ff062906ee04684fa835b06ec0d646ab8e8a1f221b5c4a906d5108e1fe84228cc7198c3af40178036005a10dc72504350f1610683c484f7060413d45a78b4e1d9a020c20f008101d628580748127023c04945178a2e1d9a263c4c70eb50d8e3b1840b01860d8c0e8448d884212341124553812218ba29dc9c50822139a27ec55309fa101429d402d805a16822b7c56f10811306260875c856f0a142e382b705610db63af86eb0f71026e04d836d046514f624f853c89bb1d7c37584dd048e075214bc2970d5514f65aa8b5d0e7a18442b2853d05e915e62bc87628f1f1604151457984a21e2a2b9c5730af22e120c2c75b005206122fbc3b1094217da249c4930ebd0e5e1cb80cb05ca0ab23c0c5b30b1904ce1c081328ed30d043db47558cba1d9a18ac1d108fa0622184c31506820a6418445d9879a202c2f785d881731d8c13480b88e7703c43b242318ad6122c118467786ae0d74375838b0ced1c2e14c83410c551bb61ac87668c57042431544258eaa1092331c4dd0fee1ee232dc2cd068a0bd21b5c48b06d5191e577866315e118ae106862a83a70c943b8419d833a074a29fc39b0439113e387853e884715ac22743c98792108a227c3910d4a113a24dc75f12ee0d2c370448d84aa1ec2175c48d0a4900b617582ef0ee10076345849a802f005c00e802c80930d9402481d28c8b166437587b28bdb08340e781170081170e32286470bde2a5a258c68b080a1d1424e849b096113ee35285950b7617b2249c6eb0cb5055606685c2828f17fc2fe8155092613ea07dc14701f5189e31386ac8dc326043ab43bd8d0e10041de46bf8382169229dc5670a751aee22488f288eb1d8c30a8474850f1d9c194828706051a16343881089cf27444f340058a720012242c4850f010976544827904b90fce207861509cd0a7614e83f2843f1d8c1068315043d19fe342867f082d18ae194862a8d5b1a2c22f465f8d3a1112329c0e90f0d16462a684a68ad318ec15a44c78ebe0e443fa41bf8d2606fa240c6b30b2a1202180c3010ecd0f161878354852b0d642c841a78b660f120c9c193034d0a0602587c50c15082603180610eb615a4206828081af131c10480d703a9062636a818884371d8c19081a1043506a60d48762835b0a540e78215032e06b21aac32906a9049e29581270a4503463af81d50e7e034426f452d8d3e156c1e387f10a59192e3b282e110350d263af838709d20d2231dc6dd100d12561e986530c950d1e39b85990d8505ce0b983468177125400180ba8b3b1afc1ab444b8ece045c225427b84f600222c8c7310b2220042ce44b3830605fc25941e183c60782311c6290c450fc61e983f10c95188e345840308bd07860f080968c0b1eb4303424d836a09dc12646038ece0a341a0863a895f0e6c3b344798fb21efc16243fb80560e44370809684e70d0425741cd84e6262c03c820712ca258c3d7898c814b0c14052403788b200da03ac06b00e9024e049870a82ab073423c415382a605520a6c3fb029901c632f8252808f011c03845b18c4616c205dc0bb15dd0126024821e8b231e643b34245866a0912174c6330d75032606482e9049d110e3b383df04390de62218766831f063c0d3417782ee155c0b3425f863a06641bc41fb858e180a05dcaf104be07ea05cc7630342164205bc0b9017602dc16144bb8eba11f425d43a7850a0b041d3460381960e9a2f8c199055d02263528088808301043cf418d836606322eec7cd039d13b63a284ec8ba716cc2f845ab8dda1ff216ac2d50e7617322bec40b08760742229c68b08a515063b385030e660d6a055c75b015609c404e40f78eea03da29ec82f04a6180c427860e87531a741d4414595f608e2069c0d3028914961ac81d107361702276c61d0af9132e31485aa827f1d8c30e813e8023017400843798192132a129cb6916be2dc42fa8b890a4908862d98252840b15043028204843f1d8c110821e84ab26e44e985d281eb13b407a875e814b0744354837880e3095402b80a500e114be1a087d288f314f427d43b582460ed207cca750bb9010e021847881ef262c4c680f90eba0d2c3af80f710a10f3e39983cf0a5d18863ee878e8c0f05b407e87688a831bcc30382048a5b1a4c1c0841c858b031c16282ae829b15a42a040518eb6029c0e98051005d04363cb82ac807b00f40e7407586b2188201ec10d00ea00f2095c0c7029a04aa25fc45b0ca10ef61de87c082ab055429686ac8297052c25f48478e4a110a01bc75b006e211a428c0f503a5089e2dc822680b30164095484f88262e0a426c2e50b41212e5c886108907120c23d405580aa2df240dc28d0b4116c635985b08887111c40d84429093278c15447f989ea1fe2423c0b103a52116556864e9087) (ReplayFast.packedGroup 6 0x2c14173426796d21bac248868106da099c1a388f30e06001407c8b0505f902ee56d862509de095c57182f3066e10845b484910b7a19a45c880e509260db43ad88f3000a03e42f4833116ba1cf45b88727017617d229ec7330ebe12443758b690306049c1d983890d9211743818440884329d454487ff063229f42778ac7159e2b6c571876304ae0cdc5aa862505e60d14209870b063e2e4411c82cd03fe18445c3831316ba2c143e142fd958e17ac17f8b550ec61f1c2de82570caa18645be83dd0dba18b2173c41316aa1d8c3e382570e1619543e183dd0841094e3b280e3172229d454488dd09f626c403c80cd04aa27bc3d887ff0eca2b1c13c82a10c82193422d8b550ec626e44bb875f0eba258c1a581550f7e0c6453e8acf04a60d0458285b30cf62b6c31284ef0c2d094e2d98ac71362237406689b913de1d7c3ae834b12ee258c0aa87bf06322b3c4e285cb172213ec03c82550f62191c13c8a8914ea0a84320864d08b62d543b180e50922124c1b6875b11e6001407c85eb05fe19ec56d862504ae20ec2f482f306622d7419d873d04a62d545ae833b04ae104c18f8b050a79094e5b48b710cd2094c39380bb97060b4422e85390e2e0bf2038c27914ea2d545638a8913621f1c2de86bb16fa0b4422e82d30dba14e438b80bb05ce1954198849f05e619a403846bb8f8e2d543b1825702d500164d885cd000a15ba26dc4db0ec5185e12b8ae307ba1f1c30b40cd89f603321ecc3d90cb51a5615283148d231aec402461395b6095c30946678d76154a330c7250a061ccc38d465983fe196a30bc7c316ba0cec39e861103fe185a31ec48303a918b6334844104722df45bf82cd05a618b40ff463994fa1894277844c8c27194430946158c2a15ca204c30d106508d6204823482d716f45c386110caa1f0c1ee8b5d07062dc40b545738e6e18da041c573010508de11b83ac8c6f166434e84948b8709e42e1461387ba184a316c0bb0afd136e12b8655087e0bcc26d46198caa10fc22646178b3a0bd2220c669088110865ae838306261cf411c84208c27138c26d460f83fe0b322cec5650b1319a418f841316d115fe3e1861116ba1cf22aecb5d0625152654482790c99097653a825c89b719843e382390b7a0bd45c383d88913138c226c3dd0f8e19842de844184722e1c210c2cd07b318440ff433195f20cc21c1c44d0ccd0cee2268b76863f1e5433343138f2a2dda17fcae915fd0bbe573865885d32b9c57f400b801618f216dc6390c790a861ec84208507002c2104239978a184a108cbc50c3107fe5e2861683df2f1c30941ed978e185a041c4db039a081c4c081550d2226e414187b10ffe19cc5738afd0f8e1e545ba89cd0ff629f454983cd159e2b8c57c823916ba2dc45c48549105e002c210864109ea116c32883dd0cd21594041844117f5020e31682ff01060d145c7408383de084404187a30b121a541c181ff0dce0cec16d857f172607b45d8831f174907b60f68bbc83df07bc5e4831317ad07be3d48be105422fdc0f78bea83771d143b3400985de00220c4c40105d105ce04281ba80df01bc046818881ff0cf40b940318c3e00c2021c0ff008501d6037807486fb18dc405432f88b6195218cca750ab90b7e39b84890b39097653e825d159d09ae1be881482e70b7c18c826b02e500261978008844303ac3b24117822e0f12057c2e105ca088202bc75b00ae02bc04e422d96d22b6c11685e904722d745b8873d0c221594166882f0c1e2e0c2fa8b7d16fe206c24f43cf85460f3a0d3c68d034d191e53a8a8904f21fe2110c683044108ae11585dc8abb29f412e44ef95b615742778ae68c4b2b6c32c865115ce095c56287da89df170c31287ae89a3134432384ee88db2424236890690371b74169879c89e72424483853908da096a277c4ef09e508a654482790451202e54487ef101520562368424836329fc54981b0902709e4114481193b6150c4ec480b84f219ca38ac5cb0b9a03e22a5c54b094d0dee02787148187030c1bd45d98bb22b3a079c98101e5122639b84888a270a8c289480781f22b42289c51303a920061e687ae804b009404b46378fde18da3edca7d0fb51ff641884768fb71e643ed467184fa19c23fbc82f1722183a06fc0df0eb90b0e161863a8e37187438d47b3960a1f1a31bc6730c6e1eca3fac1430ff51fc61ca8adb15c5067e3ec819e8a7714ec4d882548f2f29f43cb4273841a09ca20ec41d024614a2233c467078210723f6c3d30a5115d653f857487db03ac1f647e7842a0d521f6c10907da0d042d883c50ec51f2e0c1816687db1d7c2ca86b30dd60cce39983ec80cb083c3e5405980ca01620b3c7ad02cd09ee199827a819b033424d89648517073c14580c5049d1f761a588050b951ede4bb87b68fb719cc3d986258bde2a4a132c75b00c2008202fc7ad00bd04063ad802704c9017e02f86890ebd017e08080e30d561d72021c05f041e010a25cc7630c4a12e21bdc3050b06074206ac1d50e7e0dec06a846d075905d60c381750b5106fe18281bf03a119d61fe868b0ce91f4e34586a08f9b04543b446538ca606123abc0eb0ebd04063b381010b4d18ee14282b085971b0c31d8812819b03343ab8691059605523dfc4770ff609fc23ac1430565036e10380db12c503ce3ab80f301210cae19084748613)) (q (ReplayFast.packedGroup 6 0xf743e387c302f901263ae89b1019a26e456384fb00f227bc24682550f62152422d875f069625dc4b18155138a050c479875b09221bac2e587bf06322b3c3238139000a03e42f582ff05ce2da40388346802f005c3018764802f005c0b1804902ca005a024c0ad0eca1d7c15287630106068400b831d05c20124084828d03ee0a5c1b780cb0e16083413987390286124437583ed069a1d6c0e8807f01020edc1a785dd01ca166c0a640ad849e1d92024c75f002e020c1a58ac711ba13ec4d88079019a27bc24682550f62152422d8763137225dc05f8adb04ae1944056814316d22d543af8b05158e237427d89b100f2033424682550f62152422d876304ae19441ee82e10696068418e89b912ee1d6c479807f01020a440648789021a258c06281550f0e0d3c03287bf031e0124405853909c615bc3e385bd0cd2055a056cb910ec6095c58282e103420c745aa8ac711ba0a1420982ab015a258c2a781550d161d6c3df83c9101616fc27185c70576113205fc01707fe18a435640838eca09e456388dd09f626c403c80cd04aa27bc3d8864714ea12342a4845b002e0ffc5aa8763151226e44bb875f049e0d2c2d9868b04122e4458284490c4223cc34e80e315b6258c12b87cd0e160bbc2718155138a2da417987c70f7e16f43348319159e2b8c3e1825316ba02fc06087170abe020a127c0e30eb9082634585b3158e237427d89b100f2033412a89ef0f62191c246854908b60ffc5aa8763137225dc3af834b17222c14310869d15b6095c17784e305e61f1c0be87c315c62b3c18c87bf02aa038c4b1417d96aa2d7419d873d0c2207fc2ce865a82971d7c272814b09bd005e00b86030ec905763ae831d07ce003414840178eca038c00b4157960a2d5454481b1159e2b8c3e18b5d0e7a084416681ff172218420a6c6630595050e3af84910dd60e442b583b281c31d7c37580e501c21d6c1c8856b07fa108c35284d707aa05f2070c7630a9e02b200bc75f0eba005c170876303420c7415284490eb6153c05686eb0e66124407280f101de1dfc331829100ca000412782b50d7e032c2cd834d05960edc0e840bd8ebe124439986eb030614f41d9801d071202ee1ac86c8815b1f5c3bf40578e6a1bac2cc849106b21b3200bc7650c061d943b1801704be010e18e800d0179005e05d81430eca2b1c13c8a8914ea237427d89b100f20a8406682550c82193422d8763137225dc3af875d12c60d2c0aa84771092191c0218b6900ae02b43a48b91029a1d6c32f80610e920d0418e8b5501fa05740ab8017160a111430987a7101d02b61a08ac70c8e050c5aa89ef01fa0d1419e833f07d21fec582875b063205ec5678b9102ce136c0b480ac80af010c5b480bb028626c43b281b900ae010c3b280bb0cbe06e202bcadb0ec6095c56388dd09f601e4066825512ee258c0aa89b90ebe1d741a584771092191c2718279151229d415086410c9a116c1778b910956155c3758b550f9a2c1422284490b66101426382090f42113413e817b0f4e015c40740ad80c20b3c13880e104ca02b4407426788ba2e0a0dcc75f0dd62da453a8a890286237427d89b100f2033412a897712c605544dc875d069611dc42487ff158e09e415086410c9a116c5aa876313de1fec18c8a7d159e048456d862509de095c3e68ae305e60cdc2de866903722d7419885e901f22e442208b7d16fe1b6c36e855f006623cc21185d283731cf410882cd03fe2e44308412181fa1bac3ae83810b321a9c3ad817b02ee16cc34582a50d3a1e4c1fa846b05d60e842e2843480870484021413987161a7423941218eba1d7c2b385570b6612c2021c41314ea2a2405d814311ba13ec4d88079019a09544bb896302aa26e43af875d069611dc42487ff0eca2b1c13c82a10c82193422d8b550ec627bc3fd831914fa2b3c0218341068a2c142d9867b15b61894277825715c60bcc3e38b910f860c7c5ae823906761cf41ec4043958e25dc46e896302aa26c406689b90ebe1d741a584770176050c4f787fb06322b3c07e8765050a13ec03c8255109209e45448a7505421904326845b0ec60c740dc818302ce0cd4021877f03320a2416b8449055a18ec3ad81210572018409c41b994ea29f418c841315121ffc5aa82670ebe1bac398859901ca03c407783090b661a2c34e836107ea19ec23585fd0e820a941ac84910b9e0d6c12481b9082d099e56d862509de095c3e68ae305e60cdc18f8b9104720b340ff8611170e0c4c5ae8b050f8507ee07286eb050a1d741c087310b661a2c152869d0f2611ac26a84c907f20d6426182e503f6173a129cb6916aa26c43e18b5d0e7a2dc439385f51706127c22e82030bd213dc3ba871481771d94071875f01761aac3ae40bb8eca038c3b28253068a29d454488dd09f626c403c80cd04aa27bc3d887ff138a2b1c13c82a10c82193422d8b550ec626e44bb875f0eba258c1a581550b961efc18c8a7d159e02ec56389b111ba03344dc89ef0ebe1d741a5897712c605543df8319159e27142e5876504a60d1427d807904aa1ec43238279151229d415086410c9a116c1f08b9101ca099c3af80e507c22b1c4d888dd019a26e43ae834b12ee258c0aa87bf06322b3c4e285cb068a13ec03c82550f62191c13c8a8914ea0a84320864d08b61244340836d11e6001407c85eb05fe) (q (ReplayFast.packedGroup 6 0x237406689b902aa1efc54484fb00f209543d8880b0dd60a9424880b515b60384062831101e2042414680ef104a2e445b4848d0a92116c1778b5505e62c143e385bd0cd2039433189c50b9600140d8822d0b6602fc05e8acf15c6085438c8327061601c40b38b5d02de1cf45b8872717060b2422e86c70e2e08a2090c5dd0b36020a062cb6911ba13ec03c80cd04aa1ec4405848d0a92116c3af86eb054a124405a8adb05de2d541798b050f8e16f4334834b12ee2e442268b7d16fe0b4c36d86dd0abe1e742b78156816b0e7c1d040ad91e62a2446e84fb136201e4066825513de1ec44dc875f0eba0d2c4bb896302aa1efc3f7802d16d2005c3438b55091a15240218ac508b629d418c85b3070202b453e862517222b3c2ea8adb09de2b8c1798b050f8e04842de8b5d0cd21cf45b8822d0e4e03e45c188370add00b6071802d089102ce0c1836680af1f1c5aa86550f860bcc0be402d8ebe1d7415280170d0e18740a682e10dd61ccc248802d068a0d04137840106b2110c2e0859503461b34163863a805b005c021875d029a2c144bb89b1151227bc56289630ebe0d2c46e80cd137205543df84fb00f209543d8880b091a152422d805715b603843e38b5505de0f745c888f30eb600b403f82e101de0592016c02d159e2b8c038816302f901c65828043158a1f0c0a285e9002e1d7c3ae86eb136201c4072866280e32bc457786650cd623cc3ad875f0eba0a941a589630d0e27bc4bb88dd04b61e9429c80c5138a05ec03085b30f4e11ac038402d85c20a1454489b1036215bc48489070f7a14e40ae80b501660b0c23c83170636072c01641658efe0d3c0cb82b680af1d7c37582e1054a0a14343839f00ae0d64163863b03461494254850b00ea0e1433180cb06a20cac15740e191e61d6c46e84e305d22b8c56780e10361058e188810906aa085c10c877e82bb0b843de8539033a0b0a0a6cb91002e1d740218ac51362237406689b90ebe0d2c4f7897712c605543df8319159e29d453e8a8909f601e412a87b10fde2d54246854908b62c140a680ad15b618942778ae305e61f1c090817d062204241aa821704321dfa090c8f30eb623740a287c30bd203e4070c4f30add02b6152861d0d3a0e7c2b980718b6612441ac861b0cee1b540e883df08f5010e3b2804301c202b40a1875b0a9e0c7403840c9868209bc200821c815b1d740ae80c880e31d7c15284910e66068417086eb01ca03c4077877f0cc6019414886bf056a166c05683b70595010e038875b02861d7412f804280e3005c0a6875f002e237427d89b100f2033412a89ef0f62038453a8a890ffe12342a48279108a058c3e680e30eba2e444dc834b12ee258c0aa87bf01ca1bac5b4814311e6198c582812106322d545448a750ffe01c431c8ad105a2059407c412187e604820b2c5390add058e00b814d02ca05a400b80e1089223cc58285b30a9e0c745aa89b111ba03344dc89c5139a1d7c27d807904aa27bc3d88a8914ea1ffc246854904f221142d886930dd62da412b897706960a941c085d51722039407180f101de1dfc3318963052201940cc87a502aa1fec2e58319000a170c07c865515a20f7421f87c70b7a19a40b1859b0b32183456d82d715c60ab43e180cb16ba01d439e8b7103a21c9c1db826682c725dc46e896302aa16cc4e280e1002e1d7c04180ad073e0be4381816282d3038c3ae416588921d6a0a6c5b10d260d141a0883f04de1004201844281c30534070875b063a0aac0a1875c812b0b5404a8004829b03843eb854f0efd038600b80e108921d6c03083350a9e16cc30e8693029a0ffc1f9867904fa090c0d9877e829b05ec07e8061066a153c14281670efe05a40b782890366019c16b82d9056209ec15f82c1011609c43ea40e181c6271446e897708921d6c47980e1160a16cc00b861d09f626c403c80cd04aa27bc3d88a8914ea1ffc246854904f22114349870b13721d7c3ae896306960a941c087bf0b9617541f18b9106320b5407c8ad100e21a7439a839f029a0f4437585990c6e015c33b856d0ac61d0436b85f682c711244798b050b66237427d89b100f2033412a89ef0f622a2453a87ff091a152413c8845002e1a4c4dc89770ebe1d744b1834b07021efc2e585d517220c6416a880700e1053600b85b30d260e042ea839f01db1cd430e875f0b6218dc36a84dc81c30a1418e815501da258c3de853905c6067a062ca89102501262288426802f1d9430180170a121d940718048817f143404083de80931d7c3ae8049002e143415283df01c20202024c7650f5a0122040c5950159012600b804901021c1c386865681030124104824e8093038c02483ed002e1d7c071875d054a0f7a024c8dd09f626c403c80cd04aa27bc3d88a8914ea1ffc563848d0a92116c00b810b0ec626e44bb875f0eba258c1a581550f7e0c645678b05089216cc3ad88f3172201c434e8049037205ec0bb80e50dd616640fd83f5048e17ec2af856f01f20202056c3590105012600b875f11ba27141f080490e0202b44bb896302aa1d7c3ae834b1362172c4f78143027223cc00280f9010102b624885d681071bac1994081958e13ec4d88079019a09544f787b10c8e26e44bb896302aa1d7c3ae834b0f7e0c6456785eb05fe12342a4845b05cd01c653e8b5515b61894277825715c6) (ReplayFast.packedGroup 6 0x20643a181bd0afa102c35985b70b020ebc043873f02961b7c243847f0b2203820dec76501d61d7a0dcc1ad0eba1d6c1fe87ab0ab60124229816f0ece1a2c1c0815703e206e42be840b0d6618c41d785170dbe10da0dcc7570ec906ce329875e83631a2c2ad838102ae15f20d6c0e30ec9067e34587670ec60f1c30e87250eb214141bc418b812606b42fb417d82de1d9c0be818b033e2064345875d0ab60e040ab843b054a074404081638d161d742ad838102ae1d9c21d83050a061ccc0b1876506b207442a0858106421cfc142875d0702156c3b3848101ca005a0d6c5630e25063e345855b0702055c21d83050a060ff41f58675085a1eaa0a4c68b0eba156c1c081570a061d8c09f83c70e4a161c2c283770ef21b5418a81490e8e063a0cfc68b03161d742ad838102ae05f40b787670a060a9421d819d8a7e1d9a0c7c3070a25062e0718764830b1d9c39985170c6218cc34a417d8ebe03ac3b2416987fe0ff423240c18182140c0b4416f830a1d741c080050ab61d940b7817d0e060d0c345815701d603bc078875f0d2a0a9418887e701010616071876480930f04024417d8eca05bc1a185a682df05bc2d9801d000a05f43ae876507da062c21d818483171d94075875e830b0a940e8417d81c61d920bbc3d30a6a14a20b8c5030e6615143a5416f8c061d920b5c3ff07fa06120b4c4910ad60f3a0b2c2ed05ba171a0b1c3c10a6a10720aec75d0702156c06e80e5109a08fc25d881d060a066c15187ed03a9055e1dd83d682ab095c21f414d8a86151a0a5c0870dae1154043412195b6138a076c2e1058503861fe85590ee5033e0758764819b03ac3b24005800a03ac3b240058eca1eb400240c580d601a42018370813f1d6c0bd877d018a015a002c7650c06001204bc75f0ad612441d983870d910256345862901920c14350402d805a074202bc54f0c15001600284488063100c0184017872e1302002c75b000a1d9400b877d0a9e1dfa00bc765002e180a019c0e30eb9005e0198311002e1d940848355042e08643bf403388921d7c3b180e1019e00cc1cf8095000a005c3b282850e6a1a8c1c086870c3a0bc41f982a5013e0e640e885c703ca015c2bd409581c2033c00280170eca0a14019875b05e221340e280ef0efe1e1c02bc5bf07021d6c3b18687000a17540ee81df00ae1d8c1cf818301d9015e02e8096806703943b2875f01c22c1435589ef11e6033c56d8b910d4600cc3ad8765000a1d8c07080cf002e0a143af82f1109a07143bf805d01de1e1c4d888dd019a26e435589ef069625dc351896302aa1efc27d807904aa1ec453a8a7d0f322b143ed8b9104ee2b6c24684f508b623cc58281df012e060c0bd874d138a02541868acf09de2b8c09080568067237427d89b100f2033412a87b1158a29d44dc875f069625dc4b181550f7e1f6c53e848d09ea116c1c087630d0e00142d985d50ba218042f085df0296157c252803309c6102402b4121815a1292067c00504c6005a04fc3810d2616cc34e82a50ba206fc2ed8469092a02ba041c2cb056100c62008358802f1d8c00b839f00620d6431140318ebe005c24885d6805b165c199401781c2050c5aa8b05006229d446e84fb136201e406682550eca1d8c070812113de1ec4562848d09ea116c4dc875f069625dc3ad801701c6258c0aa87bf0c4a0f7453e87990fb6042418888f317222b6c5b480e5029a271404a830d159e13bc57187c70b7a19a411686eb070229d43af84910d0e2da41a58b55000a26c44bb88dd0f7216cc2ea87a504ea1ef429c855f101e096c28d816b0bce1c0c0414017958a237427d89b100f203343b280e1024227bc24682550f6200c453a84f508b623cc3ad8b0517221d7c1a589b912ee005c0718962802f29d456d8b69158a1d8c5aa88dd02aa1efc53e87db0c4a1e6400b830d0ade1ef42368539005900c6002875b0ebe124439987630d0e18743b280e1024206f401881090c9616ac07280f101de08540d6879f03b601fc02e804f013e1c0c1ac84030ec205c4067820102cd027e360875b0bce12cc0f040318eca0b8400281bd0eb609dc3af84910e661d8c343861d01c2039437582a50f7202fc0ab829306b216840ed8401076e00c41de81e30efe09bc031809f032e1d0c3a0846f08e20ac420d82cb0e7e179c26f4157800a1d8c07080e50cc61d7c24887330d82062c15280bf0bb6179c2f2835b097a146c26f871d0e421d0c0ea81eb082d053614680f101de2092090c6ab0ebd03863b280e30eb903262858230818b1e1c0804095936223740aa85cb012900b6407825b0911005e5b48adb16aa00b2002c0050ece005c1a08764802f00143b381090b4e1d92002c01709da001205ec84908ea0aa2016c4ef159e2b8c01640b583622b3a056c75f092203941b640718ebe1bac24883b280871d7c3758322800b00143b2402d87ba1f1c2de8669089a08e45be8b7f059a0b4c36e81ff0f3a15fa002c0e30eba050c3af875d054a00b400b86870c3a02fc0028345019100160218ac511ba13ec4d88079019a09544f787b113721d7c3ae834b12ee258c0aa87bf1016005c01686eb054a124405a8adb11e61d6c30e8a89015a038406280f101de08542d9800500fe1e1c203834f032e1c0c090400592ee27bc3af875d0696258c3ad88f31362005c0218ac5005a))))) (q (q (q (ReplayFast.packedGroup 6 0x140c0d282ad0196144a0b0c75d01c61d920abc49102ad057e0e6828281e703cc317415d8ffa1fd4159827e8183138c0aa83950181056e34e864482af14d4151858f059504e6544882d0271052e24b875e818b15d42ec40a381461c8c06240d38ec61a1c1e3861f0b4606942ad83c70a02034c23f85330a41034e343840101a60ef205aca89016905262a686d7094d04f62098b690e5504e613c8800814309e4050413384f2205a060cac7102d02f63fe80bc811f085c0c64085811e0302040c06d010a0202079c7b70aa603ca089cb890ac904465c4884a82032e1c10840e9970e212a070ca7f0f3103565c881ee819f2e4411c40cd908a0bba062c64f05dd02c622d82ee8147193c32a40a1879a2b4204ac0950ebd027e28381888133140c299872c812b198c24281d480530dd434740258052042401240938c460e82043c56305bd009601480fd0eca00942d9868b0ece0014014810b010e1bac24880e30eba0e042ad81f107c60a9421d815706b20e6c292819d03a20d7c0b087430b02062a043c0eb0ebd01fe2d9808709e2038c03f86d5099e13341d440878d3a16cc375858c804b00940848028804b009400287670e4a1a8c3ae869f00c31d9c0188540806f1344130856309c100960128764805b100c1b94025804a042401440258ec601840168763000a1e4407187670eba0e04345855b02ae10ec03082770efa009440c82a502c6074404040258eba0e0434580050ab6055c3b3843b060a063c014810b030a067401881f500561dfc0ac815f004900b613b877d0d1600a43da811102261c443c3802d006d018603080fd005101863ad8767000a01840c786a30eb90186110875e805b0ff4016405b95b6095c27140378202182a016c0290f6a04040028061004e028c2518459084900a6014816f0ece1d14202802d000a155425a8838805b08843af4029800a05bc3b380290c5200b401b805b0c461d94356868b0eba156c1c0815707fe0ff4075875b0ebe05ec3c9802b01ca0284233807f8eba156c3a3869d0b660d5c3c083f50fca164c1c981d108fa0c1a02dc029005a05bc3b386290d5a16cc34581690fa20e7201bc02d02de1d9c01486290d1600dc04380950eba156c1c087650d3e055c3b1843b060a02643a1805b0ece1d743b2855b0d1604cc1c08157083e10ec1828629050a0bc43e986790eb609f40bd807f095a07d43a3813d005607542da85c7038a03bc3bf87870ae101fe3b3875d08761cc4314835903a2132c1f781a30e7e027c2cf850f01ca130a02dc0930eb605ec33c827d00b607d401580ef0efa02c202dc7670c521a2c3ae855b0702055c21d83050cf209f43ad81d100020fbc02d807f0efd016e3ad817b0eba156c09980e50efe1d1c02d81d504d60272058c7870e51024e345855b0702055c0f8840b06b2024a04fc32101ca005a04cc7670c52012204ac0e30ec9024e39887ab03620fbc2cb814b0d89021e01b802d02de1d9c014862907fa1d6c35180cd0ec900de3af80eb0ec900b60b78767005218a4356816f0ece00a439a8503005a00dc3af81770d3a16cc06e86290d16100c3b280e30eba156c1c080310dd604e434a82f7075d00de0758764805b05bc3b380290e6a140c06e86290d16021c0bb809301321d742ad838103e21eac20f843b060a027c3a186790d2e00b40b787670052024c34580dd010e02643ae843b060a00dc2ad8381083e140c39a81f1013e1f4402781490eca0a14178815d038e0714077877f00ca1e7a016c02d095a04f43a381d503361b7c04a402d8ece140c1ac802d0a820d7c37285190ee6056c3b6402d86b200b204fc75d0ece18a422382950cfa1c7c28e84ad06a502660718764812b1bcc3248528812705bc3b380290e6a140c043817701ba100c3b280930eba1244018843b0a820c5426583ef03461cfc04a82850bad0256190875d0702156c07280168127038c3b240878ebe03ac3b240498ece031414a403782de1d9c014875b01ba033c04a875e80531a2c0b7876702fa00a42d980490eb605ec030808710321d0404f86eb006e038c3b240378eba156c1c082a50876055c1f1852506b207442d885950ec6024c01b86eb0b661654049868b0eba156c1c08157054a0ffc33782f7074603541d740378f5604cc1d7849905ee17140f4848704fa1a642f9802b013202c4237803706ca10cc0d5824481ab00ac23380a0813f1d94075875e810f05f4024875b00c200a42d9868b02de1d9c043875d0ab60e040ab809f0dd60a9421d839b03a2149433886570b2a0fec3f480930be6119c2e283ae813f1d94075875e810f038c3b2404982de11243b3402982fa05bc3b381ad0eba012401480d510321d9404380cd0d3e1d8c077809e81ab05bc0be81ad0ece1d7402480290d16156c1c0815701aa1d9421d80e10ece100c018839b0e66145a070c69f083e1d8c027877d06e219743cf877e81ab1d7c0b5819f0eca1df40d940cd8d161d742ad838102ae10ec182806104ee05ec1ff840300621ca401781d101ca00ac23380010b021d1c3bf80d5009e0f1c3cf820f0ec5021e066875e8053018413b868b0eba156c1c081570ece0ff429687ab0ec610c422c87650efa00a42be85b70ce900a60bd875f01d200a43c380a2809305bc3b381ad0eba1a2c2ad838102ae07c43ad83fd08a601243d584570372) (ReplayFast.packedGroup 6 0x27bc3d88ac70fb6016c3e385bd0922095c56d836901ca03c4077818300ae049c13c8a89002d013608087cf0eb601343be854f0efd01fe0c5875f0d5e05b43e540558e661d7c248843b0a0607c4205805507360d6404b86e900fd0336301876480bf1d6c352883c808b27bc02240558ad607f2022c7fb01c60112005c18b0ebe1d9c1468301050e0c0c106810b001603c406640038eca044c00187450c05000e02a81170006017c30187430e8220640c5875f01fe1f4402a828d01e503fe07f85b7007903fe3af840b0e4a1a0c07f8540822f18143ad411381c61d7207fc75f09ca11fc243814908761acc1ac86a9046a19e421c843d0d360c8c37286b70a961dca079c11501e203bc1888824810b1a742d986830c2a166437585c90e09017e3b28003031601543af805f01c61d743018819010a03cc302875a81e71d7c01e86b301ca03ca042c0850c0a1d6a079c75f007a15ac2db85830692075202ac0550ec9037608e81f2819b1df422540b78ebe158c20c405581c60152055cadb100203340c687c700b60ba4562882a8153049c1c5870480ab180c1a280030e8a206402a86ff03161d7c3ae85030d0612442d987510152140c3a5818306d102a6043808b824e060c1b440878b661a0c056870480ab062c3af875d0a06000c39288190d0610ec2a086b30b660f1c04c85f90702156c15284290baa074405683b503a900f61df857c80071d943b18003007a1d143e68766807b000c01086050eb500be56d8257105100860c5814301c61d72001c0030c05002e37584910e7216cc3c9869d048208f40bb86a7068e163401586cb0306054a001c3450e8a1d043a180210e061bfc01e802f0ec6095c0018763051a18aa001c0e316d22d545828ac704f229d40c589770822271400589ef0dc62a243268adb097e0f743b1875f01ba23cc07987b70a761ec4323805b0f8e16f4334875b00ee1bac2488503008a1fec397881715c61f0c39581110226196c3fb8b8300aa000c364818306d101464bb875f0eba258c1a586910b9500be2d9850303161d7c34e817709221bac2cc8677005e173a01ec0210dfe1c0c3a1874110320d140c586a30eba1d8c3be805100fe01743ad40178ec6084c5aa8a75031625dc20889c500161b8c4b182070ebe1d741a586e109fe14ec3d884f5158e01143fd87db01620f74334872f102e2b8c146830f0f861cac08881130cb61fdc5c1820308ba0dfc274855b007a066400b407f8ebe0dac281817107ca02140b98097031e15f418285310a6e081437284c509a616043b981d508c2048a02ec0f101de17b2028c77d0e76045a017c3f50dae021c1d840218e8a0d1402687630e861d0440c8021005e1d6c07880ef00ad01363b1825703161d7c06e88f30f6e27bc4bb80e316aa2c1413c8a750822271400586e31512193456380dd11e603cc29d87b10c8e0cbc1ee87330a061d8c3ae8963069610ec40288270ff61cbc40b81550f8e055c3e18ae315b6056c0bb8627080201fa022c7b712ee1d7c3ae896306962014413402f83161a8c281875f02e6081429b808507ca15ac399875d087615f418286b30b0205a40c780970e7e19b43f086df09a608da010c18b0d461d7c3ae87630efa03c4077877f03b606543b1877d0efe076c077829f01e2019407286a30eba0bc4142881901fe0d140c583210de215e40c7875b01160b5c3be80ef053e1dfc0da828501fe1d6c13b804100ba056401780ab00121b2c010805101520e9c05b81d7008a013415e82fb03a5022e13b804100ba16840ac802f01560b7400480a901161dc4192824c832b1504359857d00ae1d6a0c7c75f08760c14281856b0afa05cc1a4878e831b1d941ee8024831703ac3b240298eca0ba4014408980ee103c044875a831310fc3f882fe830b0a4c2a0417d8c3a16ba0b9c56b0ed905be1ab880282d31d743b3850307ca102c2b5857d09220d643b685810a82144428a871306fe0eaa0b1c7670c3a211a094c5f9003a0dc206ec7330dd605c43f985d280931d9c31480dd009104063b3840b0201048e1bf83ac82030f940ce40558b6605ac5be8b7f00aa203c36c86dd03ce05a433b40d388160742014c33705e600962de831f020100163b280eb004a1d94002877d0052153c3bf40298eb6050c3b280e30eb900163b181290ece1a1c002872500c205bc01480d2804b1d9401280eb0ebd027e3e3881702c50096002817d0dd604a43b38765004a0b840d0831d01d6039407880e301de01943ae855b08760a940b9854f0efe0a441a78001032a18342fc81d10b36027c1dd842702461ccc248866305960ad20b9c1290ece10ec152839b0dd61d6c1c8817307ee07420bec005025205bc15280d38ec61d9c392854101a60d620b7c76501c61d720b0c0b115c6138c1ee87c3066e055e2ae8156820303a4080865882af05840ab841316d105ae2b6836082d31a6428184a10de6158c3b6416395c61f0c19c816082af0e0c0ab4161906a19a406782cd03fe04445aa872a82af033c074860e82531d941a0812901d61d92094c16102ae050c3ad81090eca0a343b180250342083417086090a9e00143c4829702520d3c078822b043d055e08480ad0eca169c399875f054a1bac01282e1051a0c440b181a1078a0ac415680bf000a055c065826c82c718743438005078e156c04c87530e4a)) (q (ReplayFast.packedGroup 6 0xee01d80b480f3002c4d88079039a036c4bb403d92c6005a001c0030079002e0058004800707fc00181ec82af1ccc3b3405180a21d9a06ac00301a902060408766817f02fc3b341538d221d9a0a6c6670ecd052625c8766828b1aac3b341418f921d9a00ec01d0ecd04fe2408766827b000c301407580ea1d9a098c5250ecd049e2d88766824b11243b341238e121d9a08ec7bb0ecd04663bc8766822f106c3b3411587ca1d9a089c3d10ecd04461ef8766821b18c43b341098d661d9a081c6f70ecd040638e876681ff18cc3b340f78e421d9a079c7010ecd034e2858766819b14343b340bb8c3a1d9a046c7430ecd013e3a08766809b0d343b340338d6a1d9a001c76501d603dc39983410ebe001401980f30922023435880e50006013402786330a1a148c093852b023a040c3a6836d0dd605ac12484dd0d92163c21787030df21b0c13783a503921a343c184d90cfe06643c2404f800a03dc0198341011a1d7c07286b101e6004e3af84910e660a941b686eb017e02ea001c0cd068200140b6808d01e203bc10a800300661d7c07280f70d6203cc18887330eb60f941a4804908160d64009877f0c16034c28f80010ec6013c0d180ff0d06061c27c401389221ccc009803f089e04c403183cb0ed60532046c0f3019a0014001803302da04243af80f700ee103c03e807b0eb615ac1f280490502034c02787630c3a1d7c1f2873308161a0c1ac817501fe023424e86f506c503fe3af83e506b215ac24887330daa0f7c0e88349024e18f2069c311021204b405580cb00021b5403a80d2819318a406484ea819b1d14019875f019a159c28484050aae154207bc109068203c4077832d051a2082079c0ef01e2042414c83410652085438c40498eb60d9c02440e982ce03bc14f40df803600640cb80ec81bb1d744b1801707fa23ca06bc76501ae1d7c1a580e30eb90036005875d04be0c7400680de81af03ac3b240bd8c521d9a059c0d7017a02cc35440d7881e10342d640cd895600cc3b240bd881e10340b340498b760122055c70f0f36073a00bc0910ebe25dc1a58016813f01e412a84e701ee1b8204cc5b30c3a1a0c3a84097820a1f1204ac8110e2e1c12047c145005e210a045c1410df9021e4d8855300f21edc12a89770ebe1d744b1834b100a02f2011ca8914ea193401140838306159c0b3403180621d9a03fc18302f61db2039c0e9027a044202ec1970219011e1be85ef0ce501164bb80450ebd00f616687d105e9001e0bc8006807703140fc881680471cbc13c84bf0c8e138c04f401182ca1d92005c76503161d7c01e80030e8a13f43bd4003800601dc3ad818b00ba050c3ae400380e601fc011803b0016062c02e875d02861d6c008875f092200f43998503041a1d941a086eb00060684170828d061e039407880ef0cc617742cd86c30ad206dc04581d480771d94005803b068203c414e402380e601743ae8003001609a43b2803d0316050c3ad81a105c205b4025831d0a9e086c0c2810d0f1203c4077877f024a01940c98047004501fe001807f0eb6002c3b282e10fae03c4030407f831601740a1875c80e7002c3b2800303860704039875b0e1e0106020877e80e7017403940498d4a1d7c1c886d10eee163c354804880e7062c0a1875c80c3153c145405d81c61d92005c00b0eba038c3b24055958a19cc3b180a3102e02ac0c683950ddd01261ae804301ad002e005818b0ebe15ac1c880708017002c3bd87648017002c0c5803d00921d7c28187630c3a1c9421d85410d660a9403088090d721d7c37587630c3a1c9434383c7034a039404a400b8eb61d94001804900160136039877e80931d6c3b286050eca01343b1803d00921c942a0818b0ebe1244375813f01320a942178359076e02b40ea404d81c61d72024c0550eba062c3b2875b00ee01243e88003007a1d7c28187330922022c146804c80ab038c3b240498eb61d943028003007a062c3af87630eb601243ae80770c3a1c943b2850309221ccc33081630a5e022c149804d85c2062c3af84910dd601dc08480ad00e601fc0ea877f0b1e065c041404981c61d92022c75d12c61f7201ec6030ec9004608c8010804317e4342400b8382023a001c0210016062c3af800309f90086351875c80171d94301802100161d8c00185b302fa18143ad402180161d8c01080030ece140c0b140218eca180c281800b0ec60d04001818b0ebe124439986610d660084281834102e21d2c3ad818300ee0da2010c0e30eba00f43ad807701161a0c2d980ad0e09005e402815c8017005c00180490eca002c08a87688017005c005800303161d7c071875d0876008400b818b0ebe0f6c3ad877d00b90086398850302ee056c1f685b30d3a092c0e880dd0ced002e3b3800b0f9a1d92005c0170eca1d9c1a0800a802f000c0c5875f002e1d9407184fd0eb9005e00b80210eb618143b2402180421d9200bc76501c61d943d6818b0ebe000c3ae84fd019a1ccc0c5875f0eba10ec281876500060134066873303161d742818b05041a0c3c084835516d201543ad88f3002e062c3ae80cd041a0c3c084835500aa1d6c03b87330a061d9403f875d019a140c0c5875f09221ccc106830f02120d5402a875b00ee022c043401796aa29d40c584110eca271403b804512ee258c103875f0eba0d2c370862f0a76) (q (ReplayFast.packedGroup 6 0x1bec07880e312c62714027808d00020a3c072802f0b7e071403382d700a22c145aa814513de29d400589b112ee057c37181cd040e126c29d87b109ea09e454487ff138a1b3c13f872f02960f74158875f0d06124405680950b9a0084562831d016a0ab434e80850b32032c27286dd07ea051c253402f800a03941478001028a27bc53a800b136203ac4bb815f0dc6073403b800f003a1bec07880e312c6081c24d853b0f6213d44e286cf16aa03bc027808d0ebe1a0c582816d0b6609e4028827f0f2e124437580ad028602542e6857502960f740108ac50096056c0328289032202d43068093014e1e4c11d802b013500865828b55028a27bc53a800b136225dc0af86e3039a081c24d853b0f6213d413c87970aea052c1ee875f0dd612442d98683001a04cc3e3800307020a941f18111006e00f422f8085004200c4241401d8b6600340078761003a0034017403d800a2b6c0b687c3011e2b8c40b8ac50096056a017c12702f5008e3af8157015201c200ac1150191003e3b287ad0eca1d8c2a7800f04161dfa007c7630a9e00545828765028a27bc0178a75001626c4075897702be1b8c024868b04ae2b1c00689c5001e16fc2bd8a8904f20534326809f0f62191c1978023008209bc089805b0f8e0ce412f800301ba01b2011c7630a9e1dfc3b2400f80c600143b18015160a1d940a289ef005e29d400589b101d625dc0af86e30ebe095c0248ac7138a003c18e818900ae0a3c14482230b4a2da413c814d0b661f04117809f11e62b6c3d8825f007a008a031c7630a9e1dfc3b2404180021d94075875f0082038c08882a50eb901063b2808d009e0004563814513de002c0758977136227140a6809f0f62191c582875f0d1600340ab812511e61244375804115b61a742cc845f02e20fd401885f901421b542fd85ff090602dc1f880d0808309e40a289ef14ea002c4d8897702be1b8c544864d0ec6095c3b28ac716aa097c0b0803d04b9005600287650ec600540828040809300143b2876304a2153c18e878b04161dfa017c1a90009009e4798044801b061400589b112ee07340a289ef001a1ec412a80d70dc20532006c02701761d8c0068764804f0014013807d00f601dc0c2875f0eb615ac05d87650ec603fc20581770091009e031818501761d8c05e80e700b605144f7800b136225dc0af822504ae2b1c56d8027017602e2013ca7509ea12fc00280bb0ec6002c18e8b050f8e0ce405e854f021a06143af80ff0daa012c3b28ac7028a27bc4d8816d000600bc0348005017a2c1405d876302ea06143af87c70672000c017800b063a15e401380a7021a03fc36a8ac7028a27bc4d889c5091601d400280bb0ec6012c3b2816d01e2056a03ac25d029a035436780750dd609fc09c84b700a101a60b481d9014a056c05588f304ba097c01e4063830a1d6c0a14027800a02ec3b1800b063a06143af804b0eca2b1c05e814513de057458289b102da055c4e2863f0256014c08580690a5205a4031848b0a56060c3f588f30f6e1b3c3fd8003005e097413b802702b5039e05d80b9031a001405d8ac714ea1f6c323818500161d8c0258765028a27bc4d8816d138a062c367827f00a2039c0ad418d8eb604920c5c005030a25dc05d876300961d940b680d70dc2081c4b180e702b50616075876480db0974017406b891e049c0e8406980d601a4182818500da036a0c4c00502da012c2a7819901550296036806900d60e34052877a830f038c3ae418581761d8c3b2800d05490516344875f028a1d94071875c82b7025c02b413d800a1f440ad8606826704cc070804702a9028e40080a2817304f405c4127827a049a0b0c13d02c100ce09e8032802704f40098766819304f4064876682af04f40ab407f827a01fc3b34023827a008a04cc13d01321d9a02ac13d00a905f609e818c805304f40144025827a0092028c13d00a105ae09e816b0ecd036e09e80da818304f40604093827a024c3b34031827a00c2040c13d010102fe09e80be82a704f40a9414d827a05320a4c13d0291051609e8144828304f40a0409b827a026c3b3401d827a007209fc13d027d05ee09e844280eb04f403a4131827a04c2092c13d024905de09e87e30ecd048e09e8122823b04f408e4175827a1d5208cc13d023105ce09e84bc822f04f408b4115827a04520b8c13d08d61d9a0b4c13d095d044e09e8112822304f4088410d827a0432084c13d0211059609e86ec820704f40814101827a040205ec13d017903fe09e80fe81ef04f407b40f3827a03ca069c13d01a5033609e80cc817704f405d4039827a00e43b34163827a167a046c13d0119013e09e804e82bb04f440c876682b704f40dd4129827a111a026c13d0099028e0518128827b04f43b240b595b609e45448a750e5e02d4047815a82ab06240aa876282b71f1c001403d807a1d72013c75b004e1b2a039c0eb0ec9000e5aa855d0b1201cc001414b9002028a09cc14b09c2137c0c18822816302c4391832e81431d8c0068764811f2b6c07c80a115c6023a05aca89027220b405a4129958e1d8c12b832e81ab25dc06b86e081731d5405c8004819f038c3ae4003800603540674037806e1d7a06dc1290ecd02ae00580aa804b00943b240c182fa1d9a016c5b9005900360068004800f05b400340978016025a05ac0c100b5) (ReplayFast.packedGroup 5 0x1d9409480eb12ee073427387b109ea2b1408381050e9e1d744b1820709361b3c3fd87db16aa0c5c18d8279004e205c149857b00221e3434180190036203c08487970ebe14bc03b81590efe00745b48037035e0a9c2d28b0504b2058456d8035002a0272012c15505e61ecc0124029822a02940b24027938a002c4d8875d12c6081c24d86cf0ff615d42e68143004d00765828054802f01442e64013804600a4002802300161d9418e8ac5019e0c840a289ef001e18fc00d801903d201dc00689b102da055c4e280e501d6038c3af8977028602b44b186eb0922073447984a5002e02440438045091a1734582856101c2011c058802f03b6041c04182a5003a004c0b180ed01a6068c098402f8eca03c4170800f0032006c4078b550efe0a4406f819716d20ac40be82d30f8e0d1c0904029863a1d8a011c765001e008c01e877f007200cc3b280e3001603ac017800f030e050c4798087028a27bc4d88963002e25dc0e68091091a15840188ac50c7e271402285cd01c2011c05881e9015a12943af80190036203c5aa8b6914ea02140628adb15c600a201ec00f0eca008c147877e805f1d9414280330eca003c0f4800d02ae061c23c87d9058a0b9405781a3027e1a0c1138111005e0ee408f813b00d6149a017c00f00661d940c38479001a0b1409f86830fb20b940d18227022216cc0f480af0062055c01785a9025e14a4075875e80470014005816d020e008a01cc2e100b900de3b282f100720a6c2e340338ec600c6002800b001e05b40258059018e014c083876500621d942f8877e806303c4148402f800a07a4006800b02da04ac02580fb0b51008e01f8052801f003c3b2401d8ebe01c41c78164801f001400580eb0ebe0074078800f00ee00340b681570d0616cc067802f004603ac3af800f019e0a9409381108047058c19080ef054a008c01882e10382065c15b40318e1e073c0ed803f025a032c037812703a1008e002815702e61f44006816301ee040406782e1028a1d7c04084910dd602b423186c90306158c31a828f032e0ac401186d30bf2207a017c005003a033c17085b3001e1a0c075875f01e201dc006816d005e042c06980cd01e6040c041811d00620a9406d84150232000403040318ebe02fc1c78070805f003c00e80eb05260b842d986830ebe00340ab82a5024e05ac24886eb006600c40b280db0cf2043c0ed80e501de013c34c877f069e0db405b819705620adc16581170bc6162a011c00d02ae00cc02681630196203200ec00501e20074387807702da03ac3af800f0df6039404186830b661d342488127054a0444011401d801626c4075800f003a)))) (q (q (ReplayFast.packedGroup 4 0x1d7c20583630692030c1e1401d91e601142e6861b0041005e0b1807f02ca0544016837b026900460038023064200340ab812901a60334008401581c61d92008c0050ec6048c3b084150281001e18e80228007008c18e800f0032006c011800d0642004c53a89c5001626c431f82db028a27bc371876501d625dc0e684e70f6213d4003827915121ffc58280d7029a1b8436787fb0e5e004440080a30b6607a43b18ac50d0609740aa87c70aee000c32180f90b9a172c028815312ca022c0d182e3058500465b48b55101e0c7402a4009938a002c4d8875d12c6081c24d86cf0ff615d400b400784ee0394002800b001e18fc0a289ef002629d43b28157001a008c190810b01d6041c082874f004e058c18e8763138a26c416d86e312ee073427387b109ea2b143ae8963040e126c36787fb0fb602c4149857b00220c6c18b80190036203c5aa875f0922046c03b802911e601142e6803b000e008c005831d0ec6004c53a89c51362003c31f82db028a27bc371876501d625dc0e684e70f6213d4562874f0eba258c103849b0d9e1fec3ed80b10032006c4078b55030200940048b68800f1e3400a8179000e08cc07a802b09be1af45b48024802b0014011800b001a0c840ab810b02c60c743b1801314ea27144d8800f0c7e0b6c0a289ef0dc6) (ReplayFast.packedGroup 3 0x1d6c0924003960a16cc002807702da000c00a875d0eca05140b3817f0ebe004407280070ec6004c53a89c5001626c4007863f05b627bc371807909ce1ec427a80d712ee258c10386e10d9e1fec3cb80090d06060c0118321003600640f4800d16aa203c13c805516d212441c0801708020524066810f0346036417282c2802f001400580230eca051403b816d0006059c00780c702fe1d7c07287630d060c8400f801903d200340ab8017000a002c0118765028a01dc0b6800302ce03c43ae817f01ca013c04689ef001e18fc4e289b101ae25dc4b182070dc21b3c3fd8ac50ec6060c009832103d2034c079801d0ec6)) (q (ReplayFast.packedGroup 2 0x163c001800700e61d7c09e875b072216cc0b74009800a000c00580fd000e04f40b6807300961f7c3ae81430eb5001e3b28003000a0514302875b000e1d8c2d980c0800f0014001800b009603f40b6842b026e1d940018005028a05b402580970b6603f430281670eb6103c14f8199034e02243b740038006) (q (ReplayFast.packedGroup 1 0xfc09b842a8003001400487630132000c0028007028a1f443a7875d0eca00040b680730ebe04f43ad839101fa059c07281830dd6010c059805f029e) (ReplayFast.packedGroup 0 0x500060514005816d0eca03f400080e90efe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900800a000008000002000000000000020048000000820080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900800a000008000002000000000000020048000000820080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900800a000008000002000000000000020048000000820080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 59, 87, 90, 101, 157, 183, 205, 207, 219, 228, 231, 234] 0x4900800a000008000002000000000000020048000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
