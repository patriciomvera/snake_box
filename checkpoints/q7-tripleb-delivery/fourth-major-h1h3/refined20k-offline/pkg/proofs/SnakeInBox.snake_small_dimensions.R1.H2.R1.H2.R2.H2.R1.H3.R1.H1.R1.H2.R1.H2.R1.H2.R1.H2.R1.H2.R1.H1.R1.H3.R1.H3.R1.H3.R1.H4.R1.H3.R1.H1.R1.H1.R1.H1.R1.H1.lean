import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x102a03) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb6d66234)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c678cb)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21e434867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x10e615266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10e195) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce39471863)) (.fork (leaf 0x1021f43d83d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb0d5a2b2)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3384f) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de33c6384f)) (.fork (leaf 0x102169) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1dd)) (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x107147) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e478881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x126645274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1a433827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x12781e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x10817b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c428831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45288d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12589a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7506a)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4581300)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2781f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c6784f)) (.fork (leaf 0x107169) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x10d197) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e859) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a233c668cb)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x102145) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286))) (.fork (.fork (leaf 0x109159) (leaf 0xe25bd24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x104a07) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11b806)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c821) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba354668c5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12581a)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de344678cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2644a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb155b2b4)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x109151) (leaf 0xd159b244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x104169) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2c45688d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb5563234)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239454869)) (.fork (leaf 0x16625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109153) (leaf 0xd4da2246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104159) (leaf 0x12789e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2ec578ab)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc8589310)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa25449815) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738e3)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x104147) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394718c5)) (.fork (leaf 0x2022043f871) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdb5af24a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4d82302)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba24c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0x133836))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x138840))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x15a29416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0x10a169) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f23c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1bc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd5da4246)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x103145) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x66a192c92111a10c8e3698b030da9080e101881114e50c8653586a716061a9218fca23145a2a0a12ccce504b2339a18ec143095e070a18dc873163a21c218ac7f5141a25a20c2c18514dd0c4e53982e103c10c464908906861f1954538408d811a29b2182c4fd14ed0bee19a833103310b0619c82c085e7050c22442ed94da04dc12342eb9012232a174c8d11636233a173ca3111950b9600489cf14562952171ca6700fe0a5c06542e1929e25440cd42dd946229da16dc42705b3148427c42d79236248c54142d38a4629b2167c8d9059d0b46488890b150506160c288bb059f23740cf42c1866e066215aca6d0a420ace045823c855b19944a88640855703f407f819c854b2b1c39c42a3943e284c28042a194da091c55a8242853f022c536418594de22dc0c288ba85370ebc1d68198853310444814295871a0e4c0ce429383460f541e2806c85233bbc77f41bb83763522145c1bb1a8d0a260dd8d44850f06ec6a1428583763502073c0e718b90a0e0738c5a8503039c62c427f81ce315a13ec0e718a905460a88c4e84f30544626427782a2312a13ac1511891096e0a88c46836b06d4618423b836a30ba11cc1b5185908de0da8c2a846b06d4614423383ae2f3a118c1d71799088e0eb8bca8443075c5e4421f83822eb20e4c1c91739085e0e48b9a8397072c5c741d983962e320decb7f03b206f45b8420983b22db2103ca630625080e53183108403297c17d414794c6051a096ca5f025907e63fc8a7083ef23fc590890283c329cc518880d132d077e199848e83bb248447e41db8dba2bbc36d41cd8cbe1b6a0e3c6e10c9a1ab20e2c1a30b8a16fa0dfc0f514d106ee69e80011a7d06e603a806c836f29ac35786ad10920d840208a6680670d8c019836a836b30940d28c2682a3310c62281458cda29b40a28a7281cf31440d58c528017002c6058bfa8017076c07381d717a207545e181cd176607245d18151036e06e40dd81bf036a002c77e8efb1665002e0058b40836b06d45a741bf838a2d620ddc1bf16cd06e60dd8b76836f06dc5c34151838e2e52073c1d703aa07040e481cb17ca2f9c5e98bd5179e2efc5e08bb5175e2e745c780e7037a06e45b78b7116d62d7c0a88b5c81cf2dfc5bc80e714d1076e5f48bf683b307645ad81a116b907660dc8b5e83af2f140d38bc683ab07040e68bb0838307540eb81c1037a06e45c08b8316f62dbc5b88b6b16be053c5ae41d783962e420eac1c9173d07360e681cb038e2e4a0e6c1c91741072e5c48003171507265cb81a31731071e0db81c1170906de0dd81b716e906ee0df81bb16c906fe0e281bf16ad07160e281c71df63be459841c780162cfa0e2c1b5169907060db81bd16e506de0dd81b716c506ee0df81bb16a906fe0df81c11df23bdc59741c180162cf20dfc1b5169506f60db81b916c106de0dd81b716a506ee0dd81bd1dee3bd459641bd80162cea0ddc1b5169106e60db8b51037206ec7798ef1165106ee0058b36837306d45a241b7836e06e477a8ef3165506e60058b38836f2d1c0daca631685002e52f8b3480130024573800a83670024572800a83630024571800a835f0024570800a835b002456c800a800f0024565800a800b00145498006835700145488006834f00145478006800700145468006800300045458002834b00045448002834700045438002834300045428002833f29945308a7e833b298c52f8a7c833729845328a7a8333297c5318a78832f294c0054195949a002a0c9ca43001506464f0800a831f24ec005418d9272002a0c5c9370015062640e8006830b206c00341818fa6002a0bac679000d05c631f800282df18f4001416d8c76000a0b5c637000505a62ff800682cf17ec00341658bf2001a0b1c5f5000d05862f7800682bf16f4001415d8b76000a0adc5b9000505662db800282af16ac00341558b52001a0a9c5a7000d05462bc8002829f15dc001414d800e15d4002414b800e15c40024139800e15b40024133800e15ac002412b800615a400041298006159c00041278006159400041258006158c000412180061584000411d8006157c000411b8012157400541198012156c00541178aa6002208ac54b0011044e2988008821f14bc004410d8a5a0022084c4c30011041e210800881df107400440ed88320022075c32d00090396195800481c70ca400240e1864e001206fc32500090376191800481ab0c8400240c3863e0012060c31d000902fe18d8004816f0bb400040a585d60002051c2e9000102861738000813f0b94000409d85c2000204dc2dd0011026616c8008812f0b5c004409582ba0012049c15b000902460ab8004811f05540024087829e0012041c14b000901be08e800080d704640004069822e0002033c0a500090196051800480c702840024061813e001202fc09d0009016e04d800480b302640024057812e001202ac0930009014e0358000809301a4000403f80ca000201ec061000100e602d8004806f0164002403380ae0012016c055000900ae0298004805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x135a036c1a300e601b22d3c1a30152022c036449f85ea29bc0fc849f11710e160d28384894b129453b443d94da04dc21e4441946229cc51b82f314d900260048a54838f071c535423d94da1104222823c86770cec0ee45a594ee283c4a589f6855b069415642db85b629da16cc2d914e9168e307870f038903d607a80f8814f069c05345018a0229da27cc4f914ed140e2818a768893112453945a18d5e29aa1edc3db14dd167e00087e08b3b25ac5384599933229ca2cbc9a114e5164e4cd8a728b230014411458f932e29ca2c5c99f14e515360d9854c8197032c5334589917229ba172c92905c9051e0a281468b0b00041774583917629ba2c0c1ad128115fe0d2811e87b30f6453743dd87ba29ba1efc3df14dd0f861f08a6e884b06b4212457d835619f22bdc1a300d903160628a66819f033c53340c7818e299a064c0c914cd03360668a668af30684017444b889629ca229c45314e511462288a72889f113c53944c7835e131a02ec00300b9121e2438a748917122c53a4577834a1902120c24114d9090e1218a6c847f08fc53642df800e0b7a122c24514d9123e2478a748aeb25b4538457392de29c22b8c6ab14d515be3528a6a8adb1ab4535456b8d4e29aa2b4c97114e1159e0048a548acb27d453b456392ce29c22aac9ff14ed15464fd8a7689f727dc53b40f381e629a2078c0f114d1117627d8a7688af068c2df423980121552111c45708ba2a020e5c239039630646088c0f14ce041453441cb84462fe42a88a6717d22fb40e58bd3015e2f522b0c1e3057e0a3a2afce01079e380a2aec79d160e1e8219fc33d067e06622adc703059d156640682e68a7723f458f8902863b324c3748c94862b0c545384039801214ec2aa402b807200ac18e40f781ee29a22abc1a11052166c2c041cd8dc20732299c53316f9088e1118c028a37146c76145538a363b022a8c2231809144e2898ba889d313a45dc43959b620e546d9454f9c02237c701454b86c603741b245499a461f2c690454799ea336466845459b62221c6d9453f94ce031c55380c48a731eb43ce44b193aa12c4539448d82861142242c36b152e0d9a226ca750856102625782d8869b10240fb430f828229b216cc48d15a21212118c2d11205087e46d88d71505081e16c8a7683af299c0678a9701950756536824b048907061a68a76836b034c117415187da237c53740e7889a29ca069c30f14d502f65398451089203544078206801714e429f80e702a2072462081b50462087c00581c103aa075c6108c2317d2034c5e98c0f174a02f453340d3975a2f042a28bd3181e2ed40698a688a8b2f3c5de8bcd17c62fcc5fd8c06843f087c5ee8be917e108c65f4823117e630240058c228a7f1444635453998fa31b211dc51118d1072611d8539044630240e4823117e914e660f822318062fea111c1c917d22fc20e5c1bd17b107260de821f17bd06f611185390a7e07240e58533037914fe2898baa8a7313a45dd453396f2167c5bd45319a5e001c698452f9ada00146b7452d9af620cc6be452b9c66249c718452994d629c474989c71d29146e5388ebf097e3af228acedf03663b82119cee700123ba2118c21f17c608cc27481d5177d087e11885150a26087a28ac4e91779144e5d28a6701022e9a288ca6b18be1a24630450b9abe203c6b04507849e08b403c8a6689ff08f453644fd833620bc47e427399ca09cc67344e9976a02345db44e79b5636fc6e08db11b66369456a8d9c89bb067c0d3819c89af197c36c44d59112223c0cf44d1828a023411e44cf94e225b458a896e89970e9c1ce819c899329b409d843c848f091c53641df94ea12b40ef44c5897e29c2261c4ff14ed13063548a6a897f28442888a7688eb092c1268251033a0e6423a8a80895307940f38198894b28344a189fe89431ed4535449f941a29c224dc0c10339126624984971501125654082b90496090a248c80d11a51226155819d00760342240c51304a208b223dc141047911de15480ca88eb124c1cd836a8167079c03640b1816202cc0cc446d886a10cc0cc446b94de1fd44878a0d08850cbe0028113021e0cba234ca6f11762c5445e4447852a0d92221c8b714dd10fe4b48a70887b0934122443b847a090c0438439849e067221bc7b514ce100c03f80c688470a5c154879c884339e44d68e7a883f23c447a819e883b1bc4541422f84562a74117441b88a62acc2264419923a24a454144118c1e23f21f3ca6d09ee139411e426399ca098c67343d79bae22946ec43d5864e066c34287a287a720ac0cd43d1905623fa1e7c8eb11ce067a1e6cc99195d0f2e672825319cd03e607c8a6887871a043d243b794ea109c2568380872f22fc537431b901a274c18d4389895e0e021c3c685070b19243204381890a29d21bfca7314620b844cd437d9d4e06bc7544379904e24121bbca6901f70b1c07d437581f629a207aca69154603d2046c08d14d10dc66e98de886bf38f40d68e3e86af3b241ab435b95ae140218cc4bd063106c60d88ed286af06c47684351934e2694541434d8a062b0c27c434b933a29ca1a3ca7313322c9c4ce432994620ca21a2c64f033d0d0e3ff88d086831c343204149897a052219ac6810f761b8c36d432d8dc61b9c541432b90f62bbc43c4329901a232a0d8cecd03623b3a193c7250e46)) (q (ReplayFast.packedGroup 6 0xc8234fc30b0b091a7629085048d371b840cf4699863a32720decbe903791a5e6c88da48d27324c37e8c948d2339e44dd8e7a805b032c01680c68d1f29cc0738acf08a11a3672d8e6c8cfb08ec14146638362154c331441f81fe29a20b4ce01083e380a0b2c16902ca160a0f7c39702ce110a0f6c1ed03de066233dc089014d19e6518852714e519de00081988c870aac066416391a6058c46541118c8615da085cc11181e042c088819c8ceb15dc0cd46738d1229aa338cdf91c1919be6a582f91a9919b6256848e861b0c342c241578ad6055c2b6466b9cbe39c4740466982a20672333c6050a5606c42e8866384760d5c14146619986336230ec61d14e91976167819f0ffe234a32cc50f08b919564498891150519465388a6b0ca6271c2b943c38f5a0f0a17cc1f905f229ba326c7ed0b5919061208ab1048518fe3d686810f4d18f63f985628c771e6c58287a08c731a34345819a8c6f1a3c243457594e22a0c1a889bf0ae918d615e828e8c671a1c342819a8c6300cc317c9c714d518b63428384831315cc0c4843e8c5725144a3819a8c531fa42cf4627928a187a312c1990952047a311c9a91356067a310c42d084e29c450784fa897f143c25f84fa8c3f1fac2d6461d890e2ae424742c9856e0b24540461b85ea161230cc1ff03fa066230bc073018d1856218842f0331106e20d8a72897f12fc538460d806a05e42bc460b94ce0104202890f018e01fc5374609929625340cd46079296173e402859e880b244c2028a6e8b9b1a043d687a28b8f01ec06545c39cb239aa144ce4d1c520a222dfce051c2d16f62858df68b7737746fb45b99bba37c22dbcdb71b9516d61108da08a9336346d045319b1a369a296c5310a59150e6758cfe8a8333ac6824417882e3352297ccbf19a914a665f8cda85f70bec657451b98e6322a11ac235190914566398c848a2314442e78e068a23142c2e68df28a17142c2e38dde8a170a142e18dcc850b09dc2a48db884ef08842978da28443142c1108277050a354a285c50b1b1d088626e82210b7e345a26ec4bd0b7a340225ec4950b7633b224ac4170b72335a20bc4170b6e330220bc2fb0b6a32c2209cac30a1a29b4284849485f709f42888c9a84fb08d413e8c868373068c009829b037108d612d823518e906860bb817b0a7229aa017c00f001a068402682fb005d0ff64998412870f0e9c4468895073a13721a0c68b128e0694332864b06810b560d2894d0e460e1a05dc2d501750fee20b83fc8777105c1dd43ab882e0eaa180c4bd06010c5e2a183fa85fb150c18b42098a820bf20dec1bd17fe08242948c1684b706f412d851518010df61be851a8a6714cc28d45d386fa174a302c5330ba5180e73b8e868c0339d474345ff9cee3a122fece751d0917ee7298e648bf3394c73145f79c4213a22facdff1c2517ce6fe8e128be337fc70845ef9bfa38422f6cdd31bd517ae6ea8de88bd336b46e145e79b5e370a2f2cdaf1b89178e1438d988377342c0dd45e19a1a06ea2efcce119ed17766718cf88bb732dc66545d999723332005c00b194d06f62ec81bd17b517665eb8bee84673b5c11942839daa08ca13cced71db508ee76a8eda83930724647421783923232005c1c9001632420e5c21718ed07262ec823b050609e40e581c9187d176610b8c7a8bab085c63c42339db208ca0d8cecb0361146e75d851a8ba73ae428d45539d6e154a2e8ceb50aa50df6748837c8a673a3c1be452b9d1a14ca289ce8b0a2513a671784e8851738b4145435f9c560d7c2958e3686bf0d7c72145cf9bde17366ed85c79b92170e6da85499b3e14be2858d8a850f356c14342819ab20a0213fcd5504fd14b66a882768a170a14296852f1a9e142c6b1452f8a5e35c2296c52d1afd06ee68f81ba84eb347413a42379a3208da298cd1504410a162df82850a62344c2a48d248a6314c469945bf99fa16f667485bb99a616e665e85b7995a16d664b8511990609f611a8c7084b7305410442358a52144413e825b186e304c11a45118a22318a294cbfd0a2b2f5c5f541d996d60762148cb6903b108ce14882330a2a3b92119c2331dd90a4614885290a2a3b8a294c2331dd50df61be8ea50a523a6a1bec37d1d5d14ce2998ea30a523a62299c37d1d59144e2898ea10a523a5a289c37d1d5513a6274852b1c7513a61af8e4685170a2c2958e3885170d7c7224289851214ac71a428986be3902143c2870512142c6b542898a5e35e2143c52d1b0d0a0614082870a1635a2143c52f1aed0a062968d8484ff09fc140850b1acd0a062978d7484ff14b46c1427784ee09fc2858d6484ff14bc6b942778a5a36020ddc1bb04ee152469642778a6234ea13ac28b04ea152469542758a6234e211bc289046e152469442378a6234da110c2870442152469342218a6234d210bc2170502072c61d8276842f14446334209841209fc13a8237187108262888c6483b308842748513042e076410485328b670104533442d885a29cc4a48a708b633a742588e9e8b5f253432587130aed126e7138e25093638942028e268937244c5374475849e11d2177c00106d600cc24d82ee883b236c46b841d059d148e2908523092229ca21dc43b14d902ce0d1808b0165047e0d28173027a047a2d6c001105e201c3f045ab8346170c2df45a98346171c2df44d78dc2) (q (ReplayFast.packedGroup 6 0xd94100803706061b0406280bb0e9e02e2004ca6f141a29cc0d2857f08fe1a2422484510c86030c23289b3136e0674001840711ea0e5c2c48a670b960fac3cf80090f921e7c3d1815f0c22066a004c7bb05a1001e1e7809714de14f429a853709d6137c091873f08921144061810d136626dc0ce81f7080a24440198a6700760d843ad800705a210644eb87c9001227c431d473f88e207dc2028a67006603bc0ce43f594de237c1cb4317862e0fd239dca6d09a613c43098a668b3b167457c85688e631c64536472d879e04a40d284fc888f0ccc22346138246093411743f780761b021e7c0970c220694307819b14de237c5388a0d14de1fac1cb88f90c0d03be06f80e30909025e0d284d309de1cec04b86110c1e299c0cd8403079e29c44178606812f025c23e847f01de1cec26984eb09be13c41fb873b0a7a299c5358a690806007400d82ab0eba06942ae872509f90fde3098a6708060fdc398872d14e21d1c091857e8e5b06743a580c301d629c439f80e687ef0fdc0ce80e30e5a248429d47519012167a3a7c20b061d18a65078a008c27069439284fd83ba2484157c83109f9025e077873b0a7a14d429b84d309d6137c27884ef012e120c157437f8c26107c08c42af812e20cc0d282af00d229c41bf81dc855f15fc39e8145055e27cc536871914e618a430883271012274c2c7462990660772157c83303ba184430782ae8a73252c158437f8c22183c533819b0c1204242cf87ed0c12167c3f5876282132024084430f94da09145518240855f06940cd8145061e0abc539837f05c21cdc2cf895d14e10fde091857f010e08aa04bca6b012e18440d2860f0336299c5388609055e100c1b3882f0b3d0f3e538836785f21fac1ed42b1905618a2157c809101629cc18784488233299c01d8403019904264058448812f0f2404b87110a71025e04b87b5045201ac24540978916157453686810f3e1f2c4f8806f00d6025c39084ff0452044c126808d0e9e15744f88757003a000c34081190ea204241b38a71055e16cc15884c107f61b841e783f686cf0e8c1b3475795020fa449088ce8e9f06741f68921119d0f26344848a86cf0d941e483668c871c443d6855c87d70aa411441098746100c01d836481df1cec29e85350a6e134c27584df09e213bc23c87570afe29ac09180ef0c2618443078a69021229a4533861302020a740eb4109834a299c0698a71138e1bcc201874f07b60fac1ac864281df15fc0918a6b0ec215fc5348a6b01de1eb43da822d14ce044c24c840307ca1d3429f40ef94d603bc08381091502044c39086810f3d03be3a880d301dd1d8e20183da8ec3025c31d87cb03a9025e3888a6d03aa092c04b822c8ebf20c4193475d8f6a031401d8a668eb7041c0848a808eb30b1c53640ef94d629c44e3855d0d020c844f989eb0f3e16cc21f872105f2044c1b080ef09311d5e0a280690eae1d1c5384757845608a408980870942026c3ab86130e9e29a23abc55d13e60c3c539875593a607823a9c92109211d46490853a8e9f299c249849908061cac1f280cd0e9b00ec0ce474b8e8e29c23a4c613083e033a3a3c069141e1c4439e8a01128629cc18747458d0215b239eca310e791d0e4a187419462280239fc9430e6d107e20f8a668e7b29cc38c8a6c8e7701fc53340af815e29a239bca3114011cd66ce8dbb1b7a15146c485488e6729dc33c85508e63283c538472f8452023c116472d85ee0daa395c10102062a0209ac123026a15fa394ca6b14e2194c4e3856a8e4f1924538425b837a096c3528bf88e431f2c122436186c22b441b446ad8a1e0f6a333c4051266241a2fbc1ab033d0a4614886668a670a44299449b893617da144c6ad09360a22289c2910a250d7e24d835e8bab16c42ea452d8cde14b2110c5b10cde07641108da684ff19bc13f44bd8b62076425e8d04850319bc14045e38cde178a10bc5b1042d072e2d881ca839316c40e4450b83b219bc2d8850b1be109de2d8866f03b209da2dac1d90b6219bc2da44178b62076420b44958b62076424a428583b216c433782851b9508d60ec85b1046913762d881d909b91c7e0ec85b1097a33fa17dc5b103b20bea13ec5b103b209f212dc5b103b2096a0dec5b103b206f22edc00b0bb5176600585d88b7b16c433781d90b791816148860486fb0a441be45d38522174a295c2910a5517ee35685fa8bf31ab42fc428b89360a2a274c49b1c4613a238ec6ad1c9d1c6e3568e508e3305042bf471794e61c2e0a182448e1305f40bf81988e0f122c55d848e8e0b0f2c67947018ef21ddc0cf46ff8d92109454044c194d6168457c84c0870f36c41c38db28dfb29d425b817907011bee3e58a6d03d20a8237cc39300760da237bc9430c4615ca379c6090d52066a378ce811d0610847348e6c8ddf1fcc0cf46df9cf2101c73d46dd83b216c413e831d07991b561b286c9871e0e4454046c592422422221c07f0102110a361c82d121e23fa360ca6701922a7406646bb836217441ab86aa8d6b26b42328a728d5f01fc53346a994e228343f5843e801716c463686a900151ab653a8e49085a392a2d8cc3301a630d2148c5b114e907660ec85b305211aae76e82328d53072c0e446a7895a1122203c9bb1372067a1ffc3ff080e2a02352cc11020a303a351c80d13451a8653589c50ca6) (ReplayFast.packedGroup 6 0x1c064d98e7a8de71904536406380c2019c116405b80b6018c116469b8042006453682bf087518be372869a8ab7324c64a86930ab512860338059045a128431746f1915e22cc21f417582ea067a355c021003e006421c85568d5338041f98e028d0729c472a8e5b1ce6180c30281b10d560d5c2e886f10a5519ee490853a874b36c41d28db2874336cc1d08db08cd736c456a8db28b7f16fc144462f8f3e1f2c12143d3905a0f4a30fc10514cd172e071819c8b533364677459d94ce2fa412d42638e3619aa12cc26304b22a022abc2ab0cf510e61268438884b1b2421242e394ce02b417140d58892035422844eb9d8e0b4c7624331875a0bd4198869e83ab05fc0068339006a0752252c03506c5120e0cd83270c1e1e6a1a3c1010206088c15542e594621292157c9330a7507560cc80b10af1057e3418556822733943808ce6821b0abc47e406f85c21d02019c0a901560662003c00714e100262008a80800f13bc27884df09d6134c29e85370a6a001c0198a6700de120c00489ef13e60d1c0ea8a6a801313bc27884df09a614f4003803314ce01bc00481a50c22183c0868113033500260af81f7034a0024069806912b60be417286a9115a1bcc1938457011a13fc3e5863b14d5057e0af81a500121f2c08983270b39057e0fb8405034a0024069806902be13fc0468113064e066c5008457145a064c2ae843f010206441ef82d10f5629aa2cec63b14d5120e591815f034a120c0d286110c1e04342ce448380121cdc24183270c3e0b922cec5ad03350786202890283171c6c72f406f89de134c00381a500de1844307810d0c12044c0cd406f94ce00cc29e84d309d6137c27885a90aba16741f5807f010229bc535863b0f561ecc3e4818b0b3a0fac03f87cb14de069403784ff011a078427e418b8e6229cc4d289a706a208c4168818b08d116a639281a509f916763d68a6a8b2701fc2354425892612643958401081a10920afca0d02bd120e3268009064d11d656683de8833101c3118a7302821a3a1faca73095e11221f0ca73095e11421e8c463135a29ca019c03314cd0f3e308860f033503c60788aa701e503be30880ee862f034c2b14033806627cc4f780070a7a14d429b84d309d6137c27884ef062e0d1c538894303aa29aa18bc1a5062e047430884fc83ab29cc2ae806900d6069431d81230f961c8453481d514da13fc1078251011a0cec1e784a3150207dc27e89210802115c46788a307bd0f3e22884490916035424c819d055610043ae43478c22183c3048a70862f00cc4f9853d09a6137c278831700de29ac1a3860f0aba190c31d83eb0f96020418184fe868f18245384317806613ac278873114e6250c5384303811a115a0fcc9211195078630785a30b520faa019c4ef000e069401986110c1e066c269810d022720bc402859e821b18440d2860f0336299c17c82e50fd629c2019ca6703f2078408980070a7a14d429b84d309d613c4277803314d601a40f081a50226001c29e84d309be13c4277810d14e2025c3f58327033618ec3e584ff011a115c45681f6806729ac321822f060600cc2bf8731028a29cc39e87370b262024193403380de120c019840503ed0c0e1728a6b0c86243c1e8832714021cf43448a710f3a1fd422183ea85cb29bc1f08a9f07b900ce2bf847906d600cc23a8a6c83f3078417c809714d5078626984ef000e07845068a7083c329bc1a68a6f00fe0f7a0afca6f080601fc1ef4113834a0022086ca6f08060f82077c125023a043204bc59d14e1002608e84fc800f06941e780070e4a13f2003ca6709e213ac004800701de14f41e784f109be134c04b800914d618ec3e58a6f034a01bc344879d0c860fac27f808d0b5213f2077c57f0e62051453989d3101a0d1a05dca71141a250c2ce4009800e0f3c04b8a6f0a7a13ac26f84f103ee10144878a6b14ce29bc5388a0d001202ec0918a670c7601a40ce803b0aba1c843da8a69041e14fa05dc33b01dd002631d8a7101a601a423889c70ae6250c091844901861574390819d14d2083c07f875c800f025c00489e914e2044c535809714de243c5338405001214f41e789f309e2137c27584d313d202ec538894300d218ec09186810e42108c534820f0a7e00ec19d819d01be001a089c95307e902ee5378a6b01761a243ce86430f6a08a404088df0b12254c53840bb8e6229cc5918a70801329ac1e7833b09d613c4004806900de1cc40a280ba810302045334107880e000c0ce40bb94e6274c0f04009817614f41e784eb09e200242bf864308f2025c53785350a6e134c202890f14ce08bc077811314da1cec125819d00760d9408383a3150102ee1e781f68013002439683cf012e137c2788a3114de048c5388a0d14021c94193863314de1b0c53889a7134a034c0af80bb03ed057e0ce80df01c607dc202836b06d2299c31780410ad61dec3d582e505a104363d686330f3902ee2028a67007629a4187820f041614fa05cc71114262802004ca7114e61cb41e7809714de14f426984eb09be13c400481f90fea001c2bf847908fe112422880c308ca0674019840503ed00265378a0d00120fd40918a6f11be29bc4878a67080a283400b800f0026162404080b901a603ac086819d087e00ec317863106ca0804083831705fd02e622880e708e2030c0ce803b0066)))) (q (q (ReplayFast.packedGroup 6 0x85c65a8bd504b631b434c8cb3199214541e68cc519be151c65d852917f62fa453486a5092a33c468482750e3a043c5388a0d0e8639a45398e550bb217742f085e30d023a2427284ef1b8e13ac2a78dd71c2a29b466880610f6e0f2c25e82950996137411b8d9d1b6614b46c88da90bd236fc2a48da506e237446de85b70bde37946e785b90e7e37e46f085bf1c1a37d42e187671c12062c3988e711cb6180c7368e8301c9039e6d883690bce00ec1b88a711caa17bc50687430e7e29cc7348a6d19a201843db83cb097a067426e82370a5a364429884e71b7637446e78de51bc237e46fa8e0d1c121d9c398818b1cb639c473686031d0614ac1be81b10cfa0d5c2a985131cfa39e42318e7a81cb39fc331409b921e0de204cc001016e028c1d68ded00de29ac7448a751bae29bc04d8a7101ca02645388a0d0ebd02660c1871b1cd2320418e821709ee32a465a85d918da072c6448c9d196633242ee8a71141a395424e80af17a613942778dc709d6153c70a81450d4e039c2248d9d08e612ac1e78127129a192432b8099062a06242678a6d19a2362435a83d119ba0e1c08587050bc2178c2f483710bde1cfc5f48a6917f61b7420b8089154633140ce8cd9000633c468482750e3a36a46df8dd11bca37e47068767031639c4301869519f6340c11b8d911b4a36ec6e78de11bea38243988e5b1cda3a0c295837d036219f41ab85530a2639fc2e185bf0b7216dc2a4852d0a861c7c0898cba81cb28343af8a728137248453a84ef075a027c05280b70002123c25881150002043c05284ef016e121c31b80af000229ac04d84010f9e0f3c3078a6902060394154827b07aa1b0439380410b421ac416a8a7081cb040c3e783ad14de100427780b7014a18dc00080a3013e29ac27284f703ae0324040803b14e2283432487430f4a11ac0a2848501ce0c3c1cc809501c90456539855902b6045440684b11242166c41887c306f621c208ac115033502660a28a71141a127427284f7024205b44a68649099e29b41f38241136626dc23087cb013212640d68a0114d228b415f83d5030f1eac3d98a82830729c416a83ce822b1994189410f8f9e0c9a072c05f0339026e1d68a6f14e2283427780b7014a123c53a84a3095619b403784870c6e00040518a6b09ca136427b87cf079e183c3af894d070a19245348a01028a29b41878a23145a039c33d810f013e029400b801100020aa413d809b03060f5454081870f761ac40d98115075616842b681b70caa2ba431880e48cf719ec20587c08cf715343e043a98b2a1b9436b40e581ca0ea20f0c67b03c11f3e090811d0c2213f23afc75f0c221f12083c3d1020d016e02d873a8f9b184436147c7895a11523e2c3270e851f0e5378485121e20b448346ab80f21aaa353c6a714e50e164a683848e8f051416a406194da139426c84f700c2299a34dc0890d3501863a3807900c21aac534406f94da02dc53a84e5075a29bc051800100de29c450687bf0ebf07743af87428f7f29cc0a183f486f324841bc406f94ea0f3c3078611064e29c45358a0d05aa01bc3df47c184a2092c54047bf828a0fd23dec08906e91ee62eb85aa8f6f29b412687a982760c3a331c52b0a26198a12dcbe904b51c563d487bb0f451c4e389871503351ed6370857c8cc70df433147b194ce03f439d40098816002225dca7309760bca3a3c24f00f21d1a38dcd110552343a0e4c71b03921ebc64441c9839232823d7cc93192a2afc64047a58c1219d23ccc563164610fa3cac229013608aa0f2c1e508561c623c9cac1044d1e3e183858485e729cc29082f28cb329dc14d86588cdb109c336400d80660032053c19d087201f4031c05b00c6015405347859cce2654734463583c618d23c1c54f1c111bde167819f1006234a377ca71141a188c37b80bb0c9e1bba36acce504da339a2eec5dd19ba334234ac29703e20a3a31ec0af0f3917ee53886e70dc61a5437082d1033e26d431e45f989321b5224dc49b0bf513a627485fa84ff13a42fc4237846e09fa10bc21719411c6e0e48ca28bf71c6c2fd435f8e363982143c35f1c0a386a140c2810cde0a1c6cd477b8502365a38ec2811b290d7e1af871c8517387c14545278a4e29b2154c2a914cd1d8e00a87628aaf00842ab473394ce03fc01980cc8def1bdc53847178fd629c234fc5210e6519365368a310cf21c5a306c9450c99123653b8a0d128627da217c3390c1906e653985210919003600681b8867b0cf434f4331885e0cc22fbc88d099622542fb415f8b0e057a383c70714e91de638686470d0a15da100c2f904011a6634c851b8baa146a2e3c5c714cd03de534808901ed1d5e3ab8a6c8eef051412382bf14d91dd651885548ec30ccc24c854d0ec11dce2148771885606623b7c71109f51db631784c08923090c1508a73147e12423b5ca7708da11723b4ca0d14ed1a7e214869e8ecf3874145476594ce00d406647638c2a1a7a3b0c6c906d51d6e37286d88eaf0afc150474f8cae04423a5c1fb0d391d1e0f88741852e08b2057c0af14cd1cfe24d85f88e7b0e841d28a808d531aa42a78a6e83c307841b1437594d203dc54d837480ab015402b822c8e77299c03c81d68e6f3824398c71d1c320d7a396c02100321e7c3e5843b09430224536406180c21282320c021003229b421c80890c81) (q (ReplayFast.packedGroup 6 0x36009801500190756008800f03a90a061bd8280837706ec14045e386f6178a13cc1bb0bc506c60d88278847706c411d45ed8e0a17b23fbc7051bcd1ca63828de48393072439442759a1209d2393cc9f0e4d1f663fb8a6c884b125c21247d58fb229aa3b1c7d514ed19b63368a748e9f00443b14557803e155a017c0ab005d19fe33f874e825b034c09645cb905229b22a1c0670b9505b60b68a6c8757150c1d546c5921e1b12205ca690e56102c54047f799a217840b68d071a0609d43fb484983ea01cc114484380e6169a059ce0d1bda37e2042c2ab037d01de03b80b280e30214038471f8e3e0eaa405ce0d1bea202a3eec73f1c1a1f723edc421097a3a0475987da80af13fc02b82448edf28e43b748398f960afc3cd482d99de1502414ccd102d90e661cc8438904737b46fa4591859e188c2c8819e897b0c9c04c4237897a08da2cbc6230b2d20861e68528903f24840724803811a0c92234c913080611a22a1c4170796150a2c8c8030fe616423adcdbd0eb513ae27583aa903b0e841d582590a85206e1af8e7089d7154c2a141759b6236cc0ba84ea8e6b1d6c3358734903329b41e58cee902f1cac36048159a0e09d2409ce7903c239ea408cc9d0e4d202e3b38e0903161cc434148019b761d6a3ffc90f079e07da1ccc3990f811fee28a83cc8ff307cc0fa81988fef1c7411b825a847f2b0411f47f1879a33122dbc08d0de5154e1e6852e86af154c1ab459d8b3a16da3f7c54907aa16da3f6cd931b4919ee33d82408fcf37d43f1cdbb0eb637823f0cdf50e6d1f7e68182368af70f346628cd880e301c42bd47dd8ece17f40c58e711d021f6e29586ba89bb13741d546999cf21a6473d47d98dc2193c2b8404b809602ac217440b857606fa153c001079d00be01a802e81cf0a9c20580e68faf02b414b85608fab14643e9c5090a011f462a485b681e303c453447c3898a140a130cce504c2339a3b7c7c90acd1d7e044819c8cab36c432a8db28e37023446546d7944e2a0a2e7c7eb0b9d19be09e81988bf7092c123456994e21fcc2b445eb8fd6181a2e8c6790a421552136cce504da339a2d8c0310dad0de61bc85b68a23203c2c244eb911a067a144c5d106ad096e6e385fb04b507666e384eb0bd61c6c144866f03b216c42888e168d0717ec34146dd8bd613ac36e45b79b8e16da110c5eb09d61c6c11044bd89d617ac25e45ed9b8e17b21b8cdc706e1142e6e384eb0bd61c6c285427789d617ac13b437989d617ac1bc441789d617ac20b449589d617ac24a423589d608d226ec4eb0bd6137238fc4eb0bd61c7a17dc4eb0bd60bea13ec4eb04f906f627581bc879b17ac1e645db8bd6176a005c5eb001632dc66645bd9b8e17ac275871b0b7906c62fd81b086af17ec1ab475b9b8e373a394c5eb19691c9e2f58cb28e0b371c6e84703901a165a36bc0430af1140e53b8503158a117232fca3f11950d2e539865f13560d2a142c5eb1b8e13ac13b85b70c6a0a1235dc5fb0ba61aea369c3cb199d1a660f081a7080d0f0e24383c2842f085c33eca0d00fe29ba134c269150115062a082368cf70514369466381c20f6231bca77141e1dba2e5c0eb00cb02540ce403780ca00dc2e544738fea11ca31ac66b1b3917ee2fd8a731d8a28fc76345fb9d8a149c76345f799be151a138c1450a4e2654347426184c229b2136c27104da06722f5cca903d632aa2f0ca6d19a2337438241eb83d629b22ecc18b1ce116ce417883103350d8e2d983628b6b0b441cb44a5880612922b4ca71135215a22cec5490b33150c1d5458f94e226a404b425d99ca0974673458b99760f2c66185a88ab313ac5348bfb0d4a09f22a6c59f033514b621c82468a1b1674275cbd3015e2f520b6ccc519b205b2265c71d1b51121e386870f033511ce537890f072d110e0bb863486970d2c58d858a885b36c42658db2883b08dc6778d0287ab36c42fb8db287a302bc20281f6819f299c36080cf080a110a11bc71b046d0eae38d852c84eb1c6c13a437b8e3617820ddc71b037509de38d827686f31c6c2da42858e360a12189c4c50aa90a8e2018a6e852329d4213848a84c7050c22a425b9b2236ac27385e51ba217ac6f285ef1bf21cfc70685fd0ece098c1484217898a283c11441e187a21ad40ce41b7885a29d20d9c5950eb506b616985210b31062624e84ce8307324c3818c9482eb36c444a8db282db0f2c67741618d0229aa08ac49d0ac5041e35a8106821f055c0ba856c821723740b088d081cf14342a640e59062166c43840b794e6163c5918598814b243c4138906813723740b088ce813328343a1406f8b422ba42b6406194ce000405b80a5013e0eb4535892114ea139427b84ef14de026434087cf021e240c488890b00c20a8c3d6863f0f761f24037890b1222127439481c714e2194c2b681570dce1ac420e85fb063e1e942eb88ce80df07840208a710ca6130437086e50dce1ac420e831f0f4a233c2eb865c80c31c6c1d68a6f00de0004052809f1bda29ac08780991242240c53486a517f6026c6c48c81063a085c27b8ca9196a17645ea825b18da1a646598cc90bba14541e68cc519be151c2f085e3080a2fa43408e8909ca13bc6e384eb0a9e375c70a8cbb0a5212546788d0904ea1c74073871b075a29bc04c809b1b1213dc654806f190200046f68a6b063a) (ReplayFast.packedGroup 6 0x29cc73384211d1231b436e8cc519be151c40a828100ba362438e85e706e217bc39f85fd0c0a06c4144852b1d0239c40c587671c1a37e439484e71b221f7c0b68cd0826f04dc124413f8026131c27684db15be29a4533804b078a12dc09f8049007e0e0c18080e104c629b2180ca6914ce01440f0413f813e0ec40cc83b9027e0c0422a8200898f29a470a8bfb037a17540e4800b14ce1a945f480851992177405c8cfb0a9e37b400983c51bae3954538809b1d66131c534840f0026026c213809f110601242138a6701ce077c44183550dde07d415844c794e6399c210805d1b123a2413c8c6d0dba1f62158c4270fa507865348a6d0de60ddc07f843883a329b416384f480270ccc009411783a2131a042c2c318d9004e1ca81170a9e37b429e8cfb1c2a2b7c5388bfb037a17540e4800b14d2014404d8eb3096e299c5f486a5009629b466883cb03d20b1c42185df00ba24846c48279010a29b41e581bd0baa07240058cd10bbe09e416381e90d4a0e5472a8a711d66005c17a888d1bae10847448c6d05861b7466485e102da20543ef871d1b22179c27383710e5217bc0098df90e7e200470685310ece16640c5852f0bfe32ec30281b1051214ac7408e711cce1484266821906090216312819901a601a40d28173024631b434081c305861b743748cc90bc205b440a87df0e3a36442f384e70bda078453482c700a202bc1e780850c4e0ac20f0c90311fa1014418882f1d12122c24f849d06b232ec2b6852f0552166429f853100fe0782158c383097509a6744852a84b726943d5877d0f0218b44bf897711a6159c10f41c1874a09a208bca69022e299c025846d03ea210c53641178666299c53480b919f61a945f4809b17f606f42ea81c9001612dc63682c30dba332466285dd19be151c40a82810562243c6c4871d091e299c4878d89080a012c073854f1bda385405c8cfb0382395453880511d6612dc1a4835912423a241c081730e1600cc04e82f50716375c08b840d14da07a410385030a3212ec73385f908420a7412d853f0fbe089440c470b86b20d24533840505a61c2c360838b0206040408b84990a3229b2158c2b103ed1c063808e788563026c0e082d3096e299c5348051015e184430780e700960ac43e1840511ee1ef41c0848f02e60d24377870b022e0e2a3e1c921120d1ef628c8a6c8e17203c04e88cb033202340fa806c8ddf299c1ac8493102d0ac65348a67096e29c4447809b03820be4247835506b21b0408181010b6619241588a730c5629b43e1843e8563147428b849880f3184430782b080c701e403146ed9d12096c37687de839f0a740e7457594e215d44e18a710aea286421f46ed8b1631b4161465b8552031a2d4c2a90a7d158e10483b489eb29b4290814309fd13ce53888a1059e193c2b142638a42098a266ca6d0a421c2a24fc7ad090e1e7222ac0e1017e1152248ccc30b521f7a073c49701cd0b0e28d831d102107866eb88010025073e0e782de8137026c0508a6714da29a402884f5086a13cc0198843085e11b2042ca6906ca021205cc53d015a0b0a04dc65b013602bc308860f0666299c53482f9096e29b416380bb017224845388a0d03c20be417085ad0f89078630481b90976025c070880f03c2041c155803b0216237423486c086cb02fc06e838a817729a407e87bc8137299c32d888714d21d640288a6d03d2026c07e824f01121aac07988df1266124204dc4b714da248447e809b01c206e43768a70813712dc53483330eb202e44458a6d14e2026c2908a7301321c9439184fc81370ccc53480a90eb229b40f4843d033a0a54001803b1242240c2028365093a02ec1998a310dde026c46e849f110502ee25d809d110502e653681e905f2093421e864d0a42133453980bb14e22c8c50680b9036a10fc447c9c7091d222e5348051055606740df803b053210143604887921e07da32dc88714ce184427884df09de29a453686411086001c025888d0332000425e8a708223196c088488794d21d64445888714e1223625d8843013a0662445ca73066613c426f84b714da190421e81b90976050c00380e1013a0ad40ce819902f216c40198a66910f0264392872309f922163448380910712dc37e8381110305cc0cc42c382ee0b0c34a463d8aa22c9c27d40f794d203f407b428d851a18f243fccef04e90816102821106091bd628686f4896312c453a455994ce2fa42ac487d9b7e17b243cc5451b111bd628d881082d304cc0b440139caa1ca46fc85f30e7e004a119c2cf0dea087a0d8c1b1046509a6134859890ef334411b48739c120a2a436c77b1b5121ae20087c08b4f07fc2d348698682066a33ac6390ce90ac631582b10335219e3e787c490c724843e784110c12173c0cd47038c22183c1e7862b0fd61d42141ca7314621c0a11dc23b05051bb6418882f09791bae37586ed150521860de851490b736fc39448599bda16e242bc50f00fe08b23e9c5170fa5215672e8e6d1d0614ac1be81b104660d5c2898e7f1caa170a429c34110a5017649080a4808f011c02e48199976330c294881890a7189c1e748519bf63832425c60f0d8920a665d84950b321b4c38f439f91ba23421ccc7c1073e0e62405c141061d1c160108089087509ce53682c7056909a66728ce704e609a21bdce79020e39ea009cde11015))) (q (ReplayFast.packedGroup 6 0x1cfc29884e710021ca46f08df91bea383470487670e62062c72d85ff1ce6189c4188e890fb5041e29a80e6820b29b416381e9039d01e60428a6914da0b1c0e9805114e2004c25b80af11f623e4083853715be14d4087808d01e20ddc102825b081a0404082804909321b240d783c9101a121446989c500f220d441d8a39144e19242c081870ad5043e0838adf03a629a43078a710c2218ac04288fb14da012c25b830111ba236446d88d704b6022c0878a6914da096c04581070a6a2b7c29b81d30c1e29c4308862b058e02bc05d808511f607a40258051002606940cc811507220e3c14a82a714da07a414a836f053210f2153c43d0a32102a08ac68514e2045424e89c50909043e1e780010fd60bac07c86251472122c0698575093a062434087ab021d0a6626d858484b7041c29a8adf0a6e074c534860f14e21844315808511f602bc53682c700a2004c25b80f106ee081420681010d92126440684850792271403c8114820f074c534860f14e21844315808511f223ec0578a6d058e07a40258051002612dc073825b011a03c41bb840d081e0404082820500921b2424c820f035e2034242846d138a01e441a883b001a1a1432481150b0215ac159810711a5096e25b8a690096074c04288fb04b6183c53886110c5629b416381e9084e050c1398345111e133c0698649054e189212dce670c1e29c4308862b015e29b416381e919a202e467d8bfb037a0144009830111be096c236808b108603c41bb84e1081e107c080843b04860e34128880d084a12144e280790d0a045212dce150c1e29c4308862b11f610842a78ded1caa12dc442888f022a0f3c1e987eb1012362409f82e70629081653681e90a320812107c499091d045617e82cf11ae236c5388649099e055c4d287b3020e096a042c2bb14da0f2c5fd81bd0baa07240058cd10bbe29a41638a7103a6108405c8cfb0d4a012c2a78ded002602bc308870301762fa409581a50c9212f40428eb31992178440a8281041e29b416381e90026148427a87b7011a2484483829505d20d144878485113e228408a420f9cce0b5c29a8e15041e023418088df03ca375c14c8921120d0b5e5388a6903a61c0c32486850c1e18443158a6d009612dc073820f011a022c180846d11ba236446d88d7111e133c4d2810f0f661eac0c382d71472096a15dc92111f9073e1c88393071a0a5421c843d0a32147c364872b039d0a6672a890f1b1231b438e86dd02da3a2415d420f815e29a453682c703d2014400980f106ee24cc333840d081e0404483890f03c21ef4102c2510485074e53480b90096014453884b714e6109c14c8a6d03d20bcc0dc82c70a42050c139880f06120c2c27a84cd087a03e40cc86251242023421c825304a2083c15581c301a61a0446888cb00061ba40e988dd059e10642be84670d9611bc31d879f077627c43ae820508060ec214cca6914e6109c02584b714da07a417982c7028609cc184830b099a189421c820b041e00ec3a441e58a1e01fc201829b07c506fe45988af012d041e51c8186812729c453b8a0d14da29a41638051121e09ac53981430fea12dc186880f06160c2429c83cf064e066c14c869f034603c41f080f9011a02240e185ab020e024c18b82ab03ca06fa186ca6d14e629dc3df84410ba21544392860885a70c3416988d2868b13d44be89810e350c561e585d5039232ec6638cdd19e6205438e8eb30016177413c84b70dfa0e0437681730cb2375a180c92105d10bfe3d686530ad90bf6538864f1356133a172c5c90e7106fe01981be8567285446d847284df0aa41374293830e168209ac13504c70c240ce420194e2188c2b9856906890786364849906d5004e199801280c710e4031819c81c329c44e28649129a0c52009c6810026299a05fc0e1017d028616382b28027004c050826b14e1060e34981830ded0286536801314ee29cc0a18a69058e012c0f081b701420bf4538808b141a12a42e884fe83c3248425b82f9002629b41318a7714d2012c5388a0d05ca042447e82ff040229dc481840514e212dc534804b141a0b941ac81e10e461c9408641e1858e29dc2a884230c9a14fc03981e08403122c0b980f90066022c42182930766158c10041e1841e1892084ca7714e2283453482c700a229cc0a180af0c22183c05d8609012e13ec2e883270d1e07840848921020e02341cf42ff94ee29c4506809d0882154439187250b650bf60508770856f0adc2fd42e594ee07ac2548551013a110205fc0bf08950b3639887e71c110aee3ef82b19b22139c6d587290bca37e42f685f50fb909be3c983ea84d70b9453b426381c202fc101420995021f0414e822c840729cc0a1844e83eb05dc3d1413f94e2223c50e86530f31045e2d981dc81f305e4440409f893a122a04dc26f04d60672024ca690e562a0415d837480270ccc00983c5013e29a4028809b096e299c09f836504020bfc10482fd076a03e426d84ed0762012401f81e081f312dc534805106ca299c025809f0406299c0738a6900a212dc1d881f5009200fc15880f101f20b3415d81030556102c3648499022d080e101838b0692123c236803f01e20b1c536411788b2045a09fcbfb037a17540e4800b14d2299c3528be9010a33242ee80b919f60e542a78ded00260f146eb8e5514e2026c7598e15027e) (q (ReplayFast.packedGroup 6 0x29b2060c4f114ce051c00689f113ce29ac27784d309be14f429a853715be001c1608a6d0496093412882fd01da052400882f50b0a0794061843906fe030431d420994ce0bd417b8033033a0aac08c41498582299c201803303321d9401a81030556126417b836c828f299c20184d3002a29c427784f1026e08bc03f8147140228341ed805f05ea001c536803194ce0934018414794ce01fc27784d30e4a1c8c2d98a6d049a093c003886301d904de388862881db299c20183db05ea00c2055c24d026d00c62d383df07b6066406f819d00621cca04fc40503ed023e16380ba80ab1284012c7110b9a1f2c121401589be13c4534808f14d2015400a84ef09a6299c03f82b3004a0acc5338a69002a13bc26f84f114da210c04f8a690566015400a82ee813f0c040cc80ab124214ea012c40307b6037c53382ab080601fc27784d309be13c429a853715be29b418088430066066406680cb004a00a40208031004e0aa4105821b01ea067418780ed07fa19041f784150412052419081470946027a180c4df09e2001c0348067061d0bbe0578a6700fe13bc269840307b6037c155876503210ace533807f00aa13bc2698294837f137c56f80eb01860fb420d8a310ea503861558007033a066402180f514d9023e041808f061d01560708054832700ec21c40ab94ce02ac03f8403014e00d40178765041611e407e830f0106111a0c8ca6d09de137c27888430332001c034824f061d03860c887cf064d01560c88a6901c2064c1548a6709de01540df80750b4e29b20dfc01503321abc05341938a7a15720c8c805105e167c457831080ab29ac29e80e10c761f2c26984df09e2001c03486810f3a1eb402a84fe81c329ac30783cf0c6615dc0a281a514d2299c00a84ef09be13c429e80e1108629b2070c19901c20aa410587210f450386533807f14d2029e5338403006a14fa00aca6b09de134c278853d15be0054000801706020bd40708a71141a064400b8011000229ac27784d309e214f429a853715be1c443928723064e18cc1e78a6d0d861e7c19b82a90d5e1614397822d14ce0bf420181e506d2030c01d80a6832318ec50080af0c1e299c53486330f460aa43d686af14620b040eb872f14e61e3c15540e18f9629ac18082f5002e000400a84ef09be13c429e8adf14ce0c3453880c10c22183c1e787890f1a29a43d280e1028a13fc1878a6d08060b040468089011e1614177880f093a0c94454843e818329c43e58a6b05ea000419b81f70b0a1014487890b116a1bc40df849d032218c41b580c1056628040cb8193030e1e74319830308750c365068a708603299c17a84ef09a601fc20183da85fb0934127839907360e8c0ce42eb82860b1c12442e78c22183c17085ad03350b7e04484fe853f283c3048a00801b0a7c00642d7941e1d0a12fc55704ae097c54042d38e22066c304864b0ce90aee020853e85671c9439184fc843f1eec3e4821e8563087c2da42a79206229446942998f5a29aa14aca6f08ea0f7202fca6f00ce11d4033805f07b90a4e28685d5191220442e542799d0214ac35d42778e1e115a135ce6712fa39a212dccd10e3d08d65348bfb0d4a08d211bca6b0d020cb4149420f884e0fd2101c31d14d5074e53b8a310ac9073e406865e835332ec5368cd1079609da0b8c1f7120e04fe41783ce82372fa45338a6917f61a94414411583d229b2087c50d0baa32244088515079a206465d8495046e1b4c2a041098e121f5a009c3330025039e53b8a0d01cd041641386c481cf182427d407183321fe40198070812f02ac2bc409382ae0802024ca7709f615540f5864c8027299c534804b14e2012453b8a0d04d629cc5368143058e004c0db842b0852174425480f10331004e538804914ee2834536826b14e6050c5338a690096004c25b8097012629c453b8a0d14da09ac00e892101ce248400e8a7114da09ac3fa81090a75039e37c891312061844084860f0fd6039a049c10514ee29c44e280e10f9a024a082c1050496093c128824d08720a5406a8309090a14941018543084904165388a77141a29b4163864d0aaa15440b8894b0e4a0f3c27e40f1853e13fa073c609064e13ea04bca7703d612a42a8830b088102161b885ee80930124533407989260e442424049810a217c03c8a6914da0b1c02580510026012456f8433086a11b40738033011614ec481837701e2081420281010206103c0f0404980f229b41e58bfb037a17540e4800b19a2177c53482c703d229c40e98421017233ec35280510a9e37b472a8013021e14dc29a8e150a76240c6c4840517d209e463686dd058605b466485e104ea1f7c38e804911be0f5c44f88a10d56041440684851d12124c04b808d09ea03c4733840d05621f0475984df0de5025e53884210a9e37b472a88cb05ce3acc1588e67068a261c04b40498a6a14dc5348a6d058e07a40288301011a03c4102840d03c2046c12582b700921bcc09e803309b60b4a087ca6914da0b1c0f48051096e043c04680f1040a1034207820f053a040412582df056e06a41c0410f97f606f42ea81c918da0b0c66485e114da0f2c0058cd10bbe29a405c8cfb102a0a0403c808514e2074c21086a50a9e37b41ca8e55096e0c0470a853b120636241eb889f17d21c7409f86dd0bce32ec2c583710a5e1f7c2f785991b22) (ReplayFast.packedGroup 6 0x1c21b1c6dd14d50d6e2938a3f14e50d16199836281c7023407143298392072c636431994de237c1fc42b1856229ba049c09314d5078619981e0854f0a9c53b42fb913e13ca149c2fb0525051e17d8146811f023c534420f841e29ca02dc94500b5025e3d6809680f30ccc03c42b7856e29b218bc9d10edd0c5621881fd0e310c3653b835b09f10c1e4ff8a7680eb0ebc03a40158d160052181c1e7108507960f28e0085870b0c53543018eea29da178c041018d0bbe1638a6885170a2c7048e0b0a9e37642dc42df94ee29d431e84fb14e606dc1c441d983b229ba0d5c1ab0abd0ace50a8a1915050ab631781da854f19e434f8b250ac90a563848380851b18f453b42499462234a06fca6f00fe0f6c1ef872f01be018a115c6570c8a19d2114ca7308a62ad422741e59c061aa433441d985ea0f6a033c0fd0b8d01660338059049106fe3cf8b0b0f3506a62968a6c82d7182453b4111941a13ea07aca7502e610d416c407580ea169a076c8231c1d03064e38a70817b1314507850280e332045358c6d063a1fea02fc4a309561caa02dc7e90ea1001e0038a6880ab10140b740438a1616fc0ec80258a9e3762006ca6d087206741178083061d001e29e8a6b09de134c278800d0c8600945378007001a1c9439184fc800f157415486af14da141c397800701d900c653989d3016d009629e8cfb18da072c0e48a6b00be0c746408c891022332400686431976178440a81f7121e362438e8be90a1a14541e688190fbe3644273800b0bba0a046d585e50bda299c352868109de134c26f84f11c2a2b7c6f687cf0a9e077419d85ef1d1220bc193842317f6046c5368cd1035214c41e588430a0e1d6c14280070fee378c6fc8df51c1a38243b3873109d20d7c0128a731cd21edc738860310aa16fc2dc8dd7018201fc05389ef041206642888dd91bae248453388d311be0792012c09914e1005639182ac801b005402f800d13a6184430782e114d61a040128723022219940d98921101a28c416788d2804b0f3c38b82e6802b1844307800d05c20304537400d808601540218a6f14ce100c012800709de134c03f800d002a00c4536400d94ce29bc307861109a613c40da800d0c1229c202aca6b14de183c3088a710c12194c006401594d600041e78a71002a0b52012ca6f0a7a299c0578a6b0d0213bc26984df09e203f403d85c707be0aa40338059048600940da800d0f9627cc3d1404394e614f453584df09e2248402180190042016c02a843914d9016e0d38021003202bc29e8a6b00be1a0426984df09e2016c1548a6d011210e418786fb028a1e8c0ed89f10dca1b8432e404394e6017403889210a7a29ac533860f015e184434084ef09be13c429a853715be001c0b58a6d14e2182406081bf033200d410d872305aa19fc0a2830f0452000c00e80ff008616c416780f508fe11244078383064a02f426883190f9610543d183fd0552100453380af019229a43db82aa84530514539843901aa11c4251886b0a95086e2d98862837f183c308860914da00041e7832705aa19fc0a2830f037e283453380af000600ec07f82cf0d821014234839705f21fcc2c2819f101e042a0dfc43903270bc43c7416b94ce210c536407190660cdc19c8a6709de05ac03881a510c629c20b5ca6709de13c400382c102d5064638885cc82df299c01d80ff0191051e14987de80bf017c5378adf14ce13bc26f84f10096051c040816f03ee228c53681930b4e0664000819114e2026453987bf03a2203c401416f828e020402f8a6f15be29ac533804b09de137c27885350a6e29b42d38193033200040c88a7100ba05ba0c9ca6d058e137c2788007027a0b7a0a3c14700020644538805f14de28342358a6b028e000456f8a6709be13c429a853702de064c22b808d03a2219c539419395be29ac29e805f14de14dc29a84f109be299c0a3846b02de18ec3e7800103361b2c16a41918e4a1c8c1e784fc82df283419b80010c22183c1e7860905aa19245008145146229cc1f083f5101e0c1c04e8a6d0c82086c3db82c709a2067417e83250006121446e84070311051e533804b028d05ae4218a6c8293023415286f2828f2b7c53384ef09e2064453688430c49017e060805f0c22183c3048a7080bf13bc2698a670096100c02f800700fe051c02f800714ce100c02580c113de13bc2698adf0292068c0cc82c105ea16141ed880f12420a9a0a4c0c10292017c5338403018227cc53584d309e214f434380ef0f3a0aa4397853f007606fc0ce41498c1229c20a3c3e305ea06640d1814680bf017c0a3c0c114e21f3c304405f94ce01ec06089f30eb213c402f81f7116a115c0468a71128629cc27a405f89de134c26f84f1052a017c02c86f2802b05bc0b5801481c7248419440e180fe299a06bce0b0e61030653484f109a629ac00a80d314e2194c32484ef0a6a14dc56f80c104561e54536824f05fa001c126824f04a2299c07682090b4e100c1f182c1029200042c287ff0186064c1b040c180fe299a04bc2a90d5e08a200aca69001b299c00a8a6b09de134c26f84f10a7a29c4201814713ce27c4006807f018208ac3d68055000e0b0418781450ef21a042ae8025051a0f3c00081990e861d9401a8a7301ae036c3db80970412038423c83e301c60db210dca6d058e1932060c0c1049e))))) (q (q (q (ReplayFast.packedGroup 6 0x16340468a690a7a05744a28947079e169c3cd87cb03fa1e740c089891316261c4c18b23036e07443e4802f03fe299c3a981f70b0e21940c681950db206cc5378331053600cc5358027086d07fe4a18a7714ea1634534853d128a251c1e7815d0b4e02343cd8983130e262c4c485210f921e740c083051242074447e890311a606540c688650db206cc2878a6e8367236c3758232805f29d453b808d034614f40ae83cf0f3607fc256848b093a07443e581fd14d6299c01789210b3e07dc4698a6f03660bea0fec1fd08f507fe3e5833f14da07fc23d45a7960e16340ae8945128e250c53b8a750a7a0f3c31d8a6a83db07b4536414f94d61f540a784d68b3f0a6c27142ff85fe29aa2c2c73f0b09164e29c85e084af0ae412b80890485105653b853d082903b628c81c91caa376466881bd0a3614bc2f08cd90a8e20544368d9110b636946fc88010bea378439f80ed0ece062c341873106da1f441e5859889c714840f484e28b1b261c0fc458b872e154a2c2ce550b76383c3c187670b09161e49088fc8b0b062c39886828aff333c2a944ff811a29a453682bf03f613fa2bcc2530c9e1ed22baca6d19a20f2c66c887e8adf1c440038398837b06f440887270f5e21822b5c51919121c9c2388c6f10c115a65358c6d063a1bd2161c5db058506ee29485390bba17840dd45639b821ca22abcdc10fed15566e085ec888f1dec223454d8ef636aa2a5c71d088d152638e8daa84eb33c413a454799e21f7a194c329198d15061948cc880170ca400541c98392331a29cc1c9199114a60e4800a86c70d8c294452f86c614ba28dc36319891436286851a883714342ea41bd837a146a1ddc49d0962123a149c41b033507d614983ba82f705ec0fa439b873629da1d8c5b3076114b614988768a57209c42545278d021eec3d587a6826305cc09841d383a629da088c11114ed0bb61768a6c87b728341ed406780ce299a292c12901cd147e3aa8a72860b0c1453b4121929a0482272c08d03f111be42388450ad5016e415805a879b3224101881085871774237416d94d614342ea81c918da0b0c272831d19a2147c140827502da15641e641bb902a06ea237c46f0375147e66485e08a2314440e4850d0ba914565368cd10796177a288c5110bc6106466485148a3306f42ea45158a1a0b0c636441994da33441e584188a233344536800b0796177a272c00b199217721dac3b514d50d9e4068248867b004c535409b9b6236cc1d0839d013501be0378a6a802b005453342e793a606ca10dc66505a90546030833c826f274c1d481cd033d0056538801501321c94391821a802b29c44a18a3114de29ac03f875314d204dc201850f06fe00541e782e70c1a0d9c1ec84e509ee05441f9800c802b192400a450787920662117c095045d14162dd87828a07143c53787eb14e10af63e582bd0c7513e61f983d889e729a405682bf017504c60918131086a15fa278c0410ad511fe23f8a7680f7299c01982ab00f61d921b6cdd90b760db20a9c15310e1139e39a8800852b29d429e829489c7143c26fc305000e109c28244d38a7a0422263c8010eb618d42a444b980fe1cba11cc40f097208e223ac47514dd130e53784750ff10a8e15181d8897729d40bf83b6896729cc18584ba876b0ed42b844a7906e210443a448180fe12021b5c07508d902d65358125023a27142c3836a80ef02d403b44a586b628c418644a19822187c607449984a629b201cc2bf095a103c292803888ff109c1f04279831609e223dca6d0a4211ea23ac403079107b60f481d080db07b403640f186b603c2239c9d314e511c6640831d045511be2f0881488d703040ef430589862b7c1824467811a0c9222fc4a309562a0222cc14506b602da038c0710a5d11560db835b09c60c1a227c8090a9906ae0d581e481cb20344e980e483f320340fc44478bca179c31a8da8872f143428a422b99122042090c121024e04ac391822a86270cdc2c2422d80fe08b442b831283a7250c0e94339867212921c6ca6f072e244c1c6443f8c1e184409f83b081bb283c34f82d714e500de01b82ab01ba0f62218c6f30cf50206040859288571e6453844238f2223f220fc3cf03b9106e3fe87e50a99106666e8cf2882b29dc0fd83e0881732ec1e584dc880f2444485832c8803101448143db898a19f41ed43fd861a029453743f994d202b453343ef87ca0fae17b83d887d31a6c536415382a621ea1f0ca770a420c321eec4b307b90f4e0cd83d300b50f7e70083e91c050f7628f8238879329bc03f850f03b109860db8a7703a609821ddc41707961502176c24d05d90e4641f883d0ad50d1e53587ad0d41099e1a3845908be1caa132c5b3124221c204dc09b04ce026c132839084cf0e44133819c877319cc1c042618c4229ca089c261022509e673885ff04f10ed6582856e84bb02bc47e4113822629b4001825d03390ece372858d0db10ec60cd88050a99081e0f58711040d0e8e2af800303c90e661cc8a76873f182431b439b85c2074a1ccc609141e13ea1c8c4a7096a2a021c7c15107b10e362c48081018d0e2e533829701950e2632688ca86ef1844090811d09f90dd61ac853e847f08fc27f436f8e620db642c8e0a86d729ac319856a86d329d4215838086cb0b1c02881c2854f148415341ff83fa07fc19f40718a1a) (q (ReplayFast.packedGroup 6 0x7a4100813d023e084c187824706b61392100ca6f08060a6c28341c5875a29b40f4829b0c4a04f41098244829316b453b80b7105e29b450e86530f5a248410086850c6605c409f85c5038a22940f48523029108062d68a770a7a214c3ce40b78b8208044068921016e274c43842018b5a29dc204868902f2109c25780f51066223c2e387ad0ca6055c0a7880d1242287410084cf12fa058a2e3ca6f0b3e29b22e0c0b7101a24842e0870d0e1e16cc4e988708b8302dc40689210b8e29b42d68a771caa31b40e58be9040a14e453486a517f6146c2fb8e671d123acc2108d890a2238542e085ad14ee29a41b580b91066187406086810ca61eb42b686b90f4517065378dd70a9e334466c85c1017233ea2e3c9d310e1170640a85051bda09e228ac00b0a290ee621a83b88b6f2fa411a423384661662275cccf09d502f60f480bc8b631c041988a8284f3111c273837104f1165663684dc89cf367443684668987364c6d284e686f321e41bc449999ce12646724139804600842164133826604e40ba44a58032006c21642df8146110205bc0b705be068653a8a77141e1c440d084fb0b4a25341e7446790b621e411442df816e29dc507871109f60b7c2d2894d1066107a05bc0b703d229b213bca6f03e60a6c26142078bae170413b41ad879e06fa0bdc2cf0fe60e3205bc595016d02f62e285a3054a16da05bc0b7017a189c2d88a6b0ca61eb405b80bd101a29b453482c70da229b450e870f0b8a168c30787b9054a023431181ac817b29d405b8a73095e109c53682f3037229a44078a75084e29b40a180f508120744139808d08ce03e41608921119626ec05180bd13de0b6a05bc17b14ea29bc53385ad101a29b423f8a6906d6129436886cd016d05ee53a8a73081203d45378a6d14d61eb40bc829b084e081c367817a8b0f183c2c345b5898e3782286c71114ed1346668850d14d90ba6174852309a116c62cd886886d7012c1b541ad8de606b412345ad8e220b5a2d5ca6b0d7a1d122bac7f10ae906b60a281ac832f065c36b45a79bb2216a2cec8010aad165e05783f90f39044e1c381128a9321b42a443f19c020fc470142299b2208a2286c7f10a1916363f888208a2729cc0b185968453153411440bd817a194430e440994ea109c2044291895e0a421abc3571d12144a172c9470c590596537816505c91626202890680b30164355458594da10e4326457d94da0064382433f904a0cfa2bccd8904060a12089c1130b39119e16784668ad729b466883cb09d515261ca885a8a630f2c2484517863a1fc467d8a6d19a2143666c85058796107213ccdf90be2383439f876704f10db61b687308827104c53644fd8a3a145c54044a194ce1abc201865a82a7201c0a9447b80fe1ab2050c0a114d910de3e58242873f0e7c53b40638042007c00c82a90f5a018c533442b906624cc47e44299b221522209ca6714d21a945f48bfb19f629ac18e8c6d075633421fec4a105090ee60078619023d0ece6c98530874f0054094812b09f90db6282836c873b145c28484de867f1fa4303433d94da1d7c0d443319cf226dc73d430b840a11c463742fb863a21842a9425398da14ba11ecc810ad508ce10185528453216c2b186351b4903ee21c81a9011a0e22054ca690116014415580a901f508763298a70840b143440887270f5e0e5a0ffc21d044a031a0d9c6b5036507e6410841d0a8e07b61e5857e83671cc41d18e08830331b40de415d98da14ba0adc42906161a9a076ca73095a08a2017ca75128629dc0ad85370a6a14f44a28947079e053c0178d9d14d238542c6808d1d123acc4c48987130637b449080ed128629dc534858d011a07b2076c81f0c5605743a9853b03ee0f5c65d8c8117f615ac6618519039217842ba8d89099633ec6688cd914da0f2c20e8d911b4a158c161854b06e237e42fa8a6b18da0c7431d811b0f961bec5338be9098e081412586a51bc21cf41bc8e550b0a03b20adca690b1a250c53b815b030207a45364181830233ec0a78cbb0bb600bc6ce8a691c2a16340468e8912863acc53b81b719020ca42ee892114da334420c852107c20f2c5fd88150a020ff45378dd71caa15ac1408d890a9e330c265854b19b20dc420e8d911b4a158c2f8873f1bda37e4706876703161a0c3988e091bea37844008db11b660e841d283a7073a104c165843a830300bc53a894314ee26244c181f1103e262c4c38b230c5629b453b853d084e0f8453781f90a7a24840d18427011a175c53482bf0eae074423d823d05820ee453582e70af219720adc08d14ee29b40f481d0829f06042c6814f02b605742ae87ad14d506565378a1d0b1106064a18a7714ea14f42c68a69011a06dc5368521057e07ec12182190a01053e01789891306207c31540f594ea12bc07a402f94da00bc53a894314ee053c0f4847e829f250c53b81e9005e29d425681b703020ee45378a6b13160654173858d029e18ac2eb81b7005e250c5358a6f14ea12b40c0819514ee148428084c5111e0ee4046898b13062c8c0d9842b0fe6067c31781cd0afa1f2c1298242829f06dc0178a6b14de29d42568181032a223c1dc898b130e260c1d9814f059e1d4a0d9ca6b14de261c32782cf0ea5065619e8a7483030ccc53a402f805e25144a383cf022d00be536894314ee07a44a18a7714ea) (ReplayFast.packedGroup 6 0x21bc43289048c0707cc14885e4844319c411045ff8ece17ee2ec85e4868b17941a2423b8e7e1d9c11d400b8652002a11dc5d9031608ea2bfce55044107062ce83a103810b361c382cc8a8f1634282857f0a8d17de09c84a504d907062ce81c10bd517d66f6828a8aab19c428d854f0aa90a2e2e8851b1bea0a2a2f9c0430405035e6eb80d6862f248c18b40e5924203922f8cd9d0bb617742f7c8790d2d17ae6ce87ed0bd50eae6688a6d075617aa12cc5db0bba1a5c1d083a504b21072268c3710452080c2684169876616d20a5c54f0ba9035e0b4814b01ad130e6ce84c282d3375c537873702d2035e6ce80d6836717643008201036207cc2f282691cf61a440d9868c8bdb17940fe8344847717940fe823a8bd7167443c84c68bcf174443c85d28bc71f8c43c85b48aab37643f142218ece13a42fe8201044206c21b2c5e503fa0d9229cc1f30d1a09a212dcded0aa902f62c681ec816b106c19d853904c202f42f188150a960dc411480b4844317642f281f280f714b412d8d930441003e00f800f00f50df6741837c84d33a0c134423f9d0208fa0fece8103f9179674082688bbf3974736454d9b261532100ce890401095e74482568a673a24299427990fa09e22aac55504f10dc61b882788bbb21f42f745db8aaa17ba2ebc87d0be117562aa85f0817b02f42fb45578fe217da263c4c70aad174e2638de28ba320046f145cb85520a5c3ce42f185e2299a292c52514ed0da61b48a748773005c1dc431b85020c6a2e3c81505860c6a2e1ca03144628022e0c9210b6623f22bbc5770ecd01de1d7807683df39ec1bd895303dd10c621b84308757080c1d5430794ee252c18343e980320fa22d5c7130cfd169641785ea8b17103437f405b9cf239ec348805a8acb3204142454994ee15242b24577835619c2150c08d054a0a822a4cb250aa1009639b802506dd14a628d87668a4b18541f0436f8b760dba28dc8230511110e1fc8442868705140d6427d997629b466883cb0686166207dc0fb14d907e665d8c6d040a330c13e8cbb03f2080a0a4c4a50291141e5368cd10796126441644e5850a16ea24ccc8109c90fa653682bf03c6007c01083e9156a0cf2233c7b70a0d09d66ce88150996119c20e849883db21fc0f682748a0f0fa421644e594d631b418e858a8987130c6f044b38c1228021b4c17d06d1124609986de85df3974177448b88661c221bccd9d06f20a1223dc18b0c02108473440d78e6e035c35487ef0b710c2e20d830a88f315042f0444f842606c20a3ca6917f61a940a344098d821cec3a643cd98da08121b9c22b09210dae2c983cc8687154c10141b991b20d0a032ca73028614840dc80d500c90d960f981b086c71c5c1d84045808a29c21afc6470656201420f434583e606c211dc1f304750cee0de8c6c8523396c148431b9b3a17a443c854a850f382414343158b8639fa179c35f0bfd0bbe1af8e728317062c2ff4291831639ca144cdfb1c1d09e66fc85f284e7176c2ef42618a521772005c00b0bb9095e7588604847f3ac42e942139d620a22100ceb30c0907f675985d283e73acc144407b802201ea0e2c44f0335026e252809a80a7014c53641bf88f629ba0d6c23f14d9068612b8a6c82b7056c539417783fa29b2098c1f30261051e05e8362824b049429241138a92139a05ec2050a3502d6101814680df0dc42f8405b88c626e435a811280a7022c02982a0808b011453587ad0ca602d405e868100de1ba435c817714d61eb432980b50682016c24381a082ef06b453a801314de29b40bb8a68835b29dc05b87110c1e18fa0d0c3cf0c7d05de53984270966050c25b807501f20d920a7c08f033902f653a804514d61eb432980b5138a24844138587016e1a042d5831b00de29cc35f84af084e21c440782f314d902de53b87110731011653a80b714e612bc0228a770e22283c13084fb0b4a06844a683cf0676122c535849d0c7e1a0405e4045808a29b204ac0c10915011605b8a69008a02dc53984af084e0bcc53481e90a42050c139830f01f2028c10c84de808b07a453984af084e14840a180d503720b1c535830f00ae09cc04a8681033a01140e186e905fe030414882c104260c5205ec6b905fd02de05b8a69017a29ac34085ad14ee12dc535801314de29b41b58333070214f424580c100ea012c32987ad0ada0d0435c86e9037e0d941e7813d0ced02f6534804b016e29ac0098a6f0b5a29dc0b9829b0d12100c32987ad066629b41b5807501f20bd430d80bd14d6004c53784030b5a29dc536807501f20bd400081770d121eb423c834509820d0435c81ac817b0ccc53584b7111e13c41b98360816f29ac49080e50b5a29dc05b80bd0e1a1c3c0a78a6f14da29a403a82c70096100c243860d04f1053e2d98703022d052609981aa817b02f40a485ad14ee02dc5348adf14de29b4177804b00ea29b429081c509c502f60a485ad14ee02dc29e80ef0c4e29b4290814f14da287432987ad0179053e0cd8149029e194c34286650aed05260a4820084f329bc56f847b09b607120a4c1491242214c47e4149840231b46c485ad14ee02dc29e8cfb17d2106c5fd81810a72178440a851114d21a945368cd10a9e399c7448eb30842385428d8cd90a0a05246eb8ded1caa09e2100ca6f0b5a29dc5348a6d00ea02dc177804b15be))) (q (ReplayFast.packedGroup 6 0x395467d8c8117f614641b588151b120e4c6368861047a38546f684d10e7e33ec5fd851906d620546c4822914ee104c0b481ef09c6399a0eac41302d106fe2d68a7081bb29bc06e8a7709c629ca0c2cd89006205b42a5804517f633ec1c9822908523854018804517f633ec1c98e551cd23624640841302d20ecc28d825b04fe07ba06ec0dd019a29aa06ec185017629ba066c0310e22190c077860f0ade29c205dc0310e2229cc3108a6902c2100c0ef8a71093a125c53580dd0ca61eb40c8864300fe165c27887cb06fe033405d823903a906160c28a71068207fc3878a6f03ea29dc20181fb05f206fa0ffca6b006229bc0c281f514e229dc1a084030d021eb43ce83cf0c1a06fa0fdc0e50c560ec20fac711030a0b5c538418594ea29cc537818509c629da02dc7670bb206cc23d85bb0402016c1a241ef9bda3954538851b1bea1d9c0d9c1b30bb239e423d85ec830b06145398a750f9e29bc27180310e2229c41cf860f0f3a0a620c2c68114d505f640d86011caa14e201cca750926128c2474031807200c438882d714e100e6538818514e600e45368a6b14ea00c43e78a69057e14840fd84270a7a02b434082970f6e07bc269817d00c20aac3a5822503ad07be0d182b50c1205142d7836305a505f629e80ad057e1a540be842709a60b040dcc06103250616539803914de29b40188a6914ea01d4271806109a500e60188a6b007229a453987cf14da0afc5388a6d14261eb4388865301ce168c2e281e3054100e653a803114d629a4056868114e61c445378403037220cc0c284ad14e201fc53684f3007203743108707093a125c17f86e9008e07541c5418594da36740dc88271b1201146408c6d006229ac5fd886103960c7411585410aae29c42ba816d0c5233443888e5514d220c46ec86a51c2a0e64307820717d207d42738ded09961a5c12d873f1bb239a45398577092206120eac26701d906e601887110f9e161c1cc8a70832b0c444908a6b0f5a1a04237884106bd0366081810101b21cac27e823881db29cc34780ed0276098a0c2c5550fc618b473c8e7b0d2237d43b38465074618720bdca6b137e1b9c2b8405580821db201ec81300aa07ba018c03d006229d420a8a6c82b329dc03a846d03f614f426980170cb1013602681d4807b29cc01e834114e100f6534803114ee29d401e8a6d00ea01fc28784d3075a0a8a029ca6b18da0bea01ec92102e2248453b8a750a7a02b401888a514da07ec15f80750a460a5c147848b061900c65358a6f14e229dc53a853d14da07ec34087ad0ca600c419983f900a6109c290846b076e14040e3815709e209ec167803d0b920562029c05313a629ca029ca6f00620fe453a833314e2194c3d6868114ee14f453681fb00a6109c290846b076e14040e3815709e209ec167803d0b92056623481fe80a729cc5388031008a29bc5368a7714d20d0431383cf1242194c3d68681143a07ec15f80530f16108c08b884f10ca168c103815909ae023415285910eee0b9a029c9210d0207341d482cf05d21d4c19a83230db6289c51c86050dce0b4201ec3f90ca61eb43408a6f143a11ac17f815709e205ea018ca6917f61a940228c8114ea29dc01884270a7a014c25882d918da072c23885410bc229b40fd817d1bda09ec4e98e69139a275c6688a6f00ba36242a783f905b6395453886530f5a1a0418e8a1d1bae05b470a88610aea0614352805d1b1224842a783f914ea385441982c1120e00f45f4840503ae07d401680fd102608820c2c3bb05fe071c0ab84f10dc62fa4167838d03ea1fcc110862f066205fe2e482d10309014e5348cd114de01746c489210a9e29b453b8a750a7a00c421385211caa011418e8a71143a375c0b68e1519021a9463681cb08e215042f08ded00a61eec3c887c908462fec0fb883310c22fa4488890b0aea07d42d882211cd200bc1a083510b6619442d184ff088a123a029c04514da1a040188a7514ee0afc49083f90a4207ec29e84270a0229bc16d8a710ca61eb41d482970ac208640bf817d0eae09140298199011a051400085a303720c8c0ed859b0dc218bc0cd82cf0b921de4234819503fe255c278403194e2194c3d68a6f143a29dc53681fb14e60d0431380e5101a29a40cd8487057e168c0ac808d054a1ddc121835b006105ee0bd862e8727334453686450a09011e07f803b0726011a0aac1550b01105e5348bfb0d4a105a32dc1f30caf179413484211cd21a32327c8610a8d0c8606983208c9715543e887670ba617646fa85e5004a192a326c921104e243c483441594ee109c20a464b8d1a14cc73e8357036114a61d9816904b614a22d5c5ab033514a6294863e8c8f167440e84c68443152c1104645847a32045358c6d063a21842bd463f8e7e113a31ec54f10a10b861bb82e08c2b009430a46378766131a1b9cc6d0396155434b820306e518c6423883b120d15de26581130d2e0dc4316873f094a04cc2bb844e8c5b096c39f87e30a52113a110c08504520882314c54b040615d21b2c2f306c914e610085390361113e2ec818b089d188e6ce886d0be10d0e1a182d48c3f399c2fd42338bee08ca30ec7370c29113e2f2823f089d185640d860104ae06c4109860784d2395434640d79bae130c6fa80d6862b395418a42899bea0a243b384e90e6e0bcc40d85ec8c0b) (q (ReplayFast.packedGroup 6 0x29d429b8535006201146408c6d17f6218467d8393018229a472a8a6d017637b46c4816d039629ac18e822b08f220542a58a6f1bb2134411481850e7e10840ea851b1bea07bc3b38e67031604fc2018a6d0666380470186a907be0fc41de83ed03c21be40ce82550f51011e0188cfb008a320463681cb14d60c741158479102a36245fd83930852030472a8a6d017637b40b6854b072a063c2a785dd008e3624018816d19f601146408c6d039629ac18e822b08f220542a58ded01820e545fd8393085239540c7854f0bba29b405d8a751c2a1cfc0c88421012629d40f4847e8127399c2fe8201036207cc2f285d90ece19c40cd859c808f375c114867104fe011c2108117062e287453586530f5a1a0453a8333084e00bc336846b0312071c0ab82ff0126269c4d286e302fd045e73385fd040206c40f985e50bb2045c2098168808f375c0608a6914d6194c01887ad008a1a0453a8d89190229cc734842708d6055c17f84130dd20ecc2da8047022e1a64112419194e607a423f418f806233ec0228c8118da072c535831d045611e440a8d8917f60e4c21480c114da02ec0b6854b072a376470a818f084206445378a6d017629d40f4847e8323399c0df84130765063e5378a6d017629d453981e908fd02ee02d84ef018229d42d680bb033e29ba0a9cd9d1b121a5c27380dd8ce21d9c734818f0bb239e406e413f84021cdc30181b081bb11ec06e411790e637b46fa40cd8e6e098a060ca71006229ac09f80c1019a29b2060ca710182375c6c4803102da33ec0228c8118da072c535831d045611e440a854b027e153c5fd839309ce01bc6ce86970826385473481171bda054a0c7ce6914e619c43b385d90c0208040d881f30bca09a473d86910d1a1194166411794d61a043888643032203bc38a860f022d0306538813f14da00c406080cd14d503066ce8d89006233ec0228c8118da072c535831d045611e440a84cb02da152c53a87ad0d0229b45398521084e04fc02d8921077e38046f68e15075a0f1c1d783c5082629a40cd85db098e19c43b384e9031e00c4535868100b60f143e786430322169430783cf05a60694358819905fe030419c418f832e36746c48c6d039629ac18e822b08f2205426584c714da29cc2908e6914ea12740e381ef031e174a0cbc339032e066430c88330282149447e830f08fa0dfc06a8438832f016c5368a730a420eb41d78a75067212140cc86190282149418785350a6e0bf20c7c7d1022a0e1a0a9c5b504f504fe5388d89006205b467d804519022fec11e8479102a152c490828f068205c4406831701ca274c2d68ded1c2a37646ce8a6b18da0e4c340821d10c2139c34b84d1027e1c3c24381fb0b8216cc31587e50f12054c1958137082607340c781630b6a157c513827b0f0a09ac36d832d1436270c2b9413f94d61eb4340880d01ca274c1a089210aba173438a860f027e07ec132862b06561b1c35b818f05fe26fc4e1895b032e1a8a147cd89006205b467d804519022fec11e8479102a152c7348ded1c2a37646ce8c6d07262184273869709a20a3c38884130b6a146c3b384e903dd0a3e6c4803102da33ec0228c8117f608f423c88150a9637646f68c6d10c213446ce83930d2e139c7348e15082616d428d876709d207bc02d8a6d14e6148470a84f70062011453586810f5a1e74537807f06fe36240b68cfb19022fec11e8479102a152c6ec8ded18da2184268839309ce367434b84130b6a146c3b384e90b9a1f2c5348e6914e639542ec84c90afa11ec21688130c9509ee428876709d239540aa42438522090a131c4e91036090e17980dc84771cfc3b382258bfa176406ec20101b908864908906843f177c10f42078a66081a10cc7370bca1a34299821880b7016c536421f8bca0df410cce7d040f0d5c0d840dd8bca07cc0d8405b94d6016c06e803114e207d6340892110a6189c47e8831093d066e5fd8c8119f60e4c0ff40cd8ca61eb43138853068228744e980e5101a066c24383c30b8a168c15287cb03d2023437d824308b2091a02dc05b03ea385472a8031008a320463681cb14d60c7411585410bc22fec43080dd0aea362467d8393085205b42a583950a9e03346eb82290bae1cfc5388e6903fe37b40aa41ff88260eca0fac0dd019a067e53880310e2229ac34081910c8603bc38a860f022d055633887670bb206cc3008df504021f8c0d884a5026607cc34c85e480b703742a78d89006205b467d8045190231b40e58a6b063a08ac23c88150a96367426580cd1bae2fec1c984e70d2e052c66881551cd229cc5388e551c2a1cfc5f48413082e130c428805a82cb244c0fb4115822a1eda0aaca7101ba00c453580cd0c86183c0c887110d021c5407781178e220a7c53586530c121f243d686811426169449085c30b560b4c35882ff0b4226fc4e182b1063e087c16887f302ca067c26a8154819b29d40fa80cd0e1e1c3408b40cd94e2037442980cc83eb00c453580dd019a1eb42ae885314e103360668a7709c629ca066c1f514d6033405d41f594e200c406e8a6b03ea1a041a08627079e039424f41f594e229d453981f509c629da0faca6b00621c443218a7501de183c271839e81bb037453a41bf90b61f8c12d851b047503766c4803102da33ec0228c8117f614641b588150a9629bc06e81bf1bb2) (ReplayFast.packedGroup 6 0x2834051883303e2109c003806102a203241ce82f906aa0d64067816f01b20782036c29500e6075c080810309fa031406880ad0a12136406c806c81a31cbc26f88490e820aac14d812d061204bc19783fb0632109c0ef84250a3a0b1411c40c586aa0dd2058c007095a028c419866d06920d3c0a88a67000e109c05840a3818a29c402985a514d207c4051841f056a1d1c53540c594e2001c535842708d61a040ee80c50f0e288c51685a504420f3c20386490ad903261628333020e02b414b81f1084e001c030874f073a077c01c835506b21cac06440c58f2e183c308821081630a5c2478369052a0d4c0588616814729b415f8a68814329cc02482c7095e0fd406a880f08720e2204ec0e703d207ba001c09d14da0b1c025892103d2011c00a80e3101a28c44a18171080213d453780750a1e11b405181990c4a274c09e8513048e0f9c001820b01bd027653682c7000e07a453984af0286148421387b7099a0354155833d0076059c10a820d013a0f44062409d924229cc0a184af058e0124050820f084e203c06a809d087a091407d82ab041a00ec3a4840101a10276213800709be018404e40a194e6050c257804b058e0124050843d0ee6035419e81d9055604620ecca6f0b4a24843e7832701ce03fc307840082cf137c030809c814701841e4409d828612bc05080f905b101260f581e91582079c53b81d314e6299c2a484af14d20b1c04e860f0c221824073804914de131433e8403009612a43b982df03b10276534804503d229dc0f581d314e60a9c0a182c7035a02240468ded095e32ec1e58cd104e615245338e6903c633ec0f3892117f614640e48419102a0a0470a853b03ee1f3c6c484050096152c254877318da056c22081bd1b3a203c04e80a30cc223441ed841d07ae13ec11486970c120dc422b81670ab20f5413e87e30aaa39543e88df50ece09fc30a423b860e234c262838e845f31b40c7418594ee29b40f481850a0108ae09c84a50679089e2d28326844b1dcc06a405594d6067415581a700aa1b02111c32714ed087e405819881ff03fc1fb421d94d60c746408c6d14d22fec5f486a50a59084650684b2837313a440d81938c0206220bac1eb0f6d05c631383770979042e537829b08e9035e24083fe818f0c74535405394ce29d45348031017229ac0638dd714de0c7465d8c810652002c14b80ad0d4a367470a8ded124201742a78d8914da334420c84d3079631b40008433066e072c238866110fe0c6c265808502161eec3e484230f222fec418890302ca014c5f487b11222242c0b7882d03f6102c2d8867101ae1d9c2748171097a0d9472a829082e329b40f88e1514e639a40f7852108ce016c0dc819c8217375c6f68a6f0a9e00c465d80b900160ca420c8a6d0796334463681cb08e2198443f831b010a367402e8d8909960cdc2198921052e07c4056853d1c2a05d42198a6d057e29bc4908ded01721a040f8853d11ba148c085892114de29b446e85231bae153c0188cbb0172002c19484190796334463681cb08e2198443f831b010a0cdc219829703e202b429e81ef08ce05c4108410b94e6274c1748367101a0c5c3a985010216289c2628583080e1b6a0bac19314de31b40e584710cc224846f6868113a6073409b817511b20d9c108419394e639a41f481ef0a42119c1bd885b0ce215fc0b8c06102e2064c34e814505560c3c10cc21503ad0846537805d1b1229bc2a78d9d0996375c42d86711c2a1d9c27483cb02be1264416417180c20b540b88193080a0aac20440c7818e00c40f8829710ae01fc2878a6914ea100c01a803b08da29b42698439075a0bd418980c307c5031e03f8a69015a0a5c20180c6840f0a5c22141fb8452216c2fb882c83eb06dc21384730695065e5398427032d06462c6819083df29b429087b683db12c41c041e194da14840c9843a83ab084421c854307d5071e31b8528837f216c2b186350bdd021e2f085c68107021c0418226808b011453341a185520a5c3d0419f837a320418e864e8337162406341978446114a0c8ccbb040607b205eccbb0a32072411e85e1190229ac636831d10c202f20c7c2050cc215ec65d8397008a3202048c091045d06262ef8269062a081a0c2c211061d055e42d87e302ad05fe2dc85fd103616fc10f416d8bb208620afce5514e2367427386710ece1a5c3f18df50e6e0a4423d82010cb606c20abc25b0a3608ea09fc921104e0f3c402890710820caa08bc33f083d044e16583dc819b1fb406640ef822618d442d40cd872a1672060c3950bb9014e6408052817718440af409394e2011c4908631068d01e61658238808f011c538803114d629dc38880ef073e183c321405b8452016a023c04714e1016e34b86710fc61d9c6fa80cc808f395453680bb1bda3624018816d19f601146408c6d039629ac18e822b08f220542a580c1072a29d402d8bfb072610a402385350a6e13b426d8e150126153c0cd85dd0b3a1cfc3388767022e37b42a7803119f601146408c6d039629ac18e822b08f220546c48bfb072610a41ca859d0ce21d9c0b6854b0bba1cfc5348a750666016c1e083c5078e0efc03c86f903ea29b45398e690bb211ec10081b103e6179473c8e7b1026099c23081a10b16097a08bcdd70fc605546fa8e690e6e1084121409380b6011c70a84db09da)))) (q (q (ReplayFast.packedGroup 6 0x7240228cba801329dc392828c8007000c53a40079bda153c3f0400394da000c5398007074e0024538801514e6274c4a180e510ce147c14181f7064e257c4ac84050aba29a41548a670cfa29ac29f86810c7601043588570800f299c003868114d5001e0018a731462009c00a81e914e2250c0038a69006a143c0188933081e1034157842b120610140838a6b043600dc2e587250b8100c60138a6b000629cc00a8a7114d200d410d8007022628c40f489430b82047409487250f8a172c10b8031045900de1168481049617e43b0803b05ee10e2018c027049600240018a73002a00d403f8a6903d229c4069820b062e28c43e781dd105e1d4c0fb8327031a00c201ac00314e629c40b88a6e806329ac4a180990b861e745378187035e05ec06b82ba805331b46408be9021d00260048a6f000629cc0b88a70801329a403b802912420022014c05314e10026533800714d201dc0018a7302120134219840300fe143c00b806102160cdc30d82f5101e0f8c46f82488007000c0048a6f09c60ebc03080290e12001c21384ad05b100a653481e903de00245378a6700fe138c03083af0a1e000c2908427080600a400a837f00620084127800f043d00a60048a6f14ce100c001802709c60ebc03081e90a1e29ac340807f0a42109c01480350e4a1c8c2e040358aba172c13788570a7e029c01d819903aa050403581350f8d00c6076819d01d6198a014c0630e590026018802914d2184430780af000614840f48a6b14ce109c0038008806300a41e785a514e10026391807914e211ac304864905aa0844267814504e2118c22d8461061e092c21c800901fd00a653480270062000c53580130d02299c3528c6d039611c46408be9072e145c67d8cbb0392178440a831d0ad6153466882c3088e0e541e58e15124214ec48188fd1b12244448583b3098e29c472a814b0e7e00a43cd852717f61f2414285b10ba218f43b3818b105e283470a8ded0a9e219c6fa8e6902d900a639287230219009e0498a66800729a401387cf105e0c9c5388003104e05846c48c8114ce024c65d8329079607a470a8d9d0d4a00e467d8bfb0bc220540148d9d004e209c6c487cf105e29c401c8cfb0006299c0498cbb19020ca45fd85e1102a132c2e386a5079607a470a854f097a2fa473481f90d2e00d427183bf14d637b463686ab063a17c466881ef07560ff4216850b00860dcc2e8828b0b7a0a1c0dc4035804e209c6c48d9d0f9e20bc538803917f62fa453386a5012633ec0fc8697097a39a42a78cbb0652178440a84cb0b8e0f2c0f48e150a42375c27385d5006a1f2c668857d03de057421685990fc61f4442885bb0ece1cdc274881b0c0206242df8ded0b7100d6533809319760ca401387cf105e0c9c538803919f6209c5fd85e10b8e153c6c48d9d17d21a940fc8697102a132c6eb84e70baa12f47348161079638543cd84830c1e048404e838719a21f8c0ae88510b321d9c3e884e90b761cdc40d8601031216fc6f685b8805329bc6ec807f1bda29ac636819f17d2104c27380b50986146c3b384e919a207bc2bc836f00520bbc0c98e69002a038c31d85cb0f96029c0bb859e805316e42df85f3094a0792013ca7114d2019416582b9057e1f2c0ee8015015e2484483840508221f3c533809303d214842138609006a248420887cf0c1229a403282bf0f960774057890714ce024c213800700ba020408b8915121a29bc0d287230d16143c2cf85c30f460aa4137819b0c16034c014802702f608dc0f68a2d0acd00d601b810701fe01545338107002a02bc0f48521084e0694391868b0f460aa401a810304ce114425187c1061d00d6360809103ae00d426f807300c2066202ac3b1083e0a4c17c87eb0a0629bc03f83d914d61a0402f82a9061e045402a825101aa0f9422f405f80fe041c0f48521084e215c24081d70872017c06a40659242241c0ee8a7100ca12c4535868100da04fc3188845094e1c8c1c286490d660ed2036ca6703ba29a45388065020e02bc0f48521006e01b404882b50006299c049810717f607745348921120e101453880650956128c05e8d9d197608744368d890d2e32043528c6d17d229ac18e849500a633ec3238413015e1f3c2088015006e01b4360803501fe14840f480591026002c19485e1063618247348e1509be01840cc81a50c260ec420f81e5085a1fac2eb87d11bb217d42e8836f1bda1554274817e81230c3c106821880db128c2558a6703d2148408187c1048901960ee8015015e2484483840514d2299c0f48521084e019449081dd002a02bc483840514d2024c0f4805d0102045c53787230d16143c0368145070a29aa036c44908a203544078091055629ac19584770c920e42032c0ff006e035421c8244806f07740578921120e101453484110f9e299c0a280370b4a089c20f8639070a29aa01bc141027629bc287807f0b3e00d43b2803701fa08241b0400383d2299c5388921028612bc290842700ca209c5338a71000629a2032c90703ba29a420280af002a0b1c02c80ff00ca028404682ea807329ac0f88053034616cc53682bf0e8e0ad2018c031014629ac5388053034616cc536852114d2022c15f8342806329a405884ad014620cc0f88427000e12ec1b4866d0072125c5338297006202b43d8806d14ce02b414b849714e2) (q (ReplayFast.packedGroup 6 0x108472a81a3024e04a43ff805319f636746c48a6717f6334406e8697079632ec20d81c906761784330887f0996098418d8e1500e2024c2cc802f0bd610b40a5873f01bd003e73380c101ca320403882350b32026c00a8dd707ae11b4701800f01690396025846d0005037e6ce87d10bce18f43b3818b018a1794003829080a7014c53840dd828232ec19d8661079610744168cfb021601c2004c0090ed229c201bca6d00a614f40638a671c2a050465d810b190219345348d8900ea2fa4535851118da15a46eb82350062047400a80fd0c52109c04d40159b3a05045fd823d1976320419485e1063a03f4436800b063607a470a8a690126399c533864d1b12026c6eb850f00ea00dc02983bf0a9e005204dc4e71caa36744368e670d2e153c0a5873f1bda0392049c14103d232ec64083290016299c0498dd714d60c7463681cb08e217843268be9072e03f418d809b14ce05045358a690d4a2fa4636831d0796320465d8bfb021e037426e8cd08137043c04d40dd828239540f4864d1c2a32ec640800b065229c45358c6d039611c42f0831d072e03f418d80931bae139c6c48d9d09961a5c0a5873f0842130c31e87670316001c05e409b9caa38542738d891b3a132c34b814b0e7e29c42a78ded01bd005620986ab0169000e0a081e914ce24840528d891b3a042c67d8015102a132c0768cbb18da03745338921014a362400a854f1bda000c70a82050135037616c8179023201b40918dd7037e037204dc4b51b3a042c67d88150996050465d83cb19a209cc18d8e55020e07a409186610d2e188c39f81090ece19c42ce82750e7a026c6eb829d10ad03b65338921014a36240858cfb1c2a3674535813d077205cc08a8117102a132c22682d9096a29cc72a854f1bda299c08381e90006042c67d89210796367466880ed039e148c046855b056e08bc39e841d04b2040c39f86710ece0422076c0ed14d1042e29e8206805f29c40178521049e069c0f4805914d20224187831713a61a0421b81450752073409b86db066a16443f9858f11121b9c15940cd9b3a14f402e8d8902820f2c066869700b232046368397063a33ec65d841b0392178440a84cb010e0304534854f1caa29c429081e91c2a1edc2b5842d0bd6036405a85d70fa21d9c734873f0bce10840c58007017902d66ce86971caa29c42f580d902961d9c39f85d90c0203142f2826910261a3425287d102150166535831d0a7a33ec0a08cbb0836072453380c114d2178440a80870a42050c0f482c700b20f2c63680cd0ab202d2099c80f101a1efa05acd9d00ba362434b84cb0a9e39545388521028207a470a8cbb0f6e15ac6f6842d0bd603643e886230ece179c39f80071bea0a4405a847b1cd2108405e410b8bce001a06ccded0ce103365f48c6d14ce33ec0a08cbb083a051a05ece550522179405e40c194ce030429e8e1501b205045398dd919760f2c668827319f6385400a8815063629c421080cd18d903666c48a7114e610840a08cbb079633441398c6d0396072420c853d19f6205418d8a6b1bda399c72a80d91b3a132c6ec84e70d2e04d4085873f094a04cc0d580e481b30c746688cfb031e1072066ce550282005440a85451cce32ec6ce8205024621b406c87ed040615ac2ac40c18a7a01746c48d9d19f6050400a8815099632ec1e58cd104e60c6c2a785350a6e38545358ded18da081409180c11b3a01746c48141197631b410281230d2e005440a84cb19a205540a0805d1b12367400a88150996334465d82050246033408182330ab1055624c81c0818303043388767093604267338a7314e23954210810882a716742aa41518bba09e42a785a68283011c4138194826b37646f68370825f209c0ee412d98da0e5a091ca6d19a214c208fc661023d048665d826d087213aa039c1e30f0e0c84039411f905a031c2a9411d94d631b40e58471063a32041cb858d0a0d043e5348bfb0d4a043a02fc05f00c2154206ece151bda153c288854b0c4619c43b3849b1b3a1a5c06e8e151bda153c53385110a96188c24d8a6d0006041c08e40dd94e2395406e411d94da07a45388e5501c610841d083a5027212940c582c908720314266861e823331b41024117808a32ec63681cb0392178208ac045197631b40e581c9010d044e1f78a6e8217376406c40fb8e7e03ea084c5fd021103ee2fe80fa821317ec06241038b3a06fc34b8dd90026367207dc5ff0189005e0088017021502f607d80bd047d031607d80c504ad03fe07f8a66818303042f8400f8042003a001c1e900061d8a066c0cd0bd502660228123023e184c2628098820329bc17b823a81fb32ec0c840fb81f606c2027c04f085d011e0238a6681f7084c00181f281db000c0c240e58006055206ec00301b9038e001815e80b7000c02d40df8006054a06cc00302ad035e001817c81a3000c0ac40cf85c229da064c003051103160018200817b000c0fe40b5800606ca058c58514ed028e19f8a768143000c182409d824229da04cc45514ed024e00183e08123000c186408181c629da03cc67d14ed01ce10b8a7680db000c32c406b80061daa032c44114ed018e001850080c3288c53b405f940a29da02aca2d14ed01363928a768087250c53b4039929a29da01bc00308b900d63918a768063072c0e485e0802b106c2c984190616) (ReplayFast.packedGroup 6 0x1c53682c7004e07a400c8dd714ea299c05c8017002636742a78cfb006636242888ded00ce29c465d8e1514e6399c060842101ca000c04581f505da0e1c63685e9006200fa00cca7514ce005c003803700260064015805914d900ae2878a75000e012c035807514d9006653a800714ce012c14d83af08da005c009802b14ea001c533804b075a00dc00c402b94da0334076401794ce29bc00b8a75000e012c13b802b066612dc0288a6d080601fc2878a75000e1a040258a71058e01d423680f90332189404a813d01a6070c37480b30ada01042d4402b804e32ec0198a6714ea001c0258c6d039607245378403002e376405c8cfb1b1214446f680671c2a367434b805d14da10641638075102a03e40cc854b085208a40988e550122026c216873f0ece038c08480871c02138c01d802b077a0d82043c06714ea00cc6c48e15026210b40f280e280bb299c3548027197600cc53a8007009631b40e581c904ee376405c8cfb1bda019c6c48e150bc2021c40a8085045219c43b384e914da190429081088033008400f801914da0b1c03a866f0679001e0038a66804b29bc6eb8229005d00466f6809a800f31b40128027197632041948bfb047a1784063886101fa001c53a86a514da0f2c6688be900b9001e0198d8900ce10a4288854b0022375c70a83b3098e02440b4851b0ece13a40088a6f14e2385400380d71cd2108417980bc802333ec53a801114d900965fd8c81004e29ac636831d023600940198d8900ce29ac18e8027190231b408d83b319760ca45fd85e1102a10a426385110a9602445f48e15012632045fd8be914d631b418e8027023600cc6c48067076632ec19485e1102a10a426385110a9602442a786a51c2a29b41e580d90ece13a4668809714e2108470a8e550316001c05e40939cd200bc3b384e9012629b401383cb14d600cc6c4806707660c7463686a5190232ec70a80070ba60a1466840258066362403383b3004e32ec64083290bc2205421484c70a22152c0488e151bb205a428d876709d231b45358be914e237b404f8067006636240b48df5063a38540128a6d004e1a940198d8919760f2c1428cd0813f3954148847b017a10847348092812f0a142e94091829604d203bccbb14da33441e5811e80cf29ac033809e80d316dc533406794ea0c74534802714ce2fa405c8c81021e31b2008c0770021018e1fc8cfa806700cc5388a6b017629cc49088270d02161c1e9866505ca192429d89070f0211ba019c0b514d200cc2908a6c80bb009c65d852f09ba02ac2cc403394d602ec49088270a8a009c65d8c6d0396072402e8a6f01c229c44e28681063a29d4213850f1bb238540488ded120e161c47e86310a6e14f429a840517f6299c2ac837f0faa33ec04f8063037a03f4161844701661b942af8699010a0324413892100ba29bc53a80270a1e028447e80af14ce241c20283af075a161c05d80e114e20aa425080970066029c033835d091206641ec81a500d2030c09f83d30d4d032623780d3036a19243ca813f07a612b47348e550e7e17f406285e50bb21d9c338885b0a9a04840898309032d02ce53583b50166130205ac1e914d902ce0698096815733ec05c8c80814b39a42fd409f99f631b45fd81bd14d60c740138cbb0ab2151a04dc555029219c2008c4d300220342049c81b0c02181c062406f86da01b6148847b0cae0312004c00914d9018e0138cbb039607242f040539976167411984c6807f021440a805a806f07a453640338a1e12e2017c54f016500566f68150801f153c03740098c9a36246ce8a7514e200dc67d814119762fec28c81c914d2299c3528be90676178440a84cb010e2034490854f0012189c3198421079638546f6800f19a2048c34b8623002a0d6c29081630306399c06083d500b616746eb80c900ea174463680e50ac900562a7814119762fec28c81c914ea29c401b8cfb14d2299c3528be90676021c2f088151bda189c00486330246188c6ce864d1b121a5c668800f099610841e58e15002a0934216859d0ce21d9c24d8e5501be166412940158a9e050465d851903920cec04385e1102a37b409186231b3a1a5c66884cb03d20f2c70a801500e216642f586710ece126c08487b7085a395406f401583d20c3c53386f30286022c06080e4801f24840f48a67003200840d3824f01121aac46f87530a46289c51c843b0de609043e58145026e274c21882e703b605342038591109a0882004ca750012050465d812717d2106c0e48a6914ce2fec19d85e104c204a43ff8d890c1e07dc04f81a31c2a367453683cb19a2198443f831b099603740298cfb14e2003c0048a6d03d2183c04f8a69084e148400a82c700b224840e884cd00c603d40178215041a036c07480ca805f153c6f68a67028207a40178a67021633ec2138433086a00cc03682c714ce03dc72a8e15028232ec5fd8519039207a46ce8075060600fc6eb84e11bda02ac052854f085a362428885e9010a1cfc08487670ce2216c2658815083101b6025846c805f02940258d89021633ec1638e1517f632ec0368dd71caa00bc290814318da045408b81bd010a205439f87b7024608ac071402f9caa153c6f681411c2a2fec65d8c6d022a045c0de8085102a1cfc08487670ce2139c0914015828229a40048a6d03d214843db842714e2))) (q (ReplayFast.packedGroup 6 0x176423d80c50bca39e473d86910406118c1d182ab0e6e0b8c67d853b1b1205a463684e4802f001c538807514e500560038a710c1e018401f801f14ce0004640800d19760f2c6688be917f629a43528a6f00360f34034811f06521064330887f00160a042238dd91c2a02bc0038e5514e2005c5338a6f001a01fc6ec83cb197600046408be9079a01a408f8a690d4a2fec70a80af000e395453880750806016c7348015018e0a5c279802d05e229ac636881300e6102c4e2854d1b12028a00aca71000e01d4734800d00b619ac65d800100e237641e58c81079a01a408f8e151caa33ec2cc854d037e04d439f80230256020421f8d8912ba0ecc00a402394ce00341e58be9197600045fd8a690d4a01c467d859914e2376470a80031caa32041e78079074637b4338876700da1cdc1018df50bc601ec636401789ce04d439f84c30a361d9c036836d00ea100c73480ff0bb229ac636847b063a03141bc85e5002e33ea00fc07514e5006e0638594802b39ec008400d94e20034308860f0129003609780468007000c023812f000629c4308860f0125000e538801f0036204c003809706b629b4126800314ce29c4003809706b601fc00680150f962c1c2e580230056015425f80830359008e5338a71000e025c536800d0002005453486a517f61f243dd835b0daa007c00d8813040639546408a730f6e078c2ae8cbb00160ca420c8cd10302198443f828119f6048c22380351cd229ac63680130f6615345f4865500f63854008400394de0174035806514e6009c09d83cf0006001c5388a6f00ca01ac01383cf00ba39a46eb8cbb065210645368e550e422fec0f18519030233ec6f688150376048c2a78105088e3624042802504fe17f406285e50bb238543b3400394d21edc0018a6a801b299c0008c8119760ca45388007012e10646688a6d06b6002c36a801f0036204c10180231caa18443078e1517d201a45348bfb00c200fc1e6857500ee1a946ec84bf0502111c636800d0816078c2a68cfb037e01ec09a80ab0e7e1d9c0c580c500ea029200aca71000e025c536835b002a00ac5398a690f6e000c535401594ce068403f84bf0e5e000c53540119bda00540a980fa801332ec000811c800f299c01c803714e200c401f800714da0f2c0008c8119760ca420c8cd114d631b40e584710cc221fc18e8a690d4a2fec01480111b1210a428a8281088e21840048e550b66010c3cb8e1517d233ec009828500f6014c2f380910a361cfc3b3806d06da173c6ec4043806200242d981dc8073184401880090b660772008ca71002229aa00bc3e91025004e535831d197633ec096856a802302ec0408036800707ac0f1863a800329b45348a670022000c539814314ea12bc00b8a6f080601fc02582c7001200c40f585b3124200e420f8001100a004c53880a706b60894078400394ce005c537840300fe0b1c0088009006207ac2d9800306ee027c02c81c500aa131417c82ed07b21d4c03e83ed033a00e6533801714de01fc008800900620dfc490810c802f0044004803114e216cc050841e8027299c0a182c703d60cf40d48175011602640cc401194ea00440248a708023299c0088a69058e183c30880af002e29c404b804d010e29bc20180fe8023299c00882a9052e1572008ca7514e201240588a71012e299c0088a6f080601fc00b8087007614fc534401194ce00e453a8043095e29c402e814300d606dc224880f19a239a404b801302ca39546ce8017008a0f2c65d8ded0a9e04140248d8914d631b428882bd039606b404380570392023410184a508320c942f488dd06f608140c7804f10fe018c26581230be2040c34b801104fe17f406285e50bb238543b3404f82de29a201cc043054e29c2009ca6b0086050c53a801300a2299c53a80130086050c05786110c1e013c53482c700ce00e40ad84a90879014601c805100ea29c2028ca67057a056c21e84a9009629a201cc2a714e1004e5338a75002629bc03f8017007202bc1bf814e8073299c15e8a75002629bc201807f008612bc00b892114d202a402582ab0ee61a042e580b314ce29a4028808f01121aac12e80f307e621741c1803911a502ce0ce803b0a7d010e539807514e1005e0218a75095e050c538807514ce0a9c06a8017036e100c0358a6e808729cc03a8a70802f299c06a80bf036e01ac00b84c500860f6407580c3089502c615e8a6a8157178c2a680ef0a3501f6537807d09f1000e00182dc80bf000c02f409980060262053c003020101ce00180728147000c0e340a18006169453b409f8006033a04ec0030c7d026e001844e812f000c2a44095800602da049c003073d021e00180b08103000c05140798006027203ac00303a501ae001811080cf000c1cd406580060492030c00301cd0176001848c80b7000c27d405980060c0202ac0030101013600180e68087000c03c403f800605aa01cc00300c900de0018222806b000c030403380060152018c003009900ae0018042804f000c01c401980061da200bc00309f500260018034800f1434001ca6914d600646eb8a75000e299c05c8017002624846ce854f19f600cc6c485111bda019c53880271976385453681e9058e000c21381ef03a2050c2908c6d011a02241158133039623442f481c911ba021420c837b102a016c0048e688007) (q (ReplayFast.packedGroup 4 0x2fa41e6866110fe0a04035802700ba39a453980650032375c72a8a6b0012126434084470b9638543ff8d89085207ec007873f000a02b41f4803d013600bc3b34005800e29c4032806b004e1ffc6c48e15000229ac18e8c6d001a32ec72a8c8119f6004c0ff816917f602ac142876700dd000e5338015000e29c4001800d0011000e00b8061069a29a45338a71000e025c1ad805d1cd2003403f8001190232ec194841919a20f2c00580031caa0f34330887f0502111c53586810a4e172c41c853f008200ec2958d890852248402f87b9006600140468457116a07da002c1ad028a006c53580010d02001c538805d1cd239546408021000a04e4409862f055a385426080110efe07fa00dc2ab05c638540fb823103fe244438086550021005e5338dd9001a01fc00a8001190232ec194841919a20f2c0058003000e3954538801714d229ac34085cb18da004c0e580ad08e2198443f8281088e01d42018a731cd20fa400d89210a75006e6c484890452007409a881303ca385404e87671bda19c200bca691bb2003400a8cbb0652106466883cb00160f34330887f0502153422381bf026a2fec5338dd917d21a9400683cb1976000c0038e5514e20004640801700ea24842018e691c2a1cfc00d89210a9a06fc28d81690a76362200dc76700da) (ReplayFast.packedGroup 1 0xa6d0f9e29a45338015000629bc3528001001a32ec005832908320f2c668800714e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000084080005000000000000010044020000020100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000084080005000000000000010044020000020100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000084080005000000000000010044020000020100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 77, 86, 90, 100, 156, 158, 175, 182, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000084080005000000000000010044020000020100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
