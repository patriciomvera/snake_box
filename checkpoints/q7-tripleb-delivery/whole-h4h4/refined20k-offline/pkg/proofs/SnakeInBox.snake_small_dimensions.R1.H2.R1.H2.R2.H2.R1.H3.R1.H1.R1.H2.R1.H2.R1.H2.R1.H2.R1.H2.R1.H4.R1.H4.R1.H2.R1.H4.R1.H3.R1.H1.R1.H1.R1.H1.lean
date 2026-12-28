import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2b847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10d1a7)) (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c631461883)) (.fork (leaf 0xe619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d84b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b3)) (leaf 0x1c629451883)) (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de33c6388f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4b88f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023846f8d1)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d22c454889)) (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x10ea1b)) (.fork (leaf 0x1a625c49883) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b616c2984b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x104151) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c428831) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b21642b819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215c23817) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc21742a81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda19426845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 82 [81, 86, 114] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x14227c4e899)) (.fork (leaf 0xa213c26849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0xee1bc34867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622a452889)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf617c2d853) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61b435863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0xda19416825)) (.fork (leaf 0x1422744681d) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bb)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426811) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437831) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc59833)) (.fork (leaf 0xf21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x85)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1578fe)) (leaf 0x1822844e821)) (.fork (leaf 0xc214427811) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3446784f)) (.fork (leaf 0xce18c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0x122894))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xae15429813) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439853) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x202304588a1)) (.fork (leaf 0xe619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2744d895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xae14c23817) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x19224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x10a16d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822c456831)) (.fork (leaf 0xee15c23817) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1622a453889)) (.fork (leaf 0xe615429813) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b7)) (leaf 0x1662ac51883)) (.fork (leaf 0xe214426849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1622b45588d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742d855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x1422744c821)) (.fork (leaf 0xe214427849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762b4558a3)) (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16a2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0xc21642a819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe15c29847) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1101ef)) (.fork (leaf 0x13224444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x1822844f89d)) (.fork (leaf 0xe21442784d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2444688b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1141df)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d22a452889)) (.fork (leaf 0x1a616c2b853) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13625449883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xea1941a825)) (.fork (leaf 0x13a2544681d) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bf)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426811) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x1021e434839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2b44682d)) (.fork (leaf 0xee17c2c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4d897) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18c7112ae)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea35462855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822c456891)) (.fork (leaf 0xee17c2b817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15229c52889)) (.fork (leaf 0xe615429843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61742d84b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b5)) (leaf 0x1c629c51883)) (.fork (leaf 0xc214426849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10218428821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d81b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2844f897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1822844e899)) (.fork (leaf 0xc214427849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744688b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x16626c49883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xee1642b817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10e1b9)) (.fork (leaf 0xfa1742a84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10d1ef)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x13e25c4781f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x14227c4e891)) (.fork (leaf 0xc21442784d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0xde1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xda19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x12e25449883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61b43584b) (leaf 0x130830))) (.fork (.fork (leaf 0x10314b) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bd)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426811) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c436869) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce19431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e434859) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15a2ac4682d)) (.fork (leaf 0xbe1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7)) (.fork (leaf 0x10f195) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18bf102ae)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x10aa13) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d62ec568ab)) (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432845) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2e85b) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xee15c29817) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x109145) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x15226444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15623c45883) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e22c456891)) (.fork (leaf 0x1ae15c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a22c448889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b9)) (leaf 0x1c62ac51883)) (.fork (leaf 0x1a214426849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f88f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x14227448821)) (.fork (leaf 0x1a214427849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3446788f)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32462845)) (.fork (leaf 0x1ca19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122814))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43685d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x1c22844f89d)) (.fork (leaf 0xa213c26811) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1a433827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722c454889)) (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a31461845)) (.fork (leaf 0xea19431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16625449883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x104a07) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61b43584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21e42c857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1021e42c839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xbe1642b817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232463889)) (.fork (leaf 0xda19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18ff1862e)) (leaf 0x1101a1)) (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842e821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61d439853) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe15c23817) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4e488834e870327cc453879b0ea90d962d08bf90b450d864f48a7714910d7e4f881a686bb100c5bb435b91462df21acc1bd0d610d5e19f830e86ab2dc4488885b06990d4e32b8b7c86a3252c4be434f94b61e843e9434d96e21c7c56e887086970ebc1d481a4868715e42c080890b5a06a219ecb730332184c0f242dd87720b7219ac1990b350cce5be889b065f2ccc58c432b90fa220c17143298636091c1854327836620bc42b8828864b08ec1874321861e2fa4184431f893e126c0d44319841e2dca18bcb2d15d22d5a18acb33166e117a17bcb1d16f90bce4dd89b503550bc6294865e85d729bc53c8b8885c7288c17142e994aa29345c442e788a611540d242e3944e06aa16ec3b303490b6e05e82a485af04fc0a081a885ab114422781a485a7110421e81a48593111422181a48437274c10d42c18812103c0d442bda03e40ba0fec1fd1cf90a8e0fe8e7a854307f473c429f83fa39da14ec1fd1ce904a60948d92853704a46c842998252363a148c1291b190a3e0948d8a838b07146c2427b838a360a13bc1c51b0109d60e28d7e84e707146be41d383a6359a138c1d31ac909be0e98d6284db074c6b0426983a6357a133c00b1aad09960f48d0084c707a467f426183d233f212cc1e919f5095e0ed8cde83c30784667425583c233320f1c1e3198107ae0f18cbe83af32c40f581d71945094e0f58c9e84732da44af423796d21da211acb6d0e6508ce5998765117508865b780c3043f144c098421d93d2086e53b8a3e8433112c0d2420996ee1844101c38f07f507fe09a8b6e83fb39c40008e7283cb082c5b941df96de04c4017813683bb2a7c55081a683b3335c66c80a98ece02a45bc41d39ab606cc6ae41c59af235ec0cdcb7303362dea0e1cd951b2e07060e78b728253361c0db8d88824f351c6a28bc31a35002e0058d411a61002e0fe812703d2340c0f38cf503ca33940f08cd50252070c0e281d303b20704005902d20563192005c00b18e507060e08c8083b3077464541d383b232620e2c1d31951070e0e18cb88253077c663412783d2079c0ed81e103c6345c68c8d051a0e34046788cf319ce33846678cc1024e075c0e28ca1194632746488129191d049e6588cab024e2dba0fec1e903ce076c6958d2d1a3607b46898d0119e6337c66b8bab19b107b668d8d051776341a0f5c1eb191a06b464741eb838a32420f4ccf7036a33e20f3c1db03ca338a0edc1e703d2076c0eb81c5196632d46568ca1194632746488125191d07a60f18cc283cf078466841e583ca078c0ef8cc483cb078466941e39976000c65e41e1999206bc66541df8386076c65b41c383a6070c65341d383b2074c64b41d983ba076464441dd83ba077c815902918c5077e0058c7083bb070463f41db8386075c65241c383a6070c64a41d383b2074c64341d983b2076c814902718c1076e0058c6e83b3070463e41d78386071464941c383a6070c64241d383a6075c813902518bd075e0058c6c83a7070463d41c58386320c0e281d32046408462d41d3801631a20e2c1c118ed070e0e181c5204a408c62e41c5801631aa0e1cc7903832dac63a400b96ce319a004c0091836002a0dfc0091832002a0dec009182e002a0ddc009182a002a0dcc009181a002a003c00917da002a002c0051732001a0dbc005172e001a0dac005172a001a001c0051726001a000c0011722000a0d9c001171e000a0d7c001171a000a0d6c0011716000a0d5cb6d16d22e120d4cb6b16ce2e0a0d3cb6916da2e020d2cb6716d62dfa0d1cb5d001506865ad800a833f2d64005419d95fa002a0cbcaf90015062e549800a830b2a3c005418192e2001a0bfc96f000d05ee4b6800682f325040014175927e000a0b9c939001505be424800682db2094001416b9046000a0b4c785000d059e3a9800282cb1d4400141638e8e001a0b0c745000d055e3a1800682ab1d04003412f8e7e001a096c73b000d04ae384800282531c0c00141258e02000a091c0070dfe0012090c0070dfa001208ec0070df20012089c0070dee0012088c0070dea0012087c0030de60002086c0030de20002076c0030dde0002070c0030dda000206fc0030dd2000206ec6e10011036e36b800881b31b4c00440d78da2002206ac6a90011034e317800881a3148c00440cf874a0012066c3a10009032e1cc800481930e5c00240c7872a0012059c361000102be1af8000815b0d6c00040ab86aa0022048c3510011023e0d78004811b06b4002408b83560012044c1a90009021e0d38004810b069400240838346001203fc1a1000901f60cf800480f70674002407982de000203bc16b000101d60b4800080e7059c000407182ca0002037c163000101b6070800480d7037c002405781ba0012028c0db0009013e06c8004809b035c002404b81aa0012024c0d30009011e06880048087033c00240418106000201fc07f000900f603e8004807701ec002403780f2001201ac077000900ce0398004806301c4002402f80de0012016c06d000900ae01a8000805300c4000402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2df2312c65316f9188e32e8b7c8b37166c5bd461991a62dd230ac8cf16e9182e4688b748c1323345ba460790f22dc222fc45f16f118060008944837b06f45a745ff935a2dda2fdc1bf0db117de5088b7886c700041b145f5836605c222ec45d16f111862308b7888c7118c5bc446788ce2de2232c46516f117ce0d78092807306b401c421184222dca1d3c005074d16762ce8b7a8b4b16945bd45a38b462dea2d0c5a116f506c60db81b0841b08345b94081800602022f8c1b310510aa61548b74854f0a9c5ba42ad855a2dd21fec3fd16ed17ae4378b708bd321dc5b845e390e22dc22efc1bf16ad10162028b7687f70fec5bb45dd963a2df2004c00916bd176e58b8b7c8bb32c7c5be45d796362df22e9cb1916f904ce0998b6e826304c45b745b78caa2df22d9c1af0ea909be00486e484c316cc2db8b8683c709bc1308d4f024e35445b78d311a6a347c0f18d05020a341a130c2611a61174652b87a11481173e1de83c30349172e5bd869f16f606640ed45c5820203f40d245c396e607240c981e48b832dbc1a48061026114d629a81a48b7f002436186e4826f04dc5b745bd807a06a22b1c563195d09861308d38874b0e947f945bb874a3fc20ecc1d919b5153e2a78cea8b3f2dd4061834905490a361448bcd0519104677084111dc5166670d88df1c3916567988a291e65163e70d88e51c39163652d8a408b17077c0d44589877e29022c3c0050351161672b82631ca9160e7148e2b1c3638747078beb1c0d01c677089bd1dc501be038806f03c915d61ba8b788ae72dd415682a50b46012426e406980d22dba2b8cad7158115be5bc831f0adb2de421984e308cd147e179851f0355084e1098b728ad72cb45938b888ad32df41cc8b89164e2c6a2b3c3750cfa15e22b2ca2514422e22275c3710b5a15f2200cb7501860fa634f82a4868f1c5c4be426790ae21740d34263868e2dba12dc25d04b6069212bc3e916f907b62008b7683d3217c43081a683cf167c5bd41db8c3a13aa059c1ad0e1501e603c80b30349074e4ef89db034d04ee5b781ff176204ea0e2c49d09322e1a094cee108423b8a08fca43189e28fa005c5650ace04a40e281e11aee074c13182570016076c0f381e91aae35640f6811f1a0e351c3db8cd8823f337c67982671a0a3514673811f16dd099e6808cef19fe34546938d311a79095e12b8d0f04ce049c691426384ce049c1318d271a7e002c6ac4567838636822b2cdb31b4509c60e18d9e83c309c42b282611a7e07841318d288acb35541308d391a6109860f08d251a4607b40f1c1d71a1507860eb82571a21075e13085650ace07840f1856303ad159e0ec8cdc8acb153c676456396de32ac0348cac800f398c0038e648ac33a740028e9e8abf2dbc7b385191ec9156e7e18adf1f890e961d28fef0cda3fb21d2c3a516f9156680781bf2021099680b80092031098e12b8d1504ca153c0f38cf084af098c2ac81d904ad15662a78cee8aaf3a445bd83911d1d0a961528b748aab0d7c51f45538a4e0d0a2a8cb7d006a0d7c58b454f99ce0314674454d9a8a351c40b88150355152e04f80928a93296c38a897c841f2df458e8b1f13e200d2105cb73041601f410745478e3e296c4be452f835606d40d4452594b61c7c4be452396fa2cc44488b1c8a430e241de83628a3f254c4c2451d94ca29845c4451580020ec41b583628a1f27943ae87548a1710b421381a88a032dd415580bb035113fe5be8b1718a22c7210cc44704310abe1578b7489fb010c024828689f319645be40c98916032424844eb871e166a274ca971532069a272c87316e108f611e823f0349138611f809280d301a45b944df8a5615ec26ec5ad0b5e06a2266c0ef01e60692264c9c713a206aa263ca0b16f112fe15a82ac85570a94155807f09770adc0d444b9945a28c40d544b796f614bc55f44b5850e2e9c14544b396f60e1c2d684af8b4a2f442cf43d5886e0f52254ca7114fa2e22253c81910362e22241c75d0fa511fe4438883171111e6442888b17110fbe5b98b7707de185c1e583fb0416031c03e81a886bf27cc1af447793e22902237c1751481116e3cd89f314810e967f68fef074a2cd45bc44318c2210c222bca9f158111564a784538cfa117a1ffc3ff16ed11166e88de68887386c15d8e1c88630e3c203442f9296284209cc13916dd10ae5098b7887d714a41f5417582ea25f21cccb3f07310fc652d83f088532dcc10a8bd1063110965b7833f027506ee7eb81bb1fb1107e79884a11e6510765b783490275106e09d8b6e883310dc32b413596de2ebc09a40c5818a2dba209cf051e31100e7b881b91ee50fb67fc83ec87ef2dbc19f813487eb14ec32943f391aa2dd21f8c7a114850fbe5bb861707fd0e8e1d1900287db0e8c80043cd879a2de21f5c6690cb90fa632e8be50ca50f9e1848be306090f6e5b8891107b50f764cb897e87b7216c0b7cb7110e605bc43843d58cd2195a1e7c66f0cb10f362318bf308c90f2e5b9861706310f267d485b11f550e967f6867f1fdd0e8e7fe81bd1ffd00960128b6e87432dcc10a831917a22dea1cfcadd10b62b0a1cec8ad1156069a1cdc9b915c225fa1cccb43171100d645388a5034d009e3cd87d2804b00d4013802516e60cfc5b98319042a2f445bd4215842a2dca1cbc57d17e615fa1cac9ad16ed) (ReplayFast.packedGroup 6 0x1d3654f874c8ea7386c4768e1c89733cc425c8f328ea32b74560474f871a166a3a6c94b0c011d2e30f8b728e930f041dd81a48e8f093c12881a48e8b090c12281a48e8702dc0714741905e069a39fc05904191cf673f83771d011c9673f895d1d0116ae2d587248e7720ac2f8473391ae1cca39bc73716f51ce60d5851f12a630844c14737871a12ba39acb6f067e04c2399c8dd17111cc67948f3e812b02542f9472f839a0c12097c5e3025e17a2396cad115b62e22395c26715811c9e7e6861f1f9d1c962d48b868e43236c0d5416182c22dea38cc341170d1c466fc8e0e8e1f1c74384470b95ba25fa384cadd0e0f25fc623898082c316a430685a282ab1c6c4bf815502c230943ec47058eb616ca0b1c71d12fe058c27247038e3e2b9c4be470194ce1c7c3b2891b0fa5167e5ba869f0332167a0aac16102aa1f5237fc90d0dfb1bbc48246fb95d62b34564419d8d221a842ed400995da00220cbc197033a2b0a37ccaeb159e2b2237bcb7906e6126c23346f58e2a02ca22ac45516f11bce28480eb09b51bc619c83108ddf216442a81a68ddb1c5c05946eb8a5a14ac0d2454595462df42a28b7a89c32a5412b869116f503c622580f109c119fe486885b120908a633f86690bad088e1118229063d1ba659885d2855f2dd41568bb5055d1b9e42d8ad7159514d6299853486d30da41b146e5871a0d8a1f5c3eb16f9150e1b683628327064c2fa45418a8615040d246e3814e117a370c1030a12136a36fc85b15ba2b02257c4af16f51386060809b09c11b7642d85708db72df45978a950ba51b661e283c703491b5e0538b788dab2a6c54e81a68da72a6c368c96b0c011b3e79f8f41083e3c947838f108cc32de452984c6862f2dec2d586870b4906fe52c81bf123a0c5a14fcf811eba0a7a32ecf371e91196e7868f268cb33c3479046579dce3bf232acebb1da1158675d8ed6853b0a742b046539c4238d22c2ce211c75156e1398e0a8ab337d470545579bea3842134c2691bcd14be6d48dc284eb36a46de4255800e19847744007800e161476940078a5e095413a80071d0d14be2ab8ebc84ab14bc12a865d1c9914be216865b1c6d10b614786591c450a3e13986571c1909ce13986551bed09ce13486531bd109a60e1828f1ba5070e0e182731b7d070e13481c31b5503be28c8a8a812706bc077809d04a2024a213c42d137e2704213852e8a372bdc39b43a596a6207a1bdcb5112c10a6e28d837a83af075c14d41eb83ae34d40f5855b1a9909a60eb82690ab234da0ddc1bb074919c60dd86708cc7198c33846c19f4a3ed235ecfa71f651ace7d28fb28d633e1c7cb46af9f0e3e52356cf5505451aae7968f448d533cbc7a146a79e5a3d0a351cf051e351a6e76e8ef28d2b3b7c779468d9dbe3bd2345c2991d8d07f672081fc8d13390c0fe46859c3238b2341ce171c5919ee70c8e2e8ceb37bc700400b8016377a14dcd3504d1075e14d81d71a190a6e6848d2084cb401c132427ba00a0992138d0072015094e802900a83c307846e3400b83c2002c6e441e384a636b20f0c67504e20a6c13d81e303c235d233ac2531b6119ce1298dae84cb402413243a39ff60e8a1d2cfeb074919c67f483a48b773f9c2dd466d9fca16ea0ddcfc10375198e7df81ba8ac73ef42b1455f9f76158a2a7cfb90a9d0a8e7b182a285433d8415044039ebe100c2af8f6a8807100c7bb46619d9e16162ab8eb885333a3414c42919d160a4213bce8904ed158674282748aaf001c2c285611d06155c74945618ac23a822c2ceab1d5907f672981fc84db394413642599c9e096214ece4b04a9001e32e829d000e39242c28e58800f001c733465d9c66196e70f86599c12195e6f986559bca194e6e7828f9b7609ce0e18da684d3352c0f541c38ab6070c14782731ada352413441c3838636622adcd330ab3342468e41d9993a076215ecc9b03b1099615e82650ab24052132c26520390af615e855b0ab2404a2adc265203506ee0dd8fd50ab63f2a0ddc1bb1fbd158e2b18fd30ab63f222b1c1bb1fb9153e2a78fd10ab63f1a2a7c1bb1fb50a8e151855f1edd0a8e2018f7a85430a842af8f6c8543100c7bc429f853e157c7b4429f88063dd214cc299053e155c74d429f8ac23aa214cceab1d690a4614882990aae3a6214cc5611d4d0a467558eb284ef09dc14885571d2d0a462b08ea484ef3aac758427584ea09dc2ab8e9484ef158475142759d563aba0fec1fd04ea16147304275800e39ba136c2a304da161472f426d800e39b212cc2a104b2161472e4259800e39aa12ac29f04aa161472d4255800e39a2129c2530532078c6b8827684a7070c6ce41eb83d60a4413a826d1add07ae0e18d9a83b309642a781d904aa07ac12985628a3314645b742ab85562dd20b8c1b30392064c0b84651835e1d643aa464d835e026c049464395ba2b0a2bacb31166e2ccc2ba85808a430004290463f835e039405e80928a1f06bc28743d596fa10dc33483d517d21972270c1af09c112fe5ba818d097d18f60d981c7032a05c2241c79909050e060d78380864b0c6c192463796fa2cc454d8b188c6712445fc84928a9703ec0d780bf087209142a54631892a2ec4247462f8faa309c3ed462d860e2f64185462b96fa196c60586568c532df432e8be90cad04d609a813881c706d407146278cb6))) (q (ReplayFast.packedGroup 6 0x10c024828890833cec201c8411e9a100a2c4ca530b1123966e584791b9908c66e582311b99236e5b7806707ed1f66028806d05111e8e0268057051113f63eb8c1d0fb10a2e6a38d45029a2dba143cc0b050e23745208a5711b50a1e31c864709fa302c46e82870c72191c27e8c0b11ba015c027828505be0b64472428785160a1c02687a305b2239609b85191181238e76689a71d95238627489510c01237e0388b768cbb3b846008ee2853f197414f48dd93c210dc5bc48db886e2de2313cb7d0b6e3024313488396e6073444148d794ae292a46ac829020a1ec2469cb6f067604da468c79b0eb6223c2d9415f886e2de44f085d082b716ac0ad815f09b9033606681a8919f2dd470285991c1e3892402cb710e3e2012466c4a91485232e035863290c31e8c43048c3843a30cc1b048c1949230cc51f474385ae1d0a25dc2b5097522fe337865e8197166c06585a2917b03dc405462b96fa1a4c120862a9173279c4f581a68b6727ac3bc85b2916f386c70e858f11de2e22130c67d06e6154a0a1c143028a098416b45839c56160c7028e0e916b2ddc0f68bf507fd22ce07f80388ff327743fc48b18e2602ca457c7830ea606aa456ca5b0e3e1f52455c9dd1153295c52048a581f6228605f85f2913f039407381a4913b20fc7c848838c2e079236bca530dae220a44dcbef08c522665bd86130b3522565bd86130b45224e3da87b3034d221e5bc837310f5198605380a90cc122160988bb70265220e52e8a5308c521f65a28b2090f72de42338ba908c121e61b981a890ef2974520487596ee2dcc02e861707fe00fc1e5413580b604d2439c90f0eca1f4a001c003095606a2438c1950b3510be5bc8a53085d21be0be828490db144c1fe42a996ea0ab45d782a890d7019c5b7486996e608445d0821290c71e84430ca5b1481217e56e8aca90ab2b744be485394ba294c22f4851869207921c9c71f0725213e0ff8047026121365bb80711dd5212e5b7813f017204da424ca5b1485021e14280870511211e0a18145170d211621a838d06d1033e06781a89027015c02682828e7b2de439e845c8fd32de405388130cfa1cf6601845e8e4f2de421b866f08bd12f652e8519097a2922356c1b7035519ce1bb86008a9f1fa4356429f8e7a1fa414f42bd857a153a201c7e9080510b63938672853b1c9414e42778e4a09da0ecc72703b210b471d42918e4a0a42345c7250d15078e39381e283c31c9c0f040078e4e1c940ec80068ab71c9c0ec855a851f1c9c0ec828e84ab0764393872504aa3bf2421c1d90e4e10b471a42698e4e076413441c38e4e07640e141278e4e076409342738e4e07641398e108ceb002c33a4663857a198a0ddc2bd037519c615e86708ac70af42b1455f857a157a358c73d0d611abe39e86ae85431fa415042a38fd23d5c15148418e7a3e0a41fc73d1f091e663cc879d034d20e653585de86ef25741bb8b78906f1e643ce81dc90670cec1924831834a0864416c38d091520ae0d484dd06e615ea414c1c703960692413cb7906ea138c219845e904b06a426e83710af5208e1868bc1061d131e5bc81a7103e252c2634821888638a21c8c39116f5207e4f189e5034d206e309819503c920665bc8433063e0f32213cee1084e3b8a256ce1b05a23872252c4a5095a2e1a1d8c3b1076e0692409cb79014e19f422e481196fa228c5a285da901f067434f880d91462dd2405c31b0c5920265bc84e7079907ae5bc8f09083e07aa153cb750d3e06641534807839a0ce418648059236178a401c33b01d20c2a400c1d90e4e36e413447ff94ae1e7c52047fd881610345c347fb94ee292a3fcca5314811fde5b983390332084a3fac339061d1fce2088ed51d6e3afa3f8cdcb110a2dc23f3c3a30cda0fb43f347ef95ba1caa3f6c6cb09fd1fae07b831b0d9618b23f2cad51591002e3938da30fca002a39ecf7d0a8a3dfa393cd69030e35aa15ecb7b0e4e2dca0ecc1d90e460af2392c7250e7a2de23f4cf5b14da3d623f3d00d04c91f960f181e083031c5c1a3818112fd1f8e5bd838f0fc318442cd41db83b62dea3efcb7d0d220faa30fc61f0c262b0a02fc22f00be10a23edc4f109ee2e1a3e7c1cd039e2b023e6c77b0dee06a23e5c61f0c262b223e4c387093618c23e3cd47028e35123e2c06116dd1f0e27384da8f7f03e407b8a40825f2dc40d38267105e04ba3decb7d168a175a3ddcb450d42125202ac02500aa00e23dcc6130bc9036e2bd857901b616aa3dbc1cd0f630cfc1f347af95be2dc41338ac28f5b2dc438f8add04ce05ba3d5c36d0f2d1ea64bf818112f91e9e38f8b708f4b2dcc0328b730c3a06640e581e48f2f0e2c1b1479589ba0d9204ac0b501291e4e34383588f230cfc5b7478f8b36168c1c3808d03511ce617987388f1b0bcc0d5895513091e2e20b81a88e5f0ce4397446b88da11ac25747899f3a3eb23c3cdcb045e37323c2cb7b031e16bc1b247839c3623a470e47818bfa19dc2fd41eb9e22075e7928f3a824f075c09381ea8eff3afc76a477d9b9622046e64233923608ca3bdcb790146127c1e647779e6212c4799477596f6079c5fb85a28ee72dbc06181308ee323b40d5437996f225745b383788edf2b745b8476981360a323b3c6a10d22175a3accdf11bf11d5e335865e8e1f26ec3874755867e0c2239dc2670e75) (q (ReplayFast.packedGroup 6 0xb9c2db40079042257c08280070cae160c12a47e785a219c43f34a4788863812519ce271be215624bdca3312f500b60168406948b22ac5bc4a3995ae216c5604a33965e029c5bc49718d3e25c23a5c74b0c262afa517c0e916dd16162c28258945b2df4598891c945701a40f24a2982fa260a513cad5152a2b02247c38d091d00be017803b08511446035803d019909be288826e94472df44ee892a901b1a4434f880d16f9160e765865d1d990b465bd8ff50d423fda116ce150b05088e111822d03890b3616882cd0351287e12386268e831c4c3a048219bc209246f1458196ea381c70988208afb16045e6857c903b054c40e4a1d89760a3250dc03b0351283634b8a0c943322747d046538ca60a7250bc375142d024e06084390125285e3348580942b1e7c52d8a429427196414f4a0789ea281a4bcc6cd12f128465bb851300ce2ddc30b83ad07f505c60be817094132824082cd051a0e04145b749779bf6383c4bb4a0f85423b62506c5310d8e11243ab4a0b8a62189a163c2c1058e1ff2504c1271a6110ae5bc8a530855281e5bc83750fd113ae1b884eb179a1602356c4ab145a1ab2500c69f0ece00d45ba4381818a030c1c08b7493fb06a41b9834293eb1e7c37a487990f20c7c4fa81a893ef127c05c863293eb13741d349eb818627324f3c86102062dba4efc2591c4a38e2285cee10a163b8a4ecc4350349274604581a8939f10dc4b049cd8916300c24649cb80ae06a24e2c9c50bb5100e0f5840292c30c7c3e48491017206a2028c45f00a2119a12cc96104b10a764b0829c84db2584136468992c21a220fec96103f9001e4b0800684ab258412a49c996de142421980c30c66077c18f49c78cd214a42c049c5987e1762356c6ad03510e5e37584dd072d0dfe1bf836293870ce41824101820227060308038937f296c22d89691481234e5b780c311a510ee21d89e116f126ee0cc85a69133066c44c8b7293731254025848a93671a4435085dc89b7138c21984da9363299c38f87d2935f10cc21d8a40865f2df44ee832e935b2dbc03387348c9b093422880bf0c99268e0c185af0afd26862ca8f1c8eb338a42c185990eb1266e54c86dc931f2dbc033813a931b0bcc28f871d0e0d262633586910892091c32f49838cfa0a124bdc68116620a124bcc80717721cba444cdcb111237324bbc4431c49181e5298a4882533b8477181290f1517a63038c210bd124264848913171125d600281aa8fc32dec3f08611010616924b9c0890b011f863f08b7a92e32dec0cc8898883702dc20d42a996ea0ad40c882a892df3b842648ee292db2ddc30e806707f525a63cf81dc92cf2df449e85da92cb2dcc19c81cd0679258e5be8a951271258672388751c8907860f08db91b81257e77c8ef7087627845bc495d8e962dea4acc79d0de905b60ab81aa82cf059c0b681a692af26f420b8b768c6b1a0431a85dc92ab260460f898490ef139c43b494f96f61a4c19a494996ee019c28683fa928f2b2461d8abe928b1b340e6831091532dbc28481de8beb2dec0ed861d071e303c2ce453784b614dc2fa41d383a622a24a1c43711ba22a45bc46019296074c30046f184761bc24a0cf3b1e7a165478e8658927f24f428c8c07118124f621d89dd16f123b60b488ec927714f429f810692732774395493782061eda116c225045a0c7a232ce1b059a3872186cb7908ca2eb42334307860e2ef4186472b965e1ac2313cb7d0cd6189a342cad70e5519ee342867b1c3638747098e0717d6381241fc86106091fd621d8433147d1f5652989dd149505a63ea81690fa51c9618d824706211ac65be85d318861762357c1cd0fe918f60be863c8b172dbc10c85090192162a2b9c57316f50a8e15186b084ef0a8c357425984b209da0f0c1e11bb51ac641f86b0853320fc7c9429185221c9414c8ec8926b0a4476242a185223b0a084cf530541041e0838108924b04145b748e1820a2dba43ac92516e10c260828b6e81f3224c07c8309067e2dba3c7c78f16f50fbe43a83ee90370434470474380421d0a3d7c5ef0f5d1eae366831b01ee073437844e18a8a13823c0c51316dd0eee1dd843d0f55057e224815e8dc72de433e86e28da7072440d4455929611522a1c9ed0da514ce295838d0a850ece1d9853d1089142e4df850b13821ab2290c533086a0db429044f389e61e0228ac52b088e0e3428a4237815208da11cc37704711fc63f88dcc8a5f10b429747798eba1de41c0488f96de02dc09b45b3911e16ca499cb6f02722ef4099493195ba1ea2496c5fd0bf22e1a495cb330bad24a65a285d6924314f429f81a4923b225c2e9491980ca0fea48bcb2f16f9242e7a882a086672df455083329207072c47fc065007123ee18e8313170d23de0ee85da91e323c45be48f595ba1c7c4be48f3952a2cbc2ec48f193ae2ccc44887bc8f47275c3d1410982120692476c7a90355239e59c85de8f4707743d1487d8af616040c38adf0bc51e8e599889110f914e636588c08a6f14dc29c81a48c8f191c5b7475f8e1a02ca2d9c75f0b65191e03084248c73041c2f942d981f603fc0d24287850e18e4323851916de2dcc16c806102fa0b522a7c95b0e050bb65b78137174204e216fc54f0d5d0b6617682df05b2213a176c7a311ce04cc176813891d7295c522441b96de04dc5d1841a91cf) (ReplayFast.packedGroup 6 0x1c7c4be492b832a0862494c34916e922565be88a312511c765bd8199112914de0e686cd0bc9089e11381a885b70d2416d447f94ca14da171ca2105c61c7423f48f396fa225c49545379656177a0c4c8f316f90226044828282ef05dc0c48536966f06a4160805d080d0cf61a4833c8b671ecc2d9478996f63e6c1e48788837b06f45c44b358eca0e4a0e4c1d10391020e041808d10d121fe0cd81e485970b3c16581a88acb21fc2b2418d831a0ac2590c18f112911fe23f84e48c13182430a8c4116e91a3e1fd8407137a2612137c68f04dd2c6636480e91631106e5b7813f08351dd65bd818f0b5e1dd225ac2b509692c7e02e840f116907260e481a4963b1c7c56e897c896b060c25a4b1b871e2526033850d129226f42034b19839a0cfc392488f96de04fc4474b179c4a09b255bcab703492b162a28abe858b0a8456241b1858a06c2580cf251d822c0258aceef01692c46329859908550d4e5be85290d220d4a2adc42b0ab616643294b0f8d9227745be4b0796ee3b2c038865688232ddc766841115992c163cf86d4960703a45b74b019daa2a8a33cc1b705e513b605f863284e319e4276426584e2099257fc90f05cd04e605c813895fb3cec0844aa5954a04220b3c16702112bee3c1854c95f324d476c4af79e7a0422570cae112dd0fce61783f2879f351c2538d4484f7091c1e7425384a609ea1e7c437079d233e4678a988da32a5c3684af5824e09d2562ced914e73bbc4b84a6f889229ba144c66f014e0a22426cf3b109a3eba537c6910c4929ae75b862a946710dc0e28490941b29dc30349d59be237e42ab8ac492d725ac29949899e563cfa3fec05909b91a8e284868981860bb22e0c5c50b8118ae2b08ab5123e01c4766865483773eb40dd45f78a5219ac315442b9be20a3c3298a47053900265a48008858f294c2158c290bed0aae16382c50ff902de01080b7055514de00b80130a6d1806087860083a7037c0e9463d8a5a090c31e42918d120a420fec1fd05211a2e344868a85a307f4345427185a209c2129c2d104a502d605a86a292ef02d478b4971816a3c520f0c1e114dd09b671f826c9273375c535486b8d422dea410ca7316f903f607e8b6e883310645be46d193aa1b4240dc97116f51eae1208a0c8ebf14a44c4474d94ee2ddc28c886b07fd1d0e070881a8da724e45be4675803e1d0a130c021003a0982326c23b0f550396072864c877714ac1dd436586ca2dea31fc6d316e514ce4f1874c84b310d4299423580d208d20f5c2591465059e41081ea825704ac0b345b794a61fea09acb6f028204d21bec09b0c7d0d8e33585b6855b0df41b1412d8f3204b43af429d8cea0a72152c2a500920ab224ace250b09096624a897683b3076412c4aef8f362b963cf81a695c729dc4604ad9888a155a544ca53149129ce59585d883af075c084491f9dda29ca48ec2d705d920e62a2852912391f9628c811e892b2a24712403f807e12522ddcad9123e20e21f6c06d0919054e6a381531a890af654a87e4837706ec15e82d10b7609c41f6826483a703b40e94a4d949a29c45244ae1836e04a2110c22116dd2a262cc8e068317062c5b7488595122dba0d1c3490261062e0618349110903be0c581a301dd2b3e14c8fa0909b3e84084889c8cbb29cc32e884c93131b2c4c44acd9daa2ad2563c06104312b1651984431c4925464a88b6e957b2df42948a1f943e2df20aec15d02b51ab671e826c896312c4356482d8d22069416a882c807f26e401f80cc957737545354ab99586315c55f4ab787621b92395cb7d152a1caa20cc66f083102ee05d82b0956b3bac5394ab381420a0a110c34904411db647087f88ca31db4328424d94a6224c520424b849609340d241d38f36074a558cf111e4920ce0748832955f10241d3451f94ce147a450c5c511412ab62228dfa955311142ac4aa79e623ccc3bb86ac94630f8c75b46ad94621ab2552cf3b1daa3c94551ceeb14e63c42249c06b09252a761668005115d28ce6fd8a32953700142a64a339c0a233c7078a32953338e412c40cf892a26e40674a9381861702548c38906c503f607e80bf02611ec608187b08a3f0bcc28f471b8e3625fa410cf131e4a25044108f3a951f02e41764a8b90b6217a544c0c311092a1e4498a40950b29dc5244a8394a6292a540c4111d6d13b627685fa8caf195432b4a7f81d22dba53dc88516dd24765be8b33123929e659285d694eb2dc438f8add02dd250e224894292a3211c09d46d192a21b423f3c5630fcd201e11d880694b31ddc0d484ab9e6212ac799495f93a62962421c4a91495000e7988f330eee000c25c46a58d4a1a4c2ec42cd9c360b3470e475f83d21d7c0d3451f8e0e1c6c28f47d3836a06aa263ca67098d014e01280528e2b1e7c38a87d29043107c783466d8cda0fb2400c681165e15e2082c821020a200232bc95f0cad0766082882103b11a8e4af86a28827257c209455b820a20842ad428f820a20841474675820a20844214269820a208413441c3820a070a093c105024d1116410844484e7208408282728747208433a400b9042002c6f78e0285a30b441d143ed85a20fb2539c95f1e0129be4108dec94d720846f540b592be3c0a04bc0b5012e18e2029c05300711c8646c872094d3295c530c7a11481296652b87a10ff50b9e3d0890484ab)))) (q (q (ReplayFast.packedGroup 6 0x28ae3898a2b0165193e124864e972f0c6c3a2830e8f8710cc3e1464f8c9e176a5cac8590dd924064708901061d11162228bdd1065287e5be85310d92287a5c9c69116f5261e4a9898697232dc437785e2971f07743a84b6d96da26125bfc35f16f92d9634086690f0d2d4e02a81a482bb05745b24b4993462fc436a4b4792ba18444a34a6188861d4c5ba446788ce29742718a60965b07840f18da28c072b7c30142e385c62dc255bc219156d1cee076873a8eb300443ac4a8b83922d22134c9dd1515076613481d882c7058c5b84b1f821e2dfa4acc0df12b10cf619e8b728b6f274c2db4177801e05da578cb1f16ed09ee13d8b7c94df29bc5be4ae992ba2bc230cc0a316a50fce5ba83f30c3111fe1318b4686fb2ba423f423f847e0df22ddcb2d0b7517de2fb8b7c8c0303843004b8d814a16025c5c01d0032089a4e5c023003e089a4e1cb7906de126c186440593e61c120b8cb7302e208ec5b784d91396132c3448349018604c426b89c316de272c3448b710186216c3a8864316f615144ae869f0809270e06189c3039e08141008b7115ba2dec560869f16aa151402b879495272a4c5b7433592ba2dec34f83348d131a245b7417196e6135c26c83c5078e2e2c1e383c5047a05c25c5c7470e5d272e5b78349168113465bd869f096505c61e383c516e61344009817089a3134426c86d901e203042f980a907262dc234bc86b0d2e288a163c2c716f110162598b550f0a272a019c40500660fea5a0cb6f018622a2516ca95145925065a08b7c821325040844b8985820d724e8c21316d227421aecb7706ba2e9420249239246177a5c2cb7906ea114a5c1c87512220c2a3f3cfad1fc21f9a5c0cb7b0b4a2f4c2d043db96e22b7438f83da96ff2dc41338add16fd05fe5bc83750dc505761df8b7682b7017418c415982b605740ac84dc82f705ec0bf898096ff20bc402483d96de1434033884e8deb06cc31f81a70f3201a437a445f96f2139c04e845e8e7720f439d4b6d983e26024acc1e912b1148e2ee85230d0227f25b5c36d0af52da6109803103c928e62948b7a92672ddc30e8067126625b244aca95147120465be89e9112a316440849c1834a0b644e04b67927a27741864b6596ee1414104475190b61d425b1c6810cde17720c9c23b038e05f40c94b618a3214245214b5f9316261a57dc2470cde021a2adc55b15f6194a0a2cb6f028a140c09b46a196f61a840d447e196f60e3c3f0434383520dc41a141d983b22a62248c51914ee12425aec4ad044d2d6e05480a707252c865bd81a909ba2c825acc4f1170d0ad62d884ae831b0ad40c64b5793ba2de41b98a8a913f2dbc44f81a500c204ea5aac19906920ac233ac0690bfd17464ee85d082732dbc09f8138858702fc2f942bf8cea0afc1618b868b872dcc30b80670b8524ce5fd83fc91ff256c56a897c80d701ac0238490913706941a58759905223fa2c0cb7911361182249cdf90b0238543ac404b96de02e424989328087010c499806b009a1182021c043009611823ebc76514ae1f5a027c06d009e1182318c435071a18c25a9c49f017204fc0714b5195ba2dc2139cb77071e14144b680bf0e9107ae282838f137104ce5b780b90c6601ac09941d9941210b46e08abb1bf609cc0f581d88a7b2dec1c6853d10352d3e5be89dd0ba52d3656b8ac096972dbc286810313592a3e0788170853b2dbc09f8a8e8347381c14e40bd96de02f40d14b49834a1b64080448394ce120a0b8c53502e12c1e75b8b068f0f2df41af85d2844f372c6e68b730f0e089a5a3c0c502612d0645185da9677061c1aa4acb96de019c19f851303fd2a2e49e849b10f5291e18f887a944b099c5654a0d848a202a4eac249101526c611784e490070e0c5bb458996f61bac25745858d761b145c341bd8ad606f219bcb6f09ba16ac02c8337029e07fa222c31b0476200a0ecca09085a370455d8275088a27546f8828f03b2291c2c2424b8f12158a0b7c16f077e1e843fc8b7d0a6205bc1de83c3077e1e843fc8b7d0b1227842f0824a8ec702fc2e7475d8f160e141fe46a189ba0e142d2436394ce1c7c3e8416f86c62df4350816f0ff11b560c185af0af51ade5be8b2f0da91a865b7816f0f6a1ecc033836316fa27745bd85130412181c4d381dd151505be42d86a102de2dbc19f850d04e203ac42586b7131d05be59d891113621c7c53387630c5e05bc30b85368d6f0504033861716f6149c1c784dd0f0a0c5c2d2840705ae1a6420a884682df2b7c2f7816f09ca055c0d5895312f90fa65ba819907d10cb63ae89b084e317b435b832d04e11a8659d830916de019c11086a092271c7c27246a196f60d8c5be8b7511462dbc28680670612185c41b873511b613fc02386a10eea12cc1c781a9007a101a36ac6d50ba51e2e210878a86c7244c48887a1039a216c52b85310c2e1b242f28adf0bde0d8a4b9c9730af1244e58c8b6e87ff274c50640c787fe031c1fd487f89660b5a426c26310fd039e073803889fb3c94426855e881f104c35344098eba13f2155c409081e0aaa38cc3850812101a23fc91308fd0cc6198871885570b2c15545c38692170a1b1c9b10e3e22b43b1816f09ca05b63d4816c85c72894171424b84960d8a2a7ca670a9d2cf61c281a89677149c5bd4b3996fa225c1974171834a08f40b84a2194ce) (q (ReplayFast.packedGroup 6 0x4a1b7c38306dd248e56d8a5f1245193e2a2864e92b303844ac4b1f81da2c7a0bbc1c702ed2b4e33d8ad297eb1ab40fe4ad395a607f25f7cadd15812fb602281cb17d70edc0804be796f20b4c0bf46dd952a1b725f2c1990be92f8e5ba8e050b3224521b4c43506d10a3e5968df1001637f433d41a3851e068a588ca5b0f4210ea2f4c5e916e1068e58881a2817b2dbc03380bc97bf013417645878516054c2c3854c97b72de424d888690a726044bf837710a505c62738170883b016420e422196de019c1104bd796de03a409a4bd596e608bc5b983490e7d1396272818715be15e2523cb79086e291a5e9c44905e12f3e07487b6920f223448388048cbb1c7c0b444118822197455a4bcd849208ec3de8b749307029c4c148dd91ba2f2e49e8b7c979323843d08304923f2a7c560453b8d9214ec32f4655956a247c2c18654978f194c54ecb8b11122a720bfcb7909ea05fa450cb7300ce187442847298c3a080a229cb7d0cd60d4a04fcb79013e114a313c53b0d92189a009c015002622821e5c06707951c36386872890e71e844394bc5878a0962313c2470c4d2f0e5a280350bb5142e6a38d45051620542854a8795422a7c5434bbf96de142409b4bbd96de142407b829c91d323a415d8b74960b1e6c5824627886e189a441cb7300ce220a5c8cb7d13ae23ca5c6c0b9094a04f4246814b17131a1c5c34b3b94ce24c2578cecd16ee1a3434d8a8105412a961b881a894f33afc552420396ee1414101485582fe1fa41bb8854926f2cfc53c43fb8d9a24da1decb770a1a18921c4cb7707120ef41fd4ad389261ab2566cad5129a25f21fcc86b0c82176a1cac06907f20e52548cb6f152219d453d47fd96de16b42d782d70a1204ec42587fc957f1ccc4e880089577296c22d4aaf8a3229ea54dc31f171a06a20f4c1e9157d0eb61d68af0819f033c2d249cf90b62dc234acb7b070a16b45c0468d8d1a1a542c18ed88f071a444e74275941209d238dca5b0f061d4c38d4a9180ce143453d4a8d85ae050c1c384ae8f1b04fc05c813c8e370bcc38d878c87d710fc1f5485196e606644284a45804600745238b7891af274c46b49e79b822aea204ca570f36102225ac67d096905c60b886f293a324bc399478f96d21e3c10947b996ee008401187b886df008c00e836e92db0e1c5bd49318e3e24c21eacb7d0d2214a41ea459796e22b742cb49159c2638a2489c033019d23b65be8691086e18a2475cadd122522fe0a98a9c89d313a45a64881924a21846298848901b2ddc765807115991f7e5be84370fbd165e52d871f14ea058c47645938b26165c0f24805924e24123e9c8890fa51ee628283968e83295c3b287dc8deb2774475436f863e0dbc5574635901a26ca313c691117d0fd61fa8b7c86d30e241b4462596ee0e2c4b645eb922217aa2b2c56516e117ae42d82e680b7016c1fe45df96e6019c2e1cb73032a18740f245b596e21c7c2f545818b860b6228dc88116e11366569891514be2ca42ef44d580d225740f2443b9486314c52043d391722b8a1cbcb7707562e221a8c86b0c690abe4e882ae80572dbc07f802b01f61bac5bd430996f20c7c2c042ff94ce0d4217cc76103550bbe573883b10090b860b181aa81df0d7c431402b96de03bc26c8b7b06060be41848861087600ac17886910cd22914312402b85c203bc26c830916fa22ac5bc802b05f216d45ad8b70846b19a4178402b96f603bc26c80e910c20c2407d802b05fe0bbc11a818706a908d64248c53087614645b98b7d11562de44fb890f14b611dc22d81e911562de45b88355163e1d0456e883b06be02cc0b684e507a6017c1cb40ef89aa2de433e84d516f22dbc081862716fa2dc43dc80e912221bd45bb82f906120b844248a5b10c222b41c9847708b6314c49e80a9152216d416c88970cfe06cc077835f025a2a344ac851b04691ee6081837706ea0db416c8a5b10c22b740d9834706bd1d5e145877d1536089a37bc5ef0f711bd65b781030c4e2df426a8b7905de0c2442489e713e227cc0f48b7b04b20b640d9835f12b21bd44d2864316e1189e26a8b7906060be421b82f116f516d633e8b3b050911be5bc84330ded05b652d8b710e3e2434456839302d21d6c2378a5b16e21c7c4868b910dde20d40b684e48acb1c7c2f142ad86ce0ab226ac2f90b6a159418184d50eae1a445bd456586060be43b6862686570cac2b2437f86ce0dfa2dac5b516dd16e634087668b6b2df4081876c8287050c2da85b9108d2eee5bc86690f991d3e3a78b7a867b2de434083750e7907465b981d100c20cf25dcc0eb061228fa503ca0716f12ede25981a885e31a44178433596f62dcc1c6833487eb1a441fa410b81ee042c3804a1b832a0d92046c08d14351d6607980450eb12e965b98213174a08523e9c77d0fa6089a3f5c2470fd5096e12d865e976b27c44f98267158117ee0e0885b16e60ce41874323864617ea5d9c9d11763063c0d44baf96f2139c40c4885867622125d6ca771757274c5444ba9814e2bea454c691086e1f2235bc4370ba517ce5be89e30d6d02c65b780bf1151026604c80b10be52e9e5758aed0e652e8e0ee8b7c97432dec29386130f0a2dbc2598b2105ae2e7e02c813a8a6f0ed429b4b9d8a2e16fa5cdc4bb16a92e665bb8513071e25b23cacb7b0a4e1e52394c7290165) (ReplayFast.packedGroup 6 0x213c4c980bf09aa15142c9874b0416258226ac6f712e21ebc0ee84d5134a06b40ca8ab714851bde1318b7b005e13741ba857c88cf2d9c24f84dd08d50f5e5b78b7d0056216c3d0826304b61dcc4c98b75124e24bc17c8303149629c42b4856b12450c0e52f8a510ad10be65758ad11585097602681470e822de41318069005604ec2f7837516de2df43d081cd16f6149c50883b30c2618fc017820b0a6e0c7c461825d11ba2d9c5368b610262213c4b080bf09ba06a45fc8c1b034a0e9c1eb88b284bb2dec5b7825b145a213c4fe81a90d021d9c259425b8a321424460404d8e822dc4034814704b61b2418186bf0d6a0c04131813b16f62de41ba8669086e0f542148895044601342338b1312e1096e0a3874104c601a412d806904c61d045bc81cd086e19a45bd86f705e2097460d425b96e22de4015825b112a0f545bd425b82762dbc5b8885b04b501365bc83750cd210dc4e38429005e16b4026425b96f20dd43348437121e2dec348852907aa0bc454682f5085200bc02684af0e6e21f45f88a17071e096c391808512e22fac58988c1180e2dda026c5af011a0134184414796e2216c4878a5b07b61c7c56e8931028e058c17c42a7854e2dc21dac3b509c61b82236c46d08e604c23a0cb6f16e2098c034802b02761c7c3a042a790760a9a3a0ca570f42243c3a08872983718fc16e499396ee0e3c49947dd9326290a1a7cb77071e144c499414794b61e841318069069e1f745b7814701d204ea07ac0f500a92ff6062873497ef11fc0308b7283cf2dec2d7852903221a4c0f3450194ba139c52444bf90d612fc28040b796ea006405b46f58a32142437a441d803a006c5b782d701d610724e7c9e911f525c62f78adf139e2b02069c4dd01a51d060a387408fe729cc3f9897097c3110c4ef4a6b882229aa5cfc52716f516562ca8f1d1e492e364d189fc85b70b6c5ba4af396f6184c3ca4adb8bae21ac5d04a8d96f614a425944c394ba130c52049ff97c637c424949eb9d7e2fda4eccb6f067e263a4ddca8d16f51f463658c188ec320543b087d0923b2dbc284891c8dc71b8c5bc400784ea2aa43298ecb16ee195c285800691f7296c3fd45619d82158246fc09d0db10cc619883e6867b13d419e425b8cd2096a047c43913b102260478088909b1874608475581d21d52374c6e916f91a7634e8ada901f184c4dd47198c3a019c28687188a8725342a141298252237a3f6cb77077e2e623decb150c1602d22b3c38f0d3e144c4f5417d834a1bac0be85668f4f2bd4554479394e625c4305c5831da916060f68bfd07f904d65b7850d0269159678389ff1e11133e3ac81a488fb2dbc06181de85ff0bfc0d3403798022dc2016c0370059103628c85051491102e2c08220877b277446e83f480632dcc0e687f7006225921bdc37b15e50aae305884d0c110a9e5b88ae70ac9005e5bb8017002a1d241de421796f219f421a836d10f61b5418f413d96de05045cf40d38a4e15f2068c6b10ba609242cf40ab96ea030c2cf8be1054d00965bd844708960aac4148103067e0f9c05582ab0c3a0e3c22580670a26133c20385f5031e0092055c0ab088e112c155882902060cfc30e838f08662de4033851310d61a64343847b027a0f9c3f684cf0492101c1ab80d111f610343d340ab855618742a28785081617d403382ab067e144c081847b027a11f434c85450c3a111c2258829071e085c2d080d3015600ec26e8b8d0d760f9a205c61d071e112c0338513032a00943a4840685570aac224844d081615140ed847b1695102e5be880f0be90aae22581950e920e3c033861d0a26101c22381950b8a063c19f82ab0582213a155c38f08661e9a012c1950432111c2e287491206009419f81ad08922df4226819916ea18741c780670a261ef40ca821903960cfc22385c50866019c3a4838f0a261a043d886c50d761e9c160840d08160aac05c813d0a2205242c285ab0f251ef6358854503ba2a7c4538a010d421ef405c848d0a2204f23d3cb790c3a252453387a712fe2b745b8452f8a5e24e46dc82749833040c19f8304982f194c1138aa8982b2b644ef8a991827110c6014c1196e6019c19f820a8dc7139c3714c0d9b46049a605cb7908661f32604cb770b9e2e62508cb77071e2842441cb73067e220a20ccb7d0d22106216ac2d508a5301e28c8a770f05087e033821e8427084c5b94c058446084e1098319031e016418f4c039c0a2aa2600c71f14b625fa5ffc5190a1228fa5f8c57f17e215ea5f2cbe516f52b4e4ee8a88898f131c5bc4127824e24e46dc8af487470e8c5694bf58aae2f3433d8be317e9119e2338b7892e33bc44b849779de225da05acef1016924d677789768d1b24d43464bfb926a3b6a150c2a10d192fde1508eda84db389c1364a999c4e2a62596cb2d1bf9002e596800a83c307846fe4bcd83c237fa2abc1e10015041608285568ab304142ac4a09820a37ea297ca090a5d10b6504842c824f049c2974a2b8f3e28aa54dca9b16f12ece5d98b7297872f0c5be46f78a4e1bda5cec247179924de49b8b7c87970f2c5b94171886605c219ecb33067908d621b823495b70d145ce4a0b94162df22f9c10d0be522164428b6e920309244804759875e1d6239dc10f0e7528b65168b7c938b27145be43b981fe0ee40ea8052872b25741ca40138896))) (q (ReplayFast.packedGroup 6 0x2fcc1d3861507b20e6c399404d809a02640e6802b16de0cfc41885ef15be05b46008433125214243f689bd17f227dc43c404d8bca052c1ba83b314220144026825b098616fc0a486770ded052e5b8890d116101360a6889713e62dc44f886ff009a1bbc49e809916f62dbc4628b7906ea184c3c281cd00562dd419f8831063e2d9c52e8b6112c227dc43589b70a4505265b78b7b0c261e145bc86f7045221ac2598961164210e405c884f05da01840a581490b56069237bcb6f0dee154a2dfc6990b7d25de1bb857a91631e8442d85968def1bdc39e413796de096c09b485990b222c24bac90d112e296c37e8741009a2e523c6c51300ce1e3248ec0bf043d23160a68897118a2ce4511886b123a277452b8a86923b02645bd86130f0a12cc015897516de247419f80b9174125d659a8b708a6f17bc29b45ab8b560e02462c099029a1b243d088ab0cd6091c5e98b7a8d132b74462416d8bde2b7c0b6414d943e026209bcb6f0172053409b447596f22dbc0618ba1028a1a2424f80a308ea0f3427b82be926b2dbc1a487fc901f149c34f83870b5a203a494cb6f028e25d219ec33d0d610b1675b8b771d9601c416248f3814e2eba473c86b0d22288a464c31f0c61033e0d48387019d231e05f89cc918b294c4c6482d9d7e20323f9ca6511cd02ae49480aa828f2dbc02c814710611ee60d386ef11611ebe10f8b6e8d9f1df444487ae8c173c74367860b1e511d1e78e86ab0d4e3ca420f8f0708d5182e49a860b12ed1cfe6a388171a8917065b780c30a121702382cd471a8a054c40b8aa68d6f04f40d4467980b210a22aacecb16ee2be43f9409996f602645be85290d22057c3358628880b0e0c3dc44018ec219e2193cb6f01d62472181c6eb0e6d0b9e5bd81cb10520596375874e81330c0c0b28b7b0d3e06645b7834916e2216c04c84330a1227dc0818b4109ba2b7436f861f0a8a168a04ccb7110b60b9c56e86df123e2a8444986ed01dd015e5bd802b16de0d2441880c30d3e06644b881e500c2015c295852d0dd61d1c0478b5501322eca02bcb6f06922dec0cc81e500c2216c51588970bd61e84061869f0e9e1e3c3a3840116aa23144648057080a0bb435b8519064e155235bc85b106e26da263c7470b3d0c0e5bc8b3305ce225c18184c713262d3a0b2cb7102ca0b9c5b7851300ce225c3d0802b17fa10142c9c959171d15ae11183a087032dec2968a1a86071e845bc8a5713ba29020bbc8dd0d6d05965bb8b7505ce225c5bd890f16e2216c36e8b6f067e23cc2a288370cfe241c015892f136e231c3ad8b7905f205940d7802b16de225c58982f504b61c1441880c517ee1e0c0bb882c82cb0c0c284843313ee05945bd8b6f086614244fb81af0a2a0dd4414883109ba15f456f861f0f0a0c7c1c0863282cb1c7c2dd8add0b26187c39983990ad215ac3c288bb02ca19f40c386151056066c4d8873e91e71b7c5b8430388b627cc18148c790b620dc4db88970cfe17443af850f13ca231c47949b791620772028c02b16f20dd45b78b7b02be1a443348a8d0a5225cc3d082f51062301c0d4805114da15bc521483196de0c0602c802f02750bd618082f50469131e5b7883715422dec44b8b7916661d942e886f500562564263881f035e143c3b380c517fa018431e883093271d7c5bd444d8892113435844119d823b542084975886614244b0497196f60e1c2d6859c91f3013457f42e7912e2dc4486885b009a0b9a2dccb7906e61f242dc8a4490fb38744748e1a90e7008c010812882230444089896e82470484091896e9077006400d81288e472dec2948a8d0e451fce0388a728f5f25d411347a796f23c2420f8a128e472dbc3c282d70e451e4e2898b6e8ee7224c2db47298e522dda3abcb711b461df43d3474186be2902391cb6f067e00ac09d46fd94b62aec23b86fc8cab195478846f781722f7a285c50b1569188e47c804c8bbb0ddc1ba8b6c8b632ad44bb459394c626dc4bf44d58f42273a25bc85b15ba2b0a250c7750d4101461ba866900a111fe57c87f288db1df42a6446b9d7e06f2233caad0eae28221ebcaad15b10cde5bd869f17c905465b784dd02a20cda15acb7110760d52155c3bf0ea1097634885290c4506f65fd8792828f18fc5e285c48263066c30441259412281c68d404d96de2dc43d081470e822de412e83750056216c131806916f604940e581c708ce2dec5b78b71024a0bd42cf892f124e072c0268b7d00d2051c12e83d711ba1d045bc83750056216c1318a6d14be29440988a5114be29b4497892716f62dc40a3874116f201345be825d06ea216c2898b7705f215ac1cc89d105ee151418684a1055611aa098c131132602fc17c88290dd60e644e8838d061a128423682b50379119e5b08131132602fc3758ab71486269432142ab8b6206f2092c04d16fa01a45b887a1028e09745bd83d713d227c44f988dd112a00ac131813b16de1d045bc837510b600bc26a8069121e2dc40268b7d04ba2254015826302762dec214802f028e0f5c4f988dd16de1d045bc837510b629b452f8a51024a04ec5bd802f16de0dd43b9885112ba12dc233412596ea249c497812516f60dd45be851316ee0be41cc856b0bba1514233412588fe213c4c984dd05f20e642b589d10bba0aac2a281dd0c36049443e830d0cee088a26acb610262) (q (ReplayFast.packedGroup 6 0x150402b413580122dbc19f80e90651015e5bd8b6f067e03a4414838d0e6e015c10082050b3504be5b88b1f14b6234458e843b02f22b92046c2df0d2d00265b8812f011a05bc5bb804d001229dc4e9860680132dbc026812f011a05bc5bb89d310b624345bd861310720cfc0048b7507360664349894f0b6e0e4409a85330bed04d6449882f0bd22f541208572801304bc046816f16ee01342d985b70f6a1e8c026808d031a2b7442d890d025e05bc5bb8a7700120b8c47886c713a61a441f582c712961dcc417871f0bc500264978008825f04d45b7812f027e019c05c8424826b02345bb804d175a2ef4097c04d011a04bc4788b7503160bec09a851917ad062e046804d025e274c59c8b7d153e0ccc44985b716ed04be0978b7b0c3a2dbc0338668826b2eac5b780eb026904be5b7804d011a2ddc4e98a7717722dec41c818b16ee0234026812f13a62a1452a821b149a2dec41c8b6f14ee2ee45b8885b05f22dd44468abf11ce23f419f83f3027a066c26e8365095e25741c88487090217fc034873483172dbc1a484d1027a06a40f38785072212044ae8675031504be17a812e82d73c4427e412f83d22dbc026808d16ee2dd42d9888d056a274c5bd883914ee2ee45b8885b121a2b743a8818d1506190c3da8aed05c60b1c1bb895312961dcc097816b0e420fcc33586d504c6239c25986b683d302340268b7707fe2ddc0268a7716de07a412e42f596f61a4c0cc808d009a274c41c8b7110b62dbc56e861f0b461374061841c84bb013404689d317720cfc365872483d30bd45bd408d811a2dc20b1c1dd03d102365b7825d00560cfc3c68b6f067e00ac09e808d009a09745b78067067e2e7c37a816284bb097402684d516ed0cae2f78574843b1e1409e8c0a841b17b433d41a18f0a04f43e6408d96de216c56e802b16f62fbc30f8545067e06840cc821d00ce106c565851311421a5410680bd011908765bd81a110b62b7412e8bef1542115c449804d0a8a187c5bb869d04390236414808d07162e020d0c85b17de2dbc19f8545005601345ba81a116ee019c5658513028204fc53d848902c5068612e889710b62fbc5508add08ae224c483804d13d22de4561867f034221dc5bd861f037e0be410e87fb149e15a421f832a8deb2dbc289848914f516ae2d5826484bb0974588804c884b00ac21246f395be187a088cf2502222a8a35ec1271b4514465bd84dd07fa16840c781a90a22221a334cb7b0d221c8a195cb7b0a522dbc3c2869117760164391425d96fa1b2c5be8b7b16f210fc334825c85c72dc41718835065617a234bc7310d2d1aae7658b7700e21a6a34ec78502e11a5e359890b0bda1a0e50c867b84ca3ebc33d42538d6628642f68faf04a619ee2af85c08ce3370449c429985321af2336c2991f45198e44e86bc8c2b3cac7a0460f9e521aaa304cf291e81155e2ab86828be7155c33d400b801619ea2f6cfe10cc5179e7f086708b833f8433645bf9fc619c22d5cfe30cd9061651f8185148101461a58050819f033c5bd4099974a0262092c127024914de30785be8a4700442e043eb87d62df2233c12708cd097612e8b7c898721345b944a187561c62242c79d10b110162028b76820b0f34082436987520da223fc0e10be511d6006875887b311fc2aa43cd8a5e28221cdcb7b0a4e2dbc075804d172221ac49a871c864f23ac5b842fb96fa01344eb8b7b009a2e4441c886b02c50afe293821f8c2614da10ac48902c5064e04a81a4831b2b7448687f282e32dbc06184d1064d05b63cc87b882c72dec30e84a0829b04f45db414b86e6089a0a2c4130d51050e75b882c826f293c524409990d208544ae867480af050c09d404d813201342938b7a80a30da4267404d856a1e840a6804d0672225c015809900a2015c5bc869716f62e8438e888f126a1f9202bc04d16de014402b8171067200ac09e8099029a17445bd881b09a2184c34f819916421a740b0813f08e9015e0288099009a2dbc19c802b027a030c0a286c30d722dec268869f03322c840b080a3093e0afa028c04d16de030c0a68339112e00ac4878051009a053404c8339112e00ac0e68b7b0c261e144e48b7110b623e402b405196f217444ee87d70d2e1bd411d8193031a04dc549858a809b1e845b8814d112e02645bd86130f0a231401581cd16de0cfc418804d00a2052c0b18b6f16f2087c49e89f302da29745b0829d12c227f40d48bf906a221e40ee89570e2e13d4385421f96de28fc5ff8c07053a27f43408ada82c702640e6802b16f62dc4486814d112e2dd45b7833f009a184c3c288c516f220c418f85ef15be17b42f3821f127a27cc4f886ef02da29745b08163053a25843198795035221ac062819b000a1c84304421f96de0cfc5bd861316f22ffc43b829d0b7e1e0c5d08adb0d0e1a0442387cd08f60bb20b6c93d16f20c7c05383cc82972dbc5bb8b990bbe1d8c10f41498d0e211c44f405196de0cfc5bd861316f21b3421984e70ffa2ebc379838111bd013604c81cd00562dec5b8814d112e2dbc19f88310c261e144628b79009a0264366816d05f62dec3098785118a2de40e6802b16e224340a6889716ea2dbc19f8831063e06fc1c989750e3e296c43180a903661bf45218b61127a22941e68c09125e29c44fb863312c21e544fe81a909ba0314242886b0336) (ReplayFast.packedGroup 6 0x1445bd8b7504d20d6420f8f091e3a15146dc8add16fa002471885271582217442b835f026d05ae6d180091c6209a402b8b7100a22dec7cd8b7909ce3b2c0f18e0516ea16642ab8eb705a22ddc038869b1e12104c1ac8f1d083e1a9c2a28db915ba2df4448852707920bec7db8ac110ba215c1ca8be30d5a0b14398821d16ca0ccc7c4846f0ce209dc11386b3155a17b44678265028605aa1cacb7909ce2f344f38b8b139619f4605435996fa15145a289c50a4e27bc4f687ee84d3015c5be8b75112201442a2832f04d108765a6885d043909a65bc84f506ea1fa210ecb7d16622d3442b8786842f14b430e86eb0e9224620d0c2671581028e133885e81332dbc608809880a3015c5be8b7b00a2172c30e8b750f0a22440518b3313ba1d9c2598098814701445bd861d0f0a028c0108098814701445bc8b7b0c3a1e141c7831700ae2df40518b6f013203a400e84b306e609a44ec821d10f1028e5bd80510c3a1e1453f8b6f01320cfc25981a108f61eba04ccb6f01d20b5c4ec40518012026419c805114fe0c9204cc09900ae2df405189dd16662dd44df86b08147028c0288009067229fc19241bf849222441f440a381322dec028805716fa00240518a9515420ffc1af81ad16de03a419f813d042e2e5a051cb710132015c5be8a0715ba2dd44488b79083e3c245bb80091c62062c78e8db9026e24f40df81b50146127c3bd8a5d0cfa11841bb898505e60d1c39d835e837f06fc19f8b6e837f2dc45bd805716fa2dd41f98add0f961e14448839500122dc4028809916f60d64503805716fa38c47848b79083e2dd40c58f1d1b7204dc4f989f10fde178412c83f30b9a2b743e587850d022cc40df89fc87ff015c4df8b7c872b26cc1ca41bf80aa2e5a09bcecb1b46078c7028b750b32155c75b82d116ee01c434d84130d4e2dc45be81bf11222dec1e48f9b1e8e174c4e286e906662c9c5a18f890ce20b7c5e686b317c61ab41628731121628647d785e704ca17042b187891f1a21047928f110286233c5568dcb1b9a1fc4472888b095204da1f9c0e916dd0e56259813d03510d66028800906361d545b743499f1a3ebc3c485e70ac61704132409980ae2df404c85cb16ea22445bd861d0f0a0fcc59980f713ba1d9c5b7887f13b1026604c800901ee014419c832482e3217442b881e8133015c5be8b7511220d245bb83f316662dc456e800901ee01445bd89dd065e1d9c54f84b316de0fac19f8509027a1ff40b881a90e6e12bc4ae860d0c362f4430f81b70722099c34481af0ca228ec46a831b072a2a4404c86bb06ae2544238808b04d60d62193cb7112360c9a1f9c34916e22b745bc84e70fd20ddc2a3418b96fa2d140c5434980a20d221f5cb6f0a120a721cdcaf51a610d265bd8515001203dc5b7833f17da2e5a04ac0f70e8a069410c8094867b2bd4698433395ea34c2194c38710f10c8e5bd838f0c3a1e1459b85ad06dd05ae0b585c085f72de4219877a8317062c5be42f58f36235a131c79f11ad08a62088142842b0cfc2ef418b93d22712060cb7517b22dec1f4819901820b9a092cb7d0126027419e8b7480a32f640e781cd16e2015c5be8add158625745bd8785024a172c5ba889100a22ccc4ee8a530ece1efc259826280a3015c5be8b7115ba073c0e68125158625743c28b7b17de072c5ec81c716f2023c028818b042a27a4114426396de0b5c4c7422996f22dec1c783170f0a2dbc07485130f1a019c09e898f07fa033c0d48511043b105434c8677108d085602b89bf16f9068602b8b7d0b962dd44488b7b16de03a43c6813d0f5e085417d418b8396071c5bc808f071e0eec28284e710521dec04e8397175e01741fe8421180101460e581c716f2023c02b8b7d15ba073c0e685cb16ea2244561895d0f0a2dec5f78aa117b226ac4cc81a104520d7c38b86ed16de238451a87af12fe02fc028412596e22b740e781cd00ae2df4561895d0f0a2dec5ec81251666277453f813d02e22a2428c829d03522edc26882f50ecd04965b88009039a015c5be8b7700e23b2c56e81cf158625745138b7b07923e6c7c48fb703962f640e38da303c638c45bc8f09083e023c0c58b75043a3d1c0d08f1d04c62f345fa8b6f1a622f8c34d87c70d5a104c35382df0d6617b413285c10abe3ebc50c890b0e620b141ec8125119d0bd64488b7482e32dbc02b8b7d16661e145bd81710a122dd414e88910ece2eda114ca7f05f60a7425e877a8343015c5be889116f227a453b8b4514fe140411481a0843b2de456e81cf039a015c5be8b7b158625745f78aa103962f640e380f709ce0bd41af8a3d146e1c5c0598b6f043a01a41ee850917e603f455b42f597b2015c5be8add039e0734561895d16f2062c17a81cb038e023c273877b01ee2dd4448878516f60bee5b7813d0b7206a217acb7909ce03dc02b8b7d16ea22444f48b4504520872171c38b0b410236353808c858f2bf413b8252856b17041324263981a34c212ec18f0b5e169a10dcf2504350906332832284372bf40ddca191f5e157c354884105be3e3414c8f9d037507a660689e71a5e089c19f878c83cf18043f7419b8d6a199c27c415b8446056c18f418d81d20d5a0c5c093066a20a20bccda30a5d04d67db855e81cb00bc0d44057801204d45b7833f01d20c6c072832103961ad435f8b7b0d22))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c5b7401789e62dcc5bd8b7900862df42dc8b6f067e18f45bb80670c3a144c0258037002e171441e84d70a22031c2a285bd039e14aa01bcb6f00862df45bb851316e62dec5bc85b90c7a019c30e80370a22151407d81cf0a5503ee5b98b7b16f22dbc0218b7d16ee1874033863d006e0cfc07d8b708b7b130c0d4452b97de2dc207dcb6f16ee144c56e80fa8a232ddc5b78067067e19f430e8b710ede296c47a8c0106ee1b541a640fb9802130c1a6403796de03ec07f86eb006d012e2dc8b6f0c7a144400b87b10b8a073c0e588290e8a06bc02545118b722dbc19f863d1576144429582d907ce073c0e587450095144655d8b6f16ee144c2dc833f0c7a019c33e861d006e0f9c42781cf03962e3456f804b15821d145b889bf06da1444600404b8c5a2dc443a8bef12d2165a01bcb6f16ee144c33e82d9110221841c5836d127a012c1fe86d5171a1e2c56f80368b732dbc19f863d16ee019c33e85270a2616e43db884f0b9a2e322dccb7701f60b642e786248087010c5bc8b7b0a5219f4476434d96ee213c2de404396f62dcc021834f16dd010e5b98b7b09e62dbc1a78b7115ba091c31e852916ee2dbc0338b790cfa187452d851311ea30041bb86d50f0627a41a68649008616f21a6cb7115ba2dbc19f852916ee16e400b87d10b8a20f40e78b83069a20aa2f4cb7716de019c499884f167916f63ae81a8869b061c1a645b9937e1f3c41f44f396e2244445841c39656248a082cdf11b4614bc6fc8b71020a070c2db431d863a13ca2dbc9df095a37c460a89df0b67298436745a795ba2ed2091cab514d621cc09187d30855166e792883b1545162e5bc867d014a127c2198460891f2de421b80a5093e1182136cdf11a62049c6fc8e051c1e2dd468d842d03c2124c5b78b1704da123c2ac42cd9be234c40938df91c1e2dbc68d858b13be2a6400282cd02a615622c5c1271bf2346c70789df153221f41ca45758d921eda10dcf11043515ce52d847715761fba2b4c74d018e16f22b1cb6f067e03ec48e455b83ba1e7c455454183c217ca16ac2d516f90a6675f87311daa242c55a8ab1053114b64ee89be8a2324f44f486d500b5141e3cf858c89fb138c1a844f986ee02a4502846089cb13942f444f593ba074c3ff81dc865b1e6c19641919e3a3c443058190899f267c52542998d52210416f829880b70e3c4fb878b00b621e2232cd471a8a0a2c40a8ae0800737c43bb84ab0006305a08ecdf11a3609d4554811c800721f423280028953274c5714487962e304c136422984523c42163c5150349064679282c68193141c29b406b96de0cec11d869f0a12234c24380c3043201ac06484bb056206442c542999f1a0a62247c73f117d121e5b7833b02062d02238cd3116de346c39886091e4a3c442388410890317bc1458153154a034a238c705034511be50c8f2510820d2222fc2f3130e06aa220c925178222aa194ca41160a1b4a003cd1b04ea38146f88aa916ea3b2c003887d0ea625bc32b811d8ab60474194443f9f1e0fca1a4cf8907920d22212c2751b45108e0ee8bc2883b256c5738a2088372b745104415814a1cf21ffc9af16c218ca1dac4330d9a0ed21f9cf9b0d823e747d885e704ca092e12585c0854b27a45e1803518b20a9214cc66d041b0a6410643e98e362b9c6d243958a9a15621b7c3c916f50d665bc867d16b6209a16ec54b05b90d465bc8441013d0cce4f48ae2865337c432988bf0345049675f8f1d0e8e182c20f86271e4a0b7c4858124862b2c4c4df42179e122de4355821685f70ca40d442af96fa27c431b42a596fa27a45a285d683d32df45a281e8824b2864420812484d32b5c51241259f5e3e347ce812484a70694047848e82cb2dec0b281a4842f1554209808c83d3275c2eb416b96de0cfc41e41258cc61f9a087cd31024d030619f8678813b108c1d340999a622bd2046cf1d083e023202bcb7d152a0872028cf9b16f63e241e4825280130304004833716e9002602b8b7d001201442a28891065d00260608337013a3d1c0288b7b0a5a14ac26685271f6e0f24060861d1f3615145b8805716fa2dd4448818b1e3a043c75b8add0f9e08747c4800900ae2df4028854516e2043c56e8b7b0a4e2ed44a38b790182269c4cc8501024a1fa2004c00902322762004cecd1b72368c0f18e0516ea16642ab80091c620b445bc841f1e12015c04c8b79179a04dc0f4409997c61ab45788a0f08261a9c16f86b30bda09942e0855f1f5e2864485873114e621cc04c413786e61fa2092c37712a9043e02b80510a8a2df45bc8b7b0a5614b429380c116e2133c0d7812513e2099c5f7409d81820cdc0b58b7909ce01445bd8527018215145b8805716fa2dd4448838f0a0a10cc09b8217035e027456e87ef021e03843c3831506ee14920b5c0c1066e015c5be8b7511222dec0288527018215145b88947133204dc56e8c00826f2de421984e705f603042828b7b071e0144607852b0a5a18742a2805716fa0eac267836f06ea2cdc22f818f06a217d2060c05116e2015c09b816b06722df42a28b7b0d3e0664197889104760a94293894712ba25c406082ae82d704dc19c8b7115ba01442a28b7b0f961f3c0cc81e516f2024c375806116dd04de5bd80510a8a2dc402b8b7d16ea04dc59986b113ca278c29387ee826f05ac5bc805716e2) (q (ReplayFast.packedGroup 6 0x184c0b38f1d0156054c34680fb16de277431e833f06ea152c1d9876d034a096c01b40fb9e0e104c0e184f50ff21db45448a4d1b721e7c3cd87b70aea03ec12d8a7d0d623e6c3c28b25090223940d18ec1037a183c16f86b302c2158c05f8ecb101a077c2388f1114b2242c237416196de02ac0e685ef0a4e18f419f811d1002061c0b08037034905f61438a89137e14cc4ce894682c300041c68035034e099c1fc88990be104761b583e11381029603088b2806f0ee4030884f006d01ae5b98b7b0c7a2dbc19f805316f219f41ba806b0206138c1a883b10a2a15b428484db1052069436286bb0149041668d810480d72de4718842d1be207846d1852f09261ab41d18b7b07922dcc5b7833f1a62014c00b8f891e8e0ccc6dc827502fa3edc7cd811d1c0a066411d80c30ace1a7c02182b100d60acc15c82170a52080c35a86bf02c2097208ec01716e22dcc0298b7b066605f47cd8fb71b723d1c718842d1be207846d1852f09261ab41d183c91f120b3408e85450a52251c2d38255042d04761668f9b16f22dbc2a5842d1be2078429784930d5a0e8c5b9863d0792014c7c482611e1210b46f881e10a5e124c35683a3059a1a342098f9b16f2107c5b98b6f01563c7402983750cfa0f246988f891152123c113811d1d8206f4398890b03763c9478881ed1019098610b861d0a260e3c033834b06d2101c16c83df113509765c38503146509564d388c083db144c1a5832282fb2de45b7854b0cfa18f419f85270bde0ecc5a4826102fa0b641dc806106862a6c49f884e82cf296c1b0412196de02e446582ec80a713cc0294105820a0a2c035cdf11b4614bc6fc8b71182a09b409086ce80a72dbc5bd801716e6014c03581ed143e2df4123866b16e2106c0238add12960d4c4f081d31512099c4c88ac280d72dcc5bd8b6f04e602ac78e801704aa3edc029842d1be2150475b8e3105a218f469883c900e23e240f08b711b461c7c387841b16762b742978db9129622bc24982750d5a09b41508ebf17f61ef43a3828702061d7c12e8ecb0286182c13b8f9b0d6617b413285c10abe3ebc50c81670cae194c14c8e050a4601aa14ccda31a361d5c1ca42878ff227743cd89bf0fdd09ce00b805316e62dec5b7833312d602ac3af827284c725ac53b826305ea07743f7427393ae29dc3bc8263084509b66f88d1b1b4614bc6fc8b71020a11b460a425d96de158c0c84255802e2dbc5b983fb00a6277446081d316e213d420d80471296264405141539b4638c46988b6f16e6346c16681051c0a054c34f80c30476203c5cd4125932a2b74383405396f62de41ea8b7900a610cc09286bb0d8a2dbc2a58b73067e2dec31e8b7115ba131426b854704b20ddc0d28829014a0c3210dc06108510296030856a80a702940298f9b1c62296c7a38b79083e3c747db867d1e12346c2168df10a823adc1688d3116de2dec1e48f8903c22dc46d188f50a5e09546dc83771bf2124c29488a9091e026435686d5044e06a460a82a102a63afc235841308561cc4315821a814b2dbc092801716f62dcc0528b7083231d2430e838f14b625244bf40a595ba0ccc5bc84330a961aec362833f098a135c4e7854704b21e7c3cd83771052077418687cb1809014e0928b790cfa2dcc5b7833f16f618f42938613039a152c3c285e10b9a096413082d9034a014c03081a9063e0294427893f08c21dbc1bb854716e104967cd8f0916f210b46f885411d6e38c41688b7b16e618f45b783c91f1207840928fb704ba040c3d88da3039614bc24986ad0542104c1368f1d00d61d7c2a5841f1c0a20a435382cd07763afc0a18bfb032109b65b98b6f04ba04945b880170f6207045bc854b105200045f789cf15422bba12ec017024a3edc7cd8f0916f238c45bd83c91f123d1c19982031b4609562168df10a823adc1688b6f03c214bc24986ad0542104c046846b058a0b342b38e048407091c11a41259f363c245bc842d1be2150475b8e3105a22dec5b9863d16de0f2400b80711f120fec3db8f47124a2dc416c8a5b10921c7c56e8a7712fe368c4ca853d1d963814136869b141e0b3420981431e2204920f6cb7d0cd61b2c12387b10396071c51c8254802f005c5b98b7b069e2dba00bc01716e62ddc5bd8b710176108402e861d16de0e3c43640478e3e1c2200bcb7b16e618f400b8b770c3a011c5be866b0a52091c55e838f0ebe0b541a9869100ca278412e8a890f020ff4143878b0405011e5bd8b730c7a011c04fcb7716de09cc5a54047802e2dcc4ee8047039e07345b889bf17dd011e00b8b7316ee2dec30e876d16de144c4d688db00ce0cfc02385bd00460d3405d8b70802f2dec00b8b73069e2dba01ecb7707160ea40f6401796f6005c1ea8b78802f2dc45b98b7b002e00f431e871f15ba2de45bb83bb00ba18741c78433009616040d2842112fe1774536809e840702ec5b8403d807a13ca05dcadd180100f65b78b770a26005c41d8f091d9a3adc7188d1b085a37c40f08b7302a634c435e84930d5a1504168869b08262dec31e8f4700ba2de430e83c91f120e3c20f856307fa302401e8fb707ee220478e80bb124a2184589857316e102ee05d810481f717843db40c7863a0cc205dc3d90531012e5bb861d00ca0f0410140438d3e08ec19c8199056e02ea01bc5ef01a5005e00b8b7b16e6) (ReplayFast.packedGroup 6 0x296c1b041a387f62dba0b9c6c11f1e3e747d885e7049609920adc0171c1e0b341f489de82a7242c1518acf0419015e0a98b7716e62dec01d805716de05cc2cf415382b600ec0d18b711236165c0a98b6e83471e7c3cd8b6f16e22dcc0338b7d03ba2b745bd8b470f9e21420b9cb7d139e23443cf807c82b700ec02b8b7502b600ec02b8b7511a21e7c03e415b96e2246c4688b7d03162a7c083407d96fa07740c5405780fa2dec34f8b6f018634c40ad8b7700e23b2c718803b1d6e346c2168b731b722d540bc8bcd0be60b4434d8b711b4609d4233822d0d5a283c58a805712ca203c02c84ba80af2dc438f891b16fa2dbc061833b16f606fc0388a5b1f6e015c09680bb1f122de40dd8f470206272420086a282b701f419b8b72824b102c5b9408d9e122de475b8e051a3610b45ba85990aae0b442978bcd17c61ab41508a0f082606ec0d1808c80fb2dcc01d8e311a3610b46dc8179179a2f8c356807d1b4609d406c81cd16e22ddc0388eb71c0a2dd42cc855705a20a847658a0f162a2dbc69881d708ce3d1c4678ebf02861d1c305890b05463e6c52d8b7112361c7c0138f1d025a04bc20181bc81b3368c5b88b7700e23adc7028d1b085a2dd42cc855705a20a847658a0f162a2df44488f1d1f6e04b402b8b7b1f362de47848d311f120f2420f82c508ce1a9c39888cf04ee050c3598f110bda055c34140b19f363c747188f89143206c42018143119e1094556407d96e22dbc0588b7b16e60cfc0e683cb110601f40eb861700ce144c31f853701b21c7c01d8b7d13ba158c6048125118103665bc852105b20d5c18280d902b605cc2e78c0915ba077c21840b196de36e468d8da304ea2dc47188eb71c0a10b45ba85990aae0b445b98179179a2f8c35682a11f6e04b47848d310ac6104c23388cf08d604b45bc8a5b16e21c7c48d8027025e3e2405d803b16f602341c7861d1e8e0eec4a484d70161077e4de8c0083af1b3460c41bd959e06c20ddcb791e1229cc046cb7b1f360f2404641b196f63e6c1e486b30691068e2358465079a233a0bec791179105ce21c84ec82d324ec397416796f60e3c30e859c82ab1ea40b48155035505861a0826e81630cfc41483050bbe0b6201dc0b100762ddc0b0816714b60d840b9804d16e505ce5bd816700762ddc0b08b7102e62dcc364869116de0cfc0e6883f127a277429d866f16f105ce18a80bb128e169c4c888c082cf1d7c5bd4161816204b45bc83d516f504b65b8891b0e3e296c01387650e2a04b20abcf1d083e075a01dc03b14ce02c43b28b7112360cb438a812c82a72dec0e088a0825b2dc458f871f15ba0bfa01dc03b0d922de411a8b7a820f2dc4133859680b72dc4133812c80772dc456e8b79007610dc083805b16f21b2c11a8b7a80b70c5452d80bb0b4e2fbc5648999081a07045b7895d1822016c5bd412f96e21c7c48d82a7159a099a013c75b004d041e5bc83d516f500ee0838881007608845b9403b820e296c21d879f16de22040588b7516e22c7c09780bb07a622e40a98947118207045b9895d0a32019c19f820b0632236c427803b0f1606a41c183fc820f2dcc058815716e2246c38f8add14ea2dbc19f850d0206019c0ff8a5b0ec2041a0abc4f3039e1f445b7415396e22b74560412d85de2dc2091c41f131104764748770816302c45b8871f002e296c47f8b7916f614a420c410792620b82080c4ad0b6503ee6f88da31c0a15645ba8b71178e10aa072ca9516e62dc419f810317062b7445887cf183102c600b8b710162031c365866b002e2dc405880c717a62dea063ca950e3e296c5f78acd1576099a058c0170cd614c43648b710a9e2de421b8b930cbd014e43a8911060d005e00b8b7d048e005c5be866b00a62dec2948b4916e62dbc3488353083211442278b7913c218f419f82d910520b5412d87c507ee213c25980e480ab18f4083882907622d4a01bcb7906ea19f42b6849d0932162c28a80370c7a041c41483b1034a015426e856f031e060c2bb85f90bfa031c3628585044606c2054c2d90f6d029620a82fa812f368c5b88d310a16048a035c42b082100de5bc837509f9005e035803700a6005c5b8871f1222025c36f83db15ba2a8454f883706b2299c241862f02d204b422f409796e6014c0358b7b0a4e087a035c037002e0fc455d8b7100d612dc4d2859280d7014c2f78017006e17445bc83750cfa2aec52d87a1135e11dc1f88a7116de2dcc5b8871f12222d6c1c986ef115a19745c28461046e0f441f1876b074a01ac5b7897309ca0c7c0b98157103901ae2a581cd014a14d201bcb73002e014c5bd8b7100d600dc5b783fb15ba040c19f89dd04c6142404b84d709a6048407d81af048a02c407e854b002602fc26e806901522efc319810115ba07043e789f503b90406411887502a60d8c2a288170fde12c421740fb8ebe2dbc05585150386277456e810314ce1c7c31e833f034a20a4080806100aa04741f2813b09ba15f42a286f9128e1ac45768b25094e10243f780fb03cd054e13c827f17e103ee4a58b5e812f14545b781030c7a0cfc3d881cb03821f3c41482190e8a187c2a280b10026025c316878504fe09e4412403780d62dc400b89dd02fa01ac4ee80171e8e38c468d842d1be207846d1852f09261ab41d18b7116f60f245b98b6f067e34c40298f890a4e))) (q (ReplayFast.packedGroup 6 0x2d8432e8327134a06ac4fb8ac3000a073402f81a8805f38c468d842d16e636e40bc8bcd0be6368c13a8b7100762ddc5be805b1a62119c11686ad03fa2dbc19f8abb005e3d1c56e8b1f16f601441e48f890b763e6c3e780b101c221744fa8a15134a028a058c78706be2d9459388c110c2067412d8a7114fa239405480b1164e2dc448d802706ea149c2f7832b0af2154c0c380b90b6a273423c859110d102c67db86f9042e0f3c0ec40a996de0c045b9405b96e22c7c5be805b0e020cbc54f8aee80b72dcc0288027006e2dea028cb7d00b62df454a8051043a2dc202dcabb055e016a028cb7316f60afc013403b96e62df401d8891066e2dd201dcb7316f618741c7802700762dcc5bd802716de158c033833f00a20d2c0e385c280a3144c5b980670c3a0e3c12c840710520f7c10a88b3034900ee5bc802f0756141428a8b7102162dbc2b1816b00ce0cfc250882904162cda013c0a9007601445bc802712be2dda01dc0bb00762fa405840bb81761f7c5bd40bb804e2ddc05484d500a102c60548051004e2ddc26a8b7c8153014405d804d16e5014601d8247007608ec02880bb004e2ddc0838b7480a3014405d812c80a300ec11d80271c6202ec21680511b7205e45e689ff0d5a368c13a80d880a302c478e8b79083e009c7848e311a3610b46dc8179179a27fc35682c50e622ddc0388ecb1d6e02ec5ba85991c0a155c168869b08261a9c02886cd1e8e242c1518b7d14b6116c6988b7b1f362dc46d1827508ce233c0a18403159e1b04097834880a3014405d812c811b2b7428f4051804e2ddc5be808d066602340138b7701522de420f8f1d1e1238c40388ecb017600ec75b842d02f22f342f982d10d36104c353823b16fa2aec7db8a5b1e8e38c44ff86ad058a039448582a300a204ba058c23b007502a65b8803b004e2df40468b6f028e04940db80bb16ea23645b98db902f22dec30981cd067e296c7a38b790492246c3be883501622cc445d826b048602a45738703086a13e418f8213045e16d2058cb791e1238c42168bcd13fe1ab416280e5083e3c745bb80711d963adc2f982d10d36104c353890b054602c20a3cb7316f6093c12881d10a7a0692092cb7114b61c7c05d891b16e62dbc56e8155124a1eda046c03b0476009c5bb80bb16ea0234083cb7d13d2234403e879f11f502365b8803b04762dcc5bc80271c622ddc38f8add16de296c19f897f137a14246d18db904ea2dcc216852f179a27fc3568433004e02ec06c81cd16f6149c4fb8613028e1e1417d4027804e04b405d402f96fa14b4197402789e600ec123803b04762dd40138b7d0176062c4688a9f020d009e52d802f16e22b7405d891b0e3e368c5be8e311f6e009c5b78124804f3d1c06380271f12041c6988175153e23044a388e3011904965b88add0176246c38f8b73004e041c2b1800110522dec10a8190820f02ec58f8b7112362bbc083402f96de2de401d888300ee148416c8b73039a019c30b833f0416144c5bd838f16e2236c427802f10f21e2c56e8c0081cb3c7420f8730817700ec05d824716f902ee00b80bb0076091c11d896316e902ee279801701ca2ddc0928b71152a0af452d81bb0d0a169c05d879b1322292a092c0e516e6049478e8b6f07f63d1c01d823b1c0a37c42168db902f237e45ba8e3116ee056c0a18f0916f2107c0f084930d5a0b1439880711d96150475b82d10d36104c353890b054634c400b8a5b152a116c00b8ad5007608ec5ba8b7714b609245b8871f037609a4498826707ba27d40a981a70e761532072c4f316e62dbc00b803b048609140728b71057a019c06380bb0e9226643948b7a81cb2dc45b98b6f0076090c00b8ae7036203945bd41b187f6185c03385130f6e02a449281a3071105ce78e87a682a73e6c01d823b048e38c40928f1d002e346c5b880fb083a2c1c5bc8f090806107c32c8acf053e05ca092c01700760924123823b16fa2dd45a289e9018504165be81b10bb5030e5be8a950bb500ee01d84f280af0dbc0a9405381861a7c5aa403b80762df402b801716e2296c0dd8053036600ec029812500ae38c436686b90d862f747a381bd16de34c408241b3857a031c5138a9501762dcc26b8b7b10ae169c5778a4b13222e645b7410596e2005c5bb841d16f2107c78e842d1be207846d1852f09261ab478482c50e623adc7658a0f0a820b441508071162a1a9c48582a30a96296c38f8ae70f522dcc0dd8db904ea04140a1840316f602ac0df80c30c261a7c3fb81d104460ffc0d98252837f1c6c70282990ca62c1c32c829f1f1e19b41f941b383662bba0dec05300ae005c5b88b6f16f603965b980670a26185c5ee8ae7071e08542b185cf1812077c203405396e2015c00b803b16fa2dbc02980e5018d068e60089951091014e5b78057002e2dc40dd803b16fa2dcc1fd81cd02fa014c55d8106824b015c00b8b710376296c573803b16fa27a40d18b77037e015c0d1803b16fa27a400b8b71037606f43668507054a2dd45b78b7716e6185c0338513071204920dfc2bd018e2a544ae8b730f9e1fbc5b78c11067e019c60c879b0206143426b8a4b107a15a456541bd96de2dcc1fd81cd02fa296c21d41bb95ce253429241b198b2175a0d1c03b16fa015c00b8b71037606c40d18b728377150c54a89cf0f361fba0d8c03b16fa) (q (ReplayFast.packedGroup 6 0x1c01b80170d960cca00bc017007600c40138b73009a0cfc00386bf0d6a00dc32586410c8a192431d8b7b169200f439b86310b52088c18f81c500b203040a782fd027500f65b9863d0a960dd419f8829034a0b64030835708520c4c140827d044611a427780da807700dc0038a95004e2dcc026833f0d7e1ad45bd80311152190432286490c762dc41ba8ad7007a123c3e587cf010600ec3c78a9b0c62016a00bc037000e1b2400b8a9516e6190432286490c7600c45bd802700be135c19988a916e2225456b803d0f961f3c35a86bf067e020c01d8a9b0c62015202fc037000e1b2400b8a9516e619140188b7b004e2dc456b8b4d0f961f3c19f885d10ae0d7c29c88450106301c02ac05b16d100fe6088429007e101a01bc03107aa2dea018c03116f6009c1a78b72806300c45bc80070cd62dec02a82470ebe2af417888ab089e114446a8b7280632dcc5bc800700aa1b2c0e98b7b006e1a4435f86b50d92017c01385290cd62d2400b8b7100620cfc259807d13ba156c0e184410c922244526825b128e04845d381a9046601640c3806b027501f65bd863d067e001c3358529002e091c01382d508a603fc03081cb13c204ec190825b04fa213c035c15117e1017e5b98b7100aa2de401ec00716f601ac52b8ad7048e00f412384490fa213843e7403d83a6017c52b81cd077a00f202fc05f04ce07044ed803c80d72b5c36586c903a6017c13389db152e23043a1899d1591017e0e984e90e26074c56b8ac309d21e7c05989a5023d01565bc800716f601543af85d080ab2dc442d8b79000e2dec02f895f00aa1e845348017023e250c12381d313b601ac55c899b134a05b2035c6c907e9017e5bd8007048e1b2c2948a6e80ab01345b9403d983205f452040378d9612a2018cb7b01562dca003cb6f16e62dec0558037002e00c44088006806f2dcc5bd800716fa2dbc013805f16e600c45b88007006e00f40138b6f00aa2dea02fc8c3069d00f65b98b71000e00c45ba803796fa225c01b86230bd500de242807c8063001c5be8031006e0ccc5bb4037804e001c01b803116de2df44eb8b7b0666017c00b8b2f0e562a545ce8b750d4a0cec15480b705822dd419d8b7311421e9430e80670332071c01e82db0349017e0038b7d00620ccc01b8b6f16f602a40358b748063029402f8b7316ee00dc5be8017165e001c4eb8b7b0e562a540c486d116ea1a945b88ad7012e2dec59789d7173a184c01840979582215c04b405f806e2df40528017000e275c5bd872b152a2dd45b7805f16e622845b881cf0ae100c63668b7516f62dcc0188339033212fc0b480ca81532df4599889103d102965b98b6f006e001c4788b7516f6009c02a409794ae29dc5778a4a80fb234403e406b96e62ddc45081c706761e94013851312660e2c16c80bd0349017e5b98199110500de01b802716f601ac5b74037800e2df401b833280ab040c2848a930a2a017a01bcb7300aa2dec01b802680ab029402a8b7b16de08ec2cf8b7280ab2dbc02a8b71000e2dec04b8026814b2dd402a8b71000e2dbc5bd8027012f2dcc5be8b4513d20414453834f152a150c02b406b869e2dca02bcad7034101565b78027076a2de2021c01f00362dec0c78af2800f010c5b98007009a005c5bd8b6f12c602aa021c04316e1014e11e805280872df40218b73000e013400b84d916de2dec54a87a1004e2de405588a3069e1b7419f85eb0dce00ac2a581cd124e2bac0548055063e01ac02b81a9153602e45b183ff14a20e62035cb7d11ba259c0c2839880af1e840138b790f92270c31a8a6d1646233202acb7316f6184c041820b00c22482021c02716fa001c5b9804d002e2dbc5bc83b50dba2dc2017c0431c09001e5b98b7b005e005c5b7800701562df407083fb16e22a5456b872b02e22b02003c02f004e2dec5b8801716fa2a5456b800715820154000851504ce296c22d40559b72346c5bd802f002e2dbc0138b7316e2001c6d1827516fa2a541a78ad7158207047db8b790a96107c784863d067e38c42168179179a37c424986ad074637e478e8f9b034a01844a386fb0f962bb4428820b1c0a383c2db868d08261a9c02b8b790cfa0dd402a856e80af3d1c06c8bb51a623b2c2aa80d1118203945918b2914e2015c1e788e500d5001e0178b6f16f2152c20f802716f62dcc5b88f090c7a0cfc1a78e311a3610b46dc8179179a37c424986ad0746005c78e8f9b16fa184c0e682bf0a4e02c41d98f4701b21e1405181a51b4634c476586ab1c0a0ee403088b308260b34353855501ca242c151800716f219f41ba8a3107be0292003cebf1daa025c2018acf087e05cc003877d0b0e109c07d865680d701ac20140e194ae2df44ee832881072dcc5bd818f01060d9206cc54b16e60cfc013838f0c3a144c0338a9515ae1f3c26182150696101c160884f026610d416c40bb86820322058c63d05b9028e5b98b7b0d3e0664021878e80a712ec029405f898e2dd202dc19505b202a2028c6990d0e24b201dcc0516e500be5b98b7b16fa00bc12488910b3e2dba017c02f16e22de45be8701065e2a7c5508aee805f2dcc5bd8b7d16e22b7402d8abb005e1f2c30f885d03b900be5b9803b16ee2df402d8b6f067e296c55d8b7115ba246c58f8b7b005e151454f89bf03ba1e1457782670f5a24f44fa8a150e1a) (ReplayFast.packedGroup 6 0xc6c5bd867d0c7a05d40448183010e05f414181cb00c2022c214402f819e38c40018f47000e00246f88da303c607845b88b7301060c6c0658b451e3a2dec6218b791e0e015c0858f8901e207040528db91c0a0e6c08180b5005e0e8c38881010d1a01c45698b6f0a320cfc425813d0352130c765855500aa036c0a740f196f2000c0a18b7101062fba067c00316e22dcc0418b43167e310c42d82f9019e1b7442d86df000e19f45bd8a2f0a8a2c2c5508a9f11262dbc51f833f0a3204f442581a9171a1bcc3c240cf96f227745268909019e1ecc3da81dd0dbd033e5208905124e0ba205ac1e1092624545ae89e68007001c05a8b7115ba000c5bc80a70cfa03ec1bb8546816b000c5038006814b08ec2fd402f81c20364388802f044d000e5b9800716f6000c5b780cf17da030202bca950db611fc4f2805680072dc45b9808316f621ac56e80031c62216c36f861f0a8a1e140514003807e001c07b8b7300120c6c5a28b7b10d6000c78380a7086619f45b7833f0a121ff409e89610306021c141817d0116072c10d40a3800e03dc051403f981a34c2001cc430196020c5b880b5000e000c0678b6e8007001c0048df110d62d140418b7316e20094702871100063adc6d181e303c217cc16884930d5a0a846dc80710e1e03dc0658f1d16f63e2405280f105ca2dbc698813d15ea2a9c070840f08d61cc426b84d304ee00fc02d8ecb14f103c6052800716e203dc5b98083063603c44ae839f06ae2dba078c86b01062dcc5b88add000e03dc18d8b7b01e2063c0a6885b06ae2dba0a6cac10a8a028a078c00716e62dc400186c50d7603dc18d80f110b60d5c5b740f190d6001c5b98b7b0c7a05945b88add01062b042a285a302b203c419f8b6e81e300440038b73113d02d654a86db08fe27943f7402d9f1237c4388802c814b21ac5b9800701ee2dec5ec81cb10521ff418140a396de0fac19f814c805b0384052402595ba001c07b831b16f608ec07881990bf60ce4560861f0a8a0b9c051400396e22b7400380f716e60c6c5bd886b0006033c5b740038336000c702823b033217ec378861f05cd000e75b8da303c6001c0048df103c217cc16884930d5a0a845a28f1d16e203dc387819300aa1c440418db916e6032c621886b12c60e6c5298f8901c2058c001807116f62a8c01680250efd00b655180b50efe194c7658aa90bea372c0f781f507cd000e7928107000e00245b8870f15ba03dc5bd827700b62bf40ce8a5315ee2bf432c8aa700062c1c1c785050c3a1d2402e802d0d1e240c1bb82190e8a1bac3cb419d89720f6c405419b8c7a2dea0c9ceb709261c44356846b13be294c0b141918f0a2eda0bec24516f60c0c3a2417585ae05e20b3cb7b03d62ec40b3413b96f61bac25940599f12283c78e805881f72de4273873c819f03dc122809b08960b0a064cb7906da1b8a041cb7b16de03ec041852716f5020e041800704e203ea041c0c910d62d1407d8083019e2dca064c3450191033e5b78509000e03a418d8b7b0c260cfc1f58175128a04f409d8243158e033a041cb7b16de2dcc0e68613010503ee4358b45032205f45878b73000e2dbc074833f14ae03ea0c8c00716de0c6c5a2886b02fa2dcc0e685d10ea905f65b7817d16e5062e3a28192831317242e38364830b022c141417d96f6149c2598043000e18f45bc80e9067e152c16b8179913e04f446441759376001a0b9cb7b0c2614fc438417184761aba0b6c2431451058e43e8a610e7104066f88b170202121a096c3c7078a1d1436c82190136229202cc77f0b62016416f812d00b502964f5815b00aa0b7c052805a804b1e843ea8b6f0a12294c4ee8ecb11c60e3c01284cf1352122c2998959018a143c0b1416b8aae17cc2cc8df103c105a61bb866081972c340038b7114fe0c6c1238add16e61f3c06586df06ae2dba065cb1916dd014e5bd869f01961d3c029415b87b2160c539412d921603943bf8f1d025900260048b7282ab02d45408aa2828f103c539814682a72b745b84151881e11ac0a3c2df0e62051a096c12d022604ba0a7c2df028f242c02dcb7b1f360f2402d41438ab6295c22d40b794e602da09ac4fb0bfa1ad4120413395ba2b0a097cf1d1e0e2de439886090b362a9a096cf0708d61dfc088cf0716f21cc43048111097102de0588aa3024602da092ca7714a6274c524412194b623d208fcb6f01d22762085c0e916dd041e4c485950c29040e6068d3081ff2bbc2c640fb94922e8428c884a81b73c1c06d8b7881c3277c54e80d881b71cc430480031601002e596800a8103088c04040d987ae2f846018a9881a3019410840c18c7a0b1a052c90b0e62182400180a4817b381c5ba84430aad02de16f890b00b502d62b08654807f0e3c5b9861d067e019c289803e809b01344d0805880b72864331805a80d73b2c114405b80b601ac15a40a58ac21954792407d8b622a8c052812300f902ce0388aa28163107c02640a9839e2d345b840a5883e051203ec2df12162864331807d00d616aa04bcb73038e085203ecfaf0b7d01ae7d7813480bf3b045fd405b9f6e17b202cc0b50c1d0156209860e809b02d4354403d956a3c4a01dc681155625da01bc19b16f900c62c08b76804f003c291401787461aaa003cb6f000e00c400b8b7b048e08d200bcb7b002e009c1a78b72802f)))) (q (q (ReplayFast.packedGroup 6 0x16018802b16e22fbc0d68b7b0c7a08640208b7b0c7a15140d68031000e03dc18d8b711112372c5c58005002a2b745b84005834a1d1404d8639051a0314024822709ba001456e80730c3e13444b684b306ca035406d886b02622e5a00ac03116f6187c00a8545035a00e400380f716e2372c060838d14a61c5c1a3818112fe0ddc3e989570dca16b409d83a709960d9423981f70e6900e60638006806301e45be803116f618f45b8885d03ba06bc00380f70a8a070442d823116de0cfc3d886c50d76134c26b809706fe0524259403180f22df40158041000e0c6c5b880f7014a2dd4001885710ba0d7c6e6886710ca070442d8dcb041e022c2a885db0d76134c08680010492251c06580cd104625744108b25006200e431e8b7a8073001c01c80410636038c6e581f512ba001c5b882311b9a00e404a8227080a2bb44b884790372018a071c769034900c638380311316079a06ecb7d10ba215c052881f0e562dd204ec3710139036e0f781f30b4103560fa81fb0b4103465be8249047613fc067c00316e9024618d8b7901222f9a018cadd16ee14cc383839102f600c420b87d2819b07c40fc882281972de4053867d10121b8c3ec814a8177216c05d40c793962e2c4798b788177070402240b993d22df204bcb6f1b9a372c115823113962e2c11382d7053a145c04b40b5826e2de2057cb790cde10dc23140a3822a2a2a04bc0a116de0a7425280b90a06038c1658b868107228c00185d6808b0c6c0c6402b805601144ee8a1e808b0114003407f8d322e22015c0070106073418d807f16ea201c01586f08123029c0b6408b96fa000c042407f8106022c041823113962e2c6e5807901ee2df400180850a8a2dec138861301762dbc1f580a3067e01fa045ca7f01162df4001808501062a8454f8b6f179e0934022408b96322dba042c5db00b22752041c007008a17545bd86cd0d922df436186b904622e2c6e58b0313ba2a245b78519067e0a745d0807f8f2a1a1c0fb8950808b2e2c5bc89cb063e029c33e807f0e7a21ec46e804516e501fe5bc8009014e281c18d816d06ee0db41b98227036a01ec5b8807f0efa2de41b98227036a0ddc50382f315ba255203fcb710efa2dcc5bb86170786019445a84c915ba255203dc4cd011e062a022c43500120c6c053816d099a023c25e8b6f0f8a0a7419f873508f62e8201cc0f7076e01140e5803880f31d7c5bd4075800e1fac5b94073857604745ba40638122035406e8b8680b32df4001894080af002418d80a700ae19f4043405780ae2a54004831b014e2bec001824900c600245b980590396019402b831b014e00cc02a821112ba0af2031c68105ed01660048745048a2dcc18d80a70cfa022402a8b7b0c3a1bac171405780120c6c053801f0036060c33e89830066022402a8057048a19f45b9854516d62dec3a288290c3a034202bc05716e601940e5821116a2257456440578e8a0db426f8b7a80ab01fc03d82828097216c3d987b503ba2fba020c009000d00ce0428184805f1d1443781a480072dcc0018b7b005e2e645b7402f80062ddc017856316e500be5b780070012000c5bb8b7b16e6025c19b8e05005e01046f8803300062ddc2e7834b1b72002c596886b168a2dcc2fa8b7b031e3adc0038f47071e3b340658b710ea238c41688da303c6012c33884930e221ab40708af100b204a402b404b95ea34c2020cb7310d62d140018b7716f60e3c01780cb0da62de402081730b9e2dbc28988c680832dc401980c716e600bc0658c4300821b4c5bc81770872000c5bb800716f621ac1d7834b032a076c03c8073063625ea020c02f01961b4c5bc8b7b168a000c5bb800710d62dcc2fa818f16de144c4b08141023d00ce0018b77168a14140178b7b071e001c435805500961eec24589b900ea018c0068015035e09140208b730c3a17d40198b71072e0c6c07b8b7715ba0aac3f787cf0c5a2e5c26082070e3e11541fe878b1301018e0258003168a21ac0318b7280eb21ac5bd8b4500062ddc025801b004616bc0b38b7280670d7401980cc80c72dec5bb85f5032a063c30e8505071e01d43a489128097000c4358b7316ee2dec025892b0be901563668b4510d6000c5bb850516f6184429387e1077e0e3c2d2891308662de4017844d16661a040ae87e300aa00cc35080070bca157418d8063156501d65bd8b77071e012c2c4402f8a8a000c5bb886b005e1dd45b9406d96f616bc0c1800702d215ea031c04907d900be003802f00062ddc5b782d7023e2dca02bcb6f01d2144c004831b014226e409c80b9015e018c246874500da0a3202ac07500520862017cb730a8a21ac259400390d62dcc01780030a8a12ca001c00301062dc402b800116e6001c5b78b4500aa152c414810d005e126c041800316e2022c0658c430ba61a044a3833f004629fc18d8b7b10d61b7c1ab824302f202d44a38ad3133a079a05ac8c1014e2674339811908b9015e55d87ee80ab34c46d1808300062d146dc8af516e2251c575895d000e002404580cb1886174c6f881e303c2049c249802f095621cc7a385f316e63c745bd8b43167e21ac5bc8f0700ae29345958f8911ca22dc4b883d7090e06641488e0515521254346814715f2238c569402f800e29fc5b7886b168a2dcc017805481172c2c2d34055800e00242a5833f014e) (q (ReplayFast.packedGroup 6 0xa0a025c00300f2012c082824900a1007e449800196e6000400f8b7b0c7a027a00fc01f16e500c65e5817f000d007e00f800716e2216c00080a915ba03bc0678bef096e2de403a80a70cfa281c4318bcb16fe1c5c429819700ca297452180310302067c02c823880cb001c52d885480b30dec574401f800e007a018c34701c5007e0008b71003e00245bb816f16f2029c30b8b6f00ce144c19f838914f60c6c05f867d0392016401885ce80b32ddc30b8b6f00ce144c1c48a7b017e07241f7403183ca01bc03b8284803f2dc400f800116ee05bc5bc80a7093e19f402c8bcb0dae00c443d837711e901660008b7716e205bc5bc867d0636127c0538a4110ee1e4c36b845d16f610e40568b77021201ec2e78065041100065b88b73000e028400080d5022a2dec00380a100d2010c00080a916f22e8c02c8bcb0cfa031c5b7833f000e2dbc01b8a5b03522d844fb405980b202ac5b7406981422dec56e8007035a2e5438b8b7316de01a4000833f0c7e02a45bc867d011e2de40538a0710a6296c3ee40a195ba216c003810101ba216c5bd8b73023a1b7c2a2810112ba1e14576807505f2001c5b780eb01560cfc09e83eb0ffa06a41c080b516de14240d68b95043201a44d280fd014203240d240b596fe02d40628a53018624dc538811f108503760548b79140e029c33e80dd172a1c5c4d289970fea214a06ec6df00ea037208fc909100902d65bc8877016904761ad80ab16dd045653b80b914b6292a068c6bf0c42058205bc24701a101f618d80091751009e05b802700f902160018084805f0024017410d8006154202bc00700ae2df2084c00902d9040e001894080d7055403540bd82d602f2080cadd158503ee020828e81f301046f88b2c8013002400340f18012001a077c45716f9020e0418b7c8073009c01c400380062df2076c5a716f9038e3a08b7c81bf273c5be40dd81de2df206dc91f16f9035e013845281ab2aec5be40cf944e2df2066c64f16f9032e5da8b7c818f2d5c5be40c58faa2df2061c37d16f902be3b68b7c81531fe45be40a3937e2df2050c7d516f902760138628806b00d45be409b953e2df204bcb0916f902564ee8b7c80f32a545be407595422df2028c00701520112013c02700a201d418a405180a2001c1238b7117de2dcc05d8b6e804f091c013800700f22de4053866b06360a140c38354811b2dec3c289a315be1f2a03ccb7b0a52091c03c8b7b0d222774544851916e22dec0038b6f01d22b745b9833f01760a7430f80370321022e5b780e905ae144c46d407f800e2dcc05d8b7080a32dbc5b98b19000d009e0048006800300043268b748003009c0018b6f01d6142419f83eb027a0c6c36689450486091409687c316f227743278051004e2dbc00087d501d60fac19f82190f8a2abc23d8ba080a31b84028837f008606a2028cb6f0146227a013c07916f90006028824900022dd401388a316fa1b1c505402780a2092447086cd10162dca000cb6f088a1ed40288b73004e2a3c3d58001073a2df2028c05116ea19345b9405180a221ac0018b7d0d8e1124298825680e70b4c06440638cb60422028ca3d00a21ecc3da807911ee2df2028cb6f07f62dca025cb7d152a016201bcb6f01d204f2018c30916ee185c1d640138136004a016c00513ce078c6d1402b965a24545b8887d14c2023200ac0e5025d00160028b728017091c5be82490476033c082400596f600ac018804b144e012c018802d001600dc00a822716e200140158dcd1b9608ac3f88b8b09ba01cc1c3806313ba293402889dd0a8a2b14560874b15da1cb459286b10bb22dd4435819912e10146257805109d501ce1a78b6e809700b40058037002a089c1c3800716e237346e5822b1716012c26e80730a8a12bc27586990d0e018c496407396e2001c01b802d01a202ec5b7406389460272025c31b01ba042a016c00b140e001a005c015044e0e1c015800716e237346e5822b04622b740058b79005a002c5b7803116e2217442b835f0382216c5bc8037002a089c003831b1b9a372c115823113962e2c05580bb0eaa000c124864f018619f44fe80b50966035c278807e805b2fbc30f8545016a12cc18b86990fb5002e0158b7115ba3adc01b8031000e00147a380410636372c6e6888b1b7237c4596800b1b461fc44ee8a530eda2b4c3fc8b6f1a620cfc0558c0d15ea000c4b1804b092638c434586ad0542018c0e08865014a24044be8e050bae24dc5018b2b05d63c1c78e802c80c72dc40a18bee806f00544e58b8b0d2214a45db403196fa1a4400a8a8d044d00560038b711b9a372c28d822b046201040da8037002a2dc401081b51b9a372c28d8063000e281c4ee810b0061018e3448b7916e21f4c4da8add000e29fc4aa83770fd213dc04b4015800e2ddc00a403796fa1a4401b806302161a245be8021026a025a031c00716ee005201bcb7d048e028418d89cb17162de418f8437051209ec01b80af059e1afc5ac403996fa091c31e82d480632dbc12d829c802b2dbc09f811e800b001c07b83eb16f618f4002810d01be03b403c8b7d00722774018802b000e0c6c5b88dcd1b9608ac1188b8b044e1b3c26e838717de151456e84b309a2036c3438a0116ea2c245928b2b0ca2027c07c8ac30b0a2bb40dc8478800b00ac018807916fa2dc400281dd17dd) (ReplayFast.packedGroup 6 0x92403c86bb17da018402b8b7b0d0216bc2bf86d5074208940198603014e181414d8378800b001c074803d009200145bb8b7300ce003c006801505ae236a00acb7716f62dc430e838507fa255c023400f800e00145bb8b730116144c003801d000a2dcc19f80e90bd22dea006c5190a1a2a22002cb7316e2001c0068b75009200f400c80751f12003c75b80091be200140018e050e1e2b7401f8db901f600ac388868b000238c435682a1003e02ec124807900ca011c59d8a21115e27ec02789df1e6611ac01380150062368a00ac0071d6e158456e8071067e03a401b8015024a013c1f5806b003606a413b84b300b6122403187af160d00565bd801504ee016c48580391e8e2c1c26b861d1635007e007800d009236e4387810105f22bb400f80211b460cf2010c007001e2dd40068049007e00047188005001237c406c8e0515522b7403e81010636194c0128249006a1c5c3838021132e3c1c3768983030e1f042f1401f96ea386c70e88ef003d0096007800d009200047188b75007a000c032802115ba013a010ceb701f600246f88e0500561a2c35682a100e227ac2b0802502022dd401e80751f1201ac00d827700b6018c5838999008d007e5ba858f0a3a058a00cc001000e003c75b8e31001a2dc407d82d1001237c40248e0500561ab415080e9141a2dd4001803d067e0c6c185824900ae012c3aa81cb16f61bac0108db9005a3e2456e870f1052111c6d1801f00e20014529839b02c62aa406c865313d61584012805916ea000c00c804280b33c1c035801b04ee016c0318b070e92143446d82ad05ad013e78385651406010e38f897c8043001c19f804901d20c6c000830b010202da00fc0070636090c0e38310801f001c0008b7b0c7a007c02281cb001e007c006804900fe2dc40408bee801f1454007401f80922dec05b8081000e09145f680c0801f001c3a28013034900365b9800700020124529800d01d200f40e6833f179e2e5c021801f053a00dc0d48367004100360068b73000e075400080e9067e0f9c2f0800703aa018408b80e6801b2dcc0038011001e003419f889e8093001c0248017009e00041248bdd008a2dca027c03d00922dd4001801700821b340344049800e005c0008bcf16e50086010801d16f617340694043800e00f418d800b061d00f65b9804d002e010c0038001009a2de400b81cd0cfa01645ed803d000e2dbc01b80450352097c30c403d800e01345bc867d00b22f6c01e81a9006d00f60038009009a2de418d898300b2029c33e82830212013c409804906da13343a28646803f14642848a48802b0054089801e807300f403181571e0d00de01b800680031e84000401b8166017c0ad80388033006c00c400180360002042c01b0135020e00d80828007006c00140818036050c5be405b8036016a03ec01b01b501ee00d810280f3006c0664077803602ba03ac01b0e5501ce00d80a880df006c4b140698036028a032c01b0bad017600d86b080b3006c5e540578036175a01ac01b0069014600d8096809b006c04a404b8036245a020c5db00372dcc00d8b7a8073041c0918b78806334c46f88af51552194c43e8a610a3d00be42d8b70804f11ac0a240258b62013200fcf1d01ca044200dc01b02be14a433586910139006e0038b6f048e00e40e58044803327e450185d6802f006400d8b71004a3d1c5b980411be203e46dc80271b46043c0188099003e124c03a809b1c621ab4002801701b200bc07f402596e6009c5b88b7b0d3e0092013c05700a2368c0f18e05017a001c002802700362dc400f8e30804f281c6d181e303c2006c00c8ecb16ee012c7c48b71000e3c245bc8eb700e20b445518b731b721a6c4f384930d5a283c16280270162048c7a3827709ce01a4090801f00b60ddc0ab86e306a2037c26988d516dd015e028801b16e2015c00f8e3080af36e47028b751b46078c003800513ce1c445038da303c600144f380191d962dc475b877f01c20262028c0091be1006e0288b73000e006c01bcb6f067e00da028cb79000e10dc0bf401996e22dcc00c8b75006215142e540318476001c5f780bb16dd00be0258f891e122de405c80311e3a3adc20f8150803300bc00c8b7316e22b740258b790cfa001c053871f14b6035402880750136028c5d1826715de2f2c0188a150a92060456181a310a6067c11c819700b10146001800706362b7407680510f9e176c480833f16dd01462b98b7c805f001c5b8801906362dcc5bc80a709ce03dc0288b7300ba00640038b7101e201a45bc84e7014e01bc18d8b7315ba19f402b8a5b005e0c6c5bc80a702da06b404882d3068e0ddc371402f974606bc0328749005e03d440c405d866e2dd2028c0ed17de215c42e80a516ea021408684d308aa05fc090401f803e1d4200cc01916e6014400dcb79000e01f45b8867d02420ddc523401996e62dc456e8b790cfa001c0538019003601740288c0102421e2c1bb84370e4e034443d84f70232046c0404051800e11d4028406f86360422034c00716f210f40644065800e0c6c5bc80a70212072c039882880972dc45b9806515ae01e40348b750196012c5b74069800e0c6c56080a514fd01960328b7b048e035a032c43716f101465bc80a706360424164817e804f3c245bc8b7b1f360f24013401f813601d400f404f809e))) (q (ReplayFast.packedGroup 4 0x2dc426981cf0396071c5f781330a8a2dbc11f8335034900260038003000200145bc823b06362dcc0b8897900ed00160018b73047600145bd859f16dd0016003800300020024053823b06360a34149800501e60c940e58b72800b001c001823b0012029c18d828d05260a5414b800b000e000c0048005002e013418d80a7021208ec049808f034a0db40068501097a116423e8491092e200c50e400d800e000c5b78009047612d433e80a708d20c7c12d847c8017001c0748b6e800b000c0038001088a2dba001cb6f000e001401e800906362dd4001800d16f2005c0538b7b0cfa021c0448055001601e40c489a2801b001c0078249000200342a2815316e61f3c022400d801a0014007807316ea2dec2d7803d00221a0402e808502562dcc5b8818f15ba187c1b24011800e0024002800f04922dd4037831b007a021c0368051011a2dca007cb75001a00f40018081008100365b98005007a2dd403a8183001a01ec0418b7b0a8a1a042d7802f0afe2b7c30f8784801b001c006824500250036003800907f600145ba803d00ea060c19f802301d20c6c001800d000e00145ba803d00ea060c001800f00220fec00281cf16e2190c4ae8b7b0b5e063c3758364801f0114124807900ae2dec3408b710b5e2fc401d841a801b20a40228755172e) (q (ReplayFast.packedGroup 1 0x2de4085800b001201345448b6f0a320cec419847d110a00a45b981cf040a08045b880530a8a2fba005c0070006000411d80f700122dcc19c88bd064a) (ReplayFast.packedGroup 0 0x1c0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008002400000040006000000000000020008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008002400000040006000000000000020008000000820100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008002400000040006000000000000020008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 157, 158, 174, 202, 205, 219, 230, 235, 250] 0x400084008002400000040006000000000000020008000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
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
    exact (j9.mp hpred)
