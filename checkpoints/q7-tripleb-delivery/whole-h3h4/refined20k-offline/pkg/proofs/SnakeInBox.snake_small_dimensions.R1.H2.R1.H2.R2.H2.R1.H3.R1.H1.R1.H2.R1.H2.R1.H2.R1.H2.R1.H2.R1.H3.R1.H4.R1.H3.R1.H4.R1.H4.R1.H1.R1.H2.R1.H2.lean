import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e634c59873)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba16c2684b)) (.fork (leaf 0x1762bc568ab) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19231c62889)) (.fork (leaf 0xd619431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x5d03a)) (.fork (leaf 0x17e2844f81f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b472865)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb6565234)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c578a7)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e234466851)) (.fork (leaf 0x1d21c434865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1b61742d84b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c436831) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3446688d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf21642b855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xe61ac31823) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xba56d236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1131a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xca58d240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee35c5b897)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xce18c23827) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba1540e815)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239c72869)) (.fork (leaf 0x11e23445883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x16a2944a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842e851) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3544a855)) (.fork (leaf 0xda1ac3282d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x140850))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd1d9c336)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124898))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a62cc49883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x1762b45588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x79072)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43b869) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb8569236)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xc21742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e47b8b9)) (.fork (leaf 0x13e2744d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec578ab)) (leaf 0x1de2fc5788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b616c2981b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227448821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19224444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc78881)) (.fork (leaf 0x17a2844e895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x11318f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x122894)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6985b)) (.fork (leaf 0xde19c2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac32863)) (.fork (leaf 0x1622b45582d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1a23346584d)) (.fork (leaf 0xea19431845) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x12622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbd5732e4)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c632c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee39c6b8c7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e635469853)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x130830))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e27c4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742d855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233464851)) (.fork (leaf 0xde19c23827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c62cc51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15623c45883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc4d82302)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae324638c3)) (.fork (leaf 0xe619c32863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x87)) (.fork (leaf 0x14227c4b88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4561234)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x106605262))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1942a845)) (.fork (leaf 0x1d22c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1a224446889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x123896)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10a16d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232463889)) (.fork (leaf 0xe619431843) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x72064)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea39462865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11b806)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d439855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21e434865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822f45689d)) (.fork (leaf 0xbe16c2581b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc4087f)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3344684d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x19222424809)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13224444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1d239c728e3)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e635c69853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x11018f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x17a2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63746d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x10f1ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12c828))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19631c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1da394668c5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3345686d)) (.fork (leaf 0x13e2444788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcb58f240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec4e89b)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1bc33827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23a473869)) (.fork (leaf 0x15623445883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xee1cc33837) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb355f2bc)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b235c4b857)) (.fork (leaf 0xfa1b43584d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21642b855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb956b236)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b452825) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2d44e895)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x1141a1) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c728c9)) (.fork (leaf 0x19226444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023fc60881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea394718c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb155b2b4)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b435865) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a453889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x12223c46889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd159b244)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1b634c6585b)) (.fork (leaf 0x108a0f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346588d)) (.fork (leaf 0xea1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18622c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1141fb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x114a27)) (.fork (leaf 0x13e23c4580f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d239c64869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11f88e)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5702e)) (.fork (leaf 0x14227c4781f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239462865)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb5563234)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfa1b43282d) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xde19c27847)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd4da2246)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee35c4b857)) (.fork (leaf 0x10216d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a232463889)) (.fork (leaf 0x1c61ac32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6704e)) (.fork (leaf 0x1be2844f81f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d439865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432849) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b61742d81b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021c428831) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f44087d)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x15222414809)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xced96242)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xb215c2a819) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x133836))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1b23542c855)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61cc35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021fc3b86f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0x128820))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0xea1cc2a835) (leaf 0x115623444))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1b635469853)) (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x111197) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x14227c4e89b)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ce19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13623445883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10218428821) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xee1cc33857) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd259d338)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba16c2a853)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742a84d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17627c4e89b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ae35469893)) (.fork (leaf 0xde1b435863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da3345688d)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x10aa13) (leaf 0x1298a2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c51863)) (.fork (leaf 0xf21dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb0d5a2b2)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63dc79873)) (.fork (leaf 0x11518f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd0d9a244)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xf21642b819) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1cc32863)) (.fork (leaf 0x15a2ac5288d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba334658c5)) (.fork (leaf 0xca18c22825) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3a473867)) (.fork (leaf 0x14622c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ba36c668cb)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d84d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da394568a5)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234466891)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11f80e)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce324638c3)) (.fork (leaf 0xce19431843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x5602c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394628a5)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb4d62234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43284d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22e454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16228448889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd45a1246)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x124818))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x102145) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d232463889)) (.fork (leaf 0xe619431823) (leaf 0x12b826))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43b875) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x112a23)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b617c2d81b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2b44e88d)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15224444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1722d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc7e881)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc728e3)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122814)) (leaf 0x1f62f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21642b819) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20238440861)) (.fork (leaf 0x1161ab) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b63346588b)) (.fork (leaf 0x101163) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x2022043c841) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbcd722e2)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2582b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e23bc738af)) (.fork (leaf 0x15e2444788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec4f89b)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13623c45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca33462845)) (.fork (leaf 0xd619c32863) (leaf 0x12a824))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11a804)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1b43582d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda19426845)) (.fork (leaf 0x1722c454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16224446889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x123816)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xb215c2a849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63746d8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762bc5588b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d234464889)) (.fork (leaf 0xe61ac31843) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4781f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045e8b1)) (.fork (leaf 0xc217c2d84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1b43582b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7a0d416825)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d89d)) (.fork (leaf 0xe618c29833) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba3544e895)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x15629451883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1922a444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32462845)) (.fork (leaf 0x1021842e859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f470881)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1dc39857) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1aa3144a855)) (.fork (leaf 0xda1ac3284d) (leaf 0x131832))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd1d9c244)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c436851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3346584d)) (.fork (leaf 0xda19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12222408809)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce39471863)) (.fork (leaf 0xea1942a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4688b1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742d855) (leaf 0x12789e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13583a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc578a7)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2444688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5b036)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239452865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb5d64234)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be35c4b857)) (.fork (leaf 0xda1942682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd55a3246)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xed6483849e87670ecc1da82be896328bc43e89b7133d127e48482de893b0cd415f449b8dbe25a435d449994fa1d645a08752892f21c44d6898c892b0ec41d782be8927120c4b28a8488f70e7c1cd82be87470e941d182be88e70dcc1bc82dc88e33c44790433386663632237c3331b1511b61998d8888d70ccc6c3445f86663612182c305194111361828c9e88970c1464e4447860a326a222c30519310c261848c9288770c2464844278612323a20ec3091919106e1848c8a86170c2c63a4419861631ca20bc30b18e10ff61858c6e87ef0c2c63643f5801631921f9c34f18210fbe1a78c0e87db0d3c60643eb869e302a1f4c32117dd0c9e1938bde87cf0c9c5ee432986522f421a8c329179d0c765e08351063a2eca1f2c351175d0f8e04b83d588c603f21e7c32f09c50f2651b8a02878f233c46c845908550f063308a5710210dfe1d582be86c72a0c286831906c90d863ad86c50e4d0d7e43689ad11250d76171861711a2182a1accd9f1b420c6e18d8a82866736040008d82864b1f343e787d10fa60b7c45d88bf15290c8e0e68a7c82b329dc3738158805b03f40168102863f2f9c0438be8861731a41728c6a8613321c64486e6860f31dc5698c788317328c652817d82fa062c53d870514f90c1664a82e9192d032e32c80cb150103b662a8c53159630aa073c0e7187d002e0058c4f187e04cc0058349069e313c0768c011822308c005834f0642313c0768c51186e30e46158c1f181e0d645ff4133982a2b2460b40ed987e2fdc55d8bf880170d74076834f18260d24602833317ea0c9c5f28133060e0c24185831f060a002c78f8f1d16e9002e0058b82860b0c145c8431f86462e6a185c31f17510c261858bb8860f0c1c5e44133864a2f5a076c34f06920c841938329184e30a460a8c17182230046018bf717e22f7c5e880ed063a0c245d88bb3175a2e840998b9e81db2f040768bba86bb0d3c1a48321187630f4615835318463044601835997de2f9c5598be886a730ac60a8ac3182d0d461a88b9d05c22e7a1a8c30917410d3e60382e718110d26190833317e50c861a4834f06420c741848bc3178a2ef45d88bb3175a2e840968b9e869f0ca45e94349864e2f82199c33306520c945ea4333864e2f8a194cbcb00062f32193cbd905c62f6a192c30706422f1a183c30b060e2eda185c31f06162e9a18fc323063e2e62191c323064a3c7478d8b72864b002c5c04323860a2e3a190c307063a2ed2183c30b060e2e92185c31f06162e5a18fc31f06423c6c78c8b708643002c5bf431f860a2e3218ec30706122e8a183c30b060e2e52185c30b063a3c6478b8b6e863b002c5be430b860a2e2a184c30717260c241858f151e262daa185c00b16f10c261828b86860f0c1c1848f171e2a2db2184c00b16f50c1e5c4830594ee2e12005ca7316ed00260048b2500150bd60048b2300150bbe0048b2100150bb60048b1f00150bae0048b170015001e0048af3001500160028aa5000d0ba60028aa3000d0b9e0028aa1000d000e0028a9f000d00060008a9d00050b960008a9b00050b8e0008a9900050b860008a9700050b7e53c8a7515210b7653b8a73151d0b6e53a8a7915190afe5398a7715150aee0058a7100110ae60058a6d00110ade531800a855f298400542759492002a139c891000d0996447800684c7222c00342619112001a12fc887000d0976442800684b7220c00342519102001a124c85b0005091e42c8002846b215c001423390aa000a117c851000508b6426800a84571bec00342298df2001a113c6f7000d087e37a8006840b1bcc00341f78de2001a0f9c6ef000d07b6376800683d71bac00341e78dd2001a0f2c6b10005072e35780028393191400341c78c86001a0e2c641000d070e31f8006838318f400341bf8c72001a0dec637000d06ee31a80068367181c00141a38c0a000a0cac6030005061e2ff8006830717f400341698bf6001a0b3c5f9000d05962fa800682c717cc00341618be2001a0afc5ef000d05762f6800682af16ec00141538b72000a0a3c5b7000504ce2d98002825b16c4001412b800e16bc0024129800e16b40024127800e16ac0024125800e16a40024123800e169c0024121800e1694002411f8006168c00041198006168400041178006167c000411180061674000410f8006166c000410b8006166400040fb8b160022077c589001103ae2c3800881c7148c00440e18a42002206fc4730011036e238800881b30c9400240d386420012059c31f000902b618e800481570bb400040a985d60002053c2e900010296173800081470b7c00440a185b6002204fc165000902760b180048137057c002408b82ba001203fc12d000101d6094800080e7049c0004071824a0002037c11f000101b6056800480d702ac002406981520012033c0a700090196051800480c7027c0024061813a0012029c09b0009014603a8000809b01cc000404980de0012023c06d000901060348004807b019c002402f80ca0012016c061000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b642dc85691366274c4ea8a8709b6124c4ce861d0cde193421740378056116402080250c2e0db429a8a8306d2276c0198039004e00bc07b81050b0e00a401a8a7b0536000c01b89c713a6275454384db0a22124c2f682df0636161c31585870c3a175454082c5052918ae4d389b70c561a6434d8a950bc610ba315c29b0cde19342174037806a00a40178027004a00cc01c80f70056000c22c81050c2e29ec14d85870bda0b7c01b45e392a2178a311ccdf19e909c669482711a5500de01b80250056010422c853515060da44ed8039004e161c2ef836d063616e437145ed8bda162230ec6990d36178230bca7d08b2010401580250bde2a1a307c31906e118365408701101d182654384890a1a1632303c9db0b5107960d181e505b5181642186290f22168a301c87f05b517f6306853e838b07140e1866a898b0a4c5404205898a2a4a0f3ca7b03ce08143e345f58d821aea2f1c8470bc516a62d48a868bbb19e4342866e8b53136458c84dc8b1b13645434565946e12fc4d042ed9d920bb4765429b903e20b414d8a810a432bac14944158d820b6a1f8ca810586164a1e0c87f13390b2671d84151c79093674d8e9d137a26fc16f40f7805e01040158025004e0b8455c85f501322a0c1b6853506d2276c18d824d006a29ec014802701ee207c41685fd150103de0138025005e2ae4301802b005200d453d80f7150e275426d8493150601041b4851113a6271c1b68535063617d44ed85210066161c01c8003059200ac014803514f603dc54389d509b6124c4e989c715720104012836d0a6a0c6c2fa8a8306d2276c29080270066161c01c80030e0220ec2ea81c10d321a6c2f0899d0db20f0416f42c995020a541f8842b0c9a19bc0e086990d3617844ce89a70db20b7c4db8a9514a225441648a64849b18142c640f780562ae4020802506da14d418d85f515060da44ed8099005e009c17085a900562ae4020802506da17d42908027006600dc2c380f7006a29ec0178039000600a41708603049a009c012802f1572180c01580410bea0db429080330b0e00d453d80390006207c38085d5107607dc0e082df078109365408295049a091414983f1105a10ac2bc85dd0c9a19bc0a1823d038215922d4c6050b19166e40f859a8acb29ec2af8565150a256436382df0bbe21b44c943c1863600ac01382e10022181c1e087950b4e12fc2d4460787e210aa302c843108a0402301cab7020117fe5038b53141917f614d824d052517762c386190bba10be2178b0b0855148604c8027005600cc55c85f5006a29ec0178041007200a401282e10a422adc4228a8306da14d41b489db063616322ccc599150d16363718a390b4616344ce45fb9c2a389a2fcce6d05d639ba2f5ceeb0bd517d62fa8a868bef0b2c08045f5804a00ac0208ab90bde29f22f9c3a9085517b60e0866f0c9a17b22f8ca810cae295c40545ef950614541b445ed872210aa177c2ef1de917ae1778ef28bd326ac4d48a948bcf193433745e58dfe1b7c28545e394a229922f0ca33145a2a522efc26304ca229a2eec6130af90a56540829515ce15122eac81f0c9619ba2ddc25104b6229a181c30310ee2a120fbca7b0e4a07dc39145698ad229ea2dcc99f16d2268a102c227040a1c820f3c1e714f516de323860a8ad308a410f87208a7b15a429e859b0b1116d63bd86ba8b4329042d045b387ba2be41ef45b194fa145426845af94f61ccc39e87248b5b3b7c2b08ee08b57080c2a042ef9dde0bbc77845a9912a239c42f885c83d71b8c4ce41e783ce07ac39045a78f2a1e4c16d45a5897e280a2d1ca390b431b8c3df454b91c6152a2cfc80916a6203a13ac59d0f7e09d451a8a948b171e443c782da8a7b207c325866c81ef03dc543453b8ca219b207bc53d004e00cc01c8035010e00ac2c580f70a762a0416586e314f9164e54082170a8915a649b85688a7729ec40f853a8b1700cc043803514f600bc01c8029005600940138ab90a43161c2c5881f0a41152e47082da83af075c53e453d8a7a009c0128029006600e4017803514f6021c55c802b0b0e162c2a58097108a026402082e10b2516763e48b510f81166e540882d04160a4a2ccc9cd13aa2a1423e84da8b2f1d3c5a287508b272a0c1b1836d06d20c6c4ed8a39133a1efc2c6c791097d162e5408295020220b42c4c66d166619aa2c3c947126e10ba14dca81105a0a6a2beca7b0af21afc36282db05be225442f88a88af329ec3918b450e4114f62a580990066021c01a8a7b005e00e40158025004e207c04b84590a7a14822b4c947073a10b22a5ca7d0132152c55b82cb05b22a0429c454b8066021c01a8a7b005e00e4014802b004a009c1c884590a9604022aac81f093915464398a1b1315152e2158437162a1934336881f105a152614a8a808a8b0a44540453f91d21e44328860a8a7b211429c453b893a10ac585842e8a731e2c51c87be8a6f239c16d453595060db457e83688a4b2a0c4ed836886db0db4541452385de16320a1c1430d9a2a12290c49d020210bc32589470cd9127649b86570cd90cc6198832b057d0cee19d849c8a3f28ec3df450b85ca1e0c35f86ba8a0b2884502429b83fa0a6a27dc413081e0b72268c1d114f913365258a1913a6297a265ca0b16c6281a25fc96712d20b6a23cc4790a81127e4a4894d1529) (ReplayFast.packedGroup 6 0x18aa004c0090bc516de17185b68a7f0b8c29f436186c229ea1afc00506bd126e172849a8267098c13281330bbd113e2278a868f43101457f8406839b03041718093072e08240e6440388122ae420141ab8cde2cbc33a41a994f606a456781aa8bcb25a42f2459f8b3e2a02057c2e7015d1d663ac8a7c8eab1d5453e47578eae29f2394c72914f51e7e000885c8f3b2634542479b800a224a2c8c2f50b211e5e4058a808f03201c54042f180020bc2300c0030c010bae17589568947128c542412f85ca04ba23ac2eb08e91bf617486fc8ef30b8c03b476d85c200c20e9c1d314f912a62548a848943128454244a5894a2a12253c4a71509073e0e78a7c835f06bc53d4753835229ea0d2c1a514f506b60d68a7a89b7136c54344df89be2a1a26ec4dd150d1aee17286ba86cf0d9c54144e389c62a1a3a8c98f15091d3e4c88a848e431c8453d47278e4e29ea391c72314f51d364c98a848e930bd452f436f86de2a0a3a1c36515051cf60048a648e772034540471393122a1214bc29715010a6614c8a808ba70b8c3054595901e2a0220bc80915010fb64028a80865300242ca413396b622b2022c0450ba629ea05cc417017231740768c5318aa317c34e8c3f188630bc1948c150196305a05cc71307da30fc099871301720ca46188c1907d61ad418f83e706a21bac1f28bab154e2eb2099cc2b185e04cc19440b9982a02e460b473983fa1cde162829c8e672a044038b491015069e0d38a7a868f0cfc1a382be8e5f28e43c5869e8e5b031c06182be82a329f40c28151064517562e685d48e4b29f40a581db03ad1c76168805701f91c6e66c876319b515462a88a848e33120415f471780121652270c4e1150d1bae3758bbe87db0fb462345ad8b5a3b9238ac5ad1dc51c4e1f68c48863f0c7c5f546b58d6a2fea385c17702fe0dfa382c75114f91bee06682090ded1be611f8ad504850dee6f8837b1be51bde171839f03991a4669487d51a55119e16784670d2203fa37ac02d05b91bce3b481f905be001416e46f19ace0b3c6b246ef9a6e34a46958aee8ddb026404a87be8ccf10ac56084348b7b206440345178a2e2a0a26cc0c9053907560ea8a7c889f138458184d887eb2a14180855f09450fa654283010a9a128a1b5c439089e10d21a9c51502e2139216cc5c511510b3e16782d9107e29f2167c2cf15010d3e53e86e30c1d0d260bd84c4864305940c188a686170dac5414309950a11f427784a282870b842de41418282050c53d43078db61f3c3e1430591a2233416d418b82022ae408340e78822103454940e59be20e2c6f9400b860e1bb41828309064e321418583e90316002c1908349069e31946298c67182a0d4c0728c1718aa199c5f440e597de300c0738c1518a603945fb40e798222ffc6078c25186e039c625418b8316307c1fa80ed18650fa61fa80ed07d230dc626800b18cd1bb60c08cae860f330c66086ed19620c1c65946ed864e320421d844d08330604656432788321bb41f68c4d064e0fa461c46ed98c60fb46238c3f18c231545668c5287db0c9c61a8c3306a60ca618e8c1a864f0c740c58c20863b0fb437686ef064e0ca4375831c8ddf0c7c5f646ed8d6a2ff2375cbbb00be2ef2003cd73000e35d2374cdad000a36ba372ca831b760d146de46d19cca119c73146cf8d9e2a1475b89cf1d691b3e75a84f31d6d16b62d68ee1143e3b7a2d6c5ad15090fce78082f51e050fbe78480091e150fa60c58c2507e61ad41a48c0083170fbc0c5831f07d1062e35a8bfe8303328c0c08ca303162a043858ca4830329ec6528181150d1b3637188350f8d1ae669482851a551ade2c5836914051ad65fb809917f11ace6298c550d521a8c16f41d18dc620d429c41cd80fa01da045ca7d039a022c0e846b1926e173444a88a88d5f0c4419f82f08cc7233c33146ad8b8e1ca2355c6190f65130674d84c11d391a96542826504c22632324c6490b8216f20c3c18705bd1a8604782dc8d3f280c5af8a0a86ff0e9c1bf43cf950e14341e74693943e2a12069c3ff01a61012344c72514f51a0e54184630cff01641b2417d82fa1c2c540467d8d2e0b7a334c1ff04020afa331ca1b12b2283232cc821056a29ea274c4e909ea2a4a323ca8709f205dc26d4645956a0902321c26b0276090a148ca810426064416282908c83080403b463f950a13c423f84a28c7b124424782be8c7713ac27b8a928c7322e446182de85270a4c14e8af1102118de2a6847d0a8118d64c58a848c6709b416e46318d4a1a9c54a462b935e26ac4d489ad05be1a7c3508a948c2f3a6c4d88e9c89e713cc543460f8e9e29f22f6ca8709c22c1c26d405f80be2a0a2d5c5770b55124e24984da8b0f124c2c6453794fa2a0c2f785150b620d940e680b30a4b022c16e436991d214da0e2c7890f0e06ee44a82da81ef18143718a39097e2672017ca81103e00ba020c7db0fae2a5201cc50d0c1d00de54088370f16202a01ac81f100d00be54087010c9620ec2cf402b95ae074a014c1c50b3a06ec0de866a804f009422c802b008214d430b8459008200ac012852505c200a430b8027004a00bc07b8459020a181425f86e314720104015899d06360db2019c369150500a630b8027004a00bc07b8459020a00ac0198587006a00a401c8a7b00820a6c541836d0a6a0da44ed831b006e))) (q (ReplayFast.packedGroup 6 0x1f363e687d2929f2cac45748918f9e22424a1c6bb05b524f60be8a7a92770b2c07e47d38fa62a52497ce331c8924b65438341117d248e54082cb123f06242a2491b8a1a138a18ac31505e1164e1628592922f3a4c75049158da21ab417787bd083217ac22649118d961c82487c7d105bd24362188b050859242e37f870305b521264248a869213172445588a30306241e59686729207184c2e9421f8c6a087c3a648fd9502151456d82968b7f16fc0a148fb845607cc3e348f19152059c45848ef8b921a5c33948ed950e05ec475ca8709e217b2472c4f106a522fe45f8a8691b317344e688a891a7141c27248cd9282173430f88270cd9231e54381890b1922fe0c488bb8a2a1632447c6e30c5e29043df4693903e223a2b1c5630d2522e606482c501f9228e0c181670cdd227e34a86190ce1216e542884f10b5095654284f914f61b2c4e8874e849f093c12a8322817b02ec05e82be91330b6c43b8142912715cc2c18a0291231b6c3e3488f8e022042446c51709b9222e53d875315a206ba444c2ff081e0f82443c71102f60fb2442c3ed168e1e5a441c211041e1f6a440c5c30285196632c82a30f2d21de387870d05b521d64248a7d10e31c4426d486f82ee0afa435c5e3109e171c0d5486988b202dc21b48638e121c1c16d48618b8a050a414c72d105117d638385f490bb186c34a867090b72a143a6874f10da1b2416f485992b6257416d485790ce1e7a42ac18902e229ec40c817d0b29214e31287d110a31f245a187c48b0b15dc2c28a02909f26b44d782de909b06240b88a7b02fa00d2425c209040e1f6a015ca7d005613422b0c5530ac22812424c4db15be138a38cc47f0e31211e17b82f084370c5c17842198436086415f483385f60bc2409c83310261e5a422c1db03be13ea0d2c1a515b2069a41fc1db03be0b72418c0c91053116421b4487890e20862a685408ac3287c2b08a84902b0ad415180368fb70d2c1a682be848f25844b182da846708cc123899c8493092411a899c8fab0b2472244cd95021c3c33283ec879f13bc5438477079d0bd649a82f5105213323d6c4ef065e137a3d3ce1b1c611e0e70d8e2c8de737dc7064007800e3782378cdcd1bc11b966e68de688bf117c37246eb9a5e3512374cd2f1a951b3e2d68d188d6b340c68c46af9a06347a222c44519e906060c08cd08bfb32dc668441d8302332a1f3ccb719950d661ac86f11bf10d6600386e91bc5001e1ac83e7083a001c6cb435986b2373a1f3c5fd07ce1eb46ae45fd8b7a1e9c6a345bd8b6a1e0c69845b58b5a1bac68d45ad8b5a1b3c68245ad888a1ad467b444588361114670441b8302106c666418187ee060465c433183122a040b8818f0b7a29ea018c00f001a0b8402c83310061163e3b281f10de51476386895d05ca1b7c36185b48a070b8c31085fc871f14741c744718b1e140a18ec31d0fb50d4618e8c4306a21abc62d43f7863a0fdc2388c4485db0bb42d646d18da21f52407ce971d4d203674b8ea4901739fc74648099cfe3a2a403ce5508d9200e71c8e46900338dc72347fd9c2a38a23fdcded1c051fe66f78e048fe7112c6ec43339aa20cca3f8cd5306651fbe6938d3a8fdb349469d47e79a4e34f23f2ccfd1a1d002e0058cec8fbf002c67547db98860fda18ec7db063a30723edcc1918610fbe77c83ee889b3bdc1f7443b9df23bf220ccef71df902e605c8cd487cb02e4669400b8172002c66b432787ca32ea05cc7db0832113421d80b9064e320a3edc3e5197d1f5e1f28cbc87df3bec1f742ef9dda0bba2d6cedd0b591f5676d85ac8e2b3b6438a47bd9dae1c52176ceb305d91b4675882ec8d5b3abc356446f9d5a11ba236ce6108d911ae72f846a8bf339742fc86d11ccd17e62fc8e708de3377c374c3591b95112e6ce844a888f366c22344279b32109a372cd9508390d6600386e50dd2364c1ac8da28dd31ba46d846e58dca36fa199cd6306650ff66b083fc87d7357c1f5445f9ab60f9a003c7ad08be001c6ac86f11ad1001e0038d768f5b350c3d3cd2d0f07345c375cd010d9f33cc35accdd088b332420dc18119690fde62c835083031abc0c08445083631ec62b83f68303060465346af988211c660c8c2c863f2eb418f43f397560c7a1f7c47107de0fcc78343ef87de3c3a238c4710d5e0fcc78246af87de3c32176c2ed1d8e1b3c75e42ed85da3b42356c6ad1d8a1b3c75d46ad85da3b3a237c46f1d861b3c75c446f85da3b32236c46d0da239aa236c5f91ce911ae23586d11cd111ae2fc8e728897112c23583591b5511ae3748db888971b946e34447888e112c1ac8da888971ba46db44478dca3712213c427088e0d646d344478dd236d2213c6e51b85107620e842706b23692213c6e91b6510763728dc086670ccc20e86f11ae110760038d7e87fb11bc1fe86f11add0ff60038d7c87d711b41f586f11ad90fae0038d7a87cf11ac1f386f11ad50f9e0038d7887cb0f9422580b918fe109a1f2c18119550d461a88447083a0ff463e4351830232a218fc3eb0d6a0c7c1f3835107ca1baa241c48312be2a12320cebf0a2e3b02308c9630d861e0c35d460b85c60244320407b85c61844305407785c601ec03b464980021aba322ca7b0ebe1ab2321c26b02761914321463185c219222fac2e50be918ae171809500ed178e4d489ab0c62) (q (ReplayFast.packedGroup 6 0x2c8e0298063047d2c865378e4d0bf117de40f838880db01742fb406780ce01b411f406980ca01a411f4b1f8ce22c9c33949958ebe265220bcc550226314a1c4c417169e1e021c2c38507122a4a58dc46300ba041258bca810e0220d439d4a2d950e13e451641bb912e06ea516c4df145a1c4453e4b1580ba29f2589ca7d03122b92417ca81105e205c3cb4b1195020fb459a873a961f1f1459f87c28eeb1dd43168902961b0b140814afd8ca2184c3ba8afc82eb05d40bc82be868b0d145414b0b94f617344168722960b344c3488d1d1a6528c653d85cd146118ce06687da84d709ac3194b03873a2c062a9854095ff18b43c8851e91bf236c46f82da95fb237c31685d2923f13b448f46ef9a721bbc6898d1c95f70e542bb863695f3256442789a495ef2a0c1858afb006520ce188839310652bd64138af08437122c10d41438e0617040a14af39322257c16f4af1926e173433746318e0618c2260c0c115d9081674d8e9d09820812546c4bf15192bb604987789547131c16e89bd15452bae5368e8695cb1454191481d903a27243a44adb810e08f256bcaf507b91eb628a87ac957f03f455f80fe8ccb2a043328aae95a70a145494ad18636100a566c32f150500d6540886300692abe088810b155e2a02565c8370f7d2b2602e85ee95532aa45424ac386360c64560c9a71682268255dc09708092a7653e8a9d15732a0c53e80550a2a00cc02485b0956f2a1450d895915512ace40d861f0cd92a465488a80956300cc1b6851706362672557c81910c61e02554c79d16761d32553c78b1472283a552c099012e0742551c00305bd2a8643f879e92c3258442b4a9f94fa074c55481d4953b017429b4857912a215a54dca81059e1e2c44249e3950a0b6c12389e295330b3c3e34a9785a20c8a2aac5cd0aa92a4641a84cc951f2564546ca37141d2a2e2f88807059e1342544c10100c203f253fca391405234e27388d293cf251c1c8843483f30e4405f845513cd07c666c8cdb03e207e416e467d8d2a19f23a9c301150902760d3809d0ea5027e11d809f047d05260988149025d0c5e1c98317108d29e654284ef07e929de0348065047129d653d813f007e05e40d345a5947216921ebc3d716120f62539c3950aa60f62538c0c9019616524fbc24710ad245649f89451529201e540865714ae1cca3ebc64b0b290fce1f989148c8327dc403446f87e611ba2fcc9f70bf116f632087d688bf254422f442792a2109a18fc641063e16f46a5444792a2111a3f9c9510fe50f9632083e4864f19041934181863e19040c040b98c8202e2003c31f0c82254400346cf8c820c7c36745b58c820c7c2da4359863e19044a883591c19107618f8641083927f618f86410b7a3512222c641063e111220dc641063e106a1fbc641063e0fda076c641063e03b22d6c641063e16b468f47e580161f92368c3f30da10bb61f982ec8d5b0fcc356480b93fa202a404c9fd101111ae4fb846a88db27dc72b846c94df27f473d4a6d93fa39f2535c64f0ca60b6a534c9450e9100f60d3803d0359299e0be8a7b02f62a1a532c19103260afa52dca7b0c8a171c3af8a5a94c71154215423388c6040c080809300b20afa0abc7870f1229f441a86e304660b6c43b8157069d298646a88d705b5297e51c89b5943626d252eca7b0e52296e59d868894b3073c56f81d694932a1c28a818d0b19291e69482831a5529163c58a3b1405224e449878a947f28e437187c6946b315434e8c5286a338641648350900b2a043c58a81006e20dc5a3880494672564427874e9463209c3914a2f863e190420d8623088a1c6c663437789b62c7426e437586ea0ddc5494a2d950e13e40b884de944f37745418dff1c02287e1bd8de5142f37246e84a138f822d2c3df49ed88aa0e441ff47df8a2a2a1a005c6410fbe284c66289ff13da002a509c3e5001527fe4c58cb093fb2a1c73b84831cf1190663b814118f10fce3208a86863f0c7c2e883f293ef396c4a38e5893db0c9c05c49e982f61434272465f8cbe176c430487b8e3632ca01dca7b007613c409f81a6809f013c013876c861f0c3c207840290bf217c43d879e84bf097c4d249e7888210da4f1c8670c69278618c84550811277e34b85c911de2776596866e8c531a6434d8a948b6f18a42db49d7904e17342c449cf950206241658294920f273c279468594f62734365857889e713cc54242619156098445446798cf21a1448385dc93ab17442e6876d02f229ea4e9c31305e1059e0c181670cd5165e2cb8a7c84bf097c4ce45438ace150c2a049c5950e05ec4e0c4f109b526ee1a089b788aa199a4dac959140d253e4a788b093370e0416e499994f61d6c362836116561ca248fc4e715250b0e54082c3123d26563ad82de93273a4474f41ef99b207bc66d49919a521f74695455b8ab616421a8ce1f063b38bc72040ed863a03b41a8498f9ba237924c6ccd90ed6336a4c5ccd903c6336a4c4ca7d0db226941148756930f025c07e47e18fc20b7a4bdc4190899058653e834f0dc605824b6ccff1a0d089e53e86d70eae089c3e4496b94fa1b5c3e382270ead25962a7854092bf34a43f08d2a83db1f140f687be86870d0c19e82be8427084c10a82be92af0af42a44955840e082415f495399b21d9466d49519b1e0c0c6c8416182c21d5a3e9c09907fd) (ReplayFast.packedGroup 6 0x1cd412f4c1795d63a4a609c4fb07b521be54289ad0e990c26542830106111bae0bf886e88eb1bac22f4453950a0c04609444986ea039c229844908e9305654082c5164e23f2609c54d0951090e13582dd0106090a608ca85135a2aa255ec407157a1022607c25b04ca2b02606cc030e3629ec0f88417020d09ce54082c5019223f212ec25d04e62b02605c90709b93026541846300ba30221dbc3b7085530265418515065e1d0a603ca830a2a0d043a14c05926e251c21a43f787ee300e60a80cb182d09461288263158130065378de897ff1104218c0b708612ff641e89d90e79259623e83a912c928d63bd877d05b509e6239827906e90fde1fb80ed146a30fa5fdc5c3112e24dc4574bf9950e11f44764bf785c60b6a32fc8970cbd2fd6558845517c92d6627c84dc9347268c5ac89a497e7050409f8634876706140c683b297e305fc0bb83b2911f210c447404595020a8c540820b0691010e0228043115d14fe04c853e9103195444047a1882602343d04bef9502206c3994be995021dfc3994b9b812e1002590c3eb1a663522584ca8104162bba4a8c2cf147d10061ff8b0908010ff65f48a0286a30d44590430f89f60c3c202808d05b904de09b84a287d725441f5433392a21f9c69183331a6e1fcc6a687fb07fa17ec53788011bd219046ff880d1c262e6c1f9445f92a2117a5f6c95107f91fc64a887f097d72544199400792a2001a1acc95106b12fa65a68a0c80af031c02b876c961b025c58646118dba18420e2c89703892f9e27884de8b0715cc2c18a0a97cb10f41c8843697c7241c27882610b9a29ea5f0c9410b9a19b25efca211192281a5eec34117b714542d44505919e141254cc05d127525b609f82a312aa01f411d43b194ae2374501407784220ec4049807681df34dc377869112d903ae07780eb094d14862a4852115312ec62af823a8907120c54345db8bb62ec25ecca8709f205ec26d4227844e2cc44b5476f99b21dbc66d4bc3950e1c045e1887497af26745b2899e97ab210c37187ca933737c46f980e513352f4e543879d15ba18223acc7590eae017c28b874296570b3c57f47278e522cac3934bd18eba1d8424f4bcf800a0b7a5e6c241047a0ad4043866c979721c42f64bc994ae169c5474bc795021e2c5914bc5821e045c37f86c10dba2eba5e1c4f914f52f0652b8aa6977f09bc1348a9295572a0c1b78aab06152ef66f886391be52eee36287cf0eb61bf25dcca830a3201743a14bb78dc21aea5dac3ad140525466ab82b51aa902e64a880b915c6333a05cc0b919cd2b8e66c8cdb198e2b8c6624bb39c120eb47034bb18ca622025d7c24712850d76328835c975b2a14365887317571c4c5b2863490e3299c4388a80975320d40648a80974f0a8c064817b0e7120b6416858c974b0bfc2504ba387022a0a5d0c5170a1a26925cfc2cf052a20da591ca81106a1c441f6491b912e16fa3cec48912351976542879d16aa1d3a32dc0990636240423183fe8ba7196c32e82da83c32a0c02e845d0e8507760f081dd152501a630a85d280cf0b74135808300d2019c59180ae973b062414e402d88b200b25cdce231d4238cc7498e4516922baa5ccc39108aa2e32290ca810a4215225cbc45d068610ba5c6c32d1719164e2c98a80972b2a04151895509892196521857313391e7e43283050f3d2e4e1ca80e7080d2e4651c87771122243c3e34b8f94f61d6c3638726971b10f421a4b8b90ce23625c4ca7d10860d3a5c3c241156b2ad412147ef919e1fba5c2ca810192273a5c1cd2904fe34aa5c0c3df156a0f82577ca81098a2b1414c47ef9436202a3f3c7ef0fce34a46958d2115de344a5a8ca85143a18d25a0c931119e24aa0e0c66f038219b2536c011002e0dfc188845507fd202e5028b51141920266f888c11be51bd61bf845901a61bd2149c2930f0111b6236880a884f11b440443eb87d6109a1f2c3e519cd254605c8ce8901729b440545f994da3a22225c5f91c7e393a223c44712a2112c6ed4ab9888e375a537c4471ba917e62fc8a6e88d7394c2354ab1819a2d02416c517150d0ad615a882d14f514d629a8ab086cb2a0c4d289a113b60c6c1b24537957214da59fc123167d27de08c89f696ff083453f4b7d868e0afc38c8832946728cc5424b5b92822d6a3d6c7ad150d2a6e1658a9a8faf2a0441d87d68cbf1c0c32f40a7814e02941df840884ab13bc12a487590ea2a1a409c8131501274e50d89591409125e24b8a84866b0cfc4e94317866a122c18b46318bb618c24b0c8e712c12a8e2648aa296f711fc1c982fb0c91296652c8a7c8c57085406683ab0c5522164428a80879f0f3c54345fd8b7a17f25bbc61516ed2de61c884550632101a5bbc62d0a7d2dd61c9840a96e728dc5064b71820a2b1407f4b6f94f617342bc89cd120e2a1438c85ec96db28845044b6b947628225b0c48b091a0afa5aec83510ee20425a3c5070a222d1a5adc61f10e628ac4794b578cae20d43c58692936b232451b89b4969713bc26d49d38916274a5a4ce5108d52cfe59f8a84968f0a9c14f8a92968b17344544b43859e15125a0c0cf057d2cfe42786c90f392cee36186ba966b26b443e89a09667097c16f4b2f80b20412596c45d086d2c9e06080c5057d2c9643988d88c831904404410788361114311898b1989040e0818aab020d)))) (q (q (ReplayFast.packedGroup 6 0x2443bc44c982da13225f5cdc908bd2f061ca80e708092cce4ac8bc08de333fc68386af16651ae671a8e4483eb33640fa8cda88bf1b946248ddd0de109e667f85b508ea309c22f427784f209dc1ba40698c9e01a213dcd291a561ae413d4bc5996629ec23a845f12be163e2c78cd892db33643b28cda8be711542f946fd8d921bf2006c015001a25b23cfc895023e1e7a4f3c93713cd1fc608f878f1789111e3f8844697c72fac22347f38fe21fca21dcbeb0fe50bbe177843a88330bbc20c47fd98861ff25eecc431c492f266218e2287cb0f9462340b98172311a5cbcd4f17d92cfe6728c4495b70cb45fa4acb91ba2f222f5c0cb0bd527de6448a808507195c1414965840625922edc70f0bb51e763ce8a86910313bc5f1478997ba2a1a3c3c127167d044608889f68ee7326c54045f592ba1dca145c897110102c6065828a80ef02c403b41798f0e257437085f4806305e4018462d8f1218b441a85a093fb1cb456d8b968c1718bc56542eb8bc60bac2f443398bc6213c30d8c1a82df0ce40b7408980fa182a03cc0c3011201e222fc9fd08bd05be0b78c2e815f020c0574ca99a7e2baa64eca41106a327251ec8350ee2204239eca3d0e7910c61d48430994f34cc3744adb81221bda567c2b5159e2b6c33643eb800a09aa18fc31f07d51ce60648738994b190c2a980669947194432a82da99432a04151820b05310fce4008e330c8239145a48e8f150a3a0430b83f2876b0ed45ad4c9f8c461aba3e5c6b518a2188a237c90f0f950bb6356846f05d932763718a12863b0c742354c499bfa312264dc64b106e322264cc2cf0e75325e41a8b10992b1a446994433872210f421940f988b203e41ff4c9398aa04546294031818a00c2648c2cb05391ed648787b70f6a097a429c85311220b7a642c16902be1c12445c2e9133506be44581af028218d25d9c6b3000d05d60ba84c49237116455d443188b210c22fcc5f91d250a86150829c8ee71dcc48d4aa3985632cc6428623000a2eca0b2c1650cd926fe4df8aa2991f255414e4b33966609c469947cf88b21f3a204c39101ce1022646c72d1851322e6a68bec99131dc440d8796990f338c6224c85985632cc53d8623020e254c35945478a8e1502641c4fb0811163e2c78cda990337ec624462185a20f8a03dc62100f531fe1f3862298fb083c10882be91e70ea44db47cf81260ffa0e3c1c711e51b6e36d89af0d921f3c37e4c7b8e5a2bb263cc23d159e08fa63bc6231a1131d631186b48d4313ec35048099be237cc40488bd152931ce04a86fa98e337c41c08df298df1764382498982c22622636c81b17d12bce626800515e5314666c8cdb03e20b9c3b24b339a122cca53aca7b054629d2612c0050d652cce6898b051a3a3092350c409080a0c343504aeb9a920faa03cc0790ef10bc618882f09313262459949178186024c07e43f3901a2bac48b83f289930a8c1058c50898f131c26482dc98d717244554c0d875e086a59dce211c5e0b24720491b8dc22cea379cc0d057d175e2eb891a800f001c1ac86f318d30dec6e4454f8a9e2a124dec6f10de502862a280a1098920f643e89bc8e7b20f439e4b1795021e2c58b4c6782821ca2632c2c501921512398c7311329318e3718ba0895312a45424c618c8a0b7a4dec9bd133d248e54080c91245317e5408a3517dd317653d875b0d8a1ca2034c78900d1268e36c89bf1345316e064859298b329ec3af85c70d111e6e4de879a8e2b331438a8a7c82cb05943384c57841a1e2c26282a3150101a6316806898a30b2c26c4ac7856a0a8c2ca4715883a31422f5c657158d0bb617687150bd53146311887b020d313e173883e8b6f18542db4a33950a048c09386c914651d963b2876905bd3136694827f1a55312e09a812e983b0b9c16f4c03827e300a531c3ad119e298a025c58b141d009e013804a8eab057c3aa497b8caa170c336495782c20b7a3ddca810542255a3dcc7bb0f7226722f5c2ef0bd625ea606c4950c911ef63de85ea9807158c50d84a297970ad4151878097672f2c60641079796300c0834333976630741994a2f9796300c51743f3983a0fca379cbb30de50c7e6018bcb063d1ff65d987fc8bf72ecc2fd418198060602003cc031796001a367cc0317961b3a2dacc03179616d220ecc03083927f66018bcb13f911166018bcb0889106e601841a81db300c07646239796188a2d6cbcb180616b23f2cbcb0fc9002e5e5800b19fa3442177cc1d05dd17ae60e85ea98932ecc7084c47979633ea622cbcb19f1310e5d98e12988325042e8866c8097012c3b64c3d8cda1274065842a958f1174215442d885a2b1c21a4c3b88ba03242154c398db226bc4d14c378d5219aa61ac20d042e1cca487c7cf121d00c601f8030986700fc06380309863032c0648796985f00fc02b454f827e153c2514c2d8e5a10aa614c4590be50d665e58bb3180637741ac4c2784e2344a612cd3519fe1ad2611c395176909ee13d8a928dd31ba41f54c2194122d9c5da446188c20ca260fc8cf16d92ec609f8bb0983b3b9c5218ee88ddf348c3774ac995922a0a145c2cf05161e5a60dc671165219d2141c0cb08ba10ba13fc28304fe0b725e5ccef041a33c23c6ca8709f22122106c20d15021e3256ac483179512a62548ad5094930662888bbe92cb15dc4b247318e62) (q (ReplayFast.packedGroup 6 0x19844df4c4582fa1e22616c90709c526fe3b8883710a91d160c689be85031b9c3a2832284fb0a0413e82dc98071b043914b4f9d561ab2460c8c1152921ae4358aa8963f21ac2f1861b163d029628a845d03c210ac05280c315451f063e087c3169d241654286c7135e1d42301c60312090c2e0dd88d881b302b406c830a972b07cc11587c096e315bc5494b5982e22d6259dc20f04220d1a51ac819146a1e021a9c4f906a52cde05680d906cd2c760be858c9547145452489bf0b1927ce02a837915ed14c629889f3119e11f45428cb493e714c432b8a57068214542c6884d0f1514c61a089f3015214c424889da93e70d0428a858d030a0ecc22e842b0e5a02940f049db88ba30b24dfc185057d23f622a84369097233c1d689b68fd328245b48a048e771e0459b873a8fa7206c3e4c6570f011c2e4ac872e8d9334cc5cb46bb82461b2435d46978b921a5c33746cf8ca631120a3c3f7028d199e31787c480772a1c01d8515150518ce2e4866e8a2f295c60f44d78a2e2a1a25acdff0ff9129623a869104f10d3e13c86cf0d2211d205fca7b09e202fa0a3c5fd190d02fe53d82a3096900ee01d878b150e00ec1068a7b150205ec1518aee807700ec46b8a7b007602fc53e89db094a20d426b8633150a0d3c25b8483097e27cc0a383ed11da2a0a319c4d7017e29f44ed84a5106a14864ac84b689af29f4252870f00761c3453044bb88fa23aa25cca7d0dc60584254c7bf09521f1a19ec33d05e1129601d8a7b094a2a1a25bca3914fa1b8c2d18a3f02c212a60df84a8894b2a04151817b094912d609f81ac894b2a040648aef10960f1a250c95f0783291c2c742b193360b9c5de40bf8076232405f878b075a29f441a8459096d0aa61678ba911f902fe01d8a8714f62a040bd80c9078e0d2c1a684ba807729f453d803b05522a1c52086e3181a145c05f88350f1614e431686cd136a06fc54284f1078204fc15843c18e1e21dc25f83c0856329f43718a4102c2089c25482df090620f425240bf950e145c53d8a8102f602fc0648c56817f29ec4da82b1150205ec4da8a8509e2109452080bf09260d3425d42b1950229ec0bd8a8509e2109444780c90dc6290409f82a3172a0a540d38521069a0b3c01284930b4226945038099037e2a0c2b1845d09422dc453b89be85532a1c2868a8282931e2c50340bf8eee2f7a01dca87181a02fc0a4803b0a2e29f43718a39106a1e2c3668539037e29ec52f8a8509e20aa44a082b1095229ec542813f09e2120c2af84a28953269412f88fb05bd0ac653e88350dc6172464281610ffe1fa433740bf94f62a1c540817b181a02fc2788a8514be032462b40bf94f62a1c540817b017e032462b40bf950e052453d8a8102f6303428b82b1150a1094151813f034e00f40d680c9150a04fc54082a302f628e453e86e3052a2e5429082cf069a00942d18493013206fc4d2825f140e1d94115856314421c1416f84a10bb2131c5418a77017d0ac653d8a8102f6297c0648c56817f118c082403b950e303453d80bf0f16297c54284f10552295c2548a7b150e303405f878b14be2a1427882a914ae0ac401d8a830bda26ec1d587188953135c38584590ccd0aa63c58a5f150a28e43978a090906300a05fca7b150e2a040bd8c0d017e315c52f8a8509e2109453d8a81055205ec01d8b94884b0d2c23f84da82932a1c53d84a9150205ec606814909e20a8c212820d15dd109652f8a8482932a1c2548a7b150205ec58e84db069a0d2c1c88a7b150205ec58e82a3172a25543198425026a052465c803d097212d464144bb95020a8c4aa8aee896f12ec2d184b70fa512b661f8aa289532a1c58e8a7b09522a1c606878b14bd12a654284f1095a12a2235c46b06b22cea1f7c6250f910bbe17783ee99432a0440d86571911303653d84d3150a11f4278854e95770ea455d44d3950e134c28a8a8289a732845438c0d09a612442478c8c999b080c5814ccb8dd21a42606c5ab181932ae37584da9577116455d4c0d994230342208430981b2a1c53e851714f630343718a1b12b228e44d28ac5106a2a9c0e8878b149a294c51f85e3037e2be42e481610ffe32aa606ca87181a220c2b98b0299930d2c63d87da981b2a1c6508573181a32341078b029987390423543f195022ac41f849c3938626a43a64cc1967611aa4c8c9910d6532fe05b8b2c997b21dc2eb4cbb957237a2445c88b17792bb6248863d092a2bb2379c63d0de5250e43b894296632cc43e44cb982ee312a42bc85910ae0b6a65bc72d165932866508cb594362cca655c7e903552a8e6898cff198a32cc61583f707ce2a8c53e4bcb958e08ea2d5c553072a16aa5e2cbcb047521965218cab10c92a8e55186b5178932be31c88a6995b37745418dd308be37946e4837b19010fce5e483f299570c6c3df8099080d0c862e483210ce5328653d8ac5150d2aee2bb8aba8c6b0b6c42c86c30c692b16540817b008a2b146504c9b84ba0b7a35dc771121e1eca1e2c6bd0d750ee61dc83c508092f66371825e889b0cdc06680cf0c7a2f6220cc41908993246540877f1036201a644ca810ee220d42ca4c4984160a8c5938c90988f2c145754c459282170c5594bc588ea26445238bc518aa314c3598115000a31323ebc81b0fad310e07683e6985f37fc5e44bf5873a2fb621e842c8123) (ReplayFast.packedGroup 6 0x2ffe02a84d083c314540f04be794f61afc5184be188ba017454447c988ee0d043e44b29868230ea456cb2911592f1616282130a892ede16f863918d52dae2a9839d07b1073e1408ad9039d19c640d866f0ce2172430c884e96bf020c5a9c41307b92d4607986e7064528d65408a570efe199451a4b3794ae2374522cb6b16ce2912592c72d0ded2c7e3bf8a1d140d2c1e54381850922113a424ca8709de11f442441499472052256bca8308aa0d8a4e8c47304ee12560418c7887ff05c426e40178ac6154c5054011802e004424a857707fd13ce4e884f28ceb241c26d41ab835619d43378087128e0f6255bc17b0e222a02438c87109b52a866628a7d14f632c438d8c7e9533209c62e499190ce2a821a7c34f132211d2547c93713bd29fe3bb8a39099529262d68aea93d32cdc1ed452583822652024c0490a49026e53e82dd107e026c54f46df86fa2efa0e5c6eb02e201f453e86df0282072c5e2414d94fa20fc16e814d153d26de3658b50826f2a1427881371509221e0b8888714f9265e28a8be692632874498493b8efe0b6c12386c3128524c646e8a8e924f29f40b885150ab5241637387c28dbf1b7c4a145d3950a04fc31f440594fa145402e815084b7096c13289a0864b174c45a832480d7123c324406180d6018420248c395ae0f6a077cd071a4603ba460c01f0032023427d8404916f187c499867090a3032c215484b857e1cb402c8a888b5b0fdc2de8ccf190e34242d68c95063d186e43b8c968863110465f436788ba032454c43398c362a144ac8a5706ce0eb419c845917fd0d9e1b38b530862281c51c443194ae0ce422084308a132a1c0b8850909d713ac26e433994ae0ce4065884b150e0d04541484b88b210ba19cc3670c36294c5268a8312822a144398a7b14fa2a1c0b8851506822d642c684dd0906241c3a6833911461724453461b94f629f454381710f122a0a0e3c61b038e19c2414c1bd10a1202e2da8cca8ef3120c23e8a0686cf29ec53e8a8702e2286c54287891505015e15f87db00ad07c65418367160e0db20f7c07d0ef107a666c8cdb03e229ec38d8a7d03de07a2345c0990d1603f23e6c78b14fd1bc653d82b5027e069a374c39110510ec651b83b08ab7077c02a802a89fb13f42ad462386820a0a18fc3f70b7a333c64383e70c461bc467f85b5063e309c37447c989e227a23cfc20d04162212389c1c51645172e2e58a5c80ef0d0403b45318a622a122e9c7cd116e0c92052c46306c501de52480770e26174c54d845d00ba245c052872f090602f455145d380ee29242e984830e5d174e03b8a490ba5185630a8be08e2f22f4460469390761a4a389c07714921cbc4b4896714d515c64a3842c80ef1e2c03b8a490a2a15c440f8657197211f445f87808cc712fc5db45cf927632622b8c0771492311440f83a908ba335c215445b88b615c438b4373903e1f2219ec65710990a06167828080ef2a1403b8a490e1502f61d3833c81770dcc58f407780ee02ec05e4357964e26da05ec463017a207c52485150752173c2478491191a20a45af84dd06ae2b222e7c515163a22fc1c44443919e32d21bcc5fb100102f606586570be502ee03b80bb091e124405e40bb80ee029422a83a9088610dc17880bb154502f622a83a901790b66009801705b109de1b9837904ed0e0e16b832880ef2a14524870b08c601dc4a08a85139a21cc2e688a71592230c40f83a9187a186c31c884f0d8e1c4c50d42d989222a8a115c26b07062efa0ecc171107e076203dc22b166223ea03bca85139a202c498887305b22924331879f090611544058931150a2734439848f119e241403b8b250e8a18f449380571592173c453863902f2071403d81ba8cc7212c331479f950a2734405893110e60b64524879f014a0ea4178807715451e7e4258663950a21cc33189d3156e25644cb879f0b4d26de544853691e71b040dd480b950a292447989b7075a286c60184831015300e4db83a707562a8a5d6c86318052c9623e8a63150909de13e8276963f0c341b740e5990232b463880e5189a11d20a8c2d102a1292658f8a49164a2d4c5d68789090206341bf4bad875a2a1452f4a49963e0d0428a8a490b1a06141bf4b1f94a6293452b8341175a207c2f58c7d08ba10b421589470186031c38c8a85163e21cc55b4c7d868214542c6818514ae029419e89da975b295c1a089b696bf123c248872d031a31f457680870aa92c9652b8341014a0ea42f980c3018e18f419e8aa294c72504592486b86360782298ca2b175902961a080a50a62337c05280a914ae334c1818531014a02a42318ce114a6293452b848316be0eb44258a63086a276c06589470902207c2e681c110d62a12670cb5309062a1450d8a071471337e241872e99a712043c48cd313b514163bf8a570a092eb654289cd1759042622a805d012e0b44396810888c315fc2304cdd8efe28843f44caf83ee32ba669c18d06fd174e397896912ce24b42e98804814b145458e8531014a1cbc3c5896712d224b440f8cd299af17ac06487808aa32a144e686c112c61542052c51514ae29242c6818506fe02925b5c78b16d53356616868899a729ac3c041e983d20b725b6c77f16d90b6644b82d89933326407e4cd1903e192c2cf40bd817a110c21b4be782e22f9a65cc17d0b51320e30f8554937f))) (q (ReplayFast.packedGroup 6 0x1af60a08ab50d7930861d6839518412ee63b78bb898d718f42d541cb8722072a0ebc14503ad30e64998c1d8c3e19da580c823149a29a2239c473150d269e33e8b1491870d045a544738a2a0cbc461437188e60dc2257c48309ae12bc4d344b389061b9c25989a08ae715cc58048478a2a2a1a0eac311108d052e0a581db03a916de46885b68d2b158434a8b1486bf21f412e8c0f06bd2c5640d8c1c915b21b445647238e4629ea4abc4d70a2a267c53e887d10ee255a54cc6e3162a2a6236aca870a1a1b525b8ca870682182236ac3410b1907b641b862f03d90f1636a83c48ed730e453e41e383c61dac53d4b3d85b606ec5b8474780be1b9c3a38b128a37146c19447518e9a2cf43a8472b8d961caa627c48307613126483885a807b04fc01e4c1d8c32306a609ca7b10c6300e4e686cb146111e62a6847897ff13bc28a84e497eb29f40ef8bfe96a71e2c30540bd85f602f25a5c45513cd28d653d870717cd280625f8aa08e47173439149ef96962a1a255c54d07d20c044d884aa927b135c38a48b1865e2f0c53e851506a62c7453d41af8b92174416f8c4f035d0ede38a893d0b190cf60c4833d150109264fc8a01075a2ca41a0845d150221441db80c3018e18f41248515109a1632124ca7d075a2ca4540845d0682214450089f90e66207c53d83b70186031c31e89ef17a61c5426b8249040628044fc89ef075a2ca41a08a8108ba2144399881f14f62f4c1db80c3018e18f438a84d7049215dc58142499502074437181b30492186a040c08116a51d4e3658a2e87af239c4748a8110c628d20d2c563143a1d4c1eb404394f6010c458890703490be61ca84fb08150bc617c82f088f315cc23c4bc58f8e06fc3df45df950e06243c44229828204fc2bc41878452229c2ef8186878f03241e3468594f617343424ad788f610f456b40af821606ec057449994fa17643af849888b70b1c288845a953b2a745414aad950e0d1c2c641d594fa075455681d69773263460e81e89553116421943ff8e9a2aa448383ff14f5152616788350a912dce48385ec96e3237c0f944b9948212e25afc09f182528161ca8a04804f0d3401349b7939a26da5accb55115d2d361518c8e8be70d042f94b319472282a31fca8505f618fa570ca8308c60c645dc4add950e0d045e94ad781922cb2551c39116bd26de4db8a84954328dc5b98b4d14052a6637386e316252926241895911da2a12057c70910c1023e04780ae945f29ec431872293e720d430649f1950e12342c64287856a0a1c2cf4539957a101c04c88370a7127663098c1a93971f6c21548ad915a22c2261c26f098516162c2836888af115c19444c38986148a4e1c56716e10c8e6018ad683470fdc0d14107945e041c53d409d8e661e043cb8a7d059e0174191817d02e629ea01fca7b007e0272405c5cd103e19da1f2c2b510361312193c3e519b202e41938cb319622b8466d4501920e1402263c4c715090c7e405831e8c6b18d4542499782da31222bac4890ae916b65e28a80888b11142d64663821e198a02bc74500ad26462228a488c37186c54040e581ca2a0a4adcaa3150d1aee09586ba92272a6453d455b8ab629f2481c997150d1bc640f86f083e7256c4c8407b83e601ea05dc0bb150502960528a8285b30b64543415182a229f2349c64b0d25232e6688a808fa71f4c54047d78fae2a02461cb59150d0d4e1978352905727cc541477d93862a12212c425150d1cf64ec873c8ef72cc43e3406b875e01aa345c2cf0d150e261c48a8080d3232c03440838106230a3a4c33717e91cee00e801903d11c4e011801f03d11ade540877f10361cea1fac3f5150d150617e840f170113fe47489028853170c1b443f586822a0a0e5c4fb157900b604b802c832b28e435b415782ae06540e58925123a03244ac8a810f990c8642782df10fa2b020e5c0a914f624941a280cb150a157c44b8895150e271454185d3150223ac37585a705c6014425f81cb03750716542813f07e90656064874882af02a42d580c9150229ec4928429122624741a280cb150e1c5427f8c5d09ae055c53e8895038a1c4c541861b0cea23ac542819515021b8c29681d1147225643bd41958dc6154c2a08a4303a2140c4ac8b33134a065457c897506411dee32d899c8e9302a453d8a8718ba29f4540892501962fbc3be877b037513fe0548a7b068a2f4c54143f589fe0fd238aca870b1a2b7427141a5834a29ea0abca81068a2a1c3c684f914fa138c26d8b2309ae27c40ab4561950a256450e885a8153032405443d989de138a1b9c9cb142a1d22054c0a9150202dc2aa41a38e2a2a82054c0a914fa032449283d91502068c3c981ba815302a4543856101922a04492834506e62c7428a8a828ac303240d18a810f2606ea1ecca810e020dca054c82b150e032454080870852108c54180770ac20f64054872c8ac3120c492891d18d615843c981ba98d7120c0d185609057032448e89251506120c5408345150e0b643e6474990561d2262eca8302e20d1428a858c8da70ad440f82968d7b050436182408c871b4c35e89428ba72a142af85d280cf190c03345d3950a0bec2e9484b88ba212a472c47d11c9311638c88e4974b10fc21c81dc898f131c5d282dc8aeb15d46664c3d82e229ea613c77f143a282a601c34115050786541834103c1) (q (ReplayFast.packedGroup 6 0x16e2276c5df14f908560fc8827042e2dec109845506822d2c2e684db0322299455882e30c5610bc043866d12f624a449084bf0429002636c861d134a00244dc862889cf115404b805911710a9631580870cda24a4490821594720ff2109c0c9054a11540c88215012e22e402c8b7b16fa084c37b42a5842a115404b88b900b2150453e84f114f60d045bd842f0b5a258a10ac455068210bc1a0821512720e4447e421589e229ec4838455068207f410a85cd16f60e442af8c7314ca10dc14d84390b12021c2ef8a7d0af21ec427684e7120e2c64114858d183208f210ac2a50e7206440c98b7d012a085437b4ccd8326013a10bc21715f50f6623b850d065e0f62597c0c7165d2cfe63b887b0bf91f063e282810f812b8e0a086cb150a1534184472394f6273439146118e1a1842378c81f14f613c437843f787ee321c59f8ae307cd32ae54080c905961512608ca8510da3042654c45d191f2a0c53e8be11539312e2028ccc9887327c5908a29187b09c45ed408b94fa0174165808a8397152c550401d88aa007418681ca97c711045f1443388aa0cb42194be3928e275a553ca1b073e2a9a589ca7d05962c4a5eec81f0c1917de2fb8a808b8b29ec4e685c48dbf0c64231867e845708ac1c3826a84571b7c115467f95060d1c33f82be87671d141d980c308551a1641386848ea70f9c63a42d588ca0b522fbc8630bed17162e2875287ab01741ea4bdb9a2631d25e4ca8709f232aa5cbc5cd126e22aa5b4ca81129e1e2c1f640ed81da321c59f8ae31885289e61e8ccf167e2a546598c42828f29ec658871b028d1f963f28a26835f06bc53d49578a1a255a0c0cc3d03012d5e7008bc8957338045ee47fd9c021ff23fccab90ff12bae55c8dea94df29bc3fc4abd9a6a2e5a514cd3515d50c9e1938d0c817302e468546af81723432005c0b90015041e08386ae8d6b041c35a45fd820e34221fbc3f70bf916f61fb85bc81db03b42fe49b7920e135c2714743957a1d0a222cb69150d05d60ba8a80863f111418f46538ca62a024b1ca5716ad0ca62328328825f061409744e189c22a1a285c6ff0a1507e61a081f889d713ac543485d90ba29f24aecca914f90e6646e8398903b05dc62544bb89762a1a35ecbdb150d188636186bc8aaf0e4431041a594420692178c32b05e111e61ca84788987155c261444d94522072087c9b7150902be08780ae8757113454340898186022200ac3ab002905360a68a7c823f258c08f43c592ba0f12013c0c7004d0a1e065828691b7225446d81f28ca7194c557414992b205223a9ca7b10321d4a471c95914fd1dd64718774944f1f9c5138be2987b03b42de46bf9a261a4457946638c5e29045ea43938ee2045c38386bf0cc507561c981d48b6b01dc61e45478ace151a252c5b509490e7e4678a8304922a1a044c39f01111c9e3938a7a839f29f416786e7039d26c6380871111d629ea272c4f10dd6139228dcc8f150511a616b84690a35253e4a78a8686530b5c2b78328929f188c5414043929e010a310c44113610be601182f88a830174310413187221502097c131028a12440974b558192032c2cf44a38d12050448384a289c313c40b884e08f0f2a1450e89590ac20b7c5aa878699a72a04325880499a317340e0408f84da104c04745d5980a1752666ca8303c2017431083110e59077653e81dd02e22a7a665c0cb0cae151228cc9311509055653e805d0a32055245dca87066222ea65fc8e3148932e6540802f196b01dc53e4591946e2c7a2aec86705b50ace2ae82b3087e16425edc17117b5326606488fc97ff0cbc0c48bfe98f7122464c4015802a004c63d4cad8c321552654c05d0b6105360b88023003e006c287814c9897124462545f79502195c2fb4b698e3223aa559c6571565145e2828b690a2d32661058572992f28ec2c58a0293bb27743394c958182022236ec45d01920e7421b450b8dba142a488c90709de13e45428a7b104e24422b9c3950ae52c4e53e805d162531a6248848f0e592cc6543832f17a52b9624789da8f7f377454187f90ff631a453742f9803a0c3417c44eb8a0e13aa16ac2d50651199e1b485a48bb728ec33343a788b20e9c215440f912e176a059ca8303c20d0422e805d016617ba1ccc399081e2af219fca8306220cfa3a1c4070806026452187be867f0cfc3a14a9594fa331438d8b04944f03bc64545258a4a1a220bac2a302e924364a3890c8c870b44165864290bb05c457242a1857a0a820c3c1210b92061c45381630e091a564ef8694810713ec04182dc8347068c35a43f39c32377455c87f91bd217ec5138e8107e5052e0a58a7c87e7386416483f29047205c4118a9485330a64598421f950a2504439885d0d2e087c16f4219802208623fcc7f91bba37a2647c05d0a2a1d0a008c463012e0c4400843e787ee0f9a63fcb3b17a51aee40d861f14561aea06ec0dd03152a5e32b8bee89bf2a1c27c84de82ab29f40aa8a9684472a1443689ad0ea108861108223034d31f62f18670960b333c64347518ea22a12321cb051951047e0878117023e1e4c3214c7189ae0eda62dc3ad11ba2ca21d8c959076126c61fa88688a472a4c4d8852297570d0454345e78cfa179a3b1cbab15090a66106878b053107ee0fd876314f52eee62d8a8095e7348469b4ab599262bca36bc6d71775) (ReplayFast.packedGroup 6 0x245c54383a918522144063863d11762a0a06ec39117d903563968aa881a3235c66e40b7897e1cba021c837150e195c52b8331016e0d140218a7b0e960b3c40d805f126e173444a8a8308c614dc06e8a89019200d205bc837016e295c32b8a870662010c53d874b059e017c22c80d101922a2451340d190360b3c32b85cd126e295c22c80dd155e0f5c2d240b7906e02dc52b40ad815a29ea05bc0b7008629ec40d805f021a2a1436585cd139a1c8c06887210fee08b432b893708b22a1422689cd0b9a1b2c54382cf103620e406a87631166289438b8a83068217ba06ac5cd0606219c01a86130cda03545394153866e10f4418410d950e195c198878915050376309853f157e19b205bc9330c3e010c53d8657016e19ec40540b78cae010c53d82cf00be23342e6815f016e062a056c6cb0e45010e32b874b059e206c02f8043126604341a28897112a2a1c54181710a2e03745428a2b10e602b433d868713720d7444e8634821b043452b40ad9506118c0568a9c821b010c32b810d0d1a2d02086c0430a2e0434543412d950e11f44e0410d8cae010c499815d0e96187c086845902da0b3c40d805f025a05b423e84f107ea136a096c12d150a28ac30f881b11a20c1436187b310b2125c487412d925604b4513410d9036054c2e1810d0fa5057e499865710362d0c559415d82be05744dc40ad811a2afc05680fe825b0b3c0468abf08ce02b608988b680870e4432b874b059e010c4a380ad15b2107c210844108462a1c5418c8f0a2a1e24605869481bb2a1c23e890281af1a8c58a40ad815a2a1a06ac0d501b902b602f82cf0e960d4c541408182be18ca032c9cd172d010e52b805f0e96035c09681a50102019405688450ac624dc32b87e906d2239c474896914160abc021855f00c9010e542844d0d862e0432e83030bc619c431a88a1113a08c411b8042815b0b3c54383531505019604080d7025a195c40d806502e6211441f83e1111202b45428a1d0b9e290c51b840282e72a1c3a582cf00be0d4c54140d992b2309a040c5531036195c06c80810362211406b85d100ca0f741f0883f05e62a1c03e8225103a015a06cca870e960b3c02f835315050196209806507b9020654385531036195c3a582cf00be05b4268884507ba0f84032883f15060d0406c4065810e0b3c02f808100a6019460d867b08b203fa0b6c17302d9069606b81a5108a0f7c1808a1d02ba256424e830305fa20fc173884f114a1d3224ec84517010c061808b8087bf06944228a8506022e020d2c1a5150d05b60b687d2834b1d2c167805f06a62a0a06bc81b01ae127406881a502a60f7c42283dd0b66158c54285cf0f6d0f7e543874b059e017c1a98a82834b206c0d280d1126e035c16787d3021a186430987a50f5219dc42285b307be2a141818a870e8e2a140b1878712b21a923a3c8af17f622545418747175d19de543874b059e017c1a98a82834b206c068849d034a19dc42285b3150a256453f4677950e1d2c167805f06a62a0a2e7cc27141223a4123449d950e154c2e7410d926e195c167805f093a19dc33d810d016a062a2e7c81b01a21d2c167805f07ba2114541835382e216c206bca871036034406b884507ba157c542895914721e2c00b40d786a605cc3a582cf00be16c454140d1926e195c167805f010e127433b80d101ae19ec0c54353950e0d4c52c8483167e1f4c0b6874b1036017c06485ce967f2a146138a3894b30d4c3e98a870922123c4cb4353950e1d2c02f87d318ba05b41678a830b620d4c4228b81126e0c0c5b988a8920b048c093812b0f0d173e2af8889173e0b3c22c85cf0d162a2404b883f14b228e44824aa7819234fa20ec959154e1c2a14dccc514fa0a6c20e8b3e8d3f1a7c1cf8a0e9687043461c4a1f985e287c5ab427184e22c8258bccff1885172e53d89cd171e26542e582de956f064c540818d14fa05fc53d8a57162e05fc53d8193103e2a02222ca870026003c0bb8444881713ec1c8840a8dbf2a0c28686de93b3206c4ec4a95950e145438a4a2795060d0454e49f7950e0d0416c406d819201b24dcc81b1839183606480cb0c1919ae2888a92837b19ac0de8b0e93671a8c30c866a933716cc4a38b449173189c58747fd81261bda3e2c83913ed1ce616788370a891a4e41a8b688c53063c5a1454f89e2153a0f5ca3903d518760438c788c0310f437445ad8d6a31d420b858e831f05f40c78a7b156e29f22c4cbdd1501073e3e28b0f039e1f0a276c99b1505139e541834115c1130e10a87fc892b192c4268a7d10761a4c4438a7a87c70fdc54a8cb2854b0c642c08463173509b6136849485373314513421796ae08566ee8de4807b29ec151803c842701641f141ef89ae138a0b3c17b05460a7209ec095072e07ba004c009174e29ea047c2df132a171c0b386a90c01002663982170e32139c5bd800918e629942af81fd03f20e4410984550682120438c8ab1199a10bc21b829b0c9a251c21f84390b9a2bc4336869d010e023c26e85110a0e2efc11e823f027a2d1c27d8214842f084c5bd8c7314ca17b210ac2dd0ada130a004c1f9042e0e445bd84550682209c10a848308ee12045588adb085e10dc4a385cd054a1c6453282e109ce19345f18af10c2613b42e682f50bca181c1b481bb05b6217c33e86d90012271c4d988a9045e))))) (q (q (q (ReplayFast.packedGroup 6 0xcae4f98a8085e70bcc54343078a221182182c54f15090aee32884fe8217042c2e2401d8046007215ccc651501010615d82b9117a1f64020863885ab15fc16a413d840204f2169c377150d0ace1ec8a86825f083c097410782d2041a112c4f70565075619581d4838f063c4464181844a2a0a0b4c3f70bf904ae5208306816f060464340b594a621043cb40af8cc220dc44240858b920e82021ca87016e010c1998a82808702bc54282d3008602140e38a87016e02d450e848314fe0c1429982e115d9010e0578a850efe295c05b82d30086071c2418a1d02d204ac0a98a86815f02dc54380af06662a0a057c2d30726010c0e38a8708fa120c52b86570f9a02bc1b44333819207e2169c33307222a1c05b8a7b03120b2c064845905a610ac1a68b4c8667295c1998541150a02dc2ef8a8286672a1c05b81c70922123c4cb8a7a82d3195c2ae89cd0b9a32b457a885b0e0e05a428b42ff8d6a329a169c34b074d0ac606485f2855f241c2788a30838f02dc4968a828373024c1ea41b785a6115a0d4c093080102de1c880b7150e10c4541418d80b6093a0aec4650705052e527844c81bb2a144e687070e12278a05bc0b709ce2a1a05bc18d150e02dc19b80dc821f17a43a840bd87221154493814b0d4102de021877f103602f40d48a850a82256450e8a53149a02dc1c985cd021e1b2c4e68c1110ce197451982af14d6178c4ec89dd10c60b6c44d85be816f02f40d48ed3016e063469f81b70c96057454141b798562a1c40d8a85015a1a447158c3f1b9216f40058cb307ee1abc3f3843b14f63aac5428617143a3a041648e191d1e392c5418ddd03c202cc28a834103f2017454a8311181614fc3968a330d6601cc2fe86ef0666322c15883f3003e190c0ec41a9950606341c88a870a2a0d045bd89db030a16a205ec043129e06a405e8a8512b228740db83930b9a043c36589cd10ce197411b85e313b2277443189e3113621820dbca7b150e06341c881b515050576543881b150a02b428a8341118605720dac34107bd02f60c68a87017a0d0454140bd817a2a0a0d4ca530f8902de40d8a210d9e06a405b81b501a22a0a0daca850a62052419c851d14c106a64a08a210c3e28e440d894f073e23346208c1b02ca071c5438a7b02e20e7c40d847d09c213c40d48c0d037206d40db82ff067220fc3b9845901fd071e5428959083a21cc35d8b5b0672071c64d40bd875202f44fb89da831b2a0c64886570be2063452b877f07ae199452b877f0b4a184c2aa418d8c6a2a1454385f10a2a195c3b88179008615745838671031a21544df82cf00ba118c197891705ee1802338c5f10c6a2a140bc80430aba2a1c28a8b07089e123c543832f0c010bde17b86f28abb195c2aa8937015e184c2ae830a8c6b295c3b88a870cae0cc43c445f1950e29ec2f88a570a822a140b887888be329ec54381710cae206c3b88a570be200dc167895d08c601740b885150682245c17989f709ba123c2104537931a1dbc29b435d8c96049c1ae46339c5618ca196c455065a2f92319c7d5042a38ca2e7ce2b0592200210ac215157105ae62a86a918a5057e0b5815e8b67270c5e0459181861ff21d0c6a913b904ae1d08a04824734ac3ee8d288043008c01084ec824304840918bbc803704a40958bbc8033006400d84ec8ae325642c8454b919e1fa22a0ca3901b114fe2c68c0b0b52120c1114537979e07a21eecdc917d61b9455c430582f20c12183c3dd0d160c1a226c93508990fbe3e883ee8a2f20644e6872a88630d0421843b5918a0ed2282c32d0505134651b8bde81a32a1c2da8788816f034405b449d8906141224bc9590a9616421a9c33701b907e622a808080872a0c0218623150d02061a0842e8087020454183910efe010c40d8a8710aa0d0428a88c306a6302c34a89bb03f217c2040ca8307221dfc021881b092e2a1c42a83410a2a230c218808108ce0d4c6058560892f2a0c2a08a710e7e312c54344678ee21f444148b148843066c02b441f993e09c2056c18f02e202b21f0c93712190f7e17989f715c90f76520889086bb04a44d343538c4621543c442af921e0aba182c369143a2cca180c77f14ae24c217ec34111c9010e021877e839712fc1c981ca85e70d0454a42af8d560b7a11bc81b149a2864534423195060d0465441d78bd6075a116c43d065a32da112ccbb143d04366e8810c83af15c433641b194ae0cf20d2cc77193d062e17484ec82e7105c276416d82ca1ed2089c851085603243c040bd890a02f207fc08d022603fa021c68f008505766058694821b2bac10b40438086017c1678459150e1d2c08683911506301c1a0885d152a0c4403989da821b017c1678459122e2a1c0ae810d10361fd40568a850f122a0a0afc1db03ad057622c8adf067e1d12086c15d02da017c0868a7b150e0b3c22c891702be031c38c84e10a2a2a0a0b6ca8501b228e20afca7b02e211643a582cf00be2a24513415d950e05741a08a8282bb1d2c086815f00be0b3c22c8917150e0574063863d11762a0a0afc05f059e1d2c543810d14f605c422c8a89144d057653d8a8702e20b3c22c80cb1512289a086ca87021a0d04541410d821a057c543874b00be057419887891505057e54280d9147105761678459122e2a1c065839314d600043a28c8e821b010c02f82cf08b2) (q (ReplayFast.packedGroup 6 0x141c13d82051526039c18d8b211bba32ec0b58dd103160854401802314fa1b8c10683a70e85008e0ba84c519620ad4092802905d2262471086b9084e18d457f85fc801b2a1454380f708fe004c2408ab11632120c53e80090dc628e454183410abe29ec1a7813f001a05ec1518c570e32181c01e80bf034e15242d18bc5095200945ec89a50eca026464285bf0e0a058c22e853501fa2cbc07180a301be29dc08d84c7023a008c1c7838c81ef2a0c54380130682002427285d314fa04cc3028a8516f608a406681571562299431882e50272181c16d8a7901ee08bc33a86b0845329f442186050dc628e45418341065a197c25f844714fa1814541832d0cbe12fc2e68341072223f449c845516f6210c3718a390abe299c0c98a650932255403e86fb01321bb43c7858b03760da442f8229063608bc3ac88a90eb61c7c2f3422990861b8c2ce8605097e28e407b8ac1136e2e543f08228888f181c33a859701ee1764254858b045e1ac21d3ca7d0dc62bfc51c820d12aa2f141708995097e1d5c0f5887f12150d2e4db87350d11068e4948655089904ce0048d13187e169461585bd19fe02e41f180ef0706111c2728a7d15062a1c00983410192174c4b18d411a0e347454288ed034628a43fc8cc50e3632c40928dd315d6130c75585cd126e1b8c51c8b7b06960b241c888fd039a29946e48beb07ba10fc21c88d30c0e163433a8295100604cc28882cf057a09ec549820501ce0e9c57f86430dc62bfc1068955147e168c1708901097e1ee21d3cd411a2632c40928e8f1d062a1467f8c2b1c5618cc2138635133e150c6898cff1856083410588fb08d60e9a2a1caef0a860ad41d3856908d5190e57782b5005226543ab8703121612fc2f8446b8d6611aa31ace2b15a237742b382e90c69174e54288ed14f513965418a87002613361a08487819210de22e842e8013004c5438a8500122a0a182c439086d05de0fe808901d7299415c4013899a2a0c5438a7d15022a1423e89b10c46190c54184cd150e29f45408a8508fa26c40098a570d25004e11285d3150a11f418284f1027e11741ce83410c2a0dac3308013041e121c0bb82ad09ca03ac469866a8cc313c4217843507962ec402886eb09b5190e53d881f0b3e20d2320c693150118d666083a68c2b1174396842e899b2a0453e8a871506188c2668701103e167c41a44cd950e29ec2e98a8515062a043118a7d06821174266848309021cb421783ec899b2a0c22e8a87068229ec2e98a810c462a1453e844511d61cb42178a57178d0fb65408a570f1620d43e684cd07da1c341b44601841a080c305417382e62faa252c12505d105ce640817309490d6632884be85d333fc61589bd06b2006c1748b831765062e6e8818a8bfb242c0e385f190fe07aa2dcc6510c2904ce2dd81330b71062e6ee8de50315178e60788a68b8b0ba400d86b2824f049c445414f9c56387c319814e8b7f29f43b48c6e847b21f4607879a845308f437c82b5045116b61538374824f049c359435999fe26f4010801909da31341ac4007998a001c53e4581985e287c0108019189a2c82133cb270425068e662826714f9062e67f8c2b1902039400d81a30d66105c0c54359882e0d62281cc5518a6105c351888a896b33fc1f18d07198a29f453d8cb307ce10c21e0c0e50b0232020b5c4b509860dec50b412599fe30ac1f38c750249001e4de80210032006c6288c4d000e315462984170d46222a094ca7d19fe30fc53d8d13198a30ac65983e70b5a0f8c6838d1d194e04a44af816b078104a653e8cff196629ec6628c2b07ce140c1f18d071a3a329c52381288b5b31d443d85028b4b33fc61583e31a0e34742de80b901de1b2455e846503451606010801b0f9515fe010801b18a115765e48a7a8a9f29ec5438715085a0f3460645318d9230f455e437f9c3e0ef2083cc3f1886041c62a8c53082e1a8c2c7426794f632c438d8752829f38bc1eb40d3832227c2016ca8101920a4401640619502064c0678294805b0b140fe858108b22c34016809706fe0184069826b04ce053c37a446582d62ad2016c2c5019200b2226c6510b490d3e5428a7b08ca0712092c34f024a1132281cc2b0a0631d218fc6c9148e14c217fc9590f99054e1c88152825333fc61583e31a0e347418f81270252257c17f431f99fe0f8c6838d1d198a0f9c53e858f0b5a0c7a17fc6b305fd0c7e18f8ab5194d14c63648abd12be163c63a45178f1629144708cbf0c350f264ac83c88a07254c35a85ad02521aca250ce8107a90f0667f8cc514fa329c1e0831e883f06445328ab10279041e21884a1083e21ec08344ff8d661ad2230c7f108c1138615a857886932a041518348894309c4218446594f613bc2af8a75001a1c62230c50305b505d6006817488af324c626444d99fe11d455a84a488970b241de44319a26347459084a118850f8e2de83e2883325641ef43f385962f821efca210eee28e434f43d99ba2173c31983d487af330c21383a687770eec1fb415182a20d1c54e43bd90061ae41ea43bb93fe2c1205bc0ed13fe02da1d0c80f074104de1dd83bd026e11ea1eac64116920e9e4068c1707430ddc75084190d5a0d321c9ce410895002e00587ec8707002c3f343779da61b421a6ced30f7906be2e681ae86970e440a941b78afe06da05ac0b51501) (ReplayFast.packedGroup 6 0x2a1c1ce8113001201b4244857280db20dc3c58a7b103e27342e68a3903ce28e44ac8341106e192c3c5881f139a173422a88c30baa334434b867d109e30442dd89a113ca2b043738b131109012e0bb8a83129e0024543839d14f6207c2e6834108ba3014336866f010e2a1c1a0845d129e1e2c40f838f068228e44ac839d019230ec025896314fa14540c483f3011601b21c7c32b14fa14544fb805d071e0cfc646404988ba0d040648c3b12c629f458980b31592062416583f3009225721c7c81f0f160cac53e8a5703622a6c07f8a2684cf3a3c30b899282ef05dc543413d8be616ac06680cf0c79013e1a0864d126e154c0048a7b139a17342d5848f0922107c558859b0a7a04f42bc808718d61b1c0a0804f07d6179a0bbc39d04ce2a040048a7b139a17340648b8514fa2a0c1f080130c9a0e3c2ba8bbb058a05dc0be86d30022256451b83d8871f2a045c28a7d14f608bc009426784ce2a1a189c50d06de00cc18d831300be2584532828b17ed099e6e48c2b0b7a33fc0b180b919620fdc07787f31a82322c5378d07170a33141f38a7b14fa1c6c6218dd115d6130c5408a83073a2ca406483e1187e044c74080090592099c63d81cd1a263a3c51c81250c2e25645f583dd1d56200c1ed800912b229ec3f886e31472032446d835f047e0f041c786d30326064416786f315fe0c0c18543db9c56012c3198e19084e387c4068e2f1986305c75082ed1d3e3a4474283930f06377407e404b873e298c50d8925112a225c025423f92162cac012406d80ba145423183950aa601b408a82dd09f627a20a0cbcd047e0504270439994ca2a04593859284cf0b142d581cd091e12441338c6a845f1fc432f8369126e08ba089ca8707322e141ed8a830f1629ec40f847d0a2a0d0422e8b1d073a004c0ba811287b70e645c2865714ae1e2c18f8a8287b30d7c29243b3856a207c5774399950629ec1cc8a7d07662a1a0a1c937147629ec3f889590dc6236c1af83c10da60b3c57f81bb06162cf44be86550286017c1b243c1926e29ec4e685cd0b96149432a846087670d0423e845d02fa0ea41d98963150207344198a6487672ca42158a811752207c5aa43a794c62ddc0dd4399950629f453d8009071e29ec4e685cd0af225fc4b88a87068216a451c8c62871f0ad440f8b08845f181418582db045e215a0dbc513036d0e365408b27139d09e613c83da86b3143c2bd815c869f0e4422c81cd13950c161a08a6d13b508f60c4818f1195048e2288304816f30fc61585bd19fe02e40778af3047a02dc0918c24824f0a7c2d640e59bba37240028dd11bca30fc67f8c2b01ca049c20b86b4824f33fc61583f71a0e34746e48a8305d2320435a801b024d0d2e1a0842e865b2c845238cff18862c844af853685cb174445441b999fe310c1748dd1029d002654381b900122a0c54281710f1106e61968a7b0372192c5418a8505ca00242ef8804865b2a0454180090bbe2a1218fca87109a1e22174cddd1452263c07242e585d20b9206fca870a2a062406f42e9950600245428a57150e1e240c281f916f61cb2172ca8300122a142ef8a8084f30c0c4cd411b9bba30045418a2902d6374408d83d8847b16f467f80b901de2bcc22b80b681db33fc61f80ed1a0e344c68e8c2b0b7a02e407786c9157a119435a400599fe30fc0768d071a3a30ac11e8b21145200146268c930d69094667f825084bb0e540414251993e14c211ec0ed1a0e30ac68e8b211452048c27f4229950e145423e88c6840b0c341cc41b9837200245418063150904163a081ea80c71af41a08a8680a729dc082806300a608e20e1c33d0f5906e60e18a83150e081454181b903862a1c53d800901021e2c32b8963067a2a6c118420588ba0d04217408194ae117404041c3950a00245418a870f12030c063818516f906e60048a831502177c54241ad859603040dc41a788fa2ffa0c5ca87065e21220baca8300ba2a0452b8a870a2a0d0422e8789067e0eca0b9c78b14fa20d425b416381720e0a0abca8514f204e40304133856a207c0d6411d94fa33fc2de80b907c603bc6898d071a3a29ec6628cb307ce0c7c6ee8c01096a37446f283c10429001e6ee81291a2632cc53d8c3f150633fc61584ad0316001c710411b9bca039207bc45f190203dc2e2827881fb30fc25240f79b9237446f2817281c70b145bd826700c1004e1a0848680132a1c5428a83002600240c8819300c100265438009150a2a0c23b86d481bf0d1c2d44029936e31c4344834b0052265205fc6550ca2008c051c5f105b501860e68b7c807b0974128823c804b1c040c78294804719541ac400d89461c9a004c013150e2a1400480f7090611fc240800d004629f44218a83156207e44b186e314720d041c888fd12721734012860717b226942cb85d90952083426282b50bce17745ca402594fa197c2e68a8308aa210c32686050dc628e41a08a6714ca126437d80990dda16743c7858b06d206ec42f80250eb62e545618758804b19f416f81c30ce5008e541845d187e30ac2de8cff01720f8c0778a7d150e004c0048a8501ee11fc2408ab103f200344b18d4119161f9438d8b190906341c6898d1d0dc628e41a08e8f0abe3a0c66282c907221ba456d81cd127210fc21c8dc90e3229942e68a6f00c2181c75585a9059e0b3415e81eb17b2))) (q (ReplayFast.packedGroup 6 0xedc616836117ce31640dd8261121e22e416f40dd987621445f740858eee29f4491881b0c46010c426877502560e24042831f14f62a1450e86cb01b904ae53e80c9059608c2082c0030eee2a1c1a08773020a210c46186e307de13343268a8f025629ec09e88270b9a2bc432f82f5150a04042be86990d36177c23e84f3138e26dc13a88710cf22e22082c0030ee62a1c53e8189118611543c4810482571ddc1f7834102f62fe40c38a85090628e4427812a830f0d040bd88ed0cea158209ec68514f504ae4298ba10a7d04164fb8515150a0d043b98189118e302c241848f027a2ac43268a8f07ca227c42d8a1c810b0d041ce8a7d02e2145417989f70a7e123c0428a7d02e229043b9862f15621ce450986e716250216023845d1246017439689371036188c3b88085059e0b2c3cb41018c2614ea06bcc0314f502163b881010256035c04282de81ef18e44568bb6812b0b2435c40898592200a001c003150e12242b9402f81ca387a00ccdc91ba2379467f8c2b01ed000e0018a82802321cc51189ab07fd000e00c800914362564543834110e60e64008864b005e154c1ce800300120e6400c84428007000c0b8851505fa302c4378bf3043e0ad411d83d308aa10d2001ca8706820e741b582250aa60e7c0048959128229f40018a7d150e0d040448491091e1852044c5ab0111000e22a82b1086a32e41e983cd18f201ac26987150a56000c1dc826f04d2025412286eb060e13ac54940898f16223a00cca83030e14ac5438019091e124401783990022192c46184550682154c1ee872d012e05fc01380590eda0be465285d104d62b3a00cc0191505015602a8a7c8033372461585bd19fe058c05c802f073200440c38483150e230c295800314fa331c1dd80ef0fe6344c6838d1d0a2a0d040b884dd001214244c58a3908aa0b2423e8e81091e1244112839d0aa638643258eab0c2e3a3c04484c90e5a04141948a571a7e048c4028c8b04f632cc5378b2107ce17ec6e8810d18ea200c23a8beb1c3e1ae4213880d022a38ac4608e2f1986305c75082ed04ce3a141c9878314fa05c46ee80b3137a006404d411594fa1e2c41b8b530bb61b9c142811480071e2c51c8455106e154c3258009111e074451f80990c4a27b417c8ac3109e000c477827f0c39061e2d58a8704920024017839900222c0c5218187150509261a08a82830f1c5426b878b106e256454382f3118629f40b986050dc6063c43b89a5095219d44338186836b256453e894110e62a1c3c58443147220d437185f3018e18f438a893d174205cc2548187120e21d208ac51500ba217416b81dc820b31e403e80570ba2067c5e64047836a2a1a008c399005e0044023810501122a0a082ca87020a16ac3c58b03148615bc22c800912b2253c112839d0aa629f45418bab0dc620d449e8013049210b438a858909522194283854f0006039c1df83c3055a2d7a023ca8700220e64017804701122a0a082c39d0922123c64687db00fa332205bc0c30ded022654381f918d20bca023c00912b229f45418bab03f2030c06383dd0c7a074449e890103d500460048399005e011c00882c91c56002454381150886386461585bd19fe058c6e484c91a7e10ec68980b7191629bc2fd88010f1605c44c58a5708b225644a7839d1d56185c7478a831bba02cc0f0831f05e61f7c02e8c0106363a0429588c1107e2a2c40f8cb3000a03946e886331c3e109c717880d1986305c75082ed04ce3a141c9878301fa331c082864080230e643c58ddd150629f4004802f0732011c54380111b9230ac2de8cff02c602e41f180ef0fe60e6453e8aa515062eac004802f008e38ac52b82c908b225644a78a87044a0e7461f8eab0c2e3a3c689844314721b8c4b188350b4a38645e28129110e196453781211ba2043425d84eb0bf63794401892f1d0232042138e1f101a38bc6618c171d420bb41338e8507261e0c4de84ad1a7e2a9c36e84d9054210e416685b280232e9c0088089003a0f741ed8806808f295c49b8459129e2a1c46e8a830682011c1708897125623fc1ee81d114fa0bcc28d89f7091e18f41fd8b24808f295c541894f150e0d0446d8459073a169c0238acb0b4e1164552827d174e15dc2d58089100e0be424783db0c7909f62d389590c5a07443718901128625dc2b2404794fa0bcc0b887df0a3602cc4fb8ac9091e137419483fb0e5a32dc58d82310dee10e402382cf0582015c32c863b033e09f45c343dd811231aa1edc6eb056a009c652412188c60484445884f011a104c561840683bf0a8c064873680ab077c02a81d287b32fcc11d4399805e2b14543438f89ae14543b5430b94f6207c49b89cd0b9a2eb4185417780ba078c2d841419502004c541413d891e1244558834a821329ec4e685cd0a4a21b42f1404f94f6207c531804f196a2a0a036cddd0ff61efc010801b17720942027ca7b139a17342dc88f30af1012e2478491073100be5418a87068201b40bb804b073a29ec2d58455091e12442ea869d021229ec017804f027904260848a7c80db01b454141158112025c22c8c6b018e1c72036c177150e012c4a78009073a29ec40f89cd0b9a0d0422e8c050cda19bc043845d0112154c2bb809718d60be4063871d165e29f408a806c822729f406482c5031208c2036c26b0281012e54181770096) (q (ReplayFast.packedGroup 6 0x17340de80eb16c62a1c0d6808f0cda038c0e687b1001e06445b740eb800606ac111800b002a29ec0de8a81126e209c2e68103150e1794075865500460da41fe8a3881d719b40438b7b01d5040e04b836714f9023e49b8a7b104e173408085e50376025c23182c5019619540118ccb130e040c16d8a6700be26cc000885f133229940478087072e13020d6ca8714fa10140d680de81d72a0431580ea837b24dc53d8a8113ae021c5438b7b0c5603aa0a3cdc9185630bc281814682d32a044768445150e11fc60a41478b7a0fdc35781690dde322c0868c2f0afe264200ac1ab15022a1c0bd84f1088a1094558834880172a0c111824504ce29ec54381ab16f6002c2e688270eee24dc54089290cda021c064801514ca1eac4a8854480172a0c0018223048a099c49b8a7b104e17340808777035628e42f281bd183e386433386550e0637744cc85d7177a09341648e2b1a8237246898c2b0b7a1a44005843b028e1abc35f8c8b14de17ec4008eab027a3a0c53d8a870e3632c43bb8a810bbe08a46628e8f07ce31dc6238dd115d6379411bcc81029d08a6286847706322dec49b8a7b104e17340808341046e0e4436a83b709c630b45328be7037622044ca82290379099e5438a8101920d2212fca8114721b8c3268a8f10862e443e4824982f60d04524860704bd09165408a7d150e0624655423b94fa177c5404237950e0d0436a850d14ce3352114ca430f9d088e5418a81099a2a1a10fca1d11c5078e543839113c20d04208840d0c760b4a0d5ca85035604f45408a8701920d220d5ca7d12462a1a0c3ca870f120bcc1a08515031e29ec61686c5146105de53e877114821b6c44881e3059e25720bac86b1341055649b85c9030e08ea066c26102a902b63b887d10c4e01743e0400d95fa1dc449b8a85167229545278c7d103608ec0b281bb0d8617d4370865d0fea1ea43bd400395062a1c1a0800d019a295c00180ad08fa206c0ba8a7d136220d45aa8455085d05d62ef8174822704f41a0844508ba185460282fb062a044a067cbf913623222056ca83019a003452689eb13ea294c5428003073a2a1c1a085eb019e05dc542839d0682295c40d80ad0a2a0b642c6848f13b505de53e813d0102117406180c7180a18f463e893d134a1b8a089cc7d1581043e28a83fe81f70d0453880c3018e063c43b863d10fe20b45eb40cf95ba2dc40c780d6819b0334543896501f5033654380fb0006033454280d7031e2eea066c0fb15022a1c08780cf019a31aa087c045150d03ee0068003150e03ec54189eb13ea27ec4f28a81158a29ec41385cd0d8a043c23e8113031e06244898a7c822717b448381e70af21c84167817714f9043e53d8a850cba27342b440fb950603ec0898345001a2a1c23e8a81138a29ec2e68003104e27d445f8a7d0a16230c0878187820206ea0aac1c102a9044e5418003022629ec2e68827150e03ec00689eb13f62a04461810f030e2a040c48caa830f29f437181bd030e06440c98060830f00345288a4b0006209c23e89eb13f617b44838881172e0b7c19288a30f8e0b3c665415592120b7a089cac5150d043e06485f281f72a1400180fb158a2a1a07dca7b027a035c07d8a7c820b10fc15584fc817f189c3e88b0e816b213c16f84af0a7d00360068a82810b38ac164831c80d32fc42f5400d801a000c04286cf016a1ddc510839f017e01a454640bf8eee010c53e8419106a2a145438bf9020a12ea05aca7b119a032c64185f3150d02160068003010a29ec46680bf016904160c78b1081f705f465540bf80460f7a05ac8cd019617cc54340859502000c006841917f22a12024cc2b07c60a6c63b8c5518a6105c351858e80532204292400d950e000c006802900922a1c0068085150e188c001881b08ba00a40068341073a04f43bf8be901ba116c06486dd02f60a8421f830109d6039c55d408595f62a12024c273027a2bec5424029801a2a1c1a0839d000629f428a8085150e29f428a800d06820e74001802913ee01240c48229117e302c241848f07e22ac4111835d07c2277c3c3404994fa00a428a834115021adc40d835d0efe0c7c0c783b7102602d45428c0b0906149c11b89050446158433e85c90092277a042c45d12460174602881b0c46010c3bf811306621e5c0aa8a370502161c435899d13420c7c60582b7150a08dc63e4049835624fc181810e8053032c32582c2801b2a1c1a0839d00061ddc082845d180a021406e8c9101921b740068a8706820e740828003010a1ddc22e80dd192203240918c0514762bf462d802917f21462014ca7b027a209c2e6804905ea2a14491847d0a9a04ac26b850d0a221b8c2f281bb017e24ac5788cd10cda021c07d818f099e26640148a7b107a12c42538bd118cd00a616f89950ea90036371800d0dc6000c1a0877708ba037464880c9180a05ec56e8bf907ca2a1450e89591472283c490891d030e08ec10f400d94f604f441385cd12c62a14080863708fa153452185e5037606f4122808707860f2c336897b1242008c16d885f005226544328629001909161ce86370ade2dec1a080c90246005453280fa837b18643e881bc8477172448488a316b1087e542856115f2135c60541878fa22f1436682a881f7153423e839d0c6e0d0405085990bda247c07d8278825729ec2e6882715fa) (ReplayFast.packedGroup 6 0x37c46f980411011025e001800512b21e2c1c88a3b003a29ec04f8a1d01b215c45298a4d11f223dc541881b14fa05c41a088c30bd6025c02e851505e61e246058c7d015a05dc0e780b50e9e1e940b2409f950630ac2de801d19660fdc3578cc707ce29ec53e898b18ee1bbc1288dc90006001409a806d1c32027c69f8b17021a37441c187f314de17ec1128cff05923aac1c886171d1e28ec7258341012e07e41b58d130186031c63a8c451d020ef470f845f08ea04946948115187d04d600e8a7b004a2a0a089c44516f9025e1c88a7d036e0b440b8809708b20d04202895d085a18544228ba5062215b45ba41118682111438c861508f624f417d831503d5042e4d589a919b2336c4b68c510ece07241c085e9122a252c175410395060d0428a81e105e621ac05581eb0c2a1d0409a8ac7170d03ae38c811281a7147424b40b794fa11740b882d104da2a7204fc0c90596059a036ca3712b2286c46485fe803b2a0c00e800506661c0440f86230b3e20d2016c31b0cfd009622e83410a1a00b2010c8790221007600280031b9230ac2de8a7d198e0eec3578383004234fc21d80251c56010c67f80ef1a0e322c5378a831bba01dc6008e19059217ec40081e109ce0c44747861700da00746898d1d0b0224bc015406d800a29f427380030042009402186171d1e2a0c0f083111c5630ac2de8cc707761abc1c18dc91a7e10ec67f80ef191629bc03b8e190bf60b244008ddd1802341c65883e7003624bc015ceab0682392c0fc83d50186031c740871912b5007653e805d0a2a05c4168801d124e1c940158199032e090a012c025150500b621787150186031c5b0402588b230ac2de8a7d198e0eec35783831b92008469f843b139a392c00280030682145403b805d1c320b246ee81e109ce0cfc1fd8e8f005a185c0058cb119fe0f9c75580b701de341c3a28c8b00da30042fd801b004a344c04880e51c3e0ef42d48e80812328ec3c58a7d00ba1454669860b16a20202012ca7d0e8a078402e851506820b442028151004a212a016c17914fa05c41a08515005a024400082f309ba18540ce8073153d024653e851502e2207c53584dd033a257454f82cf0dce167c57f8862805b29f41688171068214544ae819d09b9009640f864b106e167c4fe80ab076d002e00588e10ae100860098a82801728d40858496800b2a1c5418141187e024453d809f0e360014715800b001203ac6a08dc9185616f467f8163087602e465883f701de322c5378d070006248c66283e7162e374457584c30b9e0084689812517d60b24319802501d6002c004809114f601f404f87f119462a040028341072220c40e680c908c6143418c83230d060dbc5b0802d07661b4c53280f504360efc5bc402d926e0edc08140259d1e185c4ac8eab1bba03f47108cc11c5e11b400783930f06386453189250fdd008654080c90282027c002800b0012024453d80eb00fa24dc4e685cd058a034c109802d0da60094436826114ba229c49286e312b21d843ae825b116a00842f04141950603ac0488a7b013e002c004822f15020324075809114f6027c32f864d000a002c004807d126e27342e682c50572034c04b86d3083e09842bc866d14da24944ac86c103ca161204fcb8514f901e61c9800e800b2a1c001800b00120244075814105922a046a08079013e2a0c2318d13196229ec11780e51b9230ac2de8cff01720fdc0778c8b1bba30040028dd1042a1fc41d38e191c3e02540b1843b14de05ac0448eab0dc61c6c30b8e8f00fa0d0449180c9198a08fc07e81430f4e3a041eb4141970a29f204fc079146e002c0048959012203ac53d807d013e0d7c069ca81058a24dc53d89cd0b9a0ae4064817d0da60a5c2928b0b0caa194420a409f970a29f203ec9cd10ce1ac203cca830a1a000c07588dd00160024540834108aa0d8c02f8ae100b229f40e68b611476034c1db86df00f20a2c0008925028101e6001800b0012024453d89cd0fe22a0c22e8a8101920d0407589370b9a2e5c46c8b8b04c20c0c0958169056a0ecc369819302fa0c4c53282cd057a11ec1c58ba300f201f459682dd087e027c2ac838482d329ec4e685cd0af20f044b7898312161e442654141992e162c5b38a0882570e6c19a410394f627342e68cd1195e21b42e54021928a0dca00dc10d185e2c5c010801b177103ae0a08a8681c7048417384ec81232a041518a8702f62bba047cb4908da003e2fc83a080172a0c0078223126e06ac005808f14f6209c2e68a870cda021c54080c905720a4455b847b01222df2047ca8103562a1c476847f088a2ac41a4400b81c6003c111800b11ba2a0432680eb011e2a1a075c00f02d206aa071c1ab1502177c53e400f9506002c11189370356003c07180eb14f6209c2e6866d002b29ec2f286e30b9a209c5438a3b0eee02fc57e88dd0682040c00a8a7b14761ddc05f848316321de42fe87a90f5e28fc3988728802b005426b80a30e06175c4cc82df10fa267c132826317f5028e25f80a282072a1c23b850d002903ae00181ab0446002c00780e3150e28ec49b8a8101d61b8c540817b0eee032412482a914920f9451f8b9114fe1ea40b240eb8f922a1a071c00300161ddc11188dd034500565438937068204aa007ca810356177c53e400b9506002c111893703562a0400a8a7b104e)))) (q (q (ReplayFast.packedGroup 6 0x2a1a002ca7d170a2a1a001ca870006001401b8009001e007452b8a850cae206c51e896314f61c3c3868369150600e6278834115aa1f3201bc005003a000c52b854115060d046e48c2b0b7a33fc0b180b9001e0074002800312c632cc1fb80ef0fe61e2c52b80370cae20d44438b3700720b241c8861712b228e437184430f9a0fb47558e1911ce23a45d3809700f221dc0768521178a04a47478a6f0c0e04846e8810d1bba17ec7408aeb1bca022411b4079872208941a080c902460a840b384eb059a2a4c2b581e2805b00040168960807300dc007801d000a000c5418a57081e1e2c1128391092a195c40a883b068200e44ac86e30f9a0fb451f860511ce0da4064894302460a840b384eb0c420b34569403994ae195c41d878b0cb212542078039022e04640334039848e199c01c83ec80cf25640ca40398e1a00e202ace211c560434497807880730e4411283f50192326414e8439058e126c2758bbf0c4100de002800f003a29ec4b1400f950629f4002801d0cae000c52b8341001e1dfc0218c4f1175003e53e8c2b0b7a331c1dd86af0706001400e800314ae372467f80091a0e03bc30b89590fe61e2c59b8a3908861f340d884cb1c562ed470c88e711d2158c164815d1316089404b8d3f0bee322c6598a6f07ce17ec58b85cf1ba20434497800f00120014001801d166e38ac22182c91c32372461585bd14fa331c1dd86af19fe03bc4ac8a390f16132c52b87cd11ce23a40ae80971a7e322c683898b0bee32cc1f38b17021a24bc1c187f314de17ec2e78c9f044a11542b1891d176a06c430b85150cae24dc40a803700ce3aac6898c75010a29f402e84550682145418c8359007205345fa8055097a03e2042ce8f05d2387c042846d101a0ddc177834d0d5a3a8460b8e810de226044c282e4801f30fc0b48e8f001e0d0405b400f9a26049422f8e1f1c5e02142368ddd01fa1e0c1c98eab001d05e6167823082d329f402e84550682145418c8359007205345fa8055070e0b0425e8408829b05343d08a7d0a2a0c3c16e84bd0ad60df40ee4067840a156c033415d94f60c2c2e6881f139a260c517407999821e0c3d3846d00f1054602e8322826b17240b08c850ffe277200eca83000a0074004881b150a0d0422e8135106a04dc278844502831174217861516aa1c442124137906a0d043bf881b14f618342174135868200745428a7d0d7a29f4002801d150a04d404087890186031c0c28b7c826b000c002801d001229f41a0845d028229ec021877f0ca604d432781ca826b1dfc3298a7d00861dd40e5410f86822dec30a40f3950a04fc27886cf0efe134424184bf09260b8c0bf86eb026e18fc1e8842c81c729f40218077119228dc19c8b6c812f032416582a3173901ce74083d5059224ba008c959068221cc50d894102e2145435e8011021e0174605877d104626bc4d68af7117a229c05981ae803b000c0028097026a256451c801d0086150458f8a7d14a62a0c37188351472206c4ac81030f160d0419986231186322463e870f0e222b045d0853f046a24ec30981b302ca11ba00eca831b9230ac00e8003026a001404b817902ba00140bc88350682000c4ac83910f16007453d81710a2a01cc70c8a1b10e6297c46a88d70c4610b4605887702d101ce09a81790dc611640018a3912b20d0402e8365135e26b4359801d14f6262c1998dc9185616f465983f70d5e0e0c67f80ef0fe634fc6458a6f1a0e0b2404b85fb02a2043458b841b187e116451c89590682017428a83911b9207e454a80f31bba02cc19f8c010c2a30bc03980e3003e07620aece2b059216f465983f70d5e0e0c67f80ef0fe60ccc69f8c8b14de29ec1c88a3908b2341c3718cc507ce041c6e88aeb02d620047558aa5068216444ac86171d1e392c21681f9018e044474083d5125e043470c83d307a20ee463c824b0239041e67f8b1702ba041a0bcc341000625641c88005003a29ec53e81710a2a05e450d88730e160ce42168c0b056a0f4c1e883d882f3025c71582c91b9230ac2de801d19660fdc357838319fe03bc3f983331a7e322c5378d07198e0f9c53d8a7d13162c5c6e88aeb02d620040b88003026a185c7478e19042e24bc0a1416987a60f445f98bca82a338ac400892f02a105764ac873b0e2613ec29c830d158626b462841518c2e3a3c0b881439d56392c3c484a0826b04d45414141819210ba09ac01d004a29ea08ac7eb0671040e50a89c91601025e00280030f160e4404b883515060d042f58b290206206c069870f0b29040e00e8a7b000600143c58a3b026a025c41a8aa50dc625641af8a8307220d041b5842d087e040c22c896d178a02d404f410383f2030c06381111d022ca428b8a4d14a634fc16484591966392c08a878b07222a0c1a0842d087e07e42f588c30dc620d44ac8a3b08b2040c0f080b31592145443583f9158607ac0ae89af0e8208ac53881d1178a205c47f88f50c720baa08accc518560f9c001800500da38642de83f70d5e0e0c6e4843b19fe03bc6458a6f0bf6341c4ac8eab0c2e3a3c51d878b162e0064086837e816b144416a401998560f9c1fb8cff1a0e37743718b17008200644d58c3f01e20d9204fccd919b61cec38981f518a207ec549830d0ada102a020cc2b07ce0fdc67f8d071b922c5c6e880191bca30fc640862f17aa) (q (ReplayFast.packedGroup 6 0x14001820d036214540088a570cae017423189370012173440f807d153600d4442866f013a0b8c3408071068e03fc54e4011950e003c0018a7d0412081c1a380110512017414685b10a2a118c26e819b067e015a008ca7d0a2a003c001828d0412081c1a3808b051201742d88b1303fa037c26e80e1072220c40a8843f02b21404238815a801f2a1c5c28a7c800b00ac0008a8308aa003c0028009000608345d58a8700360e44215828f00a200dc53d8aa5004e004402381b48023000c0008a83000a003c0158a87001208341c8801b154a009c5d584550856031c6e48ddd154e30ac2de8cff01720a3c01b8cb307ee03bc6458c0102c610ec5378d0714f61074755805114a620d430b8e8f1c9638ac52f88d711aa21dc1438a71002233141f384310a4204740b585cf127a1c64039402783fe0964182401b80020b241c88e19000a2a0c007802b175600244ac84551bba185c7478e4b1c5630ac2de8cff02c602e4001820d1b920ccc69f843b154a009c51c86e3106a3aac020883515062eac1068851005e006a020ccc507c6341c0778c8b14de17ec400803714f632cc1f381071ba204346f2892f011e0d446408121178a07fc12c8304806f20d4428858880572a1c6e48c2b0b7a33fc0b180b914fa331c1dd80ef0fe6341c5418009001e185c74780051c96000400183410a2a00ac03b85b514f632cc4c583e7193e0944537841d006e04540318d130b1a3aac69f8e8118ea14cc08d402b95060d0453e800108aa000c1c8802b042214b4299843512b6029c035402b80020b247158dc91bba30ac2de8cff017229f466383bb01de2a0c1998d3f1916300470c8d07000600dc6898d1d0b0224bc00781630fe629bc2fd88010012185c74781e1062200aa01bca7d0a2a080412c825714da1d140c6866880670e4453d8cb107ce0cb458b8d1d0e761c4c68984fb04b2246a013c34108b20e44107852d0a66323421680a70c91004e42e82530179003e5438a830682003c0028003041a139c53e8835006d003e5438003000a0a3c10382090fb60e4422c842a800b2a0c0018a81040e08241a18391187500060048003041a00140008657001e004c59b8835041608442c48a8714f62a0c59d86e311b618b45208bc50c3621dc0138a870e2a18f40bf8a8308ba24945418a87126e1c54605863d05c2016459e8033078a03da013ca41178a135c28a8161044e213c4ab401998fe2a1a009c001000a000c1018009041a0ec2007c003150e00241068001000a0ec45418b3b14fa14545208211041e2ba4007817109d62a5426e85290a5e123c31e84f700b6004c53e81711482084410786010dce10840e9401388ba02cc43584690e5a32dc02b80270bde08c406d819f03360684160805303a6026c25982390786148a007c0030012083400080050762080c520820b150e29f432b893714f6013c40f855515e23344043800f124a02a419e80af02f21e7a007ca7b139a207c2e6893700ca2364130818306060b7c5b581ed03ce07dc21182cf02fa08c2003c0470a5e0bca000c003000e00641018005106a0844107800f001208341ce80010006001c0028019106a003c1068a8711062a0c1418add003500063718a410c5a2a0c5e28343050611744ed8589000229ec43b8a870026123c49e8715097225ac5b28956806f2a1c14180250037162453d4019950e2a0c53e8003000e083c44181e106221852003ca83147600140048103185616f467f81631b92003c69f843b1c9602e4001820d003620d428b8a53150e3aac1a0803708ba0094747861712b201b46ee835f1c32188c11280810b1201440638cb302220fdc74080ef191629bc60085fb005e3314003801b000608340078005106a2a1c0048517006e009403686230b1232cc615802f198a0f9c70c85bd19fe058c6e48d3f087602e41fb80ef191629bc2fd8ddd1802341c4ac808100a2031c0888e8114760d7c37186171d1e11741a08eab14a6040c725866301e214d41b289ab0216010464f8e1f0b02112a003cc3f028e112c70f800707222a9405a801906d6027a017c45d150e0d04017403794f6188c2c4401b950e29f400d845d00060d04017ca95002601fc30a401b801e34fc6638c2b19620f9c001800514f6002401b8a7d108e2a1c00d8a7d00ba20dc11e824f0121006e1a0845d1b9233fc2de83bb1a0e02e40778c8b1bba30040368e190036017430b8e8f085e0144017833f0e8900be61585bd19fe058c6e4843b017229f466383bb01de322c53785fb0112000c12781431a2600bc04a403794fa2a1c02e832280272a1c54a80ab0a35003e0018207150e0014147834e800b2a0c001820d00122a041058a3b001e2374543820704120d1c49b80050192117401b820d1502082c1048a3b11ba2a1c1038347126e01e4540820b040e08241068a87068e24dc5b38a03124a004c36f40799412132c49284830daa004c532403792b21b8c1e481a30996292c5288925142201e40bd818f14f6042403288d9104a25d438b8ac1174200da03cca8103fa1b8c4ac8a8714762b9c106854900f2135c5d084a912e625d4478407983fa1b8c51d820d178a16844ac835f150e081c10483471816163400e8bb700f62404560403786362aaa00ec03315560164055895480272a1c286848b02561c5418188d914f5003e5418a810026) (ReplayFast.packedGroup 6 0x3400989f7021d004e0028011000e29ec00689371502188c23e85cd0002206c001820d0682324453e8515030e0c7c6168925019900360088a81000e2a140068341000a000409e8a7d0a2a035c53d89f7163a123c30a400d94f61734000881b126e01f40808c12800f00040088a81103600143118007001a11f4067400d80222a04002800d0006001c56e8013150a080c00ac3410002206c001820d0c5a20d452086e301f610da003c005001a000c0038a7c801b00440028013001a2a040008ca115fa063c387870d10ee12ec46f81bb03e62a12006c005001a2cec001400d94fa017400081710a2a00145e9853f00061c542418011150212ec542814b0cae24dc009881b041a290412780ad02ee0b7c2e48155001a27743708797105e1a9c41c85e902e9004e00080111502206c0028003041a010c1ca8a7d08c6004c00880011502010c53e8c90802717cc1a08b4b0196014406380dd0c7a044c10c893d106a1b8c6448467026a063c33a8560802300141058002801738ac164892e800b004c000801100160014542834100060834540881b0c4620d41958a7b09e211140a0401394fa0014542800b00061e2403a810e8023002c1a08486801f2a040008455026e2dec1a084450c29002e0028a850002000c106800b001e295c0098001000608346278a5711ba0d04146801113621fa447684db14f60abc3d78554802732443e98a7d031e1e22007ca81000607f400740118bbe29f2007ca810016237449b8005150a0004001820d001e004c5408005150a002c0078a3b11ba24dc1a08003041a05ec3e484f111da16a4249877909ae068c0f589010021004e53d85cd104e068c00a866c80231b8c51d80010006083428f8b0f0f521e8c0b6400f8bbe29f2005c005150a0004005865714ae206c0218a7d12c628f453d870d0e1e0da401c400b80062a040fe800f000a2a140058a8116f624dc1a08001000600445bd8a8100161b8c51c8455072224dc1a08001000608340bd84eb020a1114524825f0b52181c5588a7f0a2207ac3dd831b01ce1d0c20382cf0a9202640268233056a2c3c08980e90f521ed44ea8c36802329ec2e688270bca04040dd8011156e2552008c0110906259c01184930cea242c01440119502001454286e308aa0e441a08003041a16a430385110a0e07ac18d80c9106210fc14a82cf057a039c3a1400f9502001454285df14f9002e5408001000608343e4823b054a08a2002c0050002087a002cc2b0b7a00141f186af070637240018a7d0016003c0088d3f0876256430b8e8f0002206c081813d198a392c50e83411c3208343118bef1d56294c0098e2b05920e4422a81f913ce014463e80c702263a0432e86cb0f6232cc0eb816507ce174400d8001000608341ae87d718921c44110401b987e01243778c8b14de17ec40083d5125e051c6ee8c008027000c008820d0002188c5f78a5312b2206c0818a1d068215c451b80d3075a0b842e181d708ba02043d88c0500a231f4075865c80230a3c0fc400f800a29f400080250279002e1a08487150100160008003170a00bc0218a7b139a002a000ca83000a002400084430012000400288cf00060834540820b14bd00060048005001e2a1c001820d0002195c52b80130022256400d80130002001432b800f000600244ac820307d9006e0e8883514720fb45888c230a5a14cc59d865b18e207aa008c0130002001452b8657001e000c1068009150e143441a8b2315222c44008870d06d20bfa009c0050002295c004800f150e118c001820d041607f4147820715ce0a34104854912c629ec0098a87068e143436f848b0e29004e4ac8b7f11ce23a443b8013150e07f41448a99041a0a34573828f0a9228e45e2820b12b2295c14c8a1116fe246448e8bfd0cae08341468ae7051e152452b88e711d221dc408881712c629ec543820704120d1c081893718161c5400e80f70e2e047c21488aa8027135c28a852080030024002800f150e000c540820704120d1c0fe8d13185616f467f81631b92350421d8ae70416000423182c91c3238ac05c820d170a0e4406483e31062048c68380ef087e34746458a6f0bf620046ee8c0100263a3c30b895914721b8c2658eab003605ec3dd84eb0a920a542d18bc5059a0264090827b01ce2c842038dd1158637944bc8c811d02053a00dc003001200140078a8100022a1c10581fd040e08240098eab0c2e3a3c6ee82c91c56386461585bd19fe058c6e48d41087602e45c283e301de322c53785fb1002341c6628d1314f632c4019822f0e36039407e805480272a1c1a38391150220c40648463126e0c6428680a50dbe00b402f821b06060efc20380f5052a05ec0c78a7b05161fc446c892500cd003e5438a7d0012003c00288cf0006083428a801302e22e1452b801113a5004e53e851500ba118c00780050012000c53d804f14c6004c540833f068a081c165818906ad004e28a820d14c632e41a281890b6e06ec2d48550801f003c5434011841e08442998aac801f30ac2de8cff017229f466383bb01de004469f8c8b1a0e006c65983e714f6262c58b8dc91ba22bac70c800f000a000c10681b100020b2471581630fe629bc2fd880100120d040098d1318ea139c74786171d5633fc4c58c9f152a1af42998e810371004e53e805d05a2004a00dc00f14fa))) (q (ReplayFast.packedGroup 6 0x7c0c98ae3007a268c322802d05be20844fd8577017d00ce00189f480632a040008a87065e121a001c0350efe001451b8001150e0cbc00180d9150a2dec019803114fa00dc01a877f0002000c019803114fa001451b80d9150a2a1c62781c2806f03540c284810f5900c640d800100621ccc0658432806700d4002800100062a1c199803315f900d6540800102a62a1a019c005150e316c0008aa11402120c4ac82e102ad00c654b8a80805b0fa403783a280572a1c2488646804f295401540259502295c5b4400b80162a1a011c19303220bdc53240218b8e244200fcacd03dd007636c89af0eb61bf200cca8702f6007200bc005150e071c38180a2802726bc36b400b88fa27ba002ca8700022a0c1978463000a1454415851b01760c4451c800b1502009c001878b001230844ac841d002e020c00f80130016009c00480011502000c51c878b18422a1c54180050a2a0cbc4158463017610744ac80170106146c188805d09f205c40ed813b02662a2c21980d5186202c441a8018802729ec40f80370866035406581450139002e0008153150d00161648001150e2a0c197837b1bba004c7158c2b14fa33141f180250062000c0028e8f006634fc0138cff001203bc3f2861712b2322c3fd8a390f161b8c41a841d05fe282c00b8b111c321c44380870d0e1e0de453d8cb306d20f9c7258433087a04c45518c33018607a4016818100162d24236880d00420bbc1a68023182e3a044bc87191742137a019ca8702a60002018c001150e054c54040279502010c53e80010006009a017c81b16b9009e54380011502324440d8be9066e032c55440138002004c541818b150e004c23e80011506009c197802f14fa00c41068211041600cc5404031950e004c53e86e300022a0c1978479147200c40008a8709de11f409f893d038a12ac4ac89a4806300c453d40338cae20d42c4855c806329f401789630069004e543800100260844107833b00622a0c29981d512b500c6009802f04162a0432b820d14fa20d42c48a7b0002084454380310c7a123c3758c33150500c6017801314fa082c54088350cae08342c48a7b00022a0c543820f04220cec3718bc9178624f41d783110c92183c02f845506aa0db2009c02f150e000401985530062004c5418c09065e118c28a8311061a20ac12e801f025e0e3401bc65700022a1c541832f12c61e2c52b81b115362a72009ca87006e29ec24880310002123c0094037950e000419b8a7b00621e340004031805e29f4018803512c500c61ca8a85150e000453d8ac515060cbc018848f092208b201aca810002054c5434033950e0004541832f006a00cc604807706220b641c64033950a00bc53e844314720e543718a8308c60004543832f1502073463d8959006e135c283851117ae0c6c019848f0922135431e8b2715de016405082a70a6a039c1ba8567080500ce5438a8118f61b8c51c803709ae2f5c18d8a830a22141c1ca8959039a118c000832f03aa151c5328aef0bda0a9c14f8127172600cc0748534806f2a1c0e68039091e00da01cc1cd150600040ea8037950e29940008a83065e113c26e84910c7a2c9c02c876d06b62bda01aca87150a00bc53d8ac5088500ce0008a8709ea1124274403194fa00042d58bc30ae624f44ac8172804b0094193402f80020d4c543402d834a09c45ed8a288057253439e4029950208740608544804f12141d782f0804b16f41dd83e280473a845a740219d560dda00ec1fd03bd006e286838e8033057c53e40158f0a0aea009c16f0b220afa008c27713a204ec120400f874a3252006c65711ba29ec380881f139a173449b81bb0a4a16bc0108898800f14140004005800a002441a878b08c60c6400083170a1a0cbc0068001062e2e640e6896314ca001c53d400d96221c04387870d0e2229ec27c8a2d12b2123406a865706d219644498401012602345b08059007e0dc2002c78b000200345cc896314f60acc5428a87143a0012006c81b000231b440380cb0865001e197850d00622d8426f400580020acc542832f0a1a118c18c84f90062138c4ac8b610b0606a2001ca5706a62a1a000ca83000e00140008a7b119a032c0068003190617cc5434003801a000c1058a80801b0014000800714f6209c543800d1906038c22e8136801b0014000800714f6118c5408a87119a032c001820d06820f1c0d1834a800f0034543800f097600040038bf902e229f40c7881b19120d04034400f801a003c0028001000e206c30f894100062a14543862302ca080c00c86bb076a00540178a7c801b00140078001000e000c1068011150e00340098c9101a229f2009c34100da03ca008c005001e000c10689b51509003e001800f0406003c0028001000e2a1c0098341075217ac466861f1282206c0b28455086a010c0088a7d106a3224233818f09762a1435d82df0a7e0f3401d400f8002004c5438011000e010c53e800f000a0004510804314fa1b3c542861114c20522009c0110002001c0218a7d192100460038003051e004400380050002004c5fc849d11d9004e0008005000e000c1068a851456082c52b854a802307e4543400d91da120c26840079502000c10580050002000c1068a81147228845248a07150e0d041e34005950e001c53d800100222a0440d8003041a188c1958a7d000a) (q (ReplayFast.packedGroup 5 0xc53d801500120014006401780022e64541400b80162e6200aca81103e1c042cf4013950e054c000400b80160ec2008c00b166d003e1c88b8c8017155c00540038722000c22083f510d1000e002800900162cdc5c2800109f20cdc001800f001600240028b36801f2a040bd84dc8017003c00540038026195c0028a7d004e000c54185110a1a0004004800f00160ec44ac8a57146e237410687930f2a006c50682250ac6285422e8015006a005c2d3887700220014004800b0762169c32b89370b860702008c2b5102e004449b81bb051624ac02f894903e217a418d8ac0802f002446d8004802b004c53e800500120ec43ca87930cae236c65e8b3c80272a0c000833715020a8c0bd8aef1866081c56b400f8aae2a1c0a980008013000c004400b950e00043a48a8100162a0c53e8a8700020cdc4b18835004a29ec458802b091e0052005c39d150e000419b8a810e921e2c0d88a8313ee1454116848f0b19000e5418a870002000c00c8a8100160eac022400b803200c400c8a810006154c5438001065e002c00f80050026003c3718a410fa2189c3e187768027005c009400b950a0c24005813903260182007c0191502000c543800f0b56012c5404017800629ec0008a87104e007c197800514b61d7c0c786ff0042182457e8016802729ec427801f00062a1c0098001065e001451b8959143a24c412a87990f3a007401a401f950e29f428a800300322a040c48001065e0b2c4e78029018a18f4463401980322e64000401980460004543801f09f2195c40d801300060cbc0028b31005e007c0168019000a0004543832f003e063c0118003025a2a1438786570026236c62f402d8046000c32b881b002630d400f8a87005a03240bd82a305261dfa017cc9d0c5a1b8c5208a3d0ee220d401787c715aa071c43f87b8805b004c40d865717d1008e00f800108e629f200fc01314f6007c380881b0cae28f200fca7d0002000c0c58a85000a0c02009c003150e0004009801f15020eac022401f8006295c54387490001004e0098b990001004e0098a8114ad00561ce822c8027000c0008a87065e295c01b80030066007c4f289f913f6292c00a8a7b003e004c0018001150e0cbc3ce8a7b0bca007c4fd8005146e1b2c01988270072295c0008a87065e003c011802c807302fc3718afd166a005c630403794fa0b6445f848f071900d61908004802b29ec2f28005146e1b2c4138a870002241c12a8579135226ac2e085c7109e1aac3f181c9037e127c00a8602805b136c2c980c50c79007e0198003041629ec4138001150e0cbc0028a85034e11f4277800b079e28dc53e845310e2) (ReplayFast.packedGroup 1 0x155c541845d150e000c53e8b85000200240028011001d000e0008009000a2a0c0098a810016004c5408a83000e2a1c3ca8793002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804800000600000800000200000000400000008a000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804800000600000800000200000000400000008a000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804800000600000800000200000000400000008a000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 85, 87, 91, 122, 157, 183, 205, 206, 231, 234, 243] 0x804800000600000800000200000000400000008a000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
