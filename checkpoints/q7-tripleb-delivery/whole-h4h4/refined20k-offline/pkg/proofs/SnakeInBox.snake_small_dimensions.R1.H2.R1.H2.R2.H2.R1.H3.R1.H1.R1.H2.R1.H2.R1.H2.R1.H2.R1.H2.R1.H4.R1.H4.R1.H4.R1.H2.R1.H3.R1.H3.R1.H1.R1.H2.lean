import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xc217c2b84f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x17e2bc4f88f)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c234466891)) (.fork (leaf 0xd219c32829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1ea39462865)) (.fork (leaf 0x2022043c841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x106a0b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4568ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd1d9c244)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10218428821) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba354668c5)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d638c6586b)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1662ac51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x108a0f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c578a7)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x19222424809)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x13224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1d434865) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844f899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd214424809) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3344684d)) (.fork (leaf 0xd619431843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf616c1d81b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2b44680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcdd94242)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11d88a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc29833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b124a)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21d439865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233448851)) (.fork (leaf 0xf21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x18620c21803)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ce38c53867)) (.fork (leaf 0x18622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1b434865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11a804)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x123816)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446684d)) (.fork (leaf 0xce19431843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2844f89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcbd9031e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbcd722e2)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2d44a815) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12589a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d42a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de3ac578ab)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ca19422825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c63857)) (.fork (leaf 0xde19c2782f) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2c45788f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124818)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac33863) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac738e3)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0xfa1b43584d) (leaf 0x105603262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x122814)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da39471865)) (.fork (leaf 0x2022043f841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdd5b324a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1ea3545a895)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d239c71867)) (.fork (leaf 0x12622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd259d338)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba3446688d)) (.fork (leaf 0xd619c32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc39857) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x104a07) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbbd702de)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c434851) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2fc5782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21d432855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622bc568ab)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc758723e)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ca1a432845) (leaf 0x12b826))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a22c448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd5da4346)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619431843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15e2444788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x79072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043f879) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdcdb224a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea1cc32855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17a2d4568a5)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a432849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1322240c809)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1a432825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f47a8bd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4d62234)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23bc758af)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19a3144684d)) (.fork (leaf 0x1c619c32863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c4781f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc39857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be36c678cb)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x121892)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdbdb024a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842e859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61ec3786b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11e23445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x120810)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e478881)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16626c49883) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd7da8248)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd619c31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1b43284d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd0d9a244)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x2022043e861) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e80c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12689c)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x20220438841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc357f23c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1c61cc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be27c4781f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e434839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x107607262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2c45688d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd1d9c336)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374688cd)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x128820))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe15c0f817)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639471863)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13b846))) (.fork (.fork (leaf 0x108153) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437851) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c5b8a7)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x10e1e9)) (.fork (leaf 0x15224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3446784f)) (.fork (leaf 0xd219422825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd216424809) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da3344684d)) (.fork (leaf 0xd619431823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1be36c6b8d3)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c66851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f87d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbf57723a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdc5b1360)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644a889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1be36c4f89b)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12222408809)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ce31c53867)) (.fork (leaf 0x14624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc4d82302)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1a432845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ea1b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1181df)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb4561234)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x10d18f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x123896)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a23344684d)) (.fork (leaf 0xce19431823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be2844f897) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1da3ac668cb)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69853)) (.fork (leaf 0x1d61ec3582b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x121812)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce19c31827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbd5732e4)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xf61d439853) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1021842f821) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1722dc5a8b3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc8589310)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f478881)) (.fork (leaf 0x1c629451883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678af)) (.fork (leaf 0x13625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x124898)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd619c31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea35462855)) (.fork (leaf 0xe21b43284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x122894)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043e879) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc157b2f4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdd5b3364)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0xfe17c2d857) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22644b889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x17e2dc4f897)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xe21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x14620c11803)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee39c71867)) (.fork (leaf 0x14622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de344678c7)) (.fork (leaf 0xe61ac31823) (leaf 0x12a824))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb355f2bc)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45688d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1da3345686d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe619c32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x105139) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1a233c668cb)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x87)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d875) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12581a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1da3ac568ab)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc758730c)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de37c6784f)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd65a5348)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe619431823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcf597242)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e63ac71863)) (.fork (leaf 0x2022043f861) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc05792f0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619430))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb2362)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc32835) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17e2dc578a7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x15222414809)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18628c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f88e)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0xea1a432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1de1bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb214424809) (leaf 0xba15426845)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac32863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcd593242)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11d80a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61dc39833) (leaf 0x134838))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021842e851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1942a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1541a815)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x120890)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c460881)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb155b2b4)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc35867) (leaf 0x106605262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b45588d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ea394628a5)) (.fork (leaf 0x2022043c861) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11e88c)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c59873)) (.fork (leaf 0x117197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdedb624c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5c14144df88ba1194053847f050d134e5378a3d0e9d1346148871f0cd2198a267ca750e3e131e50e8a02898729a412b807301d112e612b81a9049512ce14886690d4e198a255c19d049d12961278ac90491128e1d583a7050d128650b89c5149d1276534807f04ae03a224cc96f12e20a1224bc55f037605ec122448f884e141a246c4390a6213ea236c92f126e2a0222ac8e108a9116611d88c508ab239414544538de62c44376444f822a045c143443794522874281442d89f610861ad8359050508ee460823b11890d2e1a583470505107e18f8325050d10767778efe86730ce46a8441b8672353a20cc3391a99103e19c8d4a88170ce46a440fd81fa31ba1fcc0fd18d90f8607e8c6a87a703f463443d181fa319a162c2c518c10e561628c5e87270b1462e4391858a316a1c7c2c518b10b1e1638c44871b0b1c621438b858e31021c4c2c7187d0e1e1638c3c870b0c3c5f14383861e2f821c0c30f17bd0dfe1878bdc86fb0b345e042d385a62ec21bbc2d3175d0b861708ba286770b845d042c997260cec1648b8486eb0cec5c0437394ce17220abca6502ad0dc6535809306df104c083436d8c3e1e321b4c35505050d7e33c86f086bb29c4265834f857e0c421a6c6f70cde1b4204cc09905050d2614785e5112e177a1a2c10b14d50ce66a280011a8d0b963ae875f0ec21d8c1458881110a2a02168ca6b14e2010c18c804702150b3e5358107005e0432165c97312ea0a1204bc5fb012e29ba163cc39052230ea162cc5518ae0556342815514dd0b0e6388c73057b1a8c53640fd98c60a5c63240f3981a03cc607400b8016307c6068c0f057a002c173830f183e03f45e98be317ea002c6108bfd180d0af65f38aaf17d103f66078c0d17922a945e5400b868a03f41878be505ce2f5c1728bc705a62edc16282c3058e0b2c16782bd00163bf477d8b468017002c5aa42bd857a2d8a167c2cf16d90b2e1658b7a858f0b1c5c542c385862e6a162c2d1175103f618782e7059a0b4c1708bf917f62f9c5f48be317a62f545e48bcb17862ec45d180fd05920b145c18b8516fe2dcc0cb8b7081fb2e4c5c68b8f01fa0ce21a2cbfd18150cee19d8b6f051a2dc219dc2c516e50ce63188a6a861f2f641498bda85cf0b341728bc4859b0b9c18782cd05920b145ca8b97171e2e0c5c28b7f16e606545b8430f85c22e92173c2d317650b9617282e105a22e9a172c2d317690b865ce8003173d0b4e5d5828f17590b4616182cd17310b0e16382c317110b1e16582c716f10b2e16782cb16d50b3e16782d11df63be45a242d180162d4a167c2bd16c10b3616182c9170d0b0e16382c316ed0b1e16582c716d10b2e16582cd1df23bdc5a142cd80162d42165c2bd16bd0b2616182c516e90b0e16382c316cd0b1e16382c91dee3bd45a042c980162d3a163c2bd16b90b161618b65058a0b1c7798ef116790b1e0058b4a858b0af45ac42c385860b1477a8ef3167d0b160058b4c85872d6c15eca6516ad002e5308b488013002457e800a855b002457d800a8553002457c800a8543002457b800a85370024576800a800f0024566800a800b00145488006852f00145478006852700145468006800700145458006800300045448002852300045438002851f00045428002851b000454180028517299c5318a7c850f29945308a7a850b298c5338a78850729845328a7684ff294c005426994a2002a12eca450015094e4f3800a84832544005423f8fee001a11dc7f5000d08d63f8800684631f14001422f8f82000a115c7bd0015089e34b8006844b1a5400342118d26001a106c68d000d082e3458006840f1a2400342018cc2000a0fac65b00050796309800683c7184400341e18c1a001a0efc609000d073e3038006839b181400341cb8c02001a0e4c5dd000507162ed80028383176400141bf8ba2001a0cdc5a5000506662d08002832f167c00141958b3a000a0c9c0070b3600120c8c0070b3200120c7c0070b2e00120c3c0070b2a00120c2c0070b2600120c1c0070b2200120bcc0030b1e00020b6c0030b1a00020b5c0030b1600020b4c0030b1200020b3c0030b0e00020b2c0030b0a00020b1c0090afe002a0b0c0090afa002a0afc0090af6002a0aec0090af2002a0adc0090aee002a0a1c0090aea002a09cc0090ae6002a09ac567001104ce2a280088263150c004412f89ca0022096c41d001104ae169800482030b4400240ff859e001207cc2cb00090386164800481bf0b1c00240dd858a001206dc2c300090366149800081ab0a4400040ab85160002054c16b0009029e0b38004814b059400240a382c60012050c1610009027e0af8004813b0574002409b82b6001204cc133000101f6097800080e304b4000406982560002033c0ab00090196054800480c7029c0024061814a001202fc0a30009016e050800480b3027c0024057813a001202ac09b0009014e04c800480a30194000404780b6001201ec059000900ee02b800480730154002402f80a60012016c051000900ae0178000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1941cd472d87422a8c1cd470f92222c2c48b470d848e2aec12544ff94ea141456484fe812f025c087458392e2160a056c2930159140e2818a7489f713ec53a470b8a0a29d2384c75714dd1c1e3a98a6e8deb1d5453746e78ea229ba370c0070f7d1b4e3698a6c8dbf00043e34569855a15a2074c0e914d11856149861482af05540ab46db80020a522fec09514ce17f22ebc0030bad108e148813685370a6c2114699852e1a6236cc28f00d5038e0718a6881db03b453440e581ca29a2073c0e714d103ae0758a6880630a3401842d5800a0b52273c2a109cd0176001805c8cc70a4433141f783ee29ba0fcc1f914dd0a26003828883f707ec5374313862629c2367c6cf14d91b263648a6c8da31b4453646cb8d9629b236ac2ad149d0c6e18d8a7086230c4453846cd940e29d2004c00914a91b165008a748d83282453a46bf940a29d2342ca0314e904260848a6a820f041c53544fd89fa29d2326c28f0bbd19163268a6a8ae319145354489801215c2242c485091229fa2d8ca6f0ebe15121c5ca6d0d4226f436743818b6229b2170c38b070230b46178c2518462ff4534811d14d630346098c0105c22f9c3108be887030e04606868514d22ff460082e117ce02dc5f446bd833a09bc12846bb85d60bc414146ad94ea28ec3938602819714ec0a982e6818f032c06382828d47243c59489148d2f328437f8ca28d2b0cf425183788d2710cc1414691801215642b8410d821a29aa347ca69016a046c073435f8dee0d7a103c453040e1bec145468d91ea23f4540468b93aa1a264d68b2b134918de31b8b9087030e0460b45118a223b0a343c5111d811a161c08c188c2318445de460d8c1a2f3233fce9d09b63a7a33dc1d7156a076a33ac4d7098a29fa193cdb7064e36e2335ccef0eca33c2332ce0711ce3822330c81905da244232fcd2b04e634a232eccfd19fe33bc6788ce31596336a32dc8f71501195e04a80910cab1d3c537464b94ea266c501464994d2039455480e28c8f0afc23c456b94ea15ac5408a111409190653882d9081a17ea313c2a70a3e11722fac8e311be2a022f4c2a308fe11822d3c5e90adf29a40768a9301d10e0e404837d8b5a20da13dc6a70d5a0a12139c27304f629bc3da8a6a837b06f40dd8282846308c453a43178d061ba2187c31714e10b9e26c85f4859b0a342d342c78d6e1ac414242c58ade29ba088c89711260a1207eca6b068a2a8c08840f3936e258c30040f187520e9453f40d39b6e0cdc6dc400b8c82191c07e82c505a6314c163838306fa002c16682e7061e30d46118c3717ce2ff40788be718462ee40698a6881e32f045ea80f317d22f9c6128c2317922f2c078862714d503ce5f18bd117c22fdc60380f318350df61be8bf117fa30121c1cbfd0706301c60e800b186d191e1618c7c8c8331fc647438d858631ea169c38d0c820e0460e82d307063022320cc330702305c6068c0f186230945598c2287030b4c5fe8c0485c30b245f642d385920df45f942c98702190432382d305c218dc16446478c222efa320c60d179d18de31b8a6b171e17145c64637971a013c5c746359a6e001c69c46339ae200146b946319afe20646c046299c6e105471c45a39d2626fc74a45118b463afc2888ebc8b47168c53a46139dbe0ab477043859dce0024774438386fa2fdc1c2860d05ce2f4a1bec3830c2618441be46138c1a2f42308cbb914d202045dd460f9aca0b046b141f383e629ba111ccef044633c2306cbc9012a2f2a03bc07700d5182e15b82eb0529182633c86ee8c0f24ac4948a8085bf000416f829d0529081e37482070dd918167038e0911fd180e53a8a011662281a1b4c35106d107f60fe8a6e8c03269c58c89ae8a03140453a45fb94e2107c14380430a41037e1cb80df073917d615f846e8bbb257c4b082848bb71b3453645d994e2104c2eac0490621174e227803701cd17460a881f28343068403545cf88fe120414345cd817202f41414447888e111414145c994e20c6c20a45c790fe222414545c3813e02a423a4205840a0a1a2e0c8fb12020a2a2dfc41f063116ee4db8803134d07560ea8a9b03b116e615f8a708b6b0ad423f85a988f22adc239457d868215f2027c04f14e114e64548538806700cc53445a590020a122d1cebd1d7e287a2d0c6f116021bba2cfc80312e6269a2cec96d12d60a1218ac31514e1166e6538cba8b3333bc1048cf0821f043c535456b945e15aa2cbcea705423aa22cacac7048d0eb670383ad1c11164e0888a6a8b230a2c2c7c7d31191042e3d687b10689025e5358aa10215025604a809714d516366ed8dee8b17390c14d8e448b0b3b242c2458994d609d408545878eb229ba2bac5751da516162ba8ed0882b105453845838d3619fc2684581900a20da118c505158a13ea0fac23103e915fe1248ac3048915f628684fe8adb290c2b6457b8df21bc22bcc6f90dfa2a022bbce79090639ea2bacecd05523b3a2b7c7ad0add15ce24c8a008adf28ec2b6c6830e9d097653785450e9e09742b5ca371501159e39587290509155e0da82448a8f1a844d8454594de1d6458f87508a871ba458a86ea83eb07d4142454194ea068c28785028a7f11d456c84768a73229c142452194e20c6456b83148a3320144d44319863229c228ac72714e913a613a824e89cb13fc53a44e385ba)) (q (ReplayFast.packedGroup 6 0x217653786770e120844378485b8a1e141a42cc11714d5215e13a824890ab113c087484b92e6212a429cad908e91706677877319e1073e70385c11c11072e0e781cb118921464ca8684909f1bd41058654909b26f44d341e19192078446045b18cee16c2425c7cd0dbd212613382791019149e293847d08e5211e3eb81be908b096c53689bd0699210e17782e9050520f60d881b3050520ee0d281a7050520d6715892d1c5920ae6a987d71aa9203623e880c8ec7096412a8a7e8ebb1d743b148298fa620fc11f88c882532bfc41e4123984a308c0918129050d209e4138a6a8ccf0a143338662904f09d408347638ec62a02412cdff1c2501b603686d8904705d412246c994da204c364455784de155a40fc9b513762a021c5c38b10272c342ed481193aa0c5a407ca6d0b5e26f437d85da901b11ec53f480b8ec20a2a3ffc9bd0d4227544d447fd8d361a7c14247fb999a338a364c6c90d9e096c15e84a48ff316bc4de87f790722c8441d45ab8b560b322c8ca6f0cee1d7c3844227844e083438441bf906e06fc41f445988b211542f385908983130425747f58d4229b205fc25504c6092a05dc0bb017e0a0a357c2850d5e0b323f9c52f0a7a1b123f8c46f072e055404a85448fdf025404785708fdb1e443f5c69d0f1907f60bd817d06d1051e5378203028e07f2357c6b30d5e0a123f3c26d04a11a9635486a505091f962d682cc8fc310ac2148282888725dc2218a7483430d5405d81a08fbf179451387db8faa1ee23ecc95912b60a123e7c7cf0dbd1f263c886ab0f191f1e2c38b130de907f653781fb154e07f2349c4310d251f1615d86da83731e9453741b794ea14cc27d81b9036e0a0a3e1c29f0db51106220843f05051f06066840907c50686048807303411efe30b864c8f7b0bcc17a82828f7725944b382848f73247c46044a188fa149c23c42ad924a0ab43cb84a08f6f29a40768a9d01cd1ed629d815108dd1ec614385cf028a11d23aacde31bf91d466f18df68e9f36f46e9437f86fe369a3a5cd911b4d18d66c88dac8c6318d4318465f99ea342232dccf51a1d18de2ff8cde8c67332466f4613999233921e8c3d11975183e6428c9a85870b0c64a440b990a32521c9c3930cbe36fa1c9c37f0c6636a21bfc60f06fe0e4c2058d5a8c1f183c6c9437f8c260dfc3a78d208c2718443a58d0a8c23183432d8cf68c1b17fc31b8ce08bff17fc3098cca8bff0f443088cbc87a30e3c1e88ca8871f0b0c1c78c9685870e1c1618c868ba7007400d8a69016a174a2d1c415129101ae14780b900ea06cc03545658f2e0ab449589c5144a293a270c7b90bfd0dd6525899285f3138417c41598aca0562164c2c918260dd43068c2a870f0b241c385a3182914463a885108b2f165c3aa47ab8ea21d523d3ce751d091e8673b8e828f3339d4741478b9cb2399a3c2ce2708351e0e7018e188f03381470b477f9c06385a3becddb1be11de66d98dc88eeb36d46e54771881e367219ccd1506711db668b83388ed733b4680476999d634023accced1a050fe66618cd48017002c65942c987f20b245f743f997d6300a1c2ced707090e5676a8384871b3b5c76d43779daa3b6a169c2d31939002e169800b193d0b861bb8c8885a71d641c683f9072a0b841698c508eb30ddc646475786ee322a1c2ced9070915d676585748a233aec28847559d721442343ceb70d0d1d4e75a86868b2f3a442cb47519d1e165a302ce8d0c0918a67458604885b3a24216441b9c6a106a20cce330831162e718858b0c5238f22c5c58b1c91197e6d286338c1e363a207cd61081d0f866af83e087a735741e946319ab20e4a307c40b0c6218cc6ab860f1acd18ce3198d748c6318c46c143399a4e0ce21c8cd2507210e2669183888c6b347c1bf440b8e9e102c31a8d1d0cbe34b231ac6351a751d3e683874b99e6196e66e8637998e184e65c8611994a0f46649838f8586320a1c3cc2906e90b0e30682c307a20e3c6258c27070d0b0e1618c748c1b30442d1cbeb17fd0cee5bf833a883b2df419d4385883a0e143098ee4870b0e14776441d883a168c3098ee28b470e1477545978b2e3a942d18e9a8b2f165c75746058c0a3a8c2d18e988c0b165c756442d885a3a842d18e96885b165c755441b883618a4720441b8b16393220cc4190c5238fa20cc58b1c95103e20784190c1e35ba20cc6331af9103e3188d8a87c30f84207860f1ad9103e3198d7a87c318c46c443d387a60f843078d6a87c318cc6bc43d38c62361a1c9c39307a6183c6b443d38c6635da1c9c6311b090ce619c83930cbe34d21c9c6351a850e4620d83910cbe34ca1c8c6351a810e2620c83890cbe34c21c4c6351a7d0dfe207837f0cbe34ba1bfc6351a790dde1bb83e105c2313c1c94377858631e21bac37507a60e441c48c4c86eb0b0c63b433b86fe1834308837706760dd431b417194ea14bc216414d94ea14cc2164137852205c40a681368bc7381c70486050cb5177e14785e30bbd182637b86088e8b0a3c039806a8c1714bc323457d8002182a282ca75068214342be8ac90a0916e64ea89dd0b7211e23a1c28f012201aa0d0c28f03410a56000829d08520a5239dc29102de053c09b4737936a27244d5434d869a29b2255c257095512362468a748e6b0e7456c839e80ef0314147808f0686069c03b472f80aa) (q (ReplayFast.packedGroup 6 0x2de05b8a6889d729ac0868a95021d08e63ab878a8453297c5858a6b082a296c27584f1027a29c41148049084108b652a8a5914fd08a611c822d0452188211cca6100a6042411c810e8b2729ac0868a970b25014e029805703ad29ce53480790add299e7078a65930e387c2c54661923e19822c4ca6b009a1622531c06100ce075a530c05b00c6075a442c6fb1109297e5748899123e201448847238e4a1c8c1424a5d8042007c0918a6894b713c4275805f04ae29a252ccdb714a636e252bc5dd0fa21b7a52acdb91b6e0cc4538433586620cd453f4a53866a29c2528ca6b0826013408745a5900e1692527ca7509fa2b9c2814a4d8dea2c3c3834a4b8902052c4354a4994d609bc0864a4793aa0b1c4d24a45901a048409385ce81ff03fc14341d98b9e017e0e9805f03b128d65378cd90cd628ce6718cf888ef133423a8ad908ed077628f807f03b90e1e5348bfd070d28b601780e694570b2c40a86de840b080c1024a298a26141a510c6f70cee1bc22b6c56d14dd121608c811b090a113a444c4b51111197667f865d19b2338a122c24d1556091250fc89f12721a8a49dc2b7067e1f0a43cc8951275170643c85c105151746537853b0ba1285e0628a128eef33bc3bb8cf09427023c36c40b1815e02c41414a1187e629fa506c9851cc5282e15f872c941305444354477899a11da503c6250c460a12502c07f01021ee2501c10715520422500ca3d14150e6e1ce8ad5073527f6152828693ef010c04b4081810229a24f7c71d143a282a4f4c7271476282a4f3c003076e0a1a4f2c043021d278e0a7846e93c300dc49a47e9827a074a105c20b0ddd07ee3f486de83ef29bc0fd8aa103ed277e09e845c8f9f20043e749dd866629fa4edc9d513af201445949d3805a03f24e7c037050d272e13987088513046414449c98c3e29aa42cc61f10b229a2310c34500aa041a06fc9c1059e037c14340b7816e1884535423f907e06fc11f828a938f28ec36249c194d60454044810c936b039402d80e6898312c426048e1867a030420288e09357104c4cbc093072d02960e980a503ad264e0aa868308e5263e08c811b14fd26360a28422931704ac14349158f521fb241ac06300b607422b9ca75147615ca1c3c2c9070e239c6064785924e10541e189168cff0a5c14545118cfe14423abc8350f0910b633f842c8b1720d42c54631922a1d5a308c82b0c610f4e41583d28677245419d86111a1d0f8641583e08ee320ac3b842e1922a0b82169c91505a50dfe19d891510560dfa31bc915067618da306c915067618321c9c33b122a20ac1c98dd285870cec48a82c292470cec48a86111a110f4648a833b07a10e3e48a833b071d0e1e48a833b070d0b2648a833b059117fe48a833b0bfe33921fcc00b07f11eae33f87aa8b2f19fc2cb46058cfe1812314c67f0c511e2e491878a883320d420c441b906a38a420d4987924639524c2c9231cad25fe53480b507ca03a24bec151084525ee13784aa92f3126c4df89a892ef1864454890e92e30a0c1b4896f85760e5a0b9c16f02e60a0a4b6c2870b9e0a8c22f4967893626fc4d44951850a25443e688c092cb05ec0be82828ef7166467e47778ef61ddc1454963857e0e5a4adca6b082604341a2808f00920a0a4acc321053629fa4a9c7a90d6a1e32461c8c3164223124a8c89b113a0a124a7ca6b016a04324a6ca6907d600d4072494999de088467843b987620ee453f47f38fe614ec3938a6e928f095c386494582ea09b4126494384de02cc1254941867624541c786970b350c86190832314fd24f603f8081118124ee48f8910926b29a40738a9b01d524c61938dab1b1a3652494c6e716361952492c7a50e4a21d2484c5610c05002e48a8c7f1212002a491ce4f0886394248acc470282312233fc67f14e1242617082d2920718642f9864c84b7096c47fc6a114d923f602a805301d123e626584ae91eb18742de87e491e71a5c64048f1857e23be265846e807f00fc019803089bb137426689a891db0fc41fb8a7e87fb0ff41f148eb924e0fa438748e9947625a450542cd850a0b1c30e85bd05990ad615a83a70e59239e612811d184523861f483e2838307040cb82848187030c060891091b70afc20283a091b3186430e82848d0329b437d838b8d420e2a259c2850b3a1a042594847923e211a469c95d141515c63758a70832b065c0ca8570919b29d451e86be917f28f429e83a0917b133425748b58316062423b48b3937a151a457c9a30d8922ae0ba82750afd22964df8a6d04f626a2451c29f0dd519ce53686a10699199e14282c70ce6199a375c2b90db519e637b86790dd519462e7853e80db021403645258a4a1424283464f8ca2193c54048a18dee19dc3794129825220fa448c32d050d0d3653686f70cde0d3457f86d2911312c453f482384da208a442c6f705151f2e3e586de910339b473e487f8292120429f487999de1dbc67848779bf6383a43ac5f30ca90b265fe82c8883b0e04072433b883a0e0419d48739b2a36aa397c0e901ca1cbc01d828690e303a401d80e490df381c1de8e0890db14ec15f839715d60e8a333c2cb0ccd21ae2398ad708ed21a672f8e6c8ee71dcc145486780f2173a432c9bd14d9218e03c82170cf5203e40986ce84b7096c40748618a7a14bc35f485f998a33322d8c5b114dd) (ReplayFast.packedGroup 6 0x2dda5c5c21914fd2e264998b1296ef1f84535880516ed16ce4b4868a8b5716cc2d5465b8cb60e225bbcae514ea14bc5bb4b8792d21ab25c2c9bf134d2e0e20a893907312e064e689a896ff04f44a24b7d936e25744d34b7b825602a41434b798f4a1c443e440ff80ca011c07f4489882212225bbc91f10f21c3c44c84fa96eb16bc1454b738faa2d225b8ca75112a2a4a5b7cec50a7a3b1a32ecce90cb92db62e38a7109960bb415f84050635084e3b2821314dd2dae110821d050d2da60d4876a96cf32d40d58cb68ef729bc66d8ce70ef5140653a850109f52d962328ab508c12d8e102867a96c301e433d4af18a662bc2519ca0d1ce11cce3998a3296bf1ad4345465f8cbe1842035c091068601aa3a1c2830b9a10843a1420f99de083c6784a33998a16646668a329047158c4114b5d96b629ac60788e7071d04de09e8136870f0e1c5adcbe7016e2fa257fcccf19c62bfa5acc91f02221c3a57bc09315ed2d5e2c58dae8c0f181c41f4b55900620241424b538102074a5a8c283169f02441cb4af1885e15741a9885a8a032bc42804b4d8e321c6c1424b4b885e1daa10bc41f042e0c825a4c91f11911a7e403869e968b110415f89e28cff0edc47d867e932f14ec4cb49fd93fa128c5a28286968f0afc29d89aa8e6b0eac0448734968b173c16a4b4381262b8a5a0c38919f2343259fc4f909e6091a59ec33f05052b8e1cb8ae307312cc603182868d831b04362493d94d224d4076892712792cb625182b5073a2cae04482869057011c084438990560e22308c82b0c210e4641583908edb20ac3b6433990560ce21bfc82b06fd0e4e41583929183287446046c1963a1b022e8c5d1036229ba33fc67f050d047653580b3023a0432594c0c114d1028615f860b014211ba593c1a904ae0932592c42109c924a653787ad0d0617bc4944b2394d629260498a4880b30e8402c83968d9b14bc29e86cc87cf0f9c19e83e2898f29d444a84c692c329ac02688268cdb25843364b21835e0d6c0478744963704fc2408462963319946f9485f99fa1974335885e962f29ac02680fc962b21bc0e780030b9d2aae287852f06a606a428349458a3e074a411c9451556208a57fc59919f1287e46c8a1e81a736dc6dc80d311211b4e3698aff0da12c4e3c7879315012c4637c86fd08d92c3e38e8914961b01e40774b0b928629aa583ca6f04de07e404f81f2960723bc2658afd814211e257dc0a708c92be62de831695ef09bc0f94af58dee1b3a043c0870b252bce402891f0e1d0d263908348952f29c418d8a97061d1c7e38f872105092bbe6db85c71b711a66337875f0dee1a62576ca7109b201341884aeb94d2095c574ca69022a29ca508c3fb14212b96402887891d31c5c4744ae189b612444d64abb94ea257455d482b9a36098468c42d390560b4c55f8c9885a70b4c6574abf9942328c55f8c908cb3373c6e688988ca7194c32c828a840307241008284865b0cb45384251923e20fa0dcc27304a215fc0ce81b895b30f8c1f683e514fd0abe15786da8c3720144aa89d5136e26c230bc6170c360a1256bca71009a10341884ad594c2298c02980ac95a726bc58b89a4959f158c0ba8250959b0b9c26c82bf15972bbc23845958b2a092251fca3f0011234e51d87171436234a562c7cd02221b7a532ca651587383c70886651be61d422e2c2570b9a091a027c5c5009e29aa560c2570182091a18bc7ad062d2aee44a8a4e95670334455490f913e24e44874ab199de08746784aad902a205c2b3454793aa151a126c247155a0932527ca1913091dae53a850f149d1d663b5875919de33c46738cdb15963362557c91f112a2462554c817134d2a2e12b81a904a12a160da894294af004400b8369056e10141cb498594ea1a1458f86c08f17185c30d82ca8e7704f439d441b9b6e221c6dc43d388361e2a1c4c38907a520ae1698cb088332614732440f8832382c71043e187c220ac2078d9e930f0f846cd458b87c2366220cc58b130d03467128418819f033c06844db89b629c2130c26114d1291e2ee8a8a9403005454249ef82da295a49dc16902ca205c52341d9889211340ec48b393aa25a445948f594ea06ac4e348b584ae20ec12548a58d760a0c349893a914712dc45247e78ac6095c06081750fcd0d1e17483471145214e44a89ee9097223c500469f8d3e23d20c5c9d514e20afc26d846e831306240c5885311691f0e401884a857710a415d87c2954f29a41f4849c896705e42594aa588620cfc14f857c954706cc06783550e8524964928a6e85bf10a41a882bb05bd183e318860e954329ac043810c953f0cf446d4a9d84e609bc494c92914dd2a6e40b881505092a5651c86c0821329ac0878aad021112ee25e84bb14fd2a4e50e86be887710ec21e828295231c743424a8f943229d2546ce230831133e53a8975099d00c6025803095170a14163867d0e2619b2544ca75102e2a1e16586c4950b11043754a7d94fa29d2541c95d14321b0253ec88f143a233638b88cc94b7223c52d40d181a20a0a53dc0c101dd29e653480c101d119b6336866294ef25a453a4a5f944a1b5252dc2cb140328745004a5984ae075a500c717140103ae259828481c703ac55580e28eaf10341f146d9819e1b62278ca6b04de0334206810c896705ac0b387130965031606280c90505)))) (q (q (ReplayFast.packedGroup 6 0x33e41c84c1f888626923e3c7c714dd3076531828696bb29a45fe8b5c983737140424c198cbe19ac5a44c1794ea109c29784e4982b2d2431b866b0cbd08b620d800704591f563ea883698270ba45d64b679c120eec5b34c1181a60a4c5774ba387ca203227ec50f035213f2520c0d310c608b2382c4550e0a17d2004c93714821ebc00449af935e26a435b82ca8b8b20ec2e245c18b82000c5b5438d8a3a2e8a1c2c38d0709302e40289a88f731f343dc4c098c3e2fe25f2c089021d2f8629984210a0d0ff61f283fc8fb329bc3d187110fb1194e32d8653067523961c883e09193179c47241e183c208fc4644b8d9c1e03423abc0b50ead2d6e3d48b8c9613261c6d74a3597ca2bba3ecca6f0cee1d7c51a4447888e2d6a2c3cb090b0d1f3e3ec87cf0509255e50c89568e8329ac0578be0872b1c44405874086ef0ddc1ca4b4f8a662d3a51ac58716121642381ca35176d1c0638087031501301e02786ee8be3179c2f88614980b0b242054c039b8a2dea600c89b16b529963aa8a64825704ac158839892af255c4f44be1811e043a02ec04300b9184e6628ccd0c262f825cace011c252d26662860d0cbe2e3c3084b05923e2d2410bcb05118d085610b821506412e2e6778cf104462e2a5a2c049158b107c2904a2b8b6e1bb23bec013001e2d123b6c80102f22b120b6c16902da28aa39dc42b034a1cea1f0c76d07c10ce619c83e08ee31db43b8457586721dc21c6c57507190dde2ba8376810b02143be4b93810a37b25bdc0851bd50b4e1698b948723344c1c84b21995a2e4a0d7c3e9035d1d0e41e8742859b2a6c16646678e3e199a578c1a315e12aae2138aaa95c3187c5874a01875614ec19e840501160afc1d149ef82d227ba3f3c01114011c560ce87e685ef206417b4713912e1c52336c7130cd9226e0578b208f8726fc570434788520d1a19fc89b0f850aee19f82ba86e7013c1b9438987122dda57fc06716f5080657f8b768337066c100426b94d6263c1358a7e93ef29ac08b89f6800b3094611800502451b6e28784fc85570aac36d4923889e0d12308c9230c212ffe3d18bfb8e221e325f7ccf90cb50e265f78afe86770cec1c44bf992722892419c833104226a25fbc59b0c252fd648f8805122d0ebe1d7829a971b16f4374487790ee03425b3cb67171a178a5cbcdc3172d2d462b08b5097e7173c4354bf18c462a6a5cdc6b517352fbe3298cf897570afc5d54bed80ce0e622f6cc25184617b40914bc588262f125f5c817102a291a5f4c7d311f62d225f3c5e71202230a5f2c29701a5194e3358cda800b00143294a03940629aa5d4ca75036a15842804419883239c25a8c40505b22ea252bc53b14e2292c07fca6b0126102429d8a71057e295c5a880c700920bbc07f8096955715845554be3940e2b925f0cb770b3233e25cccb9914d52f7e48f880512212f7653a842716d12f6e7038e0907660eec53f4b6996d229d2092c12514892f664df8b6497af0b2c16386888f8b34441c8467f834a20ec1b487c487730ee41cc43bd877a19fa4b7c52f050610844b74bd599562e4a59ac9a9166a26925a8c36916a1293e53a895d149d2f161ad8bc497a713cc1cb4b4f86b62d3a38ac5e50e292f466e08b96979f29d450e87210d092f3603c81d0979702dc5724bc9984a308c09188fb0bdb0a5c32945df8bda177a34ac40b0b3506be03f8694835b06b40d782828737015c033839a978f247c38747158e2a240a4bdc0b312f50b5618f82d4978b023c1cb4a13818e284a5e1c59b199d2e1e2cd8632883736dc6dc841b11062a02343ce071c1221bc33f4585970e29d2216c42d0d0e16125e0cd971b5519fe480867e977f18cc32f4bbd9b822e5c6f340ff863203fc1cc4bbb94e20ac418f831897732dac00285c096ef333c66c8a3519c62dda5dbcd0d07112ed62cd8ccf19c5262e1d0805913152ece0498b06976329d438f84c6975f147453f4bad856e1b6a5d5c059083d071e0e181c708b913ae04484ea84d709ac1a24b5b96b60a0a474ca1d11d12ea61a983eb01820f8a501c09314052e9e50389108d7b02cc12b86bc93bf143c4ef4a25923e201448c4659944a288c540437f86fe0e4c32c8ba5864e36325d1c3ed0ad12e863a5865883f71f340fd48e591ca230a5cfca0314d52a4653a8a1d15212e76414828a842733bc1098cf091eb06a40ce88f514dd2bde57b8a6e8fbb283c35f47cb8fba1f2a331c67d0cc5081e1af828b0b6e081a5cdc7a30f192e664c780fc8cdb1ac433e866c93cf21bc14383b79c0e0edc70442119c0e382443789e7039d082e108820a96d733bc5b58cf096df013c3764b679c0e0ecc704456d91ae15b25adc4210af91d4e3a985849283148c50c845c8e9f2d9c5ad89408cb319643a7433b96b62d9c19d477d8cb21df22c6c6590b190dfe5ad8b6706fd18de5ad8b670c6d18365ad8b670c190b0e5ad82c292472d6c5b3892287a32d6c5b383d0871f2d6c1c742c996b60b222cdcb670b3517fe5b38b5b0bfd0fe65b383f880172d9c0058cc319ad15d65b785748b0b2dbc2c24b978cb2375a5cacb6719812e4e5b38cbe810b19646ec406f810a01bc36c4b918a46143c342480b8ebe202a1c9cb670cb22d6c6d18392971f166466c4b8d800e29fa5bbccfb198a18ca121c2930b8d08f605b8243047a030405980b9017a) (q (ReplayFast.packedGroup 6 0x36e09880db04fa062416d813105da29a440c891f036e1c3c488856501b61b3c05b82650f9a04a41208c2f14de1c44535804d082a209c04a86830f461f1c32a826904ed09f653a8895167506de0c482eb05e2226444a81b70312225c44986a5026229a43c8826516562a2c53541b794de157c0db42658c3e09f430f8a6b009a02dc50388270522099213ec41314d5036e0c482ed026229a440c80db10f2225438e861f0d9e29ac20a804d04fa0624176881901b621e4534861f151629aa13ecb710a7a26c447885b5029e09f206dc0db14e909f635d844f0e8109de3ae887d05c9036e0c482ed123e206413b8a690e1e29ac17880db0f7509de0988791031213544458893112e1a94065877d0a5e0afc53786bb178a29ac135c61f165504c60c482ed103204c443c8a75085e062417582f105da2064098887914ea198444c84a904f904de4e187d4826310940c482ed0c3e29ac0268a690c4a188c05b82db123e0bac178881901b6135409888950d9e10542338499026e29bc39387930d5a2e440d68c010abe0a4409e89df140e1f3422f84b50dbe04a413b82c1062609ac140848888cf06241768131112a1b3c20a861f14d6013453486250c4602dc16d891f05e2206406d84d5026e29bc39387bb057e1534250846714d2187c53580b70e82023c42c81150232046c08385cf05021302233c6bb052204f40a78a0711e21f3429e853502521afc4a084b5159d099604786ba82630624176861f14d601345348625016e0b6c48f82eb05e2206406d84d514ea06b413286cf082a2a4c287876b180212542a98549052204f44ef8a070f9e1f3423381d5058204a40988acf84d60c4a549c18901b60bc430f8a6b14d229d43ddc4d50efa3002272c53109c9099608882911801062613281890f76110c49547bb84ca29d40c487bb112a2cea3ddc26514ea062426a8a69152606243dd8b79019629ba549ca6b009a09d42098895100e14f44d880b314d618841a28117089e24962e782b308f11eee53480b704ca29d40c4871d16e2187c29e8a6b136216d4209844f0b111c56202804500960da44c54189831229ac026841306b91b5609f848108bd19fe209835c8a9b29d450c87ba871b173c5b241898312187c1328a75112a2f7a0c4ca6904ca29d40c48a6b04ea103461781d9016a27045378b17071a25a4356438d822e013426a8425057e173c43f84a108f20c7422785350656263a0c4ca6904ca0624492871514dd097e4418c2a8407080c5494189884a032c0c441d9896a153412f838c83131094597826514ea036c26a8a6f0f4a1c9c36a86ab0f1a29a413080c117160114025867f03b206245674b8b880a0d72597c61f165d0ca61948b8a965f29ac206804d06b90ca619482188f771eec342452d913222542964891866e224257dc91f0b4a1c3a132c26514d1149657d845c898322245b2426584ca2a2c5354277889a04c40ea421d827e08740e842658abe10bc1328b69112a2bca132c3530352157412b842f02ea030456784c104ca09dc202852515b1037618a80dd06212cae3d28bfa93bb187c5bc495786a2304a3c9c89512ad1b462c6877e842b0c7c1928214843333bc678822316d6086419789dc824f1e4c093421b8f2219c43684215843608521cac5e7072929463ae87088db72cbc0f0430b86160c3432446cf9032247c48b45738df61b3a23bca1d08b109f60d686da84a70acc14340db89aa1f5c1298a7508ee206417682db112a247c43c870f122e04a453480b70c4a188c5358415009a036c6178a6f0e4e15cc15f842510fe0c4c22783371656294209bca6b009a09f409b8b9f011a1aea23bc42508ed24ae53a871d098d11de23b892b185e29a259dca750e3a2b5650e8b3a9527081456a82869257094c53a892b112a2bca495c4770e2a29a209bc19f026d249653a89690d5911de23b84d514d6104c02682bf062111de1298a7514de11dc4b486ac88ef24ac57984d508ee2b4436a4477925611da3f9c081120511de15f825314ea1f5c26a86d5137a112c48f847708f20e0c0aa87f30a7a2494165492b84a6225453a46d582ea158c257412792561b52090c121024e0a1a403ca750e3a2a4a36aca150da90df6403837c95072a0c53a40a7814e0742529c21b03a12206143841f008a0c72198ce6b0aee220210bc45908aa085a10fc307061224d210dc21f04360a1a135ca6b009a294c198826a814314bc0504c2f94d6013413e89e8985b046c14d4c2b910e2a02614c07901d91f3e31286230f9d309e2fc84550fc6290c46e4ad580f22b52612c52f11e12cbe5978897022216941be452d834614cc2724253885e094a244c52d0911094e0d482530abe1daa611c60f0d2e2f52592c5331649094e1298a6b14d22a2e2af80b315151df6297877c810f29ac08a808681b7036c070831293630524240886a8407080c4d84b89889e15ba4f4ca6b0826280a129c2530c3e22545ef425384a629a24d8c13f03a9094e1a9842f15e229bc48f82ed0aba22543eb84d5137a2014060825305da22546048a6b081a01341ae4253880a0f8c183883f04a621fc30582bf0a5e262c022833706390db620283e284a720144de86ab12d227a44d88a0f04a6274461186ab0e4e187c3d28a2517120db2611ca6b151705d413a8a8a96771afc59d8684954329ac08a8aa09843) (ReplayFast.packedGroup 6 0x28bc3ee4ab38ac62aca576ca71081a2bb247ac96911e9263608a8b0c89ab29c4209804d056e135417583109153324434b8c12844b1f543e2420d844a0834377482b92ca26322f0c8a90bc110fe5978632873b29bc045839d03f10c76415831c82e3005c0088a75087e05c261ecac3050d30ee159847f142d1dd63ba8da31b5d275e2098093056e275a61cc387081508fe08a8089022507960f2823e982732645ea4bb3976629ba1ecca9b0b3a304a1ebc3d907ae091a3f5c7a30fd530de44c83530e1d30d653a855f036a05ec0be84a70299098e131827114fd2e8e1f68ba2876b0ed43e34c33833a095c1254a4994d61024524450594ea14bc2138504832b0b6c4c6416982d229ac3d682cd12720652618cce719f930be561898a8ca717743294c2b94ea144c0d48341182d26de40289b68d3319dc34c4bbf965e2efa1cec05700ce0e7218cca7106320c4c26d8c2a95ef29bc2998af69857206416d8b34945314bc5144a39947229d2576ca7105722bb2611c04306252e16221849317092cce5388da301a61de2489c91316662442522ca7105b22912609c6b513aa269205ec9bd01791436286848e931b12dc47c413b8276263245ec4b71179271e11e8a6885570a64155497d856e271a245c13d12f9121e538828711220acc2e44485890a121c245898e981322442a447fd8c360282331c7fd0cc5083e107865e84270f3c493870e841f084c1074c018a7625c225fc4bf08f6285a0d6c13d002e06b4287805e97f716d41434bf9899610e43054be5853a2eb2247c52f091d2ec6010802314e20b6c20f82b309962a5a0e6c709039a19525d5c3e908391dde41d8ac0826f16b409b420f8cd61ddc5378003041e0a1a5bac1650b4a1aa22dbc5b70df6114a554ca6d16ea203a2f8c80b08aa17c414541fb92d607ea05ec805155100c605e803500612aa635582e4935b229c454853904f62aa2244c5550911205e40a8817176125de350896913aa26b20aec9a712ee0b2a0adc15d02b619d4244456984b215a25d4ca6f0cfa1e8c4058586901f29b43508885101d2e6e1378a02971f222c5fa424984e61e8c12442b58a5e0d0415a468586821a125c5c2cb14e9010602080fc882f105c3484b2994e2104c15f8aec8ca310943284aa796522a9a5bcc531084e292a58ec9d506bd2a5605a893489ef06ac27b4a3994722a5458e86c496cf095c41d824e832b17e40ca44f789ee1b12354c6a90fc92cee1348abd12f51f7e35087de967329d4217855f16d121063e988408bd70b2c42645e18bc217ac32649df857e1ed2092c12513bd2cbe1c386948e9f1d3c5364b2b857e2b7a592cb1b15a21b52526c72717351b3e26d84cb15a51abe14285bd0d5d18461698c7f05c105fe15e817e86c322641b041b78c2206da063c0c714d502ee05d8a6887a30f443674031802200c20fbca6f029607dc054886a912f0f4444b49c5964a29d2446c88b17f119fe33f8a7083f722340fd4295949a29ba056c2d7052901ee03d80ac920722a4481458794de161c384444586b21112083c273020d049e4e281268edb05a43b6416d914e05b257ecc2314d92a5654a8a7495bf14ec1cc41a18702039206cc0d905da29c206cc81915be0f6c06c81a114da25a42218819159e29c426d82bf0f6a210a56fc601137a29b2567c9bd0d4226a206cca750a662ea204cc0d9005602620d0c1a114d12b0e18d803906210cee19d8a7481a32b0c0684ab994e22eac15f831a9533136c4d64a45883e29c418c8a990635080e53488710405031e20680c6942f11e455c8474824b0bb4538411f948a049408f85ce8443088433d494d91163022172c2e5135101d603a8a16904f29c426c804d104e2bb205dc0bb129a0a0a549c415080a1a8a50cca190d590a5615c829494a7110c4b4846e941329d41a98ba893bf29c4202835c909b1aac42649d7802e00442108533072d271e53884150b922a6418c49b7936e18024e1cbd50d2e29b234acc9114da31fc34b869488df2bf423749ab8352144c05249558a6228223efc9550fbd240e3958902880729ac08d84030219265e4ea896913ad2496492828692c30afc58148d3850e0a8c26f461394d200dc08b80e687130e2430948978d9e2eda43ec287083e0acc54b487b8a72234a43cca6b022a2f92272c4e514e914b644a852d14e9216629989aa904f2b6c189457d8a320b9659c89a684ef09dc43d82e4888b11142be47df93aa26b2018c17300611f56666877b19d2217a3dbc1550d0607ca1d5ca690ec61eda056c3ab0112045405647cf809e0d723e3c53b07451eee1b48996818f29ac14180c7009218823c9ca71057e1014576808f10851df6202876b857e016236fc0790a2e294a367c3870c6232645ea8ccf0bfe0e240db46ad94ea225434246a594da1a741a6465b87d21d5a329c9b9134d1906535840d019a258231ecb671c0d1846306865289d729ac08a84ea8aa7336c308454d94d6303c47382c28a9329c41898adf0631130644b87de87df0fbc534449994ea14e434244958d2e29b2083c0950c7a041a233ca750e4e271a19dc7270d890a060d3894684fb0ac4538426984ae06744a1426597fa29a45358c0f11ce2d220dbc3870c6232645ea840b0b36184c662860d06762e3c32d41898032006c00e864082632ac400240db8262036c221842f1255))) (q (ReplayFast.packedGroup 6 0x2c844548c81180908961fc82248daf1834307875918a2214a360c60d0c1e1d643bd88528d5f371c5bd469b9b8e2e4a042cdc701091a564c387748cd3261c6d8458b8b161dd2322c58b1b610e4667d83908c6733ec5db463199ce33fa308c61119a1185e3088cd28017184400542d385a63342307c2d319a51836169800a8bff1d3c31945e18e9e333a1c3c3870c1d176e1c3863085930b24307459b8e3e19a21b6c56303fa0db20adcab714e20d3c0a78842827304e40ad45378e322ea21e8c6170d5d06de1e881b68a531a743cd878f0f19149634d876e8a1b0bb462045078fba29d2219c2d90ead04ee219817b027513de30c85e08917286453a419f833e122a255c2d717c9127e1a0850c882f09e420b4467969629d2205cb9b14d500c616e8030873b059c5ba4075868601d217dc46714e909b640c849e81c7038c534426b8d8229d2100c3551425040e1398095020619120fdc5f30e4a1efa0fac44309ed06b600781ac828f200c0fd400584d62ff41c3863105a6028c53a8c7f15fa313c0a38a7114da1e44205871119b60e1c63f8afd14de18c41698c4f19a61dec47287330f0e028c53a826b03561c6c38c878909562d44002414794d6303c47380b30e9e2b344728b770402336c12b8a8b15d629b435589bd0e221e444028c0b109a110c3d187ed0dba189431185db0da629c41c0882d03ea1cfc17d8117127900165fe838718fe2bf466d820114de09b453687910b4a29c4489891111320e74606874f0d4a051c00244ab906220bc365440b94da1ea430f87ec87131a7c08887b905090bee05e89bd181614c426d8b79124909ae5fe83870c620b4c6488c991386313c5368c7f0d2a1e4434b869d159a333c47282010712336c135813594d6303c47385fe8147028c60682c90c620b4c09a860d19b229bc5358a6d18fe2b8457e8d0518ad04d64028135014630341648a6b112a247c0618a6d10562b8417d42258eb2089217dcd050c620b4c63f8afd189e0ce43e28acd0d2a09b40ba84aa826b29c44b4844301463034164863105a629ac5368c7f15fa313c09a8d0506721f1456680cb0d2904d63c58b0e8147028c28387eb14da26f44b989750d42146409a8d0505f6141c4b48a6d14e21a5c2218c7f070e18c41698afd189e0ce43e28acd0b36102c0658c9085f729bc66c8b290c22183419c87c510be22a41c38630826b239c38e8ae1140e303c3f686e50dc5028e283896914da29c44de897312ea1a8436b84430166206417e830105f60bfc181849f1542341463f8c1904ae25a44ae8443117a292c240852501ce14dc2948461026a263c05184e698330b841698a6f19b2183419c87c510be0e1c57e48bd92d2110c61d844f01cd1fae45e85070fd6189431182ca8fd729b41c3863105a631fc57e8c4f117a2b843c8871d0d2e1fac66d8c5507c20e441008b5d0b3522f636b8abd070e18c41698d0518320ce43e28b3b14de336442f8c7f15f91b8e6488611059218c44548c4f0d2e31fc62c46d798fe3114536850718ba110c402869d0e3a1e444ba8973137a281c3f686e30dae1b9435485db181614e44188175117a0b8c5d34c45988a0e1c57e4c5d94da3244308869711ce31fc17088a9189e31145708c0f05923162550c71d0f222b8450387ed0fd6104c1398a6f154227dc44a8c3b050e2de45258a1d0a7a1afa62cc695159a333c1f0839107122ff42ff4c45988a34146278cd306721f141348c5090a71f1419c4225844a0ce2415c6a118b5141e5368c590d3a316c283855f1255141e5368c590d3a316c538871d112a2a444298b91085e06a429e850706b2226c4154c5b937a269a415c2db105531661c38c5912f629bc66c8d050c620b4c60c83390f8a217c63f8afc98b329b415e838718b618c41698d05167605d430686951152316419c4c5b937a269a62ccacd0f89315e19c885f0f89269e40289a698ab334c3bd40df8826037a629c2c90c612b366698ccf0cb9054e0a98acc98a329bc66c866b1861313e0058cd30eb1119e4b4846690bf334c673885e989b1c6438d83d89897113c0774c198166183413784aa8cd30b2c334460d99b229bc00587690eb219ac6628cd08aa718342a9449f89b6127c4d446d38da629b2496c92d01d1154e60c8552907320e448f458f932e29b2158c29700360a2c1de858e81f30ac407c839881bf29bc535809304de2ecc06f46e18f2a1b82102c0210032095c1028079033a19ea043ca6b016609bc0434c4994d602cc4fb4b9786a6123a455c9bf096e20fa0eec13f040a0772157c0b311550a6621282f305320aba54aca750596131a4e9ca9514d1251603f8944812f29c4195831a807300e40238096807700ec4e944e594ea143c21381a309c919a614286690cc51d2e5cb8da30e951d5e1f58756988f29d42878c16988b0b4c1c38630945310e42af8a28942700540098a12984b05543418439184911ce0a5848108e528a60d48a289583158c5604c43887623c2620c56311c125f64be8a7084c309843c8824a987f136c027834e974f25d44b989a1174d1dbe33e84d084131dbc1048a6e94530d04514446b88d607ca597cda314e21dd43bc8ba50b152c1e43783b70bf521664218ac2873b02cc537826f036a2164049853308260ac4583839d050e2c3608b804302250d3e5388405069d1d1641d87448fbb) (q (ReplayFast.packedGroup 6 0x2f2a568c5a9128d273e49a8a73139d297e0208a5f100a247c61b4a5f8352311a274c0b309d10a865ed82a10bc5248626d853e8f3f31fc1c346299d0e18a2172c17502ee0b922bec79f0f662a02252c8d90d45038e1c080e2808316a453580b304ea29b402089bd100a15f42af82e5057a095c252457d8b5229ac0598275097113ae490879714bd0f064de88050af901065388a6b04ea02cc02084ea877f0efc1e08a7e959b37745de431d94d602d418e44eb89b229ac305841309d6173a55fcdfb14322ef2506cc7f0591237e3d388de86ef198c1bb47ab9cbe1eaa381c7030d5d237e3488e7f06ee18a4331440f9c1e103a3d0ca0d0f411eae5068e728f07380470a47699bfe1e0a3accdff1c29183630687688017002c3b443f987f21da23a9c60d0eb11c0600587588d233ac43d545979d62165a331ceb10ea5132675987aa83bb3acc3a94195810219320c8c01b03b905e60c1819082d3237c380416789921a42067c61f019d05960b2816702d105ae0b581790cc5050e21281948273050c09c44b58a9e12d201fc2f1007d13de39084f6833f10ac0cf4031801a00c21cec6250739261e4c38a708bc30e1c2f04abd80da0a0a1cac58d0f0106460c883948a370e0443644b5896a146c1fb85688d2314d434849838fae117a24fc413009a08fa0dec1bd093d16a62d48a6d01b629c211ac2351305258e0a782e692bf2ff42a6447388e6197a381c9630e05215e448831286df0dbc53545a98b5229c45368a6914ea02f44af852f09b22774535804d10ad257e5378427019516ee4af85ba87cf101416c83e68b5316a44b48b5e8b5329c40a98a6d017a29b453789dd14e229ac13a8a69143a29ac209804d057e136438e8b9f0112271c02085cf0c161ab45b884430b512ade35a8bfe8c17109c305468591321a12551c35306ae2612550c33d08122cb2545ccf1041233ba51fc0230042034a50cc183030a2bba50bc19103262bba504c0190036034a42bc42710ae29ac43f844f141116a629e85a891fb23f414349c9882627245494a1382aa14fa504ca6b04ea271c07e4a03839a0a2a4d2c74b1bcd247666d891d14dd1e1e3c389a48dcb1b943358c2092d725ac5a646e597861b924e8cbd10d3511de447847693871aac4de89a8930f2c2435744499b2a11224b1c495178524765e1891c929b2f0c5fb41538a76054a224c669089124f653882bf0826209a429c4db0996214a498c5cf10051abe60189310d5d247667189138b322d02369c1410da51a062d786809223222c22c48e5882a27da471ca6b0812280a436ca69022a30a242fc6651be637ea42bc4270b691d3e53884cb0e9d214e35a89a4907b206449383cd12211f1e6288cc50fa919166ca86448edf013c3b7439f87322b9c1cf477594d609d458b46a594da1e44352476b8dee29b231acd970c690d0e44c889509f502a61a18b3c814f02a405346dd93a228fa313c0b310ad17561278abd04951656297876a81a7034c538414b8902052a238c387115232020a5c14b08e113c615f853b08262d0a25fc2830fc204f431344a399221b72239c495170d11263578da31b5510461878add06250c76535840d13ed0b3e6ee88b684c700c4141425b94d6024c16740c7818e157c0488a75132e29b20d1ca6b00920dc2063c0910346265c53640c594ea14cc5044091857e132c04884250eea031c2e7825b04c603142028ac284c7024415f84250eea132c29d8a750abe06d4281844904c5096e53584130086024c18e40c5912a2bca01fc17d007d024615f84cb084a277c3ba80c70b9e0bac17686bb01220bc441e8853018a225457942598f8a2d5a062ca6b082609bc06282ce819f02dc4e08a68818f1044202808b057e031c551835500c21f1a063c411099610944ef82bf0eea158c06c84a3095e112c4ab80cf0a7629b43508a09080a11cc04580c70822132c21289df057e1dd42b180d9094612bc2258957019e29b429d8a09011601941d884f114d214ec26582bf084a128425f820504b22b842ca40c79656031c48f8895129a29a42ca8205108a096c23b40c794d609bc06344a3882214ec5048895080a11cc04584cb084a277c15f81fd02fa1f1c436806115460a0c4ab87d7160a081453444118822021c53444118a760afc21287750996277c208889515e5104653a8c350abe06d40a6850305e2112442f426394ea30d442f425984b21d8c13184110d2111ce50084250a760afc239801909462a9404584cb13be238c00c84a309960afc20985d491c729ac5c186e30a0917561d183430ba922f620a8405122d217e2af842f095d214e53a84390abe1ed40a641a394ea068c233482f94e2005c00a884315d920b628b8bae808329ac08b8040900710945b24387870e2f545908abf18711fae03f8baa8fbb26f44bb47bf8cbe12545c347b997ee2d04319879b8b321c7a3c7cc7f05911e36499891d12311e2e63f85fe8eeb132c50b476f809a1ba23abc52f057e2f12382c52f12c51c0647187010e091ace3598b5a8e9f0afc20985d48437086c53647338f8a2cba346c68d1109175653886bb0baa0a0a392cc39170d0dbe026836e8e3f33645c3471b94de1e8c32a42d585460b5238cc46315a2117a372ca6f19b616646718c208dc722545fa452d912a29d4287852c85930b245ea8b21157e301236ecc531932) (ReplayFast.packedGroup 6 0x1d6a323c4cb0c8d15ce2d785729003247c488474389960afc54b44f794de1eb443a434d8d4a02cc1a6435f8d4227541af434d84de06d42ab8261057a0d32107c9d1041e1a6a1c4ca1d0bce13dc1c44497923e20043e681e081af29ac30780b304de2a144eb849712b6035c3a1479b90f21e6c4e0459d8e262be42ce432f865e30b2595cac312491a063408a6c8af71e742bd4b1589061a6458a4b2192ca2c9a58bca6f0b221a6429e848308f12c3e5de820f09552c162518c9114da31fc34b8c0517691dd653580b30ee9217e5ca885f0f052c06406847895ab22545e3483194ea225456a48219062208448b4afd8fae2d92239cad708e52b765de8ad70cbd2b6e24a871e8e03184438049138c2e1c023c7c79f0c2d16ae3c7861684f70a1413d8b550b551c7e4a6863392261c7c3194ad7947e28245b546299be60eb453883270efd10664348a8d083208e4314496b951a20943ac866315ad166666d8a6f0b3218323c3c96b0f0d269641289a48c1f09bc06445e18bb628343078c7f0bc10dde11c83768f4f37ec5468a670f4d22763cc8a8d1139269611c8a8d09ad227651984c9137607741c247df913a29d2255c635134910d621a835909551e8632e8b190109135e51987a109ad0dbe535809306de301c1b846918472300c3ef44d78d2226ec56e4377904a1e645468691146626ec1bb435f8c122c041af41ff95fe07fa107ca3f142e083a244c4d709111ea63d48b4d0f911226138848895af18d44d28dfa864729c4262832306351e9e51988690c5339f43d38629085a14441c2416582ca296a3adc80b051619dc3ad49ad929a165a3efc799104a13245468385146626ec0ee435593aa26b20c3c18703261f7a037c355034e01ba314ce810c5126ee73f86288cd3365c334442d9d0e10b2264ce8709911a4674386908a233a1c288476998361da2042c0850ed116362c687688eff306c3bf49b3810a1dfa3c0cc1b0f01197604287808bc3178432e474b9786197234dc74b0d35260e3a58de893032f446f447358a4626044c1418d84e606344d941918e6a29c201cc03914e1008e01181908273155409c4135826a29ac60788e70bc110462088a7089d726ec275413984f204e2004c9d900112b2e33a8312957333144a48bbe955b107c611431994e20afc20984db0b722ab42378adb1316010c18c4aad88de2ae20d1c09314e2068c20980671655068e5388b470eae104c20f81a308412a864b28142866329d450e871706611eee13780c90f751a3637c86fd0d19227644e8bce8f771024537809304de17443dd40c9819229aa544c0891249033620680cd020d01460288ae280fb0bc403e86ba94bb37cc1d6882480fb01f46214a0388de2a824dbc95d136d27f653a86c5166e1afa462c2bf158521ee46b8294904729d4165882290ef178467145258a4a2bb232cce6b0aee1e640ad463f94ea1c5c50d866d093117d62fa863e878337cc1d68876828f051c16383c08c7f196446242c58c7e0b123b9c61b0d6e21ea104c2090ee517fe63f8cc508d617fc5598c0c86ff31fc24a837e93b731fc24a8b48926314f4383472385da23e2211c13d034a108a33eca6f050a1c8c33e85868c8329c453587930c810c3e53882b905ae0c3a025ca7109b2012c177834e90fb12dc498482790fa29c2310c84301b9094e5388a6b009a209c31082528f732ab4544438f998a31fc1c38ccd071e331424a87b88b5326f42d48c5a939737ec5048bbc8d170adc56b41a389c61a2a064c0c9034526ce02786f2935b136c565818a92c70cbc424468b809214821e0c59d0d150c5635083c0807329ac02180390629237e55281bc914b01dc45247bf88620a744ab4393998a2e8451f8a0901a62dac1c946af98061abc51f8a0916d62d02273c67509cd1e6e139876e8ecb2b3c536446b992211aa1c9ca5d07251cd615f87351122308c4fe47258d6a26cc4e68c0a8cc7331410887be8c0b05445f9421195162ac410845b590ba280a2cbcc210f360e42238c369072d11ae5368c7f0d2e1c92203c3bd0731059e2038166833f05ec0cf446982fa2f820adce5b0aee056a1abc5f705290cde2ed8470866329d451e888f0d7d0b9e3b289ca829f11a4235404180821094221882b14d9032e3eb8250808301040658a7512d2276c53640cb808229d40a78a7101961364537887f0e2e287444a88610b6a2bcc53580b3089e1dd20adce5f1cfe0cc42cb86050cc60e120a7ca6d008229d44cb804114e2032c5378a7d14ea1c5c26c887f057e101450e8a6d06ae26f444a880510c20b9c23c814f0e2a056c189828f06aa2a544c585ad066e1fda440ce8711bd208e53a8a3d04d516a635389ac86af010453a85a912d22874538840500620b6406582bf09b229bc43f871714fa0d5c0208a75019629bc38b85b50a7a2dc21abc88106ae1df444a886086af0d5c1b4886112c501b6060883b05060da403645a98b5229b40208a7115fa29bc0658817033a208c4ea8ad295fb29d438b84c684d709ac53a4aed937a2d54300426b913e09aa51cca75113e25a451c47f18a7a1fc2573c8d91119243e46c890e919b233453a4add8cc60e12568c50b0ad10d2630c83488fbf24e44458c268f6726e43ef449f84ea127a36ec7b3127e1b7252fc5f3032901060208a5f112a2b442b08af295a3297c0d48ad10182))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc429e8895143a26142218d8d1a0a01043358cd9001615d40788df31bba386c5388da3057e191c581847f0246293c5798e5b17fa303c19b878f02ba1f1c5a087c5089221cc2c5858d047229b472d84831cd62c5434c81ba874b26dc5798e5b17fa29ac60783370f1e153447387c710ea1f145a0858b14e211242c6823909ae2a3441287591c0e21bc6fd8be7146a2ef44398da2849b1e6c535410194de19ac66c80f11be6341401d8e1b008232441268805075222544db8bcb0dc62bcc20a8a6b181e109c297857711ce128c2d587c70f8a29c415f8a6d18fe2c144158acf1682368c4fc85b9074a2c5408043a9849a20146c68d0500823244537866b19b2002c2ba80f10076377470d8a6d18fe1a5c09b82e1182629c46d18e5b0c2e1f1c3e2858b16ae0982080ca6f11d239ac72d8d8d0cd6336400585750b16377436882390f320d5c5468a33137614441c2842d1cfa21a45338dfb17fa04021d2ca6f0e2e19dc3af85910e0e09cc04a8bd309710d5e6ee844910e60d366ee88250eb22afc0e742619be61ffc35089bd084e39ac4d4852f0aee136c2dc80a109062c5434c86d118221a42126ca6f01e200ec48f855f1672287444a880511d22bcc5358a7117f21d5c2418a6d0d3226f40f087d7088a2c82078c24d1472093407888050ffe29b2078c0f111162ce412688e914dd03c601d824d14da10bc2b281b50abe222c48f880501e22e3c35089bd01861c3c1b38a6b04de0d342ab826108b2085c24d852314461f5c22e8b110da5093601d824d14ea0d5c126833114de29d453884cb11161b8c5798415010e1094624853b05690d5e3718ae5125e24dc46a83a504d5093601d8a71111609341d48357012229c21d4c8050dc62bcc20a8427075214c40438b791892249426d8acf14d90ea63718937125e2b94537884b074b25d44b9880511162874464891f14da0ab44de8acf0d0220a44e68477101e19cc1d0c1c10f2a17d21abc03b049a29bc1ab884a86cf29b42d786fb1026083a1abca6d14de28f438b888b143a232448f880512e626644148681101e2aa440585ad06ae199a126ca711116341448f8a6d167220145c786a1137a109c38784151352136c1b3853104990d9e01d8a6d0aee36340208c9118fe0b8434b8c13122615d430b8c390e961f142c586a1100a26f44d484db123e222c3878c0f14d62e3c20a80c3084e39ac6d18a710cca377470d8a6f19b219ac5828b41089221cc1ca81371cb608e43cc84c9070a07744dd8a33151a2e545de8bdd0142182c52a80d30a960d9a1b8c8d510f50936043824c86cf21244e041378d42201448f84c1026e16ec5234333980a1c7a011c257033a1274011844e849b312415a403b807614144cb8a6c8077093401d432f89b60ad201dc03b0a0a20145368acf1056136c221897312ea29c450f832f007614144028a6d105625cc4ba8a1f14d602cc5678a710886136c1998087187609bc5bc828700860dc2199c50514da20ac4ff89f90076201456789d9055a273453786e3125e1d7446b8294865f0cbc04386e3082a312429d82b4865f29bc53e42b594962492127ca6d137a36345d08a17146a146c407424d849a024453841bb904a30440dd424d8076141444f8a6f14da1c5c51e89bd0d4228a446687390e7a1cfc14a86cb0bee16b4411420f8ae629b20dec9390949057619b8c91058621d2080ccd914de36342558495182903c63fa861a80fb040461e403b94e200ec28284f114d6201456a405184e6093a01dca710076201428288b314d900ee537803b0e221e8c028850514da01d63f6882b0c4618941654051807629bc38887a30a0a014428289c700fa22544e4405180a22774536405194d603c4536853d0fda188c31282cb0b36229c19d403b8a0a00ec4cb8a6c807701046c68cd914de19ac682843b11ce014472d85050aee39ac0de8075181e16ac25187c70f8a00ec648800b0aea162c1d68df31c3629b463f8b050d2e2d046d1864510e626cc11c84d7151a29741078bfd0c6d00ee21d84130a0a0afc0de8075068214bc15a859514162b8c1d483a5012a29b421381390a5e0afc0598805159e20ac26d818b0b7227e4529892502aa11ec54e844f00760eaa03aca6f02ba29bc38b852f084e01d4536415d94da1eb438b88050d3e0ab435089bd159e20ac0ae89cd13b225d4499862f0a721d742b586f90dc106f6282843b082602cc03e81bd0a0a201456a41bd81e229bc38b853d16e103c621282bf0996128425a841301660b9c3238417022e010c23d80fd04ce03c442441bb977a2a34079cdfb1466299c32c40f181e223b4197407d89962a9421283410a5e16542af80a1124a00fc0de40518876104c537866d01e626dc38b895d14361dcc15f868509961b3420b8ae30742023c1d483a506ce126414680510c8e2c0c4c58c2f008612a4256807d0a920934199876281e729d41a0843b100a14bc0dd80f30a2613fa1b3c4cb082602cc2af8bf9087202844c5803f11bd06ee53a852f06820afc3968757082602cc265855f08721c2c27d83670376111c01f8a6d165a1a843fe47738cda1dca21dca6b100a141456a4075900a1a7c567882b03160b2c4fc815509ed0146221843b0d9a014403a487590ee23cc5da42e7884a104c15f84cb16062a24571407b94de01ec17389c08eb7064c0c781850f5a) (q (ReplayFast.packedGroup 6 0x189425983d8801730ac005405d94d609bc53686a1007620144de8a71010e03c408b89f700ba105437f88210d91008e61d8022834726f428c411d8df628aa005c00b0376289c0ee400b834629d40058a6f037606d459c811d0d6e1ac40fc411d94ea201448f8c37023907e64028b58834729d40058a6f0a6606d401d8a6b04de024c5d981f90ba2068a0ddc1bb14d907c6538835b14de14cc0da80b304de2ecc0f8842109c6012411f85be83e726f4340880083e3091403881f2837706ec0f88939171d07c653a800b14de14cc53580b303762ce45388087030d06ee53680411a0a002c0dd8697192231fc17088a9187224720ddce5b1be637746828041066e002c2ed86c10f1e1dec3e28da3007629c41938b3914ea29bc2998a6d0d4213ac40289bd084e1ffc4d481f11cd627344ec85b90aaa152c0dd41f194ea14cc2a041bb88f615dc31e80ea81bf29ac5378533036a183c21080de82d3136c15f852f169e11040c589df03e225ba08eca750a5e109c0dd8c1681d7386c3bc898701d5002e0058a6c81d71634412832e80172ce4075800b14d61c4c5f586a10d3e194a075c0eb001629ac53a8427100a247c296870e81d7002c53580eb12722e3a075ca7500822ce40058a6b01d615dc2138e6b1a0a30342d58c510f8a336472d84a3122629c43358ddd1be60afc297811d02d22c145a0411d8d42381c7048b15120223ec2dc8993110a1682075c7130f5a13ac35089d50d0612cc2ce8af90dba16dc07585a115361cdc08887cb0d1a081c40585e7125217bc30a8a310c9d002e08e800b144e07764458b73119e2e3a08ec00b007629c418c811d14ea2de413780b308260afc0498b0d09ca2bac1bd85cf05aa0a1a0c3c805171e239407841698672386c34a81dc826f29d421380b3086a09840098136823b29d418b854b0aaa0c640058041001229c427586a113aa061c02086830af6290c137888b016600ec20989e901260dbc591876f023a1bec37b816902321d1c2f883210fc60aa41a1431784d20c620c3c9d50d421eb40c3835f062e16dc31685f08643021c190826f0166104c049825b06de2c8c20185cf0dfe263c25d84e686872c4446e40eb93aa1a843898af901d50c6672d800b0cca00ec538832700821a5c3358ddd167234146488cd918fe0b8461c88a90dae2ed430b8b410c621b9434a831916720c5218cce6b0aee0c6432f834317fa04021a1c939171d077636882390f3213241c281dd137628cc54688251b46261a18cce1b0cd2300c1ca82390f3213241c281dd137628cc5468b95177a368c5e042618272104c059860f16460a0c2428954801729c420980b3167229d4005826f0a66024c5868b47100a247c0788c37010d002e53a866b1a0a002c5a08bdd1592010466c8c47100a247c61b8c0f1609002e5388b3914ea098409c83a504d2002a130ca711672010434b8d051922396c63f82e11152185c48982610f8a30e43a5400b9672002c53a8bdd0a9614bc5388139084e26e451387b301661a8401d85190b720c6408f8342874b26e451387b30a9614bc05986a10076109c28c85b9063212141a1c89904ae169c3ed400b94e219ac66c800b1672341472d82610f8a1e3c62842619b46377453a8e1b06722cbc584880504c10a863508e071c122c5448088fb0b72264c442857b0dde1bc402787af02160464150432f84722272192cdf31bba20943ac89cb0d0d017601b832500b904065358c0f11ce18da06bca6d0cde2bd201dc0d702020cbc01d80c714e10cbe4028ae50c4a188c2f58a6c84ef14ec15a419f836a157c212850f033e11a435e403b81ae040444a891f00762e9c495403b94da035c5388101007610bc44a8a6f0b1e132c3d1871d0fda188c3128a1d057e2c5c2cd89bd092d085e46b84d2829b05543284101820229b209bca750a62109c0da8a6b010e09bc20980930c1e2c8c6248403029a271408c82b50a96142433a4101820229d409b842714e22de406b89c716721ad44de8c0b09b630ec0df8a6b04de113c0498592837f1e44402891f0c3e1c3c34f895311262d3209bcb39100a1ffc5364101808200ec06b8b3914e229b46c68c9114de19ac66c800b17fa1e3c19b87c70ee21e8c38886b5100a29d46ee8e1b0d2e04dc4ee89bd0fda368c72d854d18162ed44ec8c210b162d5c130888b0fb2188c3128a6f0f46247c2b289bd02021f4c3e68a070cfa14dc13b87f8820306fc10b40d781ae29d444a8101065e035c53a810114e202444cb8a6c865f2fd45e58af3082a29ac5918117022a14ec2e78a6d02bb20144158acf088616e206bc1010a66035c402815d112a2f2c3718af3082a29ac5918117022a29c40788a6c82bb04040da815d1132311a0ddcb3508a216e206fca6b0166037c535415d81ae20140808533123e2fd4061870f082a29ac5918117022a29c453680f18d4226f421387ff065e26a206bca6d008200ec078810102ba14cc0da842f0abe10dc1a1891f055a29c404880d70b062b5457d83890c320d242f286a30c7618ac31c88c1118608ec49f881d10361a3422985d7133e19e4145415d885e06d4299855f0686247c280835906b62594122826f14d62014387410181e237cc682803b1bba363470d8041192229bc66c866b001615d40808a75143a225438b88311cd615dc1d2803b020229bc53a87171062) (ReplayFast.packedGroup 6 0x173c3eb80a3007e255c0fe8776828f239c5a0815d0d2a368c24086d116121c0c608882507a604e45c68dfb177a2f045fe8c1481ff1a7c0a340e3900a26f415f8005080a1a8406083e90a1a23841f3833d153e2b3c0ae826d074e0dac4e6848101fe29ac0c8844f01c620e207fc2ad100a1c5c3d6869f11b214e42cd878d0be61d743f886f480f729d40bc8a7114da00140dd8165037a29ac5a3809114ea225450e898512e6110c38b86bf10c2133c53e8005080a010435087490e9a292c07f807b10a229ac3b7840a81ff0afc00284050d4203fc3898147153626bc14684db0f6a0da207fca6b01fe102c4ef84db0edd05e65388a6d000a29bc29d89bd030e05e40dd8a1d039622541a981be839729c45378187000a06ec0bc81bd02e106fe46d8be717d22aa20deca1d14da26f444a869f123e133c1c48aa9012208ec41585e5059506ee06c88e0830f0314002417994de0596538800501b223840b2417194de0afc3dd8a6a8297292c0a58443153105a653689bd071505965368a1d03e504e67358e5b0aee04e20adc7a3140e1f2209cca33110104de1b38b9c81f313f453a40eb947a1c5c2fc875a8147287438b876117ce072c45f8294814312dc15385d309bd02361f582e3004501d61a5865a80770bb41b640238ac607f43e0400594da00144cb800500461c7401d8a6d15c21e44535808d0f462adc31286230b3600040518a5b14e21d5c0508074814700145368023011a1e4455b86250c461c7454a40a18abe2a82046ca7114de00140118a6d15c2021c050808d01d614c453580b3030d023653680a114de00140118ae114e229ac0438531036a09bc059803b084a0b6c265855f176207dc413844f083e010c2c9830f011a2a82050c005004622542678a9112e62f8a011c023000a265c5364023804626f4536407b932a25d44b986a10f5a1c4c0a382cd0b7a1b1c3764023900a008a02ec613136a209a011cd050082324400280f90c022ff43c7807b026e29c40508413057e008c00280f90c0225cc01d8b4700ba024c27981f114da1fd40a389a9051a05a203dcc510f8a29bc3358cd9026e29c40508413004604e415f852f1be60cdc4ae8577007606ec72d89ff13f2110c05988e7064e39ac0518e1b14da31fc34b86a109d60a8461c89a9176a368c59789cd13b216e41aa8b410906055458486990efe08e403d8a6f112a1c3c3d6891b14a101ee607807b182a37745e08987177a0d343d340a1800a03e4300897312ea243c02e8a6f004627fc4fc8443143a29c453686a11352136c03d860b03e6120c34c407b807604dc53880b30046136c29782bf08260d5430580a102aa11fc03d8aad050d017607c8005004614c444a8137016601720a3c7130b3504de002889515e629aa08fc60b0912047a07cc005112a29c401d82db0046157c07c8aa1028e29c4011803b05b603e40058136828f1d5c5798a6a826f00ec0118a710abe001416d80f915420a3c0b2809114dd03e61ac829d0fcd008e0028a6d026e008c4b489d5102e2b4a011ca6d000a225450e81371a0a010464880f9181e31fc60284a30b561a5c3a587c5007629c453588e7004637cc0518e1b1056257472d81471bba05c438b88611b462cbc0ae8bfd162a225c0ad417181f229ac538813714da104c5378c49010e14ec2e7815c82b71b444c380f0829f1b4422480f18472209407841479c36028c251832714da324463f8c050b561a5c3a587c51056257472d88e709e229bc66c866b160a2d0434a8da3161218a411c80d7151a29744e88bc117fa305209bca6d01f229ac53880b3000a00ec50e8895132e04d616d86a114d6104c0488425057e29bc38b88610c9623bc3238b0302aa11fc12685fa82570d5c0c28324822328cc0ad40f9800a225457940f1951a035a06fc15506a9035e735857709ad008e0028a6d004613ac350889f099e287406b8a3914e20cc40488a6e81af20ac4b9880503e62e3c48f8bdf137a2b3c33980d7125e24dc4e683a08047008c5378330804728e401d8a7107ea001453680df01f203c422180b3100a2b3c26d802281f3227c53580f112e625d40de40f1905629b206fca7114720242005c55f164e226c4b240058a0a29b400581bf000a29ac06f8a75007606ec09b8a7081d729ac049826f0a6206d43ab82bf0c1e104c2208adf12de31244aa815103fd037e00580df111603e40758bde81bf002c06f804101f227540788a6d0c3e275448a87a9102a1e1a078c93b13121aca06fc0f914ea00140da800b14d609bc0498a6d01e2053c0028a7501f2002c06f8a7081f3001453a81b50abe123401d817106b625940a18a7081d71894311814681bf09bc02087b301e21e444ea81b50a66024c3db80df0c3e254c3598c4c81bf09bc4e3841301262c3429981b517662bdc04380df050e01a407c812b0a1e117a002c00b14de1c443d18a6d0d3a1e440028a270ce205e43e4866d137218943118bf1140e044410d85dd0fa227bc11a8884800b29bc536800b0e2213ac59c800500122e3c392892f0eba0dc2002c03b14ea06ec020800b14de29b459c80f10aee109c735800518fe0b84454866b19b2324430b8c310d2e2ff44ee813516ba1b940808bef14d613ac4e38e5b1bba37cc538852f064e04e415f84131b460a8407541bb87f612f42a58ad081e31e8c38887c90c46))) (q (ReplayFast.packedGroup 6 0x29ac662871f16820b0c5458130825706945bf40df998a314c16984a30faa32445368c7f0d2e30144d6408590e62744042823901be035a071c0e30b1a08e44b580d6823f0e1c3fd80051989044630687530cd633141694107816a2632080c079022a03a207fc51f054e2c940d740f98fae2812078c2730f461752029ca7114da03c41a084f509da0d6c1ac8353147629a400282570352014c15f89ed13f614f407f84cb12ca2c0c492891f17962f7c59f803f0c4a188c2108291027a03e207fc6a113f2316a07ccb5312a103c629e81a901e2157c21c885a81e31a844fc8c5a81cf027c435405380a6095c534405394d2001403c8a3d057e27ec29e805314d20014073835909f213b402f813d0b99039e534800500f228f429e839b035219ea029c0e709f213b45308a6300a624b41cf88051179039e1cd81a90a1e2962071c9871b45037e546804194ba0102030c6d1134901064398df30255001600280410ac615840308a750fba29b2030c06114d9028e133828881171eb4374408794d6270404482670771018600280410ac615840308a6f01ce110c0308041000a15842b18087137a1a045388405057e028c00280410ac229d42b18061011629ac5378717143a021c5388405057e201456784db01bd028e53a8a6f0e2e28744de86a1123e0f741ef88950a322dc4051886109b622fc15880e281cf29d43ef852481c730bc23c40df87be225456188611405022e02080050ac229d40308a6f137a158c350859f01fd01860438005008215842b18a71057e14ec06f844301c60014020856114ea158c53882bf0a76037c4ba844301ce287404389bd0d0210142ad8551018200643be808b078e22541cc806500c20ef41d888c30bca03a45aa89af04aa20342dc40e381c6001402085630ac229d435089bd0b3e03fc00280410ac6158453a8a7101ce26f435082bf0a76052c34081bd0d3e04d433940e394ae0c7430240df8d4229d4071868901be1342073c9bd14022014567860109b6110c0734087800a29c420282bf0082158453a85510ac603044478a7d099e29bc071853b0886292c0438041000a15842b18a75111e133c35089bd0b3e2b9a043ca6b010e0c74524860f04de024c15a8287023604642e8867506d20ed2075cbc109562e945de40e7880a0afc29d806b13be216415a40e38fbe2bb2066c3d3171a035a064c6d1180603c2062c9bd14d901764c3805c817f149c53f807b898a11ec29f405d8da20dda020c00500820d4c21380f9008229c4536807b017e1a64073899709de120c5fc815c808329c4536804100f61bdc0b485ad017e1a6433b8193030a1a840028a750e2e039c07580e30192041c08f8147023e396c03d8a8b00821a946828c7f192229b45fe8c3905c222a434b80050d421bdc05f867714e229d407380eb01c6032466c8bb51682185c3a587c5020e29ac4738c0f182a19a4080891307c21a5434c8483080a37cc38b8169108a1d7c14b80c104e609244e080d3018a01ec14b8041000a29b435080bf14e229d407580e30dee19dc07380c9020e101406082731382034c3d7811f1cb62a2c3528d0518fe32445fe8c3905c222a434b8cd9176a2d0430b874b0f8a29ac4738c0f182a19a448983e10d2a39ac6f9818f0aee05a41c086730f2a1e5c42284db139a368c5e089d1010a017412789811bf61e0c1e98799026e37742f18751171a103c08840c5841a013c06680c502160a546ee844f0a7a300c1db8769104a0f4c09c808d106504e66c68635161e37ec5c68139094e191a0a3c8a11442089c1b989cd145e172c1ba8483132104de1e0850d027101761f582d900b9047e536807b017e29d437b81690b5a257431f4107857e1a6424184050e2e19dc37b87ad0b42228411385b109b630fc29e809508f20bbc08340c9857e101456381b303d207ac0f381b118020d542d080c881d702fc53e40e7817e1c5c538807b008229b435088450d4a19dc37b80050182092c139818d163a288426d80e7080a0afc1a782ef01d616c42c88b17012a14f4083c42b08e103ae0f781ed06a9039e38b86770ebe03ac5858586818b09cc535840901fa0cf4083811712622cb205fc0bf14de031400240bf94de0104536807b0d42001405f89d506be2c743048273009e238a05fca6f14da01ec37b86a1000a030409b81b50a6226f4352884502d202fc125838104e229c42138b970122201428589a909b616e408f8ba301cd04de5368a6f00f61bdc14b8185000a19cc0b485ad026e29c40dd813594de001406c8895105604d439082ca826b29c415f8005080a26f4537853b143a1a844028135152a26a40b885e50692136c46180951586101a09bc09114e104d653889bd0d420014402882b026a26a4221831d010e136c61d8286826b223c50e8805123e24e448c84cf0c32236454a82cb067e1f34398826b11a2232a03dca6d00f6038c4cb842716d1038e4cb8a7480f70014555817914ea1c5c0208a6d137a1a043358a71192231fc17088a90c2e1a5c03d8cd918a229f455d81cf16e2131c44a84cf1be6396c29e8a37088625cc0ad8d050dae1f140718ddd01fe29ac6078c05160a051c536817914ea1c5c263897301fe29c403d8a7d112a133c5b8853d146e110c071815b123e287440289bd057e001420286a10182192c478864702aa04d412686db026e) (q (ReplayFast.packedGroup 6 0x377455d84251cb62584323809108fe33645368c7f0d2e0b840ad8c130f8a08943fd8b2f00d2261c2c6823901be29c451d809119b211aa06fc0df1586105437140df9cb639ac4f38b6b104a197c54680eb01e503560018b2914d6018444a8af281170ca4195821880d333145388059168230345b58413158501661648c910d2e0cca001c027011628ec534800504ae035440c8061004e28f453882bf163e14f426582db05e20bac048842512c223c4323815508fe023c1418069112a198456a891f172202dc5358059117a0754078844f124a000c0218a6d0a9204244488095025215143e98208811f28ec538853d147a1094323847f12c229a4002825700c20afc56a8a6b0826113c5358073011e1d0433d839900862bfa06ac02714e2069c0d286bb011720ac536406180c2009c4158a6c80c3158c51e853d14e2101451d84cb084a258417682bf08f230bc0138aa3143a148c09288f102f22b0c4928a69095e113412b806080cb2194300406180ae2f32022c46f163623fc3e14027808a14f4013848102ba29b202ac481027e29a407c845e804f29a40b48a3d14e20afc29e8027050e01e403084050efa022c03280550731018603089f515e5022e5348257079229e202bc05717d9009e03089f515e6009c0228a71057e101456184db14da20145674037803229c420f803707d628b42904027804e01845348257008a05a44f589f5088628f453882bf163e14f440c808b010201e403982870006038c20280c105de210c39d88c30f5a037c0aa807102a203a440c825712e625d406a883b07ae07ec16583d10b5a29b2074c8db05d20e5c41d88fb11ee240404a828b0a8a1d9c53689bd0d422b3c450826d139a013c208825d007a011c09389350796091a071c81915aa018206fc18b0ec9022e40c806114d205a4538808b15aa0354002825701820f14177883b0cf621c459880e881170184534825712e625d40b489f5147a29c415f853d11b220f404580c10e5d022e030881915a9009e03089f514e2022c40c8027068e247c387402794d227d4030808b103223ac29e8a3d02d2001412b807f025629c415f85cd0e5e039401380a8811701844ba897314d228f4538800504ae01fc09582bb0b9a23640b489f5057e14f44028a9311d62b8c43888fc80c329a40228169147a29c415f853d14d6113c20980b300c22b8c0448287008603f413c8267093a0fc41fb8a6d101a0572030ca3b14d2001451e8a7114d6104c0598169089e2c8c66c8cc5181e314c3ba8c9102b6011415f80530a7a3774045805901a60a1c09a82ef05d220ec51d8a69000a01145388a3d02d229ac22784130a7a0afc0458059050e010c3a08053181e1dd40598b2319b233146298c9102b637740698135108604f403080fd04ce09e408780950216000c4f589f50886037c04088c311f60ecc1dd8901051619dc2a2820903aa147433a8b0081bf29a451e816914d6113c53884130a7a0afc022808b00b20a1c02187410166095c029812314d628f451d8a6902d2113c0598a710a7a0afc022895d01160164143804301fa099c20987411bba303c3ba84a3000a33145918cd90ff6314c648815b05a61d4c72d897312ea27ac4fa80531be6037c534800504ae19ec0998a71057e04f40e9851d14e203b4074803d025a2b2a06fc84309c6386c6c68be917fa2f8c3b885c1087e153406f8d0516662fbc07141238e5a0f6c06a83610ade03b41b1803305f20bda030cc0f094633143fd8c5302d232440ad82d30ea629ac51d8a69024601144ae85771cb625cc4ba8a3d14e20afc6d180531be639ac29e8e070e5a0f6c70d8bfd087e0e441f08b2f00c2261c1c78be31a0904d62518a69000a33143fd8c5305a61d4c059825712ba396c6d18df31c3610fc1c883e1165e04d45ab8085019208445f741359b1a0bfc309405994d602cc209800504ae01e402c88790112035409a408b947629a451e81691bba01144ae8e5b00a639ac29e880514e229ac209800504ae0afc0a38a71057e29ac0598087181e113c3ba84a3000a33142098b2319b21fec6298c9102b60b4c2bb8da3034a069c11b8d05044a1f14597808b1586136c5678a6c828f04bc143807901122fb433d413580920e6441d80670cf504be56184db159e29b2045ca6b082637cc14389e716d621e40448b41009225c44c38e1b00c1021e5388a6b08260b444e08286808b05a42218a3b147a29c415f8a690a7a132c4b08647000a095c0228a6b082602cc20b808714d2011453580b304ae29c44fa82ed05e20bac41d891f095212b40a3408786362b0c097828700f22704044808704ce0e640af81610a9e2bfc444867b046612ba022ca7113ea0114549861d0c320b2a022c97512e623640b289a3133628f45388443147614f44788155009e04d4022808a826b25cc4ba88d914d229c4221864712c20afc4c5813501822f2a09ac9a3133629c422188f102aa191c4b0813515c905960928ae4826b29a412b8a71057e158c0fe81b90dd204d40b2417980e200a41b44171816626320b4ca3b14e20afc23f8805088614f4323847909b62b3c536416594e20afc38a812482b70b4c3ea8495182502ee43880bb00de0a1a0a5cbc90585021672d8b571be60212066cdfb0199051e5d38246827320ec55e41378926124429f4135899a10f44f14131981a) (ReplayFast.packedGroup 6 0x29c20b2c00b0b0a29ba0adc28f0be6065406a41598f0208e45ca8a8d0a5e035a0abcddd0f42217c5328418816b09cc3d28a6b081a02d402689228163095c03980b901c901560528c1c80a302c4625404587d6273a015c163104d002e5388805001605944de8a6c8017002c4028a69011a095c0d488950a1e109c29782bf0fea2df401580a5008a27cc02a402b801629a40ad8169084e14bc53587f5112a2aac5fa8415100a2b9405982570352113c5918a6f000601440058a6902b629ac059889515562fd420a8169089e2c8c213852f02d6201415f8a6d159e136c0c5807102ae05640c0802b02fd01465368c5b159e27fc4b989750316281c0aa8b3f00a2025446b8704805700ac2ec416b94d61dd44d8844e82d3002c297847f02ba29b20b2c00b12d218020b1c019003a17ea0b0c115022e234a0afca6b0166113c209858882b722545558af2828f1a84536408d800a29a2005c1a90872157c0468a6b14d2095c00280b3113629c42658413057e143c0cf848f14de0d64612800b0b1e051c5fc80950e9e11fc07781ad0f6103be0778a6a816f001410285ce811b2aac02c4033803e006c14e887c804700cc0d5815b14de008c3938a750aba119a011c03302b629bc5558a75004629ac30e81c912160234555803302b629bc53a8729004629ac46c852313e21db405b82ed14e102de0ad8a6f00662aac53a8729004629ac46c822f0582001412b81ab158200044b28073014a05f40bd80b700da24344828a6d14e2132c01d840506360fac4488128811b0b2c4c2402382b629bc5558a75006606ac5608161006606ac560808d006606ac560849b095a109405b82570baa09e4133815f120a29b44de837d0fae2d945d1802282c3159c000896500e608020afc15b14de2aac55d415b955629d45368a71132e0242019c03314de056a019c0330a7a000c53a855d06a610bc118415b95e229b453a8997012229c20a0c11713c103463aa80d0820329b434b8c9118fe0404682861f14d6303c5fe88e7036d0406536869718fe0b844548c9118721c7a07cca6d0d2e324463f826481bf21cc06f40ef822e2792019c90b0066188c3128aab01432a1c53a40338ac600cc17a82f3095a1dda019caab14ea242c362897512e623645358b3b14de2acc4fe89991336110c4578257121a241405b8a6d00662b042ea80f112f2099c13c885d01420fac1f48ba315fa056a050caab14ea242c362897512e62364535803300462b02019caab14ea242c362897512e623645358b3b14de2acc4fe89991336110c35f8523115e158c12b890d120a02dc536815f02020284555890b0d7e22ec4858aab13fa02dc12b86bf0a461b142218a7512e625d40af88d914d604043eb8161096e266c2b18b3b1566243445789790afe09e413384b103b224140a08a6b04ae04040d2816307fe046c347897f15b2070c39a85cf00660da2050c0a101de20dc0ad838103420a5c51089350386113c124847f12ce118a077c613164a03e2050c10100fe0284077416189be11740e1887082bf069c5558a7512161b144ba897311b229ac5598b3b13fa07644cc899b08861afc29188af0ac6095c4868905016e29b41f583e907920f0c1f2814112ce25941198b1b0532113c4a78345012a013c14a820b0ae21f5c0ad414194de25d44b988d914d625a44cc899b088602dc536857f0492212442e815f0922056c3e987350282083c50985b482bf23e4538415b92e625d41be8837059607040e288c703ca0a520a8ca71099623120a3c72700061c6a077c1a1106d011e6078a0c807b00f402380ee80a31c6c0288654826b2f5c4048ace826701cc100412d8cf604b40e8406380c620d433d812d8a4606ac35f41278d2e29b2091c8f514e90426025836881fb0a941df837881f312dc46940ed800603b2079c25709d103b62b386be81d30af434e824681bf331406f40e7801a00542e240e38892300c56b8bee81bf2ef423980ea819f0a3c42140a787da15a204dc09504121bd2047ccc5192231fc1708a6d0d2e304c3fd86110faa11ac1c8406994e203d408a8ac480cb29c44488c23050d01861c089d280bb30ec06e8a6f0092240c5354059912a2bca02bca750e4e000c44a89fc804f001412b807f1356000c09f851f128a029c01381ab00ae110c4b488050a7e136c5678a6c80af1b142d48a6c80a7368c62982d309461f5411287c5165e016402e4027813e026c0e84003947601a402b800314e2014c58f8061004e122c53480df034e1f8411b86ad0a4608f415f853d008a225453882bf13922b945798805019e0b44429892480af009c58f805300d21ab42918895147629a40028257000628f453882bf0a7a019421489c914da20ac26586471586173c03c805703ad019651d8a69000a095c06f805300d22c7c01386ad0a4614f40018a7101c622544e4806501aa0a3c53681d3028205ac41585a5011d01965348a71057e01e403987e100ca132c5954065900a0192071ca69014a120409f807303aa1f8407340df80c2000c0138895100a2bcc5358a71057e17643678a6c80d301a4013882b14d9035641d87e9050501a60348061000628ec51e8a71057e14f444a80d514e2132c56184150dc503561738af314d501a651d8a69000a331406a8c910c2229c426580611a0a000c70d8a3d057e368c0298df30a7a)))) (q (q (ReplayFast.packedGroup 6 0x6fa09ac00b026903b600580ec83db002c0f6405980160162050c00b0141072e00581ca825b002c09640538016014a013c00b004d000e00580028193002c0644085801602120a7c00b029d082e005821714e9035e00580d68413002c26b41c980160722103c00b0cb1081600582c514e9080600582fa83ff002c28341e9801607a20dec00b037907ee0058a8283f3002c52741ad801606b20fbc00b157507d60058984833f002c0cf416d801605b20f9c00b115d07ae00586be83a3002c30141938016064a0c8c00b032106ee0058b8a830f002c0c34181801606020bfc00b02fd05ae005816a8373002c28a4169801605a20b2c00b02c906de0058a8e836b002c36241b380161afa0d8c1ab033a19520d7c71f0353257c53441218802048414d41a7998a125438f400b83722aac00541a184b21aba0cacb57198a253438f86af0081063e3a18a7082b733644ed815a81bf331456d80de82b736346628ba115ae056a08fccc513a211cc34d40e398a60b4c50687d480af31fc1c38a6d1872015c3358b410d2e2ed202bccc500ad0386662878b071e21cc56e80ea80fb11e4237807d063501864de80610fed0236662871f01bd00f6536808d0079036e059849e819f37cc4f38824819b29c403c80730c420a1a061c08d03661a8453640bb883e08545b040b58b1a2c641ca408d9556002e53689bd019a247c402852f14e20afc046850f14d2109c005854b016a065418a8519113202ec06184db0b722fd445e8a6b094211ec11485cf00860c4c4b18b98819b1a8453640bb986e065205ac1a90aaa14ac0c7409b89b20c3c39d826280df249c324405d915a22ec35f405b87620a1a02bcc7f070e30e456d403d900a015c426402f937a06da016c257007a1484017802d03d5015e0c580c7140e0022022c3f3075d00de4d48b35183e2f62004ca6904ae29b4004819d100a036c4e184db109a110c0028037001207cc0d68a71008a29c40cf8415057e0364561404594d22d8c03c8276806f002406d8a6d0a7611fc0ae400994da29c453781ad01b6000c28a860303160afc004803705b20c140e8403794de000c28a86030886059435f8037027e120439a805a806f201406d89c309b606b453781f314d214540608009137e29c415f84050006059412b86bf0a46180c221804500b61f5c45c8957006e29a4147864d0362015c53a864d1206025453580490826215202bc0950506035407780790f6100de050828d006e01e403780d4808b201406d819f035a29bc0f985150012000c301844302ca1afc23f8045100a29c420282bf137e270c26d8021006e06ec147891f027a115c4ab805711720a0c4218a7100ba29d202bc021003a270c26d8a7102520e0c24380cf0375011639a805a806f29c41ce85ad009e215c3fb400994e20afc537851514d2000c0b282570d7e148c301818b0886015c06d81ad163629b40608009003a00844de847f09be234c23187d701c204f40e88805123e0f34421883700e60682004ca6f000605944038cc518fe0b841698cd9022206b40f98a690a2a29b406086bf0a46015c3018443163607d46ee825702fe062c0638e5b0a0e036c6d18a71008a1f5c4588957035e119409e8e0900120fac53882d9080a02ec01b886680130e1c08f8d8d0faa20140cf89c30fa61dc413f85c118422cbc5ab800914de29c405a804b0c82042441d828300c601cc0d3827b013619ea004c46b0a5200245f780e3083637cc439858d104a2ef4066404594e206b45348a6f0a2a000c0b286bf0a46201c02b860308862c6c53680c1080a095c02d82d907d60b7c0228037027a0a1c03c80ba80b729bc0da851502ca141c06d8805123e067c4e18725025209fc1208b12808b29c416c8045006e016c4b64009925e1aac004852908da207c5c041f594de000c0b28a690a2a1afc45d88b704ae180c2218057035a030407fc07f07d2068443880ff10ca160206dc1ad14da26f440286ab14e207cc048812514de013c00185150d52036c0da87a31142059448f86030142266c2ef86ed16da1b0c420888483e706fc53641f194e20acc18f8312806f00dc53440b9817200543a241c38352070a091c1a9024502c60588a6881cf004c073415b86fe29c2031c00502b5016e02d8062808b0114534416182c229a20f7c9cf14d101a607b806882631e7c09840ff81fe29a20f6ca770a8d035600280d48273173409c41638036058a0b8c25702e105060a08a688397000c0e541eb84ae29ea013ca69004e29d2053c551014d028e12b80a282570014095413b834a04ea0f4c0030675002e0058b68834f069c36c40eb81d629c20f3c00504090446088859883bb001466285db05a5075e3ea82250e6500de00d803683a725945604005800a29a205ec0bd14e904d609a8a7481db03b453a41d194ea201444a89c3109a136c4ba85c9140e289202cc05914e9072e3dc8a748007000c53a41c9936e29d20e1c8f514e906fe4cb8a74837b07d453a41bb8bd629d20dcc00b167106de4bb8a74836b293453a41b38b6629d20d8c90314e906be4a08a74835b2b9453a419f955e29d20b6c16d14e9065600584fe8327167c53a41918ace29d20c7c00b0a05062e4b98a74830f27c453a4181941e29d20bfca1514e905ae3948a7482d31cac53a4165912a29d2063c97514e902f605e8165018e) (q (ReplayFast.packedGroup 6 0x144017804500ae1482022ca6907d629c415f8323005e14840bc8527017e2564022805a813329c42098053160e002449e8d05001e001466286110f8a0cdc3ea405780921f82028c0a714d1003e70d8005198a001c53880c3001e24f4648870114de07dc0288ddd1be6396c0048d05064e368c0938339165e03245848059066e06ba029ca6914e200240598257049609e41338247000a331400380c3001e24f453781f700a2377415f8df30aee39ac72d8d0505b2138c04c8e1b14da01c463f807b0a4e284430989e700a60164607400f94d229c466c8c7f05c204445368007001234146d180b3000a095c49e80ab057e32444548339165e030c0288ddd015e003c00b81a5085622d4123807100f6149c02b82d91872069c4c380b50175015e534827904ce284466c8c7f05c224f40038a71001234140888339165e32442098da300d2015c4c380b5017610cc1bd8959014f147425e80a6817732440028057018629bc0fb8e5b001234146d180ba815f001c53781f700a2377466c800518fe0b8449e80c30012341408880ab06722cbc6488a710826396c6d184e302c6015c4c380b5015e021c05dce1b0472035c546885f01d6016407c40af94d229c420980b304ae01245dd844f14e60a1a028ca6914e2104c12b807f07ea04ac27182bb050600d40248bbb00a102ae5348005198a31fc17082d314e233643e2808f186201344a4841f013502365348a7109c610342198351050602345a2409590be08e454680d6811b29a41f5825700f2041c01a80d4811329a403f851f06962a9c08c80fc810f0b7c03a402f94d2001412b80ba800f29bc0fb8a69000e02cc12b842500120834227856f14d212dc0598257041a113c10f81ef16ca0fcc1fd8849038e1752003ca69005e158c0038009055d001e0b28a6f000607ec003407594d220ec0998282800f29a410d802f14da158c059825714de001c0d5816b02d203a420485a50266247c01181d30d26000414280af0d3e1f943eb80ab009e29c409488791811001e534802f02ca008c0038a24808729a453782730f5a22d415582b7010d001e534821b005e158c04a8a7105da05ec537800302ca06cc0c0817f03a2110c0598043011201d4236800714d20bb40ec856306d20ff42b6820b02aa0afc4788535017d01d65348089043600bc2b18a6d14de000c0b281b3030205fc0e88443012a0af453882ed008600146628c910e0236343088c7f05c222a43e38771001234143e2858b02f601d46ee8cd90ff6368c5ab86af016a396c05981271be60da41fe808d14d2241c176802303b205943c6893f0c86081454085790dda1bcc00384db02aa0d3c15f80bf020a059a046cc0f180a02340ca8dfb07a6042c37d86f7039e30445c68219081e1d441328ba0821700bc04a82bd14e20bb4206810b14de000c4cd81d082171bb4027835c8113086c017856314da29bc00181d10886025415e8a7105da010c37e8a6f00060bb40e884cb069e266c5b7404394d2103400480b314de09cc3d688b506a20aac227810b021a010c0448286812b29a4537800303a2110c01785630012085407387bd041e29a4017821b14da31fc66c8005198a0b8445487fb0012084430887c71a0a1f142b180e7042a1ef4059857f04ce36346d184b114de1ddc1a88a71081a2b6411180751bba2d5c35782170046000c0e8844303b2239c12b8bdb12ae115c0d88207111a025436f8286841f23e453842079b1a00246828cd9000a331463f82e111521fec5a08873177a1c0430887c70ee21f142c580b51cb637cc02083d31bf62e3410c840f0ea22e8432f8bfd0bfd06c6534800504ae282436f80d2805f29bc0fb80091a0a33640028cc5044e0cdc3fd802f024e18cc077cc9100b206a2017ca691cb600246828d8d000a331411387010aea184419b87c70f8a162c70d821b01660594322802f10de01e402c80ef040e08e40d68bf5041e29a420a89c104e621e4027829314de36dc6dc8aef110619dc0d881c511ae17f4270894b0b4609fc2a18a6c841f08a46d18a691c36363412b88731742260c42f8a8d044229946ee820f14e108a600280091a0a336455c4221843229b20d8ca69000a01e412b8a6f000606c2103c65d1b4621ca0d8c1b104421b9a077ca691b1a095c2248ddd041e29c2017c0091a0a001466282270c220cdc3e387c5005d02565348117016629bc0018a710826010c077810b012a19540aa815108461aea017ca691b1a19140048d05000a33141138c910e0215d42c580d31cb6247c70d821b11ce05945388da3045221cc6ee802f13a22ef411c885f151a20143878c0f17fa081c0df8a6c840f377472d80051cd628cc103815b14c908a6534825700fe083a113ca69043605d400480b304ea13545b3421b843629c2112c9a10369086e17880490cfd08664de8e5b0f5620140f6820683a729a40d581b903a5085e34982830d760aaa10aca690026005c0d281d2842329a4059855904f215fa02bc0091a0a336402b8a6e815f255c538403d94d202bc5c44009807a00220a6ca6f00060a4c0a681cc817b260406883c11bb900f653680bd007a188c31281650f1229c40488a6f00060282107c12b11490836010801d054621f2017c9d10f41002e005802e80bb002c02e40098016002205ec00b0179031e00580c68317002c0c541bf8016) (ReplayFast.packedGroup 6 0x85406189a909b612040a2842b0a7d00760b2828310860d4437580ad0fae247c0f04015818629bc00189a909b627344ec831108ea0c6c02781550e12073437985c70456181a009c0e11bf5003e538800702ca29bc00184d9001e06f4091887e801f003c53884d914d229c4079813302de210c3458172801f001c537816514e208040f4844309b221fa003ca69016605940038a71001e005413a804d0056004c010801d0e76113c2c481130f260162010c00701850076537816503f2008400e83b7147e363472d8da314e20014662800319b229b426c873b056626f406e831310320cb43fb87f9070216b45dc85db07f20b4c61887710ef200bc5348257019a0f2c072402f9c3601640048251008e34143e687fb0f8a03b40c88b4116ae22ec0e8887313a237742218bbd02b22492015ca6914e200540268165001e02cc015841f005e00f41098141050e136404d81f101f6130a017ca6914e200540af8413005d00f65348a7102ca29bc0e5828f013500be534801d002a09d40598252805729a400a80db14e100565348cd9000e0014537808f1b4601445ab8015001234146628c910e0218440938c7f05c2304c3e383e1165e29b43508165001e07e406185771cd6396c5388257137a064c01785510ab600f42218c39170e069c439811f0f42201456784db008629a4538802f002a095c03f812b00560bbc03a402b94d2001c0078a6d137a1a840c9802f007a110c01580b314e229bc0b28013000a201412b87eb07d201fc095851f159e136c2ad8551000600b41ee891f106e1f5c02e83790356064402a828d0566025c04440439bba037c15f84a110be0f4c10480d107be2a5c2ec808b1076197c5208ba0807b29bc00189090c0220240c8402b94d229c401782d907d6001c0c4800f0ab6154453686a1137a064c0b28013002a29bc0fc802b14d2001412b8079022a05c401a830d061220ec5b288630cf611ec23e806712b100ae20f802b0a42136c0248acf007a04d2017ca6919b2001c0028a6f011e368c0288b57002a00246828cc519221c04308812718fe0b8460987c707c22cbc0b281f9018615dc7358e5b14e2239c70d8059035a303c0808c0510e62ff41328045023e0e4c1938043130600bc16e8301097e055a028ca69000e29b43508a6f02ca07e405982571b1a010c62d82ff06020c0c17e8443028221b41c6403d90120a3c07682830a4604f44b6401594e200546c682d70085005601e8017002a02ba021ca69000e29b43508a710166059412b80130346136c574802a807b29a466c8007000a29bc0478da316ae00246828cc519221c04308812718fe0b8460987c707c22cbc0b281f91cb6239c01e8a6919b2001c002808f1b462d5c061800f085200040048d05198a32443808611024e31fc1708c130f8e0f8459787fb14da1a842bb8e6b14e2239c1a3835105d2377415586eb0d5e113c3eb80b514d229b44de812718fe0b846098a6f02ca07e472d8257000a33645fe8c3901be217c1e9820901a2056c1e78c5b123e0df46078a79037606443f9403d9c3601646078c0517fa011200cc3510555003e402800f137a29b2009c415081a2fd2007ca69001e01fc03c8ddd0079003e53480b3003229c40268013001e001c0b2825714de000c0218a6914e2036c00c4043801200f438686271bba06ac0bb817303d626a448f88bb09b6094441b82b9112210743c28312807b29a463f80190166095c0048d050e1a189c5348a6f0006001c0b281ab03d606dc72d8019002605cc66c82e10222003c6c685751666034c6d18a710166239c0028cc5024e0b940de882f1c3601645fa8c0f16ba10545fe82c9071e03842f0894d0b2e1624042844916ae045c332815917f500660048a69000a33146488611000e003c6c68da311ce29bc68280510fea29a4003803d088626a426d8a71081a003c0598a6f14da0afc00c801105d20d444ab8c3f025e0c6c02182ab0fae2284143824304a100665348443000e030c009800f0166006453882ef00920d3a00cc283107622d43bb813d00e2099c13c8a6914e210340028257057e128403d853f08fe2e8c227806100ca006403c805f03b614744168aff066a0482028ce1b00b207dc6078e5b066e1f1c0eb8bfd03521f145ab80459b1a00141c788730186324466c89db02b6047c4c187a1012900f600389a680270034009801500ea29a40028015001a003c6c68da314e2001c0598165198a29bc70d805917ea00240fb80c3181e1054682828101ce22d40ee8e5b09461ae43e381d70f8a2d5c01e8873005e28fc0698c11089e020c33b810f0ed6063201ec059181e128c0048d05000a331409380ef0e3d00be4e887a10472035c546885f00ee2b32007ca690166059412b8a6f001207dc007800d002a0a3c03988b50396099c13c804514d20024059800f001a005445a8a69016629bc12b807314da059414781cb14e200bc22186cf0ade00f407b80f503e100be53480b3000e29bc0fb852304ae01cc0b2828f039600bc30089bf02c215ba022c1f5088600bc2b7803d156a145c08d84bb0bd100be147818b0ade00f407b80f502c207c426d88a2801f29c45378165000a000c66c8413127a00bc0d581a503d6138c2918b07011a023c007402f94d229c405980070186104c00482570496091c133827900a6058c03480990866))) (q (ReplayFast.packedGroup 6 0x6ec415400382ca29a4000800900fe14ec001800114d2002c29d825700fe29b4095880511d6001c00080d900b1001e15d85cd00b2247c0ae8a71117a00b405b400394d609a4059809304de25ec0018029004a001a005c00114d200244028b3b14d6002c387891e801729a42868a70800f29a40b2880504ae29ac5cf806f082a0f5448b400394d2000400480051866059412b807f025620140ce806b01520a0c14f800314d2000414f8165000a147c03f8805033a095c1098379074e080a001c0030f0a0d9412d83a304fa2d8a001ca69000200140ce851f00fe095c1bc83a704050006000800714d60162000ca6914de000c0b2800d03d600046ee88bb059e06dc0608257036a110c07f400194d20004537800302ca00340da80c7002a001c535800b03162ff466c8c0d18a604440028cc505a6128c3e38d8d0ee21fec0618c9103d606dc72d81271b46005c0048ae71a0a37cc3e28131001e1634439804107a6004400c8a69000e3034535800519b228fc5048a19142e1a1c2f680131719006605e8bbd174237ec5c68e071c120edc0a58662802f1de42c58ad718410056534801514d229bc0018165001a06d4063800714d6062c46c83eb0182095c14680350376297c072401594de000c0b2800d036a031c0038a6b031623640f5852304ae0b7c53680630d3e0282005c00b002a29c2005c00b14e100565348a6f0006059400681b503d606dc2918443164a1cec16f840500620afc0368a448023396c06b400b94d236340008a6f0006059400681eb02fe07fc0608cd9000e3034629811114d610140048d050aea29b44de8da3002a201448f81b500160044221818b0f8a236415f873b09b2012c084858b16ae28943c6887f002e001c535800102ca29bc001800d036a062c46c8a25127e07ac0db82bf088612845738df31b4610146c68e5b02fe07fc6068005198a33642a8855b07be08b418d8ac31806022c4f380cf016a0f4c06b8b8d1bf62ef44398b41141a1fea00bc947050220ec4218bad12fa006456187d7050e0e0c12882930142221c2e385f30afa213a00aca6d00021a9c0638c5a802300146628007181a038a007cda314e200146628007181a314c1698cd90ff61f1c0d0400d94de05a40038a6b001a06ec34f8a6c801b0004537816902d62bb4536400194e2132c534800714d6003c53680c105da00340bd817500760fac34f802300120fbc0fe82bd0a1a101453782570f5a059400881ab02d605a40c885d50b4a000415f87cd05060c4409480b9009e1fbc08188a10b92171c0ef81e3118d004600782ed02ea0af4202800714d629bc3d687cf102229a400682ed080a0304007817b02ea29b401d83eb000e29ac53787ad084a26f415e87cf114205441f781fd029a2db40088bad0fae201441f401194d229bc00181390506194405c81550cad003e0048a690ac60bb40038a6b018229bc00784cb080a00340b28003042a1ddc56083690f7e10c41f18bad038612bc1f787d7089629b40da89bd06fa14fc0dd815509ed003e5348a6f035606e4560400d801e29c42658a6914e2030401f8a6f001a00440e9817d000e29ac2b187ad02ca000c53681f3123e012c0928425009e1c8c40888a1029a2db414587d3044a22aa007c00d002229bc0e9817d000e29ac2b187ad02ca000c0f98a6d001e050c538400f830606142d789bd16da012c3fb899d0239001e00381bf14d9001e537801502d2059400381f7100a06ac0b5800f0036148c0fa8443027e120400f8007002a06ac4028a6f02ca07dc0b58169001e006c29181f503160b1c0dd84430902007400b8033053a00dc5b284db14e2138c15c8305152d007e534807304ae0c2c2308309060e02c200ec28d14de05940fa8443090229b4141813b028a14fc26d8ace803729a4002813f04ae12040528b2500e6110c2158429084a0a0c5368147051a2b4c5c2828509b6116c3eb816d058229c427185d8801f20140078443084a0314300400f801e001c00a81ad14de120440281650036148c0fa818b033600745368149137a137429f401d94d2003c70d8a6f03ee396c0048d05000a001c5588cd9016600540d581dd18621f1466283f907c236342c5813f04ae25146ee8059100a05940fa80470ff62d0422480b5047206b40b481bb0332062c0cd891f09020a5c21f865f0956217c54680d71332266c07881e10dd21f5c0aa81371005006e534800f00b2303c0048d05000a001c5588cd9002a06ac0ee8c310f8a33141fc83e11b1a162c48f8a6f03ee04fc12b89451bba12044028e5b1c360a5c4738165014a075458d86d510ca020404f87d7108e231c0e784551be62ff409b838f029d00560038a6f001e07dc2408805027e059400181eb036a148c221818b018e1c6458d8735137e06b448f8837032e070405081c5052a29a414b8165000a095c10e807f03ca231a007c80514da06fc5348a71000a001c0078a6d0d42006c5378027057e26f44d489d909b61204010813f081a0a5c0b282570006247c4d384430b8604b403988430bb20c6c043801d030205fc0c38735002a20fc3ce825e8037001c5368021137a29a42128a7109960764176801f0036049415f8961094219440c780490b8614d404e807506d2021c05186eb066a032a010c9bd0d4205945378021040207a4221813b0902051449089a88043) (q (ReplayFast.packedGroup 3 0x340e48e5b001200146628c910c2234143cf81d70faa1f140618da31c363774093838f130e02d411c853b002205745468c8110be154c075400d8016030c000815314e1001e5348001000e105400580c314e2036453682bf0a76079c402882b159e110c26d807c800f0004534800d0012067412b800707be250c53586190c3a003a003c00114d20034004819d04ae001c1ea894314d6186430e800e800f002c4028013001a002c00a86190c3a001c536401594d200040058a7109b6030c0f380c1007229b441584430a760ad2009cacf14d9003e005800714d90036402819e801729b44de8001100a07b40488a70800f) (ReplayFast.packedGroup 1 0x14d20004538800702ca079c02c8bf5082a31242e78bfd14d20004001800b000e016453588e7181e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800082060000000800010000000000000a0008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800082060000000800010000000000000a0008000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800082060000000800010000000000000a0008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 103, 156, 175, 205, 206, 213, 219, 235, 250] 0x4000800082060000000800010000000000000a0008000000820100000000000 hsat ?_ (by rfl)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
