import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b7)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da334658c5)) (.fork (leaf 0x102175) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1576a7290)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15deb4566)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61742d84b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e61dc39863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15587a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x85))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c63857)) (.fork (leaf 0x11e23445883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15aeae292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x153876)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1181f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15369f28e)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631461883)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16fed829e)) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x160eba296)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x188f0a2ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bf)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x164ec2582)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2644b893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc33857) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1596ab292)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c437831) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x152874)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4781f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021e434839) (leaf 0x124898))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15eeb656a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232463889)) (.fork (leaf 0xf61cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x185703604)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21a433849) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f861) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x4f01e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623c45883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1dc33857) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15ceb2294)) (leaf 0x1722d459895)) (.fork (leaf 0xf21642a849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c698cb)) (.fork (leaf 0x16224446889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578ab) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1488e0)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c631c61883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x172ede2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x161ebc296)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21d439855) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x18c7112ae)) (leaf 0x17a2d45683d)) (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14585a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xea1742c855) (leaf 0x2023fc7e881))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x13224444809) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1646c1580)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x149862)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x101163) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 51 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1181df)) (.fork (leaf 0x1422644b889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e43a859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2d853) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x184f022aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa1742a845) (leaf 0x87))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15623445883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xee1cc33837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14a864)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c17b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1546a128e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19631c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1616bb296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1578fe)) (leaf 0x17a2d45689d)) (.fork (leaf 0x102169) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220438841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19226444809) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x159eac556)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63746d89b)) (.fork (leaf 0x11018f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021c434851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd219c23827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15269d28e)) (leaf 0x1822c456891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x14f8ee)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842c821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45582b) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14b8e6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1e61ec39833) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e879) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 46 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa15422815) (leaf 0x5a034))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15626c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15d6b3564)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2e85b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1566a5290)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x173ee02a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1626bd296)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1d439855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2b3)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba1642a845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3646b857)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14c8e8)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x157ea8290)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e2444788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x1e22c457891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15e6b5294)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19231c62889)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1558fa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1642a815) (leaf 0x7))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623445883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14d8ea)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15b6af292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1538f6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x104a07) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x153ea028e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a631461883)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1706d929e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x160eba572)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x15787e)) (leaf 0x1822f45689d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x15226444809) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x63e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1656c3298)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x159eac292)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c6585b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1a433827) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(finish h)⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14f86e)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842e851) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14b866)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec39853) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433829) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc558a7) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0x5602c))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b817) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15d6b3294)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b21642a849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61dc39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1548f8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x155ea4290)) (leaf 0x16e2d459833)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1736df2a0)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x161ebc576)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d439855) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18ff1862e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1b43584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0x15224444809) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x164ec2298)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0x122814))) (.fork (.fork (leaf 0x10114b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1498e2)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x108a0f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1776e75cc)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x103163) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1e22c457831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x118a2f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10aa13) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1722644b889) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021e434859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x15eeb6294)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232463889)) (.fork (leaf 0x1e61ec39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x4e01c))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x19623445883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1686c9590)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1cc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14a8e4)) (leaf 0x1722d4598a5)) (.fork (leaf 0x1b21842c855) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc5588f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x148860)) (leaf 0x16e2d459893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1616bb574)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220430841) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x1622bc568a9)) (.fork (leaf 0xea1642a815) (leaf 0x5))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x1922a444809) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15a6ad292)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17aeee2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x152e9e28e)) (leaf 0x1e22c456891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18e31461883)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16f6d729e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1606b9296)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232462889)) (.fork (leaf 0xe618c29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1887092ac)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21a433849) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043e861) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 46 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1822c457891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15deb4294)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x181efc2a8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x156ea6290)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x151872)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639471863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1626bd578)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da344668cb)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b5)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9c0d9409981321a1c612433786e60cda1accc1f1782222a1abc19f09a90d564228353973a2e121a8c2c5190e0afa1a7c443087e06da1a6c4410b1610ca1a3cb97168a2fe219fc70b182d0cee3878c16866f0dbc0d940a7814e09ea19ac15302aa06da199c3f507e606ca198cc1708fe0cbe049810e864b0f041e381b6864743ec885427184e23cd2190c2711e650c7e1388f30863b09c479741f783ee391218dc1f71c850c660fb8e40862b07dc71f431383ee38f2102c2051c6d0c461028e34861f0814719430d840a38c2185c2051c5d08461088e188613084470b430584223852181c2111c250c061088e1085ff002c70442fd847636c217dc23b1b5d0bde11d8dac85cf08ec6d542e58406363a109c2131afd0b8e1098d7c842b08546b8424b842a35ba0fecd61049607f46a942cf8496353a0d2cc130349062660781888167304c059406598260192157c36b0a350a9636c88dc85470fc40d9429f984614d41a583b28533203c3bb87cc851b06f433d89cd0cdd0a1e7a48f4b04fb0d3461142719e520004795426f9132226c44e889f037226dc4dd8c3484d306f44e589e3184a024c046426387b610fc19c843684c3361c6c482218d0a3072058c69b0162307a108ce0d037e383a102ce2b1c5a06863c98c1f034230a20ffce1b18da38720fcce471c9207560ea87ad183507de71c81c31c7507c66fc8df71b9631a46e6411d9bc20472005c00b1be637840fa800b047208ec6f981f11b4236c46e1800b0476080c6f981f11bea37646ed8dcb1b9a36fc6d782611b3d07d66da8c651b6d07c66f08d9718b23662005c26303ee08ec6d982391b4a08846ca82131b0a08440fa81f903fe08140f8800b2212441c68a400b8016348a0f8c1f11a6108161028d3a83ff07fc6a441f983f235620fac1f51ad108461088d7683ef08ec11c8203042608546e38dc91b6e36c46d08da31b3236446bf8d7104d207f40fb8d511aa635346a081351a7d09a66b08d5d0e39098e11d8239040637746ef8dcb1b9a097c6e18db11b4609866c78d8718a6362212fcdcd1b9636d46308db68497092c69e81bb1a7d092e0fb8d408477369c0e08da88473080c1108d92840708e411d820303fa07dc6b18d651aba35446a98d4d1a8204cc69f423b842a35ca11cc2131b0108861108215042235d2110c2131b0508566b580031ad9084e6bc81bd1af508460fa82031acd07d60fc81f51aad07e60ff81f91a8d07fe10281ff1a7108161028211220e4414689421180163482102c1f11a5d080e0fa81fd1aa907d60fc81f51a8907e60ff81f91a6d07fe0ff8203220a440c68842038016347a0ffc1f11a5907f60fa81f71a8507d60fc81f51a6907e60fc81fd2206440468741fd801634720fcc1f11a5507de0fa8d3303ee07e487f90fd1a1507e60058d1883ef07c469341f583ea07dc88090ff1a1907de0058d1a83eb34a40f8cc131a49002e6078d1680130024658800a83df0024657800a83db0024656800a83930024655800a838b0024652800a800f0024646800a800b001462280068387001462180068383001462080068007001461f80068003000461e8002837f000461d8002837b000461c80028377000461b8002837330546088c30836f304c6078c2e836b304460a8c2c8367303c6098c2a8363002c6068008835f002c6058008835b2f7400541ab97aa002a0d4cb510015068e554800a83332a9c005419392ea001a0c7c973000d062e4b88006830f25bc003418192da001a0bfc96b000d05f64b4800682f724a400541798f46001a0bbc79f000d05d63ce800682e71da400141678d6a001a0b2c6af000d058e356800682c31aac003415f8d4a001a0aec6650005053e32f8006829b196c003414b8cb2001a0a4c655000d051e3298006828b194400341438c9e001a0a0c621000504f630d8002826f186400141358c26000a099c611000504be003860f000904b6003860d000904ae003860b0009049e00386070009049600386050009048600186030001047e00186010001046e00185ff0001042e00185fd0001042600185fb0001041600185f90001040e00485f70015040600485f3001503fe00485f1001503f600485eb001503ee00485e9001503ce00485e7001503c600485e5001503ae2ec800881cb175c00440cd8b520022064c5a70011031e2d28008818b153c00440c38a960022060c4ad001102fe2548008817b0d8c00240bb86c2001205cc35f000902be1ae8004813b0d6c002409b86ae001204ac3510009024618d800081170c640004089862a0022043c1bf000902160dd8004810706dc0024081836a001203fc1b3000901f60d8800480f705ec000407982f2000203bc175000101d60b9800080e7031c002407181860012037c0c1000901b605f800480d702f4002406981760012031c0b90009015e044800080ab0214000405181060002027c081000100f603d8004807701e4002403980ee001201bc075000900ce0398004806301c4002402f80de0012016c06d000900ae0358004805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x305a088c111182d045608a8c168bd706ec01a44d789ae30a226fc4df1851137626e8c2889b7136c614420f841e306a104c2091835082e1058c1a841b083460d45e9837e1daa13fc27f183d0a061408c1e862f001c18b42838506307a1dac3b51845179e56f8c268bcb1f2c60d45e38f8a306a2f0c7cd1835177e3e38c1a8bb72b8461345d983de2fe21dec3bd18450ece1d98c228baf236461045d390e230722e6cad7184d0b061608c2085870b0c610435186a230822e5c1bd0cdd171e46d8c208b1b235461044e991a23082004c0090bc5138e27184e918650c1660f889b07290bde67c89aa842b309c59f847d089d0136026863b1835035618280d51c02380c6fc8df703e2085406a8e011bee37e43a14215982e056c6f08de71ba208540facdb50dba36da06ac58d05ee37840fa82f71bc2171c2c680d5042a374c6dc82e7098e07e4171824b0a0e0b3c6a58c4b1a99171e17b8de10b1a305c6e68dd101aa08520facdcb1ba207d410a40d59b6a03546db45c39842234c67188d6840f081c60d45b186ee0df40d945ad9852167c614819f047116ae5358cf914e116a673d88171cf90e1e1c38c268b4f00242de85e2871700f4017838a8b4b28d451d8c348b37146464d85168a0f141c6af42f785ee37aa269c4d3219d164626990cc8b1b0bdc6f641f983f2362a263c4c71b35162e60f80ad05f209ea2c2cc1d113a21d2298c5410a6230ca1e4cf9d07923e7a2bececf11423b422bacfef14523fc22b8ca87083629b44bd81b48adf0dfc1bc8a6c8ad3209412281b90acb00140db45619e1e0bbc786455f9dba3b7c7678ed11d86322475d455b816202ac2acc88b183d155e48988d08aa31b64468453f8a7e308a2a7c34b09bd153629b85288a9706744868c1e8a932e5c5c98c348a730e5c61a8b93171114a628c8c970a210d6660f869906b1136629e81cb0a390bbe48b8c2105de307c49043b998420b341f542bd98420b3415e82ff84ba096c0d942e58d321cb2130c64904bf0ee4611423b89b230a211cc543091908460dd8622840b307443c8cd710e9080e4e689c9036907fe220843d186507de7ce83d71f3d04765378cfd14d5002e0ff852903ee08141098e2904220b94130800b040608e411d8e091bee382c6da825f023a36dc6da8df91bee361c6c480f50dca305a08ecd8f1b4604746db8df91b321c4a08ecdb11b3e36bc6e28dd9023a37ba130c2611b7e0bfc0f88dd485cb0bfc0f882e51bb237c40058e0a8a53076472941ff9cce39942948e5503fe395a294c2131c4a0c4418d830983b23942109c3090a520bdc6f8821305ca376a294ce0705ee37ac6f08e051bf231ac6fb42f78426375c6ea825f042b07f46dd421383fa09846e041fd85ee14a429c8213042a141c0fe453983f23632294c4c71b39141e6ae86491ab5140678d80071e3913fe7ab80051eb113ee7b2837f1ecd13de81483af2055138661390a316824282269cc27219611f486442fda1d607bc87642fba1e6002487a42e584c2371417e84c704723682130c2fb04c207e41724261898e367a0fccd87183a36241308099182d076672381d91c8e07e461087b31c91076660d81d91c9109ee13d8c1e89a330745cd84cf8efa21c2263cd9701623662262cdf71bf21d7c3ac81b8898725ec543862b134d12b65cd8839171512ae1a18377064d12a660e877d183a2e6c47c8876894f21dc60e44a58d7618a431144a193e2309224dc86f1839125e1238c3287db02940db42a387da0a8a142c285183d0abe29a82ae89271b64489872c891b0d2c26a44899836074c2938208890f308c24f848580ba0eca0eac1d50f66308223ecbab183911e639e81b888ef239447188e9182e306c025811088e31c3460b446d833a09ea233c0d701b606ca22fc4bf097a06ca22ec5210a4a30ca22dcc23075e0ef222cc9b5137e06e222bcc2512aa29fc4e58b9908a50dfe1bf8c2282bf1cc40af872c88a727cc612444f95b2309a224c5191932144a216cc2105e2071c1a8442b89be31c426c441f93c21b7c53542959d9e0a54768436993c20da21bac5c106ea23ac610441d92f206d220dc9df12f229b220cc6c513c229b220bc8a7114630d2208c53508210ede610890f109a235a1d4cc290a6a145a1b2c3b71845009e01283a9004e00dc1b28c28882b3a0474b441186960efa203cc210f52236a200cc2907ff12c41fec5350a210fe64fd8c2487ef12c41f8c5370a210e5e5d8839687df19c41c243eb857a30821f3c7730ed50ea601b8027004a308c64783a918510f8e85a81c9216d0f5664182bc87a33fbc2228ff0879f1e9c3e543cb9f823f5a1e0d037038a40e21d8d0d507610eee44a8c1e86eb170461086bd0f520dd20f6c1ed21bd0ec60f690dc875f128461143ad830e063c4d243ab92ae309a1d4cc230a6a0ee21d2c6b90cdd0e863658a7083db43640f690da873f215442981b487371cb4663872e872f2eec61a4395983e2254676888c871f23d460e438d98361f1c66f87c485173b3c1458ed08717067c29b822486bb305c475835c87132cfc613438792aa2e6456c42bf857e308215dc2bb18410e164f088510d8a19ba1bdc4db192613721bac91311a90da64ef81b486cb308c1b18c91076d0d8e1dd8c22858b308417882c486c30b14610435f9292269a1aecc17150e1b2c383435b86da)) (q (ReplayFast.packedGroup 6 0x162e60f859f033e162a374cc250d021ba2391c14f029a17e20b1c5d302c6129a203cc170e7619f419f40dd91c6101a06cc0d901ba06ca13fc27f18de0a0238fc1b50e02084238ec77b1666173238dc5930b422e0a38cc4d5085e068438bc0b107291c4e05880a90e591c46471870f8f522372386c1cb07e10a8e0f481eb054505be0b8816f18651c2e3dc81d309d11c262748ce10bed1c1e346873b0e711c1631582108e031edc3da81b48dff1ee428946f7839e06ca37ac0b1015a1cb2379c7b10f5e06d2378c62d04211bbe0cd81828dd7309433d8ba90dd330944aa86a48dcf309c2ed85e712a21dec0dc41878bce061c22746e58ef61822371c94b0c01171e0f081cb1836238c0ea85c6846b00cc01c8114846308c411a834e8db712dc2588c270d9b2e6c5c242218442305a142cc1f0506316c14246c186e2037435746bb86560c9a35cc25904ae06ca35bc90711be17da113c22704560d3a35ac2cd05b617da359c4bb097206ca358c227045606da074c0e9092a11aa215c42b185111f623e8c268d5f01040f285ea8d5b1b442e5448389062a4c61246ab95762af40da46a990723072353cffd1ffe0f447f18fc51f9d1a966128a7f08a51a8e61087a911c6175a1a3cc210f6e1b8427441ef950a07bc47b83468d43305c08b8c5102211a7e614859f033a135234ecc1702d21a6e04b81128d23416c8384319a096407c18c468f9fea4022345cfcb1fbd1a1e7d18fb88d0b3ddc7c6430d9eee3e4a171c2e30619193676a8eea8ba33b54778458186b63afa2b4cea91d7d151e7548ec486270c4c74b41d983b239ca283ce5b1ce514060ec8e6c89ff396c73644fb89f6141c76b44fb86b61404760435b86b613fc755435b862613ec74c431386160c4c741430b83b20c2c73741d98602076472e4035801e00340dd805d06b600d2046c1bd01ae024c128808c89eb207411e856889c330843db89130daa23421d2c9dd0cee06f4423869507490fbe0de868b07dd0c1e47b81ef151e2d145d38bf8831b0c1c0c6424d8a8e0932033c54700cd134e2e885808647174427a41fd83fa1932125c1fd1bce092c2708dfe860307f418083231bd10f8e1f184d28c870f8c32144f789ee190a33fd07f212119d683e90908ce341fc847466fa0fa423a336d05320d119ae82990668cd3405418f46679fd6400a332cfed2001198e7f590008cc33f047ec465f9f323eba32ecf9b1f61196e1438f8284e33bdc13846599df209c232bcecd1dc119567658ee08ca73b3477146519d423ada005c00b1d1d193e0058e8c8c9b379c18041fd8c9a07f46de464d9b72374a17dd0e305f50c6e87082fa8623438c8734309a1c2439a06ac0d51ced0b3e06a8e74801703540058e7884270b3c72f40d58c9a0c2418d831101aa084c713464d859e398a325c2cf1cc10bee87282fa83db435c0f644d3a18e134a321d0c509a5164686185908ac343042c843e3a13e0f8a27bd09d07c5131e84c84c686434254190431fa04e0c7a18ed02506390f0681183c109ee40c21e0c3c1207d0a1e7a38286862b3d1418a430f9e820c3a186cf3d061909c6785827086073c2418142e79e0a0b9a171cf0105c5141e75e85019d4e13fe74a84fb9cfe0c4e735830b83b23962180cdfd0495076627081d906260c2c70f8dfb060107660ec8e4a89c33794191cdb91b9d07e66a681f885fb352c0fc42fb86460bec17e90f085f70bec87c43238646138417e90ee89c30bec87b43e387c642cc27090a887c70f8c85e44c7898e42c427090a6898f0f8c85d4321864242bc27090a486430f8c85c431f863e13dc81a431f8782410a18ec31d09ee40ca18ec3c120810c6618c84f7205d0c661e0903c850f0c6418e82871ea90c7627f8f62863313ec7b84315862a0c641438f52863313fc7b0431589f63dba187c30f062a0a1c7a8431589fe3d7a187c4fb1ed90c36186830f050e3d3a187c4ff1eb90c3627d8f6a84e309c418685611e310c362808f2686070c8418185611e2d0c0e2808f2485cf0c7c17385611e290b9e2808f2285c70c7417185611e250b8e2808f20859f0b3c18c80d51c460c3a167c1d91c9d092e1258315061a0c0c710424b83b239320fcc2e7098e07e4171824b059e141a31fc77f183912de25b8c288a7f42ac29f90ac8c7b2af43ba88450bd118ee61081d30771154661089130aa118de61485930a9d12ae00084aa8c4730842a844a5837612921f3c1bf07cd18860de809307be023230fc1bd07490d5e6148bc117860d5c60f4385837a0e1214cc299183518761b58c22875b2e6c55d8b8485ef061c0c782f70759186e40e823d1bf237dc3a487430ad205a460b4619886a324c21b46178dbe20fc146461580d201cc21946138872315c219461194da333c53a40cb8382032a26ac4d51851183e4498c1e8c1b223c60f460b90ea3072304c8731839181e4488c1e8c0b223460f4007800e24b2301c7cf183510862108c248c0300044a045ff95b6309a2eec1ef0bb9044e0898c168bfb1c1c60b45fb8e0a305a2fcc709182d17de46b8c208beb234c61045f383821ada2f8c9f9184917be4fa8c24834b06840d240b3816202ca193c001064d12be4fb8c24830706fc0c1442388463092212c425184910a62148c24838b07142574427884e30922f6c1bd011904360868c16822f045c60b410f821e) (q (ReplayFast.packedGroup 6 0xb5e4648521183a2354610807505ae1b62464c8c7119123563fa8c2291a7066c61442d7984221042e188e305ad23460228c16919f1c0427442d783fe08fc16b820f008a305c4728c1c916f22dc60e48cd88b616ac36c435d982e18d41ae48cb921a0d1a464c183185206441a748c197822302463c185069d230e48686a2918330a44458c1e917f22c410548bb91c623a410448b9984201d42a586a3041522de42084d0916706440e78182916318fc61348af8dc20da240acb9b1839062e4d7814d031606e21c7c38f09a1095640a8255183d01be087806f022122b661085c901be1f12455c3d901be12443ee423d9cf639f411e8245036d229e24f80ad085d11e639d84789147081c04182088e6b1cc46608734913f055c0ac8c328d770f6c1a486ba900b02f40db47a59836309c3be8b430bbd1d7e48987108cd317045c2415b83e20c040ad8de08a7f1aac371450198421b2c2e143138a7e41ec33f885d0ebd0bf617e8e69182e1e946e68501082a1fdc189465b8a7e1d7a241c4830cd10c66402848306310c8629f83208783120c1e0464b85fa192a171c78905c50c3e3c4830e862b1e2418a42cf8f12196a109c2fd059d07e617e821283b307e417e81d881ab0bf406a458185fa07e42c0489783f20bf428044fb83f20bf427d8eea912b0bf40fc831286170bf40fc830a86030bf40fc830083e30bf40fc81f086b70bf40fc835b1d891946005865089ef14fc27b43e38a7e0f8a321c53f0c85131e29f84c68cdb2014336466b900a19aa18ec48306390c7e2419017063d224e402904e91232014828488f952a1762446cc1702aa011408b488b833a060a443c6d313c229aa442c207006608320edc1db03be06ca2abc557184122060f481eb036521fe28b8c7d0a3521f62af8ea31d5921e645a88b1037121de1d78a9f18460d2c2174205913a081243ac115188e044a439c9d113a606d2438c447013a06da226c53d03ca1442223c447089a30ca04cc099183921be4268bc1170521b64268c1e90d337e43a18df690cf30947e383d10f75202e489880a90cb1724538464f8d56193c0da485f85d20b0a42ed08d20da41d242dcc1b0c52216647a85de90af42043f8908290ab07e417e830b0b521052429c52703a621262898ca70a290f1661082cd03a60d821e1c3c3078a30ca41dc97b105f29fc536482d8a4e072c28b482b9072210460f825510530ba41b0482387923e4440fcf731ef5206e7d38fa907923dcc342481983da15841d888028c0b18146728558902b20ec60e4811913a1a34306480f89e230a2406c49107b210ba404c3af076520064718c1c8c9f309c5cc894d089d002e17e864f101239a4403880100152026167800a900f08bc72a4805a08a12dc82342fd9c36309c31f8e1c83f307e43d28c170c720bf2241d01b2032120c54b8c16900743a417d4801842603523ffc6d30d26172a3c7cc2101a20bc43c7451d83a614d428e47f98dae191c37847f78b52395a3facc290696014e29a84d4804f014c01385ea847308e461447f196662cc40dc47ef88f6120461947ed951211cc308442d9842034421647eb81621a6421947e9875e2a7c21c471d8e3a309a3f3c6d70c8e08423f2c341087e184a0adcdf902b637da3f0cc2712a226bc0c785cc8fbb11cc23547db984e1dec3ecc94b089d038607080df14d91f5e1a5849108711f5636986d703691f4e02e87d1807e17aa0b8cc1708f605c40894135826a04cc39647338e6605143964747984e06e43738951031e26ba39ecbc10b4210e2318cc170e7a18c43a38741997617e2391cc1f0d1a1c8a39fc73f0e8230d23a3c747182d1f3e39d868d0e6d1b962538cbb0dc91f3639d868d0e65187e349861e8dcb307444d86e4894f307444d877b094d1f2e5a08c268f93306c59f877d071905fe4d4817f134d1f1e1a28326811f027c04747c598420b340e982be8f87228418b47c1901e1e1440547bf879a06da3bbc5950aed0a6660d880f0eee0a6465b86028f7b203c0dc47bb9f9e092e7f18ff883fb1a4c2ac41f183fa07c412547b3812e1ac23d6c16b062d1dfe166877f18391e9617e804d03f11e8e7bd8f908f4339ec4158e7c8063044c0878615006206da3cfd0811666420a117ce7b045e39f2228cfef08a23fc23ced05f20e91e6e73d88251cf91e667528eac8f2f0d2c2c984388f271e4c60f479585e20afa0b2c3f902ca114a3c9c78506091e4612782510365032e17082be81430284065478f98420b340e382be8f1b39ec40e8e7c8f133cdc1d58f3889074064241901a8f0f1dec1c3478385a20b2c61947818ab202c4217476991321da23bfc77d183505a66fc8df702d205b40db476f8bd206d23b6c175094d1dae0ea8c1a8ed3227c61a47679fce3ff2047c08f0bd91d961bc872a8ec714d428d414b8bbe052c2f04761a0f2422a3afc4f7098e07b42b0830907620c6a216cc21059a10b23aec89d03711d6e1798c328eb31e9c3d581b48eaf3ab476147558a6e1cba391c89d0c0d053e60b863113521c8c0a78cbb08e11d4e33b85ca8ea3113c0ba85da8e9b308415d8c750581189e31382108e97307c3c2889b0c1d05364d3814d135d1d1e318873d08e11d1661289551752114a39ccc17152218d460b868311ea17f2397c1e10a211cae0f0853d0a21085661389550efa0852392c8eb0e1d) (ReplayFast.packedGroup 6 0x26f47cf430f863e19b2173c2e7061d084e1098e888f130354745466d912219b218ac89120c90a1e18a8789050e3e1247cc3151f010c7618a8f7e81df404c18e40ed81da03ba16dc8f9183a23f416d8c1691f3306c47c8c1c81430084050464f8c9e309a459c491075e251a408ca91126d1fe64e289288f4b149c3d247d390820eb20c2c18511651dfe3d587f88dcb204460f46bb819e1f4a169c2cd05a61dfc2ef46b78dca307206ec0dd18411abe35b8c208d5b20fc33d86ac86e70dcc357457f88fa15fa1b3c4b906cd0dbe1b784b30d75129632384a4918f277c46348ed91da3082377c4b50ddd14ee29d82f30b4d1c263848c208a0f192c28343858cf21a5c1c2494795061afc538469b8d36305a4a2c01f00320d3a302c605183d250e5ce8b8892832f045c4493f896612d40d9493d90822e1249dc90d12731c0446e49378d0624d64aa8ba913f924ce365890d109a1c92498c4b1185124be2598c28925b404418e41df83be24ae02f85ea81df03bc0d94929973a1e0641c8780924f045462f810c8937307424d85d2924b1264235466b81c6039c0d94483890619aa491c34b185124861858895082a08bc734491f950629c2449cff90783224c80683c0923b2ca4841491994fe15ba13fc27f183d1ef640987bc90bb14dc61448038042007c0b48c1710d11a3e82a905f20f619fc27b81ed10060ec42b0885d098d0c663478318883b25ec20e4917984213a466485d6922b181c66c860c92231b1433b883707d107360e681d1036521d643a8c168937339424d490b96fa184205cc0b9036d242660f8eb90afa241e7618ed890b3306c31a885891c330a429b84db192622e20adcc171b9a056a1e6cf9d1f3e07dc1ce83cd036e0d3c04f86188d9f16c41ce80510c31137636788e0852b29d46658a6a85170a541458c3281430cd4050409b89aa026c26e4779984e1de422747c793aa27640da43e993b21a5c2e5436787d20cac1b387c6920b07ac006837300822302480c15702b2138c19a48f78db223a22afcedf0abe3ae476148ef94fe272c41d841b036923b61618c5f057523a64eb8a9f0b550d96611825f191e0d9246dcc1711ea2212468c0e70bd520be4e5882e91970cac1cc48c18366119c2f54885982e2a1c31a85f88c03272c5418a6c894b1eac252446d983e167c236442381c6108a2f6cee705723b922b6cecf10f23b422b3cc1b059a0822121c0370076043211fc23f048630ca211c0a90bd9081e7fe908b202241e418e81cf9122418a03ec34b0c2500b62b3855d005a01d4211402d984e236c2e085670ada00b460e8c2111a206fc1b482071836073c0c1807d1851108e61187f484fb239c59d85d8805b236c2df85c1184209f42b5855d0ace00b4468856d08462e6c60e4423984616ac1d78b8f1852307446b8c1b039e23041a5843884fb15742b3827d00ea1fd4611427d96da2df413e88db0ad615742b385bf0b82308401688d10ada2214614427d91b615ac2ae85550b7e00b446589df12f2106c2d58a7f08460eac13e8abb184d09f6300827d0fd1236e2e08c210db123464208c1c9197170461088cb10823072465cc21182e1b2c2e188e518392326614853709a922e6614853709b913be2778c2891171b8436f81b4910b16ac1d78885039e306c46b8c1c910b06fc61081831116068403e854b183e06d42ac80b10d2e10d2377c1dd0ddd1f6e5448a7f084918fe613863f0b991e065e08b8e8a1710d46478432884730942148c510845081e08581050a16308203ecc210a960d1a03cc207184d00b603c802d0b7e01f461289cb037e20ec0da8c25139630743758c268443239434185fc8133026411040bf9836149c05f453f8fe2000c0db450f91963082285c8e30de617d216bc45b14e1081e2ff8cd50bb502fe025820680f325e401685bf00fa30944e58a7f14d900f60c1888b0342152c2668780805b0b5c2e08c210dc206fc36f81b500fa30944e585af0b6e159c2ae8c29005a143c2a58c1d10822e743518c1b0a4e309c3e5897914fe252437486ab0fb614fa016cc210d96305c2878c1d18422104614807500f206442a586a31836142c05e80c9099a06dc442804505aa22e4121802d007a30cc05f83b48a7f05343a3450f8fea308a285c637184514160cd84d485af30a429a8c22847730a40c88183010a08ea03ec5c100fa308436c407d8a0a142c16b85c10b5e16dc2b3856d00fa3074610884111ae306c2e188e5182e0114287407d984214fc60e8c210b86235c4748c1b00fa236a457cb9b171d14fe4208c1c8a1f308460d88d5183a210445d85c28a0b0b5c2e085af0b6e159c2ae856d0a0a143c29f8c1b115d231e55d86e2915f3074610884112261a8a29fc50506fe307429f8c2110822394280453f918e23546108841037e14fc60b80451842210445c8c288a7f234445786e10dbe309c0da853f04fa1352463c8c703062322475c6cb11c32a1c53648db918e060a46cc8e518391b8e4bc86e28a0b141428b81cf1836307446bcc211082238c2e148d5847e090c0ff48d19842244c2fb88e511a222ea282cc210db101f603c8075110a083403e834e85af17042d785b70ace15742b68505183a0b5c60d8c21037e1f2c6138b9b0efa235437086df0fb3309c0da86ab0fb12356610884111c6170a461c8c3184123261a781911851)))) (q (q (ReplayFast.packedGroup 6 0x268a05ac3af153e10c2044c9130182037c06b82b905360ad436e8a1d017202d446287a90f6e1ed4288837f184e23dc1b48c230b62205404485a10b262e22044c0df01a2080c61280d718460d2c1b48a6d150a287407b894f01621fd434f81a1183e0e5460e8899011102d6611834b0172287406b80b5183e03242d8869e81930ad415c8a1d0172144205ac6dd016a1d7c60e40b79712341c4b540b59846034436e80c9056a0ae406f8a1d184e02e406080f901ee03d406b829b183a23dc0588913109a23741a589b711ce237c04483e106d2191c39683af0fd2164c649859f0b12168421b80b100d202cc30380b510c6134c4d18b89096e272c212857f01d61122044ca11184a0d2c2d58aa1153602242c9824881132e6c034834b171214e42d081c90a221fd44bf85b1033609e403a80b3041e02dc0448039104e0472124c3dd0fd10476126824881932134611834b0172287406080f901ea037c15c82b50dba03241d78a9f0c3210c41f085630b421c6c5c48d07184d03264268c230696244c064841f14d6253408e83e1084a18642198c2708fa12742c489a30d56146432380eb0d661dfc2908c1a81930dfc28840b98a6a308a01dc073007602e2004c49d001103060608c1d0dba1d7a060c0c10b42164c3b680c9018221b460e40c994163072060ca1d01ee0ad414d82b9054e309c22580c10696308a060cc1b00e6030450a80c9143606dc01c8209142e14d46114a178186149450b4a1d896a12cc2334a1b810e02141074a1782d630cc004849d18452856611853509bd2846417837f07f9112e21f844b184a2e644e58a0f92aa27b2436c5a10b26167c60f8a0f05620ae415a8c23096e01cc0608c1b01ae16642c48c25087e112429a845d0a2205ac43685b0941f12b46134a0b9396250a436c185036d1db62cf886c8ca330a486885a121a5157e5038e9d0ca108ce764855e846308c411981fe867f1c0448988dc86770cfc65a833a82f305e43b648a191420a4c60f4a079d2209547494a05983e3aec763887c91e73e744da8f9e8b3b16740044885839e41e237bc73f11e62212023c47f008d075e0eb86f68c9b1934171408d81560f7c0464a038d922a1c4bd8a6e808f011c1cc4a01886e316c21c49ff9d9e0a3c76849fb85263a8c7688ead120d27e617580d1078927de3e5851493eb0dfc3958c2293e707d46f0886906150c060fa830102b5210e7578ec31325095612a88431841080e53f82030c2127c618e8f94894330945488683094127be055842e880b101421c4301860221a24d6c62b12f62a1c4d649ed984a29fc1fc477f92f61dfa4f5c5270a291ace44f816f0e61141661486b3069614124f4cc1702aa26ea4f3c03b1375229e1a5859f114d279622180a30c31278e61088e50b85277605689d493b70b9c76c8eee929f0d2c40689d5075e253a4ecc3db036527562178c9d0861273e61082eb059a0d441b08c1d04aa0d4a4e1c9c317051e2643383c085cf1e2417342e38f120b8a181c789060519663c4865884e31e2413849c981be253a4e1cce91719270661281b7069e0cb421348798d7e2a1c53b43398b3e02942194285867221e444d8284867306e443c889d05090c9e1ed8339064d26fe61082e905751ece2148425065a1eca4decc29069618dc04084d48bbb15ec2ee49bb982e011435049b78f1618f21f0c3e1139e30924d2c3af0fd201b405c405798421ed42a8404f809e015c217406d887201b421749a38b2616845c5435393960d4a4d0c6bd11ca23723cccedd0abe15f43cc499d909a2eec5c4480f97363072277c4ef101e06da382c6470e09265629381d30a2520c673d88311cf9264e76d8ea30ad1264682a905e8dff1ea44ba86fe931f1f2c2e64281901e0a024c6c9e913ce113a461c833118507de7ce8f9f03ee1efa4c5c76318ee0ffa301c603196e17824bbc9770bd1174e60e867b108e174a4c0c00503711d7e420875e8a7f1fc431f428189de14fa033c067016d01fe60f82eb050201fc13d497f9852014c29a88138102137a312c8130c4a17924bec52703a61122029c053185125de61481a100a51d3e084811b0f4e1dcc3c5874e92eb149c60d460d81621832464cc29033e2322146c847051925ce61183bd189a097a4b8c845108e06d24b7cf9d08b23e7a4b6cc230a8601841d9496b8eca2e0a3c4cefd05b63bea06ac78901aa25a473840d581aa3a224b4ce7b1cfa320473449679f6a3ecc1f089cf18491c1636387048e9f1aac3b747498e921d3c0dc455388fa154c5c540af817a02bc213432f982e06cc06c832e92cb25ec313476389621d8a35dc1d70d75258e61385ff19e6179a421c84318391b5636886d50369258633c85ca92bf3a142d4895a92bb3f4c8458fe720f23ff449681ce92b7395c2838c1b1d0a3a1c1178e6909fd256661080df059a0f5661083d5057d255e0ff8436929f1b741b48a6a8aeb3fe47fd85751fb61a2a3b2c3e113963092076c4b3096a03b211bc9cb0ec908ce1198237069d25364eb8a9f14d525261d78a9f069e18624a3cc2107d6318c16147659732224232bc5c90ec913066148593098208e2329c6570ca63b3c7688ec71d76322475c4937984e2e6c227492987c20f642d548fd983a2e6c0b141618bf205842fe4891970a33b45c6482998420784414466d9bc207d40f8431f9f3a) (q (ReplayFast.packedGroup 6 0x3e46144117982e01140b681168e0b1edc382475f8db21d7a050c01f01411a3e4908c208a73273444b437b8cee14e2067c0cf0d1d060e0c18c2486770cec60b432786520c9a1b9c8c318410b8e1bd8c28830b12d40c24189916206220e8c37310cd010e0e88042854f0a9c171456d9bf237dc2b6816890873b943904283921a09ee41988dc80d709ec035828281d73b6407547498e92210a1e5c66f1f560f2c0c8895c8443088460b4a078d8a1b240da44dd8cde1372126c24d0a8d0a9e75182a6848b073c82f907920ea422c84384c70489092e12580ee93f727a41a7420d841a311c10549ef809a22ea4adc95b040508ee7d4823a92431af4487892088ef305c025847702220b342eb49cf8d7a155a4e4c90d122d1d263a48ed8933b095441c858a8acb0c941cc43139ffa3e444968fa7061e1594189496b868206da336c66d06021e3c6e548558c2610e43f583af0735203e126800513f608f22c8cdf91bee21540b4424587c60c840f685910622091417d47bb893e203a021c0e700851ab634986ac8387070c0fb47498afa3aea2b6c0050e91159611d87bb07810a4e75d8ed9132625ac2b6428f9d9e3b442b68293051e15924cbc31520f1264616482c692d71e6c1264967984203444e749659842119c1dc495f9842037c1dc494f9f2222524a6c3d903fe10e24a4cef3060524f684084ef2105248641988e50bed23267428202901f0fd440748c589ea39f2450c3f513dd225e33d8814912b3e9c11d486d973a211c5c248638096159a42ac1c30e910b9e76c82e6909713fc1264837875e118c53a481d94fe184240dc04d0096269a40ccfcf1fc5205641b87fe901f02a421742e79f223bbc1738f7a901709347574805849a15a23f3c34f07d91f862c882448f873df47c847619fc61d767d3823b1f9d17f62fe823a8b472e642d145959cf639f411e81c10b291d167f1889287db10e421a833d07d91c8677782e68e3709347578ec28dcb10e4036880480ff02b403f46b39b96305c6f0886905f915d64b8835280cb192403244dd8ec20f2a0b2c95517320592044d0810112420a1b9cfd11fc615d426e8ff880b7016c067837286670ccc0d9468f808200d2343c8e31839155e489855719ce163233cc3c91ee50ec634283b08cc320d441b81b48cb72e7449e44cf983a2ea426746519d9e228476846418f1617a230fc84b0c3d126e3be849a8c7f198c24146279072307230fc69712c1060e34181828bfb3e246118f7d1f22206a2e8c6790c3d168e4aa84528b2b207441281b88b03168c2ca8b8c8aff3b3c76c4561838206e229fc53f1841157e61082c905ba0b0a2a5c6c90c5617f229fc2c905be0b0a29cc8370c3d13ee61082c905be0afa065cc210592032a26ec3d11f890cce19984aa89a7158412241f58d7e2a7c539415b83ea056a189c651062a2644189447d940e07d4490444b8ca21a3a20aca0703ea21521e5c6510cb50ec64b3868686b7259c330430b92ce0f2a0ecc1f503b10bf60fa8a070b010ac60fa8896854f07d450384fa853707d45038894850b07d418541f183ea07c2126ca070829092650381f506b5002e503800b1d3e3ada0f6c65103d9091632883b08477259c7de420f940e3a72101ca071d3506464b38fbe83072a443a2413591361d72021c043006902e632886431031022627781c10fe101d60d087f4807b0ad415c8c23143a00f41bf83fc807b28746118c270112037c06b82b1054e0ae414d82b50dba112429a85290a2216c45088c25007a203c3b6859f0b2616840df87cb0a6a02e45c48abb13c20da403a81a103060dec3238c1f121e1c043c28965183a1c8c3f8844b037101d60df836913c20f8460f890f0f9614d42ac860f01621a3409a81bf06d227845448a870322066c03a87010efe191c38f8c1b10160134107810d012e13d20c8c1bf0f9614d40c1837b0c8e1c0438f8965132e14fa09aca6f0e4204d40df8191033601d44a487010efe1c7c4058c1b009a093209ac18306f622c404287e11292000c1428c1c807b281c0fa865112ce1b7415a82b901be308c50e85350a520ac406b80d1142230941e88fc7129a3f6c28885b1037e3dcc849834b184e02246fb866d0c96035474e855f1bc2401414d81350dba0ad415880df184e308c50e80d7057214d428885b1129a284461283dd0aee3074420803d0af611f41538009037e11243e5834b01120a6c3fa823b09be1a7c0d0854b01861d7c60d8203183e0ebc3f48719069e07fc46a87c2840729ac20f89c913be2dc410187010c8e2594372801905021b9a09ad0bf20da1fd411d84df0d3e06840cd854b00ea307c75c8e6920aa39c44af8e9b1d66194c76387990cb20b3c407824907c227844ef83690e021dfc3f3864718360134405820f048a0d3c3f487eb026909265368a6b09ba26747c48a7b150a0ebc17e89d51d5e02c4761839504922ca43b48c1c8493420c269831f0cbe0f2c33184830cde196c8459079039e24b47fe8fe71fa63efc7d58f95063a0c0c77a89090491134e3b48c1c8897254431f424d848a083a124cedb1d4a15a201ec53506962df45b687f509be29ac03a83af0079080e60f89cb16e23094302834f0fd507261a78c24823b13bc26b40f98b3e232207bc775126d03d6320862681d7174417340c9869616c40cd805281832e6c49e40b98eda) (ReplayFast.packedGroup 6 0x32a421080930b6206cc0dd8cf90db2015c1b48a6b075e06a2048c09113c2277c2e08c2110820fe2048c5c11842244c2e08c21108202442fb88e70b7e29b4311814114e22a7c5508a9b0d5e308c2b78c27075e15ac2ae8ca902f230a41a5806d087210fc46641a9984630a41a588cc82f32e6c6128a0f0dd62554355808b035206ac61a40918b82308436c408b97361aac5c7402b995200ac00b8011002a0ccc611402b8b82308460e8179184a00042b585550aba16fc654808b005630740bc8c2501161704000856b0aba16fc2058550805700ac36c8c250886308c61087db11d21fa428585ab14de02c405289e116e225ec60f84530f1606d2015cc23184e022c61088410002097c19480910116308420186d9184221042e188a105b600aa12fc25f10821b8444586df157a1dd402981a10bb5097e3f485ab13c20fe2050c0a105120a44619410d908206d435587750bb500ae60b8c23185225fc29a81b70486011412f802b021917fe3e585168aa3308442086d90fd216ac4f083f987f23082229cc1f121e18121fcc7010aa106a622983f910d626340d485fe8e6b2ca4614853509bd05e60bc8091011616fc2b5855d0b82308465487350db229fc4e58a71075e10e404e8c21139629fc53883af00da23366118c2912fe14d414f81b7005e233239ac5c1184216fc4e58a30895719ec477421b8a6e20b20bcc56b039a308a0b1c16302f206e210cc21b04320eca21acc95076905be0b7889f0e6909be4d389b104dd073625e84aa80e33084233874d04ba0732031c07100c610d241ac8350c8124ae0ed892a8f333ab45028ec90f31073661082cd0399126e00f801901460d3c21a4405983a23d424d43fb87f61012378c1b50faa1bc252dc649053d29662e08b8894af0d2c0364749896e268a1a4c3010c9639c44648eaf04921d2460e420d832a083404284d681b312d425980d881f330a41a484b301f1294e3e5838693931c044e440b9898e02e2527c9cb17090a6660d87a9053124962398924907f20fc2e5452f839614bc526c5210a29292e29785148e1b1c346144a498e7e17e2106c20d1835291e61183b519320d8a375cc25139a1baa11ec23d0b52306a4dfc3e107b21842354c255137e1aa460f4609983a2e6c30449b38a4e14722e9c5d306f20dfc41786d8934f1da44d9826e84f71b6413d4879967e269a2fdcc17152218d42fd4873893e0a7a3dfcb990f7d1f4e20e88788e4b244c39247bf8d562e121ebc3d70f7d1ec653f841d0c21196e04380810449174e6138c1d17521df447185d3148e196c3d887af0de621cc3e9465b948e30744e5865b096e30745238c2711c6272c3e9865b157a1b5413d85ad183d291e60e88e3184e2ea43be85d3148e1ec43d78b3f0c9d291e60e8a230b821cac2588c2884f7243c13d47138e261882521c30b0cc5290659f864e915322a40dc4a3f83961ac411247798d7606ca267c67b099d1d6e16f875a831725545cc89a7031618b43558778947b309c51dcb3f0efa0e1a51cc84106a5257e5cc895e87a701641e983be946f309c59f8773157a0e1a4a0c84d128122e6614819f1171029e17c80a6946b13b42738c32928721044a14a3389e20702077c66f01dd175e0f085d694632a7c36c85aa86bb305c341835c945f10740c541e58db207922e3c7cb0a350796419890f0b8d07760f281dc937b30a42c989bc82b305640e24a2da126131a515c1950449247648e9080945330a42c987f48b1f163c00449eb839627aa483c9070e41136629384d8944f141c2d488c8906f243c172424594fe107441b40139852164c00941d183aa1442077cfdb03a21a9c1e080ef0489289602c83c706c907760ee81b28d83017c360446b892211aa511c84111c617d62fa8ccd0bad1b1e76c83028443305c3638220943b0c0450e44a18d32181a1c1ccfb09410e061c1838094433eac0c846b38d6619342be8c1c943f307417e857d0c99287628388c890c7218c60d4a178f96149c4d3c955134d285653084e8838307dc0e0896e92133ab4484495f8d56224230cc0a90c310bee34683ba83db07b417d43818702308417f895e94231a4c396492581a624924accc2103a625622eec8f91f29070e0e1896e85b30b642ee49ed88be0cca3b7c0b113a905de0bb81b88bb71c043b741758f96149c2ed844f02ea062a4e7c7cb0a4e130a4d2c2ff059a0b1a18dc8a3036d0c26184831a9143308442088e50a0115fe2cb88a085270a4c2bf499392121c82110cc17152218ac110495d83e213fa490cfab04251a468309075211a131c1f183090d220c6a42fcc21038e217a482c04b08ea043a462cdf902de37da348c7e10642422482a86908d873dcc361480f817a0cf421847b38dbe222c38089b6848339ec1208e7c8d870c3411d8f890d0917c653f89ed197e17c2149cebb183e0a4c40789928c3f1b0c30f4351918a39ea0e6c1cd06a11d3e84082812105112e18a844a8a0b309423f87b28027004c00785048cb30484427874e86b700440078904850f1964143427184e20a1a167c659059d0c4613882ce83db07b4188430983da0c220c8c19106b5230e0c88fd4842706447e9420f8426083a06ac0d5041d0c0e77a830284073a1c10145a18b4230a244bca9f1349168e4e78c208aaf168c612454b8aae30820b2c165184905b62a58c1681f3))) (q (ReplayFast.packedGroup 6 0x167c61440b78b421d942b180b68deb094c42f4699887210cc42a83af0dea307a16ec2dd05da30ca274c5c910a50b562e484e8848f091c40b8c1a82d707fc1a782d502d626ea009cc290a86004a302c91b0d321812410cec71db91db601786e487fb0c043258c291ce2076473481690a860a421cfc3931ee50b9648d82e4809f0e7c1fe8c27096e30a402785a10eda164c5c58b9b1839013e1d78c2918460d2c027829e8ac32754612429f984612d449f85b100520a7a2a9ce7b1cfa20844138c34873f0ae415a839f185203b452f8c22873f0e7c60b803d18510e7e36e891314062a1c2d5841b13c20e7c38089a118391226245843d140110962858553084908ae41885608093306c1158049091129de0768a5e94eb19dc1444a7388fe309454489cb14e119ce23c867293d702940e4491f8a7a0dac4f543bf864a0efa45ac9cb123d0ff65398c17185222d415c82b50dba275c5438c230ade0ff2539c0df11ed216602c822b044919ce4728858831f063c3394a6992a219ca52fc53514bd299e1bc83fe94bf0de4288490198463e240fb865e916b3074420888f93ae297a2a9c5a10aa520fe60b88e513c219dc41f888f0b550d7e548835e90b319f419d4651967e1df442c454995361522275c36b0dfd112e49683c1061e112a272c90109ca13ac44f44f59cfa39ec7678ed10ca222d427a476b8a361dac2884045836e1ac4022856682f305e410446418eb21902532c77d0de5298e5cd8c2694bf1b6c6144a4f86d6308a524cce10bc50ea625b83a890f31f5420e8a6e8e7330a429a84b10c6d17ee60b873911ea1a0c66385fa8f4318b443c472b983618d43e446878b621caa2fac5b10a21010606d80410021163e61082550d0e17d22b0c7a10ac208f2298c2ff0aed03f62dc858e81f703f407d85310b1d242660e8ea31211182e60e8b9d0d06182a21fc341087e10ca518c6ab0181289e3e58448944b1b8436f86ab0f66277c06047e58b260f743f24a2387ba2e124e8c9d10f7d283e3558b9b12b1278e239802c93932cfc01844a38946169a4e3c9cb0f7d25b6611849f069625b208ac3791315044e60b8113022a013416949b192e21b6a018c031184d26be1ec87dc924b06840cf85588de7306c37985de889b0df422647d18a6e12c428c46a5896a14421f2c3e512490be617c8061044900b660b8335005a06da344c05706d119ce35289ae89c3017c3e8447d8ce61a242e5425998520d2c34f425784ae09642d841f383e6138220ac41508fa306a0e4c01f00321d944e581c90a1524ae2588c288de306d4323871e87d70b6c47283ea841f083c73d80d503f2395c72a8c7f1cf90a6e20e86f08023004449541a9853606a2400c9c918411416400850489f313e461349ab93ae1d944e5849b184921ce4398c22934f288c61047258d7a1c9226cc36b09b112065128c2285b3120416c4905920a305a4c6ca0f184925665c58d011709245648a8c1e8b1b1634610408f87ea097406b808e8513278414441cd87e607322fac5f518411aee1be86ba8c3f271c30f4941944e256a47fcc2104a6157a473c01d003208f246bc023003e08f2466c9e10ea522de026810e915f0de461145f18be23092447c715067500be1de802f076521d64378c228a37144463b851a8b3b16740ff45d9967a2e542ec486f970a30a425b83fc87e32e1461484b707e121ae6838b8290c72204288442986fe10a22ecc8ff0bb1212e61181cb06fe14f4288482d9852137c63984da902730842e489588c1332ec30447db8396306a3bcc84117362e2a35bcc1d17361ada0f9c3791845076e0ed81f3125516162c28c1c8d5f306c3b888588d37054c34d46a5996a26aa2c2c67d0b0918c660b888f149116362c68ce709d1108e0498422886b308c2a18061086a25b22edcc1b0a4e218a2b5c3af092216aa121cc2300b2090c523455593ae2504683886e8aa32e6c5c345139732293a284cc1d108230743be88e311f9141604c88b689f31df45cd85e683b706cc0ed805f044913866118491053d133e1b58c228957133c60e436398460ebc22d8c4f06c5114e5a18c2688531f2c289440d98421af44f1440b919216a44ad440383a61ee46104349897a12fc2b98964866739a460d8e550b52212a194c5b107fd0a4640984d4851321443ff427f982e2a1c318402b8056306c2e08c210db2235c60e425f8a0613e44b941ab98520d2c4bf41a986921c820c5cc2514fe309c5cc8b3f141e05940c54141983e02b413f4095908222ba015c02b1839018e21f833d0fd100ae0158c2280631df449b402d812e21d2015c02b0b8230842df88f6805700ac2e085bf005a00c45ce89cb0756308442086d900ae12ac35240318b7e00b44e5802b0b8230842b5855d081a30a41a587e90db216aa016cc250b7e1704450814100563084420856b0aaa157465486d900ae244c27086b506d216ac1d7809503520dfc28487ed00c600b42d88093185226f41a5804f006106a62df85c11842210402b84e106d215742b5802b19521b642d58095075e06a2031cc250886018c21241a99852295c0d44179844e141204ec5b10ef1025604e80950fd105062e088a1182d024629e836b105900ae048802b14fe3092015c091151215ac2aa8a7f085216fc2e088a1088610fc0168c1701222a246118c21108200ac2b585550aba) (q (ReplayFast.packedGroup 6 0x3440f082f10f1e0afc72a82db12821cac0ad4153951601fc06783f31dce03440fc8e55059a074c30183d504e225243008684821f0fcc77386271d6609c44a48ea30f31033e134875e80ff09a46138b3f17361df40688c7d0b820d0c3b289cb13be2784612875908fe0b4c5c585a1019e238c14e82b30a0a159c08c810f02a60554499807f1381033e1348c2718fa2e6c1a189df13c21d6416986f904d2309c5cd85c118fa0d0c4ef89e10eb20b4c5c589cb184a034417580cf08da220c61484a906de1e441b0446d98fa033c6138b9b068602b44e58c25011a0bac614836f08da06ca37ccc1f09d21dfa169cb3f01a2095441c884112e2307c31682eb05a60d821a1c5c118fa034433488910182095460f8ebb1dce0bac1e283611d46395416d81f90e5603546e686031d620c041388ec7128221f44a44337929209c2067c0cf184509a672b81f901aa09a477386fd0df209a460d834305d603440e98527078a093c1288c23066e0ea21a1c95b10620bac60d80d103a622b41e2824f04a2308c04e896711d2127c61280ad0686158c4ea46fd8bca09c44a486851d463ac237cc2691dce395c0fc80d50c4e3acc13889491d461e62379ceb3140909a66118c291836010c42082688ddb07c432546cf9d663abc11946418c823b72342cc1f1d7215f4410467982a6025c08c42698a4e074c1b5804f10a614d41598517127e1b6c05482688cdb002c3298ea31d61190675d8ec68c4f002c75986528c0b24fc61446038016194c300cea31d61179675c8c1f00161954329857d1d4a3ac2218c4311835177e2e987da8ba3180c60d45b7982e012c4828a73021d169625b8931046d0c6e60d832d0a4e0c6a2b3c04d0096177a246c593091915763028c1e8a9312dc2944161982e18d40b0452d9cf639f44738825011111b6127846c89d306d43b88640895f170443144a1805612c42bb423b84763e24342449983d60ffa238c7b51341111e60f891b0f160d62172ca9f05c910de42885d0886329242f24079984e1dcc03c894b0369027e04f843287e7035410781f90c9639a43368e5487c30ea428943bb83420ece4988a28867b30a449f87f4858b172445542898e8211c2131cc1b0216041459f862d0de5091e1b884e8846327144a141ad9f12308c32e865f0cf20c720d1c52d149900160028e5711ea30720bdc467002306cc2d8803f002105465e084a0827f12dc3864107984217243c7408f92f61c12002c08f000a041c4508c1c820f25040f88de10602372c06985c905d62a3460d88d90f89023e4a083011b961bf460f828903e2378400280d30c4e023c61183790932041c1ec87dc820f1bf422b8c26811f17244008c2913be172461085bf1846309c2aa8abb046e157461281f3069604e4406407187c2272c21b8443184900161f98c1b151e25040f88de11846127c03883011b961bb438181f9000a023c08388e51839041e0f88de118460c046e580d11836072c376870305b619b41628107069630a2083cc1b0602372c61181f11bc2127c030853d08be16d42de80d105e20cf41d98a4706fe15bc281850d0c020f846128c29020e01ec47080bb147d041e0f88de105e20c046e580d11836072c03086bb093e06cc36780a90462041c0a8408f91423072002ce691ce2232473d8e7d0482209c0bd8247000a239460e40059842034409f8c1b03e237841808dcb1cfa05ec73d88270f36308c35d849f0dda1be437e8021000a0d4404781f11bc20c046e58c2101a21bb437c87030dfa02b41758c1d078a23ec3c88263184a06b439388b4811f023c47d8c1c811f023c60e413f847a028c09f834b185104fe0d1813f185221cc1bf856f0c020f844f28c24834730843e283c50b7a16d412a8447086e10c460e83e10b4229c45c48aa10a91023e60f868d123620e409a87230be60eec1cb87df0346023a0d6cc25116a272c5508a9b0b4a30d42f981ad095d041e083856688bf308c1a18a9487e723d460e433d8602372c0f888431bc107360e983d480e32a3c4a081f9151a2a4c7348e71119201c4611408f92361c1a038cc1b00e20c046e581f11bc21aec1bb808f11ca3072047c3011b9607c46f08c2101a20bfc2e0863a80e339f473d8247183601c429a8c2880e30c046e581f11bc21aec12088d711ce01c424f83f3097a0d0c0e6851b076616bc2db813910e210da038c071067a08f454b851b08be023c60e88e5184101c60f88de1093e0c046e583b3027e2a8c65484bf11b201c2551c51b0b8230844728c1c8c2710dc30980b10b42156254bc5c11842239460e4a9586ee0eca549c3011b9607c46f08c1b085a239460e4a8f93ae2a7c4a083011b961bb43818a70951b23d460e4a8b9cd216a442a4a818f3225222aec5a10aba2e0a295c52b0a6630ca20cca87083111f64f0847c94fb02dc4ea42b593c20cfa027cc2914fa0dfc027803d182e0ad415c8a5f183a239442086b9122529f629a804f056a0ae42884a79805e06da49cc6e509bd03de07b8c26914f275c3b288a68cbb19747c48f948d732a1c365841b083224e2007c00f089a13fc00a86b889ff14f42fa4017860213fa007c00f002e1ae222acc25012e115423d842690bf149c28b484382a6028c0a8429385261c8235cc2ff10861ae448448559ce2232203fc07f183d20c618086bf1b991c3e486870e8ac7) (ReplayFast.packedGroup 6 0x3aec761846f06051eee2ee87408cdb3dec336473790161cda3ccc1470286178a262c4c5143d1bee37d87a48cdb11f43364795927e086a237cea3100903a61b8846f01d11536258854c840f120c4f8866f1242081a3b9cb3f0ac90c863f0909306411a8e3bc8b8913c21aaa21acc230696127c21a440d881a244c6e686a31cae080a2c5ce690a0a0ac42c547718a0a1d4e7348de1182e372c43482b10c351d0649088230425081e7f3820701711cde76184708e57308436c854a814f029c60f443b869e0f6421d4485984614d4242472786fe2a242308a6c8e4b1a1475287988e4314f428d46339ef611da218cc1b0f7a06e431984308e1b29b41bf898b18451c1e35f88e88533306c47182988ce719cc60b4705967e1f62381cf7d06191bf60cd86f987be276237ac4b710ba14a2201cc2101a21e521b0c425100a200c1a842c198420d8463e82c083ab07542018c1a8c37202c73e8e7b1bc2186c2c546f3a1022cbc84146f18b26295a0fbc1f718451b5633081908da31af448987250e16306a367c2031516395a34dc34b0b3e127c4ee45059cd21412336c2130cc33e247c8465d808206ca1afc41d06be06d2325c1eb004d190635f8a8714dd07d654381f48b17202c3fb842286031ed44db415991222e1412a858a817b02f40ac4203860223241018969002d11c67518c1d13b611c42be8ebb100918b66f088690561189e464880703e1184e259834500a5176e61485351059020e2ed8083017d180e61185b112d917be6128ba90bdd18062c9834b0f7517b62c9834b0ac117962c985d7893e0d2c4ea4561923215ac2b0443f8b2610fa034cc1b167e01a2242c34b093e1212271c46b1409056627180bb02b1121661185b1090a06ca2c7cc210f6e152a2b4c8f50e5501a631680688acf1b144b04559983e24342ac45658c6a2a1c4d443b798421b641db45478a6e28fa283c80b120d07c60f888c9040625a44ae45058dda39c41018a8b1cae25721c1c383184913a660d8e550b5228721c1c95517520e0c0c14337886e11ac3298685066d12a621b846b0ca6281419b416b82d6305a0ecc6ed03b1084e7d6821289473eb446141919f5a0642246c8f90cb911f647c8f96863b0c7432e4477863a3e5a181cedb060511c676d8720841f083c758446d841e3aca005c20f0015035606a8eb088d70354759443781aa002a20ac4150a8d109620a85688847105475743018602141a205c3010c9507c60f8850687e7280430942a38b920a8c2354045838e01120f3c1e70bad0e0641e847086db1984274407980f2258a07dc6d1107d03c607880fa86871b54378433399360e02196c48d185101c64eb8070858b0de416243258da611f2175c6f518410b4e4eb89ea85131a6c60b427d85ea128a138cba504f909a64e48c268393047c4e8415b84a6163a020c36d008105561ef84228283275c0e4410f8b420502067c927182d01fe4e9843680e70bbc058813b0e6d01be1448c1680d3306c4718a64806300c461080690f52269a034c0311dca395c0fc80d500163a8c758865304e225243cc895b060222846e6403180fe37840f880310c9603542f28ea31d621a14143894906063b9c484875f12b500c60aa815b0b9217040398069021e01fc0ad80690bda317c63e81551bc207c432580d5037e033c4cc899f006201ba067c0cf0b921b7420d877f06d225c45318668819f256c3138eb3019d043e233836f185101ce61289cb10da0d543d8406f817e22c449b406982b631f40aa807f1bc207c41348ee7021e0b341928c2300fe37840f8815502b609a408782cd009617042e48353184a11fc169809700de046435f807300d223a4212876514c619a2169c07f1bc207c40aa815b04d2043c29382cd00963b9c63e864b01aa002c16988a313fe1dfc6138ea31736272475886691296194c4f0827109d20baa192c64b01aa20e4415866d1cd209c4738894908161bca175c64112910b4e2e08353184a11fc1b5810f0a4e012c77385b50b7a31f432580d5064a0e6446583ab065a06dc6138027173627242b187910cd225644ad85db078a1d9431388d504e2142c4a482770de509a62e08c7d10821d7c489829d1472306c2ed80bf184a012c041847f184609a43db87b506d2298c334426986d6306c29389a108ee07360378039063615920adcc2300fe37840f8815b06d6214c614415b98361d7c087415580fe37840f88c2302aa1d7c7738155096e192c06a815b1caa2504313827112921b3c19985ac82b712dc06a80911516189c759827112923a8c3cc415586d6306c0e985270751054e16681cc821f3b9c32580d51caa25043138eb304e225247518798819f09c47518a8080ff033c0a9807f021e12dc0488c22821f043c37086df0d56309a087c269019e238c42087a902a61c443f185d10efa309a067c15304d201fc06785c9021e192c06a8ee70c0609c44a4864b01aa12dc7518eb10f32250472a80911845054e134807f019e1724087864b1cd2083c0a982690ebd054e773860304e225245458eb31d461e62087c301106237343bf8a87083625c408789e10ea61c9c2d5410f8d56309a067c07f019e12dc0f085290a7a308a067c269019e09a43af81d3059a39a410780d11dce0f54301827112921a147518eb0819f39540fc8a8b021e1d7a03fc269184e01fc067810f02a6))))) (q (q (q (ReplayFast.packedGroup 6 0x308a03ec0b920da307c2be8eb91cae07e421b8655185221047728fdb1ee60c4406c9005081a1b64235868512920c740778c1f1cae210420684a31836036436c84c1121e02e4614880118463b9460f857d1d7207e421b86551ee60c44235868512920c747e3830b1fb630941e88663200a072c82a848307ee424c1ee84b10b261a3c6e6906d0a6e0d2c4de83b3002601f40d083291bc2183c1e68ea311363ab42b68993026a3dec336864d1fce1b0c7fe8867125a0f040e790790cfe1a4418c868b1f120ec2077d0bf2126309c82a815b048a0f444c98f7b08ee1b541fe848301de3f1c611866d1fce3ff449681cf09ba4204841879f09e207047c4831281df1b6442089cb02f203ba06cc4a3185202e40978c251836072c61183d914be12441bc80d90fb904be60f8c270b4a306c05c8721184503960db8341127102e66118c1b0172149c251804b0396307c0b983b7117630a429b802b10820dc461282270db2130445180bf0696024425b84b50db6309c3bc8765025e1cf4072849d0312173c0c685d486e321044e58a4f0db6217a0b9cc1b094602e460f868f18520dc40b98c2506de086c25a8c2308ea012c36086d909820cba0b9c0b906e2306c61488410436272c36d40b99dca395c0fc8841081a0cdc235868512923dcc18e8c1f121e00ac85f906d185214dc7ed862302e630947e383d10616198c84980b9184630a460d802b183e243c34785371082188c0b98c9b08c616ec2d9846908ca309c6128b9b07a627844ef83f881734014613824513263dec3368fe71ffa24b4225830f10ce308c82a81cf20f219fc05c908b2102420c3cf84f1038222547c48f9087a70d2c36d8b890b421cf44bf83d2848b3a8c75641738db200ac4208a0b13960d4c0bc8a7f1846168436d8173048a23bc2b7834b12fe137c232876c893702a44ea4145a102420c3cf84f10ad904ee2d8802e80fb0f742c98061093e1f942f2807d093604c409d814513f50b6629282d8898320cc48786b4894f373450f44a39142305a195c32b13d910fe54d8a7b14dd04ae60b86bd025619ca1f8cfdb07e10f4e1a5854302d60f4c1a743f18d4e0fc47f343fd9fb6199c3318fe707a23f1433643f18cc2128a1c9c021003e006460b80d313c50bee75c8c1f0bfa22542628a1f02560bea13dc91d0de630d212bc0a50886142a0f3c393077907763b28a22827b3b0c211813d101505e64e986ac825f309460d804b02f1049e011802103ed0496092812712dd04b6096812f12dd04de00c801b03ed001e00381cb1836238c42087fd03cd03260e58c1b1736210407c81dd037a1aac09b409b98522e2436d85a10135001e0038c23185207cc4ef89e1019107ce42086db0b59032632387fb0219001e0038c290c9207ca003cc1f121e001c5cd8841185203240038c1f0aaa1b644878841182e1ad4611815b0486277c4f0800e8193306c471827b104e1ebc35183690b420fc436d8a31037a0324611424398520d2c2a18b9b1082305c4168b8910de1b6c2d0837d0e4e0a4411c84df03361bf437285b10126090a0f2c9cb123221ba0adcc250dd6272c077c83b138d003e3fd86470219001e003800f01de072c60d81d502b503be00780071846095c1fb8c28801f30a460f81e51846003c53388f6801f001c61184a7183e07942a68f731b9a102c21b8eb90afa1954258844d07fe0ddc17f8ee506223a8c06a868512920c747e3830b1fb630941e8866307ba0d2c2c98f8913e2299c802853d121e424c12a8c1720da051c1d98013137a37840d085b1079a0524028905512420bdc21f84831fce000c473816907fa215c4648135001e19342fe83b101dd129e6118c1f03ca0ffc1bf8a670db220ba186cf730d860c342514271950a09c217dc80303850bde1ee834f0a15052644e82fa828f308c61486010026180a0a2c1950a8d050e0758312827b235c2b6413791c62cfc3be8162800f001c61441359d72307c21283731cad04ce2c38576800f001c6118c1f033e0eca04ac6930c2d001e00380951836174c611409590461b6440040079846150c5cd88330962129c2588c230b5a072c3e888230962212c61184d9104a30941a585431736164c4198c170a36130400388b10ef61dd437784ff0ffa024c36c86b50bda2dc41b48723027a04cc07a82f6800f20cc1ee81cb1846150c258851b09821f4442584d91736179c09a81450292051c0a189a9150a29ec0038095027a04dc07a40958962164c1a58735072e02541808368826b20cc0c381350962308c1a585430b260ecc0d087fd0db2183a253cc1b11c62cfc3be85090f32129c0dc89510fda18da416c6d90ad51fb63f885cc85ef06e417b86e68bdb1b6461183dd182e1fb42d5856b137a1fa4121834e800f237c4818899000d13062588c2316da130455d8b7d157a004c0d0888b09fe1ff42ad85ec904f04f409b88dc8c1f1c643078b710ad51f463e587d0904b23dc411c64903e520863f886e686273dec32f830b13e21d043318fe70625058e4b1818702c517de42085f6900320bc495884a8fc7287c7be447190821ff447286cb0fe62372126c24d08e11f8611d8fce8c4f39c43134673825a19ca39bcebb0e6d17de2e485f68fb70c0c2be86c68607202c181472186f21c823e2c89509451ef60fb8894898b22542fe88f3098911be17e80ea8607) (q (ReplayFast.packedGroup 6 0x190a0ccd0bf09a50636535819914d9062604c85ca81cb039461441859042309a08ec5a1023905ce29981728117022c61341498292307a0bcc6c5119901a6082806882ef06c40d789b9114a105c22c40f392260e02078c0f301e105c608b824882d716bc16c415f86fa192a0abc9cd0acd052e3098c288287045c20a414183aa1522095c8470649010608581c8801b003402041238f76308a08bc203084503660ec88c8816f1d443a3407388aa28d2007c073016e001c2df88411736256425b800f0b5a308a05bc0b7000e210444740b7816e01cc3908c22819317440a58176816f01cc61485371836238c3be8263167e003c05b8379184502de0e8851102960322045c95316621732007c073000e307c00785bf0aa9003e614800700e6307c611800f0bbe0de41fb8bc10461003e60f8073000e3094611808b01b2003a045c37907ca155203ec3ab04d101ce00388f6807b2f04045400f953e003a00cc4530a2d00460ca89c0801f1b6441b40078ebe006461484b1108212dc1a98c2500fa306c05b803d096612d408b8c231cae07e40958dcd040611ac05b807d003230a42588841096e0d4c612803d096612d460d8011011a1a1421b86530afa3ae400781e1184e2e6c4d186db0eca243c003834b00e63a8c7568ec30d8e0a1c36c82cd01260b1c02888770b6e3dcc0a1900520da0f447e390bf20aa3f6c7c481ad061618fc0468eb9069640142be83d10eca0b347ed82c71d460144756814110ee10bc761849f0d8e057c4f890930245045e60f808d0022308a039c09318360b3401e86d90a6e078415082f305be188438980730fd2045c0b88441044e0d3c22e820c801f308c03e8c29016e00f400c84b3096a306c008834b0a1a13f4159890f0962210436d89df13c212dc1a98c250db2309c0f0800f067e0c04380871306d210741d78211043227ba0a1c019096e30a42588c270256210436d89df13c20d4c612807d183602dc16684b3096a2974239830106860da402681bb065d04ae00c8c2910821b6c4ef89e10db2239419f41238e9e070c1e540b7982e1b6400c8c2910821b6c4f088e513be0cfa00cc75f003201f40f08c290a6e14a405b40f58f96146205bc0b70b5a308a05bc07d185203d401e80191836212c42086d9184e308c095882f184a048c05b818d03361fd2091ce5703f210dc75c8c1f0afa19547b980f50256048c6f081f108d61a1416780191836212c03e86d9105e30941e88fc7200a3e24611890f185200f41668841184e2e6c29b906d20aa07847ed8143183e04ac00c8c1b1096056a0a1c00702ae42fc84987550a3214942908143075e0e74537815f0e623e74544865f0d3a0c2c3a78663090613740e7892d1ffa3f9c49089f10d8e3b0c7518eac828737346f08c25185205ac2d085990b1223147518c2507a23f6c7e381f9086e3ae460f857d0caa3dcc0f8846b0d0a0b3c2118ec30d8e1c8c212874b028505ae614834b12fe10e429d816a82af30a41a58a27183e14dc2c98013065a1ce44de81a10292051c4108b7d16da04fc194855b0ac1051e00186e505ee0ebc0588732828725bc0a141238032306c425807d0db220bc6128c23059a309c0f0814702461d9447582428247306c00c8c290a6e01f40f08c23184e051c28c85210a4a127c178817310961b644178c25069600f4166830102b6001c12189e113be1c7c02686a10246055c4ab415b90822394097412b80fa195c61140f581ea16b461140f5983e306c42080191096305c472812f1846195c03e4091984a272c0c140458126270200cc0190b5a308a00ccc2700fa170460f801911c62104512870e803304ac03e85c90b8221046138c1b0db2056c60f8c2917360ae42da85bd184600641bf897b0d4616843fa81a10336063402289e1105a0dec1e9404592f625e40864019983e01f415482b90256243c7c48c230b9217044208c2718361b640ad83d11cae07e42be8eb9185214dc8368b9b200a42fc159829d20aa07847ed882f1f8e424c0488f73003216844d186a30e462aec55e81050396239445e8dcd01ea080c42b846b0d0a06246118c1b12da04d40bc8503030a1d2c4c08044831337841a1874b009a06240ca8a1b05c5072e03e85c11082309c5cd80190b421a8c0828c2913462aec36c833e831307e421b8655059e080c0e0856d0cbe108c1858ec30cc61b1c103401980fa306c36c85c90b7a16d415c812b183e243c6148c230b822104613815b17361fd40d0819b029206340c4807d0572306c2e485c11082309c36c815b184630a43fa819b031a06841a5842b12fe14dc14e88df11ca22f431e81cb03e6006400e805913ce01142818364831306240de8419083e27842d883af07a507ce487834b069e1b943f5882d16d624920e5c5c9087e09c42e08b9b108219a43bc8369072e03d459a8820831b0f6c1ef80108313307c487884111ba062455d8700831321045cd866913be1c020bec7e90fd61cb20bcc1550c0504ae03e86d9185214dc61385c1173621042e481e118460d2c0bc837f12f617fc35185a1025609fc07d842b0d5620820bcc07d0b92305c4728841025e307a0b9c5990b4d04d624f8061108504be48686b880fb210403e89e113be0fe203ecc2900fa07cc61140ef88a21ef206cc471000d02e60be8ae280fb01f41b98c1e80fb306c03e80b9123e) (ReplayFast.packedGroup 6 0x41547738b8b0b422ec45dd80e3182e309c0e38a8705de0bc410b821d04860bec13f87f1030a258c3e58b3b167e2cd445f873f0659038e3a682c305b63a8c35b858512de0cec07180e7067a24fc0cd868686773dcc75c8dcb0816307c2be81d1062203543428949063a4014836831904fe264c42b80cf9f123dec4f886d5019d0cbe3f4864085e72e2c0ee873c85770f7c30c40ed8a7e0d2c6108a5f09220de425b80ed0a5e21245c582bb0a4a1684179894c861b0f643eb8379088210f422e884883c727c436a41c783c6071c1974307a10224f4264806a85f730a41a5854309ad063e0c78c168553307c41c867d0e761a3444e87230be6111439e4243983e05243fd87ce831f19f4121414d984e1b9c0dc8951031d02de0a680b68443088461042839466225201dc24d0b5213d472b803a84273ae460f8213061a3f1c35985fb1cad04be0978c2282c7309c3048162849715e42c184a08463074c19d42218cd60bc43a6416d9fb60f44125412f983a04bc0b68221183a05b41a08115185108861ae8c1a822b16fc08a416d983a05b460b8333184d05b60b68c170e0e30842e28115185105b6097816d183a309c4e58c1711662a44341855707ba24d42228a01069630a20b6cc17025e30740b68221183e08c43fc861f0d56309a118c9cb15221a0c45982fb184d05b660f8c1d107204bc4e58c1715221a0c1418c1b11ea0c1c1a187f9096e0e140b68c290a6a00ac118837f06f20a5454c8a9d05522ce43b4860a868704bc60e8c1713962a4434188b305f6309a19dc1d5122d0aa660d863506be0aa435742839842307c60e8c170676309c1418c290b8a045219dcc1d025e272c60b8a910d0622cc61382fb9396155c49a83dd185211143cb4231983618d43b585c70d5e0d7a099c895025a372c60b82fb112a049c2ca412f984e00ac0978c170676309460e88a10666074c35f83410abe0d0c099413b982e2a1c095873b083a01bc3ba8987130624da099c3dd185212c43bb834b026604ec2bd8489093a08c21a1ca870056275c2b783ff18510d0660b86bf01f7210460b88e5150e106c07d833e8277165c12b8c29076614d41a58197033a03942bf813a825f309c60e812f1842170460b833303a60d041bf83ff18510d066148c1f182e307419d8283077630940978c210b820ccc0e98b9b107214d42588593069603d435b86bf183e20e460b8a8714de29b40a783af16e22df43a389d5113a1832141cb9b13ae24443c081050d5504be60f8c170676307447286cb106600ac141812f03aa0dfc1ff8c2885ef211417b42dd85ba264461941338af204ca19dcc1d182e0cec1998c26867716fc08a8c28866715a460d432f8ca2306a196c63900dd0c963808a148633305c4348de11b963ab4124877082a3054460f4315803e008c138420d8246083216fc2df183d0c4e60b86bf0dee30d217bca9f13ae1f4a175c0d5039508367bd87671f2224b444a88190419041608481050d9215c2154c6350f560aa216fc84f088d083633288930906083216ccdcb0c5a305a163ca210daa0f2440f42bd93b619b215cc1e90d49083682f820c85531e9c1af40e987b21724074423188ba14ac28c420d840e0834118428d8cea41b2121c73b067508e620586ce843320e4108421593be0eb2108c9d717822e220bdcbc102f5077e2368a0482f727145c44147a0ea07b48468210806f3f6c1e880368287309404b8443084d011e1e3804681df06640f640cf929e00fe7bd83fd07e2089a01bc663048500564f88fdb0e823dec1fe8f9109060864442892d0ece03bc1f840138026003c61080151836071c2e080cf007e00dc61140cf897a12fc0674013801e30842e0800f184227d400780151836308400989cb038e30a41fb833314fe1842067c1431841004e0078c210b8230a42c9800f1842005460d81c7019e308c009834b04721ce44bf81a1184e005460d800f1842071c1a582cd05d6307c41c8593184a0f742168b9b0fa2051c0078c21002a05ec60d414791da0ee44b282ef0dba0ddc1ac8149028e04fc0c2414388ce0af2067c573097612e44b240738a3e292a02cc6d3051900de06d837d03bd00262a28008802b003c6108c290b2600dc611801303c217042588a6709fe1d54226801507ea0dfc53f85311216085201dc14313b500de61484b1006d00261798008806f309c614800f1842308c2a1803706fe016201bcc230b5a307c41c8c290b2608e40d085430c6e26f41a5800f18422e6c61283dd057207842e084a1058a2cfc476857b05de0bcc16f814900760aa437a803680771df4227803b09f101662e0872e80770eac03940378a860ebc54f87e907f61b94378840f00b20ed41eb803b006e159406742b99852003c6108c8704b609740f0832918450aa65be8abd15761f5453542a188ce057a131c263040505ee2e0825b04ba1a1c25e817a80e701cc140429d8faa16aa007c00f184d090e241824284e31ac451581b684df09bc3034231836208c2131c80710a909260f8880701b1091602685e2843319d410c42438ece19bc49681b1110a08c60f6908b0421089e241892d0cde221410cc1b121160c24108c4c70331083618a8670840f0c5483d41cf839e19c20f9cfe70ccd07667f38ffe83a310dc32a400b801619520e5c4370ca507260058652836342fc27b41afa17e))) (q (ReplayFast.packedGroup 6 0x54613412f985214d443f40f39736210454389d7020a28c41d08b89142605e2047c59f0a6a0d2c01787e6802b305c00a86cb0346305c09780151226023c36588af183a23944208b9b01e617dc368836910e9068e07d8c1c831f3f6c61283d10ece198c496830f20da30a401b81472102420c3cf82830f11051e82f8207051a06c4836814682ef3e747cf831f02ee105c4548c34830f167c0528443067205fe05a8928802b005460e41719a0e2e2203fc6bf139620ec03f895e82c704dc092808881db172453b40d9822e3b0a00acc21025e305c6138b9b150e00544eb80d9157603b42e481050d5625c43628179029a2e22076cc17184e0ccc06c8c29096e00544eb80ed18450536509886481db30840e98a5f0a6a14441bf81f481b3305c0978c27173600541d282f712b102ae4eb8b9b0b9219a408289c3108a211c4b8841d118e283414a4085982e1c1a00acc17184e02446108015029a021425b8abd15761724043cc290b3e308c1a586bf010e25ec20e836912e205e42b5876e810f30a42cf8c23069625fc29a8a870c2219044df82d3075e21dc07280ab029e00ba042c12f002a0534031cc21184e17248028c170666074c04883d11fb62a1c5cd90551dce3dcc6e5840b10d21afc13f841b18463e24031808712f604ec4b885752126215c2b186691f8e0b4c1b481c306a21dd44b1828118521a6c1a585351bc2135c06c819f032e138c2548e691202252416c830b0109021e6148c170c822a1c6138091137e10645cd8024810b1cdc10640258b3e21dc0558c230a6a0d2c1d7814f101200bc3f3819712fe135c19e84fd09e20214043802480c73e246118c17150e1afc20d827f10d24014613809107a23f6c1998b9b20aa3dcc6e5840b107212b411b88911236158c0ee8c2901da22247e389e105a61a6c6f0909302c6308c614853506960ebc43b8063101200bc0558279036e014c26b833d023a021c27e80850049058e501887907361f341b68775106a1fcc42b83510386395c73482390ea627cc0b881a908d608cc3ed8f7b041a072c167831d03c500960dd802500f2082a0a6c015184e30840a685c900dd05360978c21002a309c60f8c2910722e6c33484ad17622eec01f40e782f21a4a037cabd183e305c0378a75083901be60f891b182e1afc13f8abd10722a1c536864116d60da4550874b0e4618ac0dc806f12a205fc38a89ad167609ba067c49f185214d41a584850b6212cc017897f01c900fe61385c913c22e6c60f88391346305c04881dd150e1afc48d8c23069600fc59d8b350e7e01bc315898706d210fc537878b0ed21c5c43b403f982e1afc13f8a87184e2e6c01f813b083a1b9c3ba80f7030e260c0dc806f164e1cfc47d8630807f307c48d86bf184e2e6c41c89a3012207745438a6f075e21dc15480b10f26053200acc23182e309c19980911842033c0e98015096e30a41a5859f0a6a297c34f85110bea0dfc1ef80ab10ee190200acc29182e04bc0678c21184e0ccc35f80e701221a6c13f8015184e024429a834b066630840e98b9b10722e2c441888902f203b4288803f075e190420e877513ee20e46138b9b02c500fe2cf89d5015609dc14f874c802b3aec7c485350b3e0d2c80281d321262a1c5cd90551dce3dcc6e5840b20da063c1d7849d091619041bf813b034621244fb88570a4a061414584d703a2067c0cb83111cd208e43a982d903be3b0c4a48293063a27c47bd82c71f2200fc00a88951f8e1e1c4b7418f8a6a167c1a58c2103a6305c4ea80ab029e144414f874d07d609cc20384d713ee06120a7c59f06fa16c40ce833c81db167c1a5837f06fa19041d789d5015609e419e40e7982e309c19980cf1842074c2af80911852038e0e9837903460f64248834b0b3e14d44248a01061a1494176859c819f305c61383331842074c0978c27183e30a4073853521263b9c7b98eb91b96102c2be81d10622038c11c846b0d0a252418e906d1072305c04883d106662a1c5cd9055038e12dc52f8449144e1444802837f029e063c076894705b63a8c35b85851d5a25bc4c980ce838f04bc6138c1f18523084073853521263b9c7b98eb91b96102c2be81d10622038c11c846b0d0a252418e834b20da20e460b833301222e6c82a8b8b0b4204cc24f894704fa275416d82c901460c34751858503861d3c8028ead13263dec23e86d5007e22547c48f9081db40146e5840b047211ac34289491cd21d4c4c980ec831f309c55e908310ae2b2456383ef139e1f62099cc1f184e2e6c41c8b8b177616848498dcb081608e42358685129239a48368c29182e02441e8833320aa1d4c13f891b132604cc60f891b0a6a0d2c6138091150e2e6c248837907b2203415489f714b602c41cd879314aa1d1a099d00501da215c0c787cd11e223ec54d827a81db3dcc7bd8f891f223f6c75c8dcb0816307c2be81d106220c7423e86d50cc6378401f8227112a04cc3b38127025a395c115821281cf305c35f40e3825e309c60f8c29069620e460b833301222a1c5cd90551dce30840e386bf212603b407184b7027e27d42248a2706ee053c0738c1f10720bbc1788223043a090c02986410b420ebc3a58a47037226d453440e785860b6c0fd8ea30d6e1614377896f04420cea071c12f184e2e6c60b8091183e30a441c8c21038e0ccc35f80ed2126) (q (ReplayFast.packedGroup 6 0x1df4849905510fe149c3e5839f071a27c43178921011200da071c97510fd033e614869b183e127c1a582f313460d3c4ea897f015224fa03fc93f10bd010e003836b0a6a127c1a58c170a4e08c4021887f075201be49f89a309350096611800706d630a429a8025184e307460b86bd000e2104472875f042a1b4419f8c1b13c21b6c42f4025984e308c60e9055182e038c35f90052126372c205806f047211ac6f088690b1608cc0e58ee712920a1c73482d9184a0f447e38fdb20da06b41858663019e038c61488391842305c0798c1b0a6a001c1b581d310be1b6c4f08c251736149c1d481dd10a60854543807f004a190443c8985131203da03fcc211dce372c205806f047211ac6f08c1710d2162c119894901c640147c48fc703960a1c0d6830b01e6395c82a90931cd230948368eb9132601fc01b818f0a5a1f8c7c840cf9d76033c03f81df006e051c84090830a5a1e7c3c48b310bfa11e415388db1cad03ce41c82151736001c614836b0a6a305c47a865901e61dfc1b440f391220dec36d86ab0eb221fc31487a481c7305c6108c29000e091c1998c1c819f3aec7618c1f0e6e276c60e88e70f360a3a037cc1710d2372c6f082491dce30847e38c2520da30a4003840b212607840378c1f09c612a41748949184e033c0378c1f1852067c2cf8c230b5a0bec60e84b7182e1afc5cd88f5167e09fc54381610309033e82a8c1b1cae08bc1238285200a1cdc246830b00fe00dc61180cf17363072067c5271852307c0cf853706d616b442c83a9183e167c49e830704ae09540ee407f9f12048a037cc27183a30a40038c211f8e372c2058c1710d23784124846b019e306c72b806f0466072c7738949050e06b41858247200a0a14849800718460dac6128c290a6e120482a8f89182e1afc7e3906d04fe022401b807f0245033e6138c2103c230a429b800718460dac2408c1d182e30946148333182e23d441c8b9b000e0dac1a586bf0cb2246c29b852704360ea436d84ad134607741b48bbb176212943238629148a1a642ec85f908860d3c39f8195166e0212065c49f00c20dac1df4087800e133c4294085823a13e203fcc1b045e3b9c751824c80c70bec2c483c2800f001c611403f8cfa081200acb9b0d562e2a003cc1d182e001c1998c26800f001c60e88a1182d001e60e8c17000e00fc365801505660ab412a8c271752018c0f2403f984e001c00a8c2100fe094c01f89c5183a2e7412a8c170706204461480cb171204145078a0902ad00fe60e803f182e0244613403f9842005403f8007183a305c12989cb010a2e7412a8c27010e19a402084b7007d021e00a8c2100fe094c12782510b62001c4e5825503a630745ce886e810b0054610807f04a6309c0658c2880ff30a4610801500fe321c12e825b03a60ca203fc085182e309c0038c1f00fd02160038c1d182e309c4e580cb030501be6e58203182e27cc30d4007800e30744508c16800f001c6138c1d0666305a003c007002a321c12d825d0b62074c1ff8c2880c7005412d825d0b62321c4c58c28807701444ea4007982e038c5438c1d002a09546138b9b11420ccc003803b13ae03cc042824f04a230a404380ab171208540828abd141e281c0a681788077001c60b8c1d184e038c4508b9b184a005412a849f00c600ec614834b00de19a44d181dd13aa0144014849f135630a41a58535019e121c0f1403b982e3074613833301c622840e9801504aa2e6c6128007007616845c5806e810f16c40e98535109217d4497893f0cd601741ea820111a1021660e8b9b183e0862031c69b185100ee614834b093e275402880290a6a1a9428884b3090900a61be81e30b61001e07180851852038c07d8c17183a309c19988a103a6309400a8255000e00a40318215010d00a67ed8c2507a23f1c07180fb1dce3dcc6e5840b183a305c4508015184e0ccc0e980071d460bac18880d5063208cc4a4831d0616198c12782510b620d2c29a86bf04fe21a46f09055200a00a473482d9007619b40ef90930bea12dc836822710ae022409d802f075e1902043c4b7007f2af40434029984e14d44fb859f0696307460b86bf04fe2e6c00a819f027e03e417d833d03b60614014813b10121902003cc1d182e22846138b9b002a095460f800700de2e2c3348bbb176200fa003c0fb1dce41546138133183a307c8368c172126246c61283d11fb63e2435f827f10d237848028fc7002a09547b98dcb0816001c12482431dce11ac19b88570e4a252418e89f10616198c11381df0cda24844c98f9d1f3e0c7c4b7811713721d2c72b8bbb176207bc18940fb982e1afc60e80fa826730746138c170d7e04cc03741df9fb60f443b3400781e6001a071c0e3184d03b617782e103fe0fca071c0e3184a032c61440e3802a307460b88a1055a0acc12a821511ca1b2c5cd837910de278419f40cb984217247738c1d17360de400a8255182e14d40ef80ed0666074c28d84b7171616840658c2109f6002418640cb81c630840e985350b92032c13e830c81c707d407182c907a907d660e8c170d7e04ca0f1c07b0679077e2e48c17183a2e6c1bc801504aa275c19981d310dd076e610819f07aa09441278c8303b61e420e3c5a102e1070e15d848481db0aac076417182e22e0a0d1c9d7178221ac1084147925a0c3c82a8146802b) (ReplayFast.packedGroup 6 0x7c409e4049940e10642b8404597361df43bf8b3f06d2053c3ec402981a20bc40f08013001e30a4611804918360b341e286bb105600a44eb8c27034605c460f85a1033e018a014c0491836078406882cd105630a461186bb0052127c1a58c271736011425b806e808b078460d80d1001e0bc41e28c290a6e01843c7813520da041c34d804520aa127c2da85bd00a21624035853703c2306c08281f71cae3f1c0078ee70026132c8408ea300b501ae11288e10a8e08a411687ef0179018e0a587908093004c03189d7185201ac25b8269184e252c5cd8077183e01240dd89b080d7018c613806b183e16b46114077978203e2035c0131072068a031cc2300c230a429b80d105e207844ce81350696018c0658c27032a196c03b8b9b0e920bea031c00f03c2018c2018c2900d614344b6406b801e078403180d105e20b046118c290d360d2c162849f026a004c030853720da00a47e38ee7184e01dc0fb8ea300d621cc22f83b506fe0f5c3b989e913f609c40e180bb00f6238203bcc290a6e065432d88e080d7307c2be8eb91caa0ccc0fc8dcd01aa13a434289491fb60f447b981f903a20c4418e8a43200a1d5c4ed863302063e243d1405b9ee6307c2be90051d720f447ed81f903a20c4406a868512920c7402d8a430201018e1788c291846127c0b9834b01a204d4030853703c20b44165806b06d6032c20881950cb6018a035cc2318521a6c1668e5503f23a8c06a868505d6003c7738949050e0b6c60f857d058a401475c80d105e204d4009899d07a23f6c83680291f8e3dcc18e8a431d46309c82a877d11fa0ccc241874f1b9a03bc274892d0eae0af40ef405b92423e244f84049833e12dc259893f0f22029c2c0404598360b3406881e1010611fc02d80bf06de012402580770cf206cc37c8044806727c43ab82e7020500a604e8c1b00d602740098b9d139600a404b8033171226746144097802603440f0800f0d52308c0e48a0a805330a4009899d005230a44ce8b9d139629640098b9d1852272c0ac84b70b42308c3fa834b093e234c4ea80a90c0500a650581e1001e0bc44768c290b42308c1a5849f13aa02a4014896c80d730a447a8a830026272c4ce896d086a0dfc0b04033802603cc4e58c230066211442385c90f6100ce0f08c29183e067c29b82f900c216842da85bd00262e7406882f10db6026c45c84e50cb6031403586a1006606dc04b8289128a11ec050406b83c2307c0cf853705f2031417880610cb616f42da84e50b42034414b82cb021e01ac06681b70fde30cc1c58235091e104c0e241c980c2003c0f0840305b60bc44768c290a6e306c2d08bc1183e093c128819f0b620be40a58c2713ee230440b877d048905866138a37075a12ac3d081b4813b004c5ce800f0f1e034417883c503c20b34415809d139629642d08669096e308c028cc290fea0d2c24f807b13aa0144301409d939630a429b8a590cd212dc1088357183e093c1288c23068a02720abc7df0bc101fe29a807e81df22140e780ee82070f447ed87c503be24b4187875d0205053e42386cc8203120c33781df029e24b408081ec82073f8c449810281df055c0b080ee80e3028c03841998e8a06620d8c8e51275040e4cb8675029e040c0f64199932e19d40a78309020706640bc90550f3904060d8819881ff03fc081810111fe013c16e41b1910a055a0d7c46d0391063e0c7846c8307060c23641ad9fb60f4461183c9028d009638187e0800f307460b8025035a0dd460d85c1185212c400385a303aa308c29a836b10bd06b660e8c29004a12c40d68913000e305c4728841184613ac15241ad983a309c60b8333004a30a461080070086308a07ec54105da03f20c8c40b010e11ac5028ebb050a036418184f50d8d05de092812d02ed063e20582630471060e28286ed0c4d05ee84683e282f342345164161a11606ba0abd08b1459053e84981b0829b28840f941479442198a09dc1910cc5045e08b82328267202c119412384763f42085c8b7182d041600d831481e316e407840438b82010a01fc03f183903ee0a78c2880d3042c03440f185ea03c2071c96b0875010e2588042804b009460e40ab9cf639f41208496804b308c05580fb1082305c4728501056e0094003861d111e30a429a8c2710be145c10a8c1b08a61ea43be885b01c503ee60b88a1015600940038c170c3a210444789950dfe309c4208c1b042a1df40718b3f10b503e641c855081e72e7441c817a8157307460b8c2718420ccc6118c29000e0dac0128c1710a6149c0e983a90155038e4b880e281d3094441440e391ea283c33b84d0819f2f0441c8170810f092411c404386d626ca01ac36b0a6a127c44082b90a2a19ac0d9805d006a0e44208403786d6149c0e98853075219a2012cc27183a305c4508c170666001c60b802513961afc6148247006e21144238570806f2e64003852703a6272c04384cf0cd20ea46114025984630a46128025006e307434d8c1f121a213460b80cf1266306c6138b9b0085033e60b88e50a0100de60e8007004a3094610836b185214d4773869b093e0d2c1e48fc71b96102c7c48435090e25cc017823908d61c9419b89490cbe0c2c6138c29184a009434d8c1f1072001c1b585351736033c25b80e3000e009461280e9185240141b5853507923f1c8368c1711ea)))) (q (q (ReplayFast.packedGroup 6 0x2cfc3be8c2910721dfc03d806f06d21b4c2d58c23075e0eec39c86f1009a0a045b684f8813f0d2c244405f984a29fc0b289551752017c04ecabd01ed026e60f82e505be1f52048ceb9183e39a472a8333094d021660f8785123601ec182815d102901ce61485350a9d004e375801280df04ac03d405f984a1bac4c68a7f12aa28ba029ca7f0cf627f2026cc1f123607f2023cfdb0f8a053400d892d03be07647e287608067099c1328052802314147348c1b1caa16a44ae871a8013308c0088033183e003c4098c1b0012309432b8c27096e28ea008cc230012309461386eb1396004460d8a370f61006e24180ee8023003c0198c1f059a004400d4033801230940f08c27008e172401986f51852091c51d8c1a806730a429b8009184a309c4aa804701be17245ce81e11396024422b8a7f0dd61ba404c801318360b34019804d096e02dc4fb83791845013629b85c903c2166c3aa8a1708c2042a023c839001230945ce89cb1852011c0378c27001230940f08b9d10721df44e5804d0cd22af461486db0a6e017c1bf8019184a2e74375897b0fb1017e004805e80df306c01b8c2280bf3094030404d808e30a441c8009184a272c5ce804d03c2011c6138009184a1bd451d404d983600dc6114047984e002461289cb10722e7437580470cd22af43d840478012309c3758c250026306c4aa8c290a6e07840198009184a272c53f861080670dfc20e89f7027e03da009cc25139628dc20e818a801300241628c228013002404680130036308a009cc23184e306c59f877d185200242cf808d033e0ba429b81e1002616b407d833d00be12dc06d82250bd6011440b804d079d007e5cd88e90dae1b4c50788450fb1006e614859f033e078407d833d01b61382008c0d701d10036221809e8013308c0098c1f107230a429b81e10696309c5cd801b003e002416680111ee611fc00680370436012c3ca89cb0eca12dc4d180d701262e2c08c861509022704041819507120212014c6ed03a20c4418e81f112ba141c0194011984e004c60f883900223f1c4e5853906a62af43d840119852309c0078ee70052378437680111cae07c423587251292004c60f801f07a215f475c906d1d4601ba008cc1f185220e46138b9b0efa004436d89e100f500460098c27183e20e400d821518520d2c29b86590efe01cc1b481c70fe900260098c29183e309c00d801f17360d2c41c857d1d7214dc83680291bc21bb40078ee7183639541c481f108d61c944a48009012e026c25b84fd096a12cc5c5826909f207741d5809d1ee611fc023865d0286024c008811c813b3f1c1e88ea300dd026e0098029183e306c04b8fc7184e20e410a877d1852006c5cd834b0a6e078428b809b073e246c32c807b04c21f5434983630e59026e0148de11caa30a4009800f1dce41b475c8c1f0afa0f44613801f0dda07c4235872512923a8c0374097939628dc29c87b080e719643bf821f0faa0da440485aa80673f6c52190050c6601ac3cf81c102063e243d14009984e306c3be801b03c230a41c48e550026307c00f8b9b107214dc007875510920ae425b84b308ce2e2c13483870b420eac00480971ee611fc039800d0cba148c37c80930842109c063843d0f0600ca04bcfc71852003c77380291bc21bb40f8846b0e4a25241e88c1f0afa3ae483680131d4601ba019c75b057d007e41c81a28037004c6138b9b18520f4460f857d005237843768eb9107241b40078ee706fe0dac1be8f73012e16c449f81bf03361fd42d0809b1d46035434289490036296403083691f8e01bc3bf8e5680370dac7b98c1f0afa00a46f086ed1d7207440078ee70622025c2d88c2901423a8c06a868512920c74166809b1fb606fc613801310722e6c1be893f03361fd42d08b8b157616242cc85370696136c1bf905507a2401483681e10a3203d40618525118a006c7e38a7f0a72255404e881b036a1c742618e5714363e240e08dcd13e2051c06c84250906276c32687a307621f1409181df02da066200dcc2906fa025c49f85b103361fd42c480a10a4a166429b834b09b6030c462836b1ee6307c2be80291bc21bb475c81d1001e3b9c1888ea301aa1a144a4831d013616840098c27173641541e8900520da01bc72b877d0066006c00f893d00d6276c3ab80a7010d00ce1e88fdb06d63dcc60f857d005237843768eb903a2003c773831101aa1a144a4831d148623148368013184e1df46f086ed01aa1a144a48b9b183e20e42be8eb9123601ec3a58a75038237347c480870065029e6e68a7500f5028604d8c29012e16c40df8c1f0afa00a46f086ed1d72003c773836b1ee60dfc00983d120da306c72a81f108d61c944a4809d1f8e3a8c037409d984e1df459f8a7f0a721e84327409b8052025c2d881bf184e004c60f8839173630a41be893f03361fd42d08b8b15761f5460f855d0ff60b9204bcea3001e30a40098c1f184e01d4014837f00c23f1c0de857d1bc21bb475c8ee706d63dcc5cd83d120da0354342894900de395c3be807b984e2cfc32c877f0fb101be37681d106220c740f89055184e40143ab89db00dd01d64eb80ce80df01ac84090830f3e13c40e08fdb03e21d5c4ed86330dda0744188831d028e40140818f890f4501ae7ed8a430cda0402031c5a100e901864e5881c80b725bc08140519bc2) (q (ReplayFast.packedGroup 6 0x37340b480d903220142019c03313961d944f082d306d23f1c04f841d03760cf449f8197033a146c43f808f03ee24040d985bd0b6a14841d78a43064e0a2c3208169047a3734031830300a100ce7b980091cd20014614869b1bc214140d7818300b2002c50282cf1d76012472b895d011a03ec0128c2720da401436680c1108e3b9c20e87b1129218447e3831d00d62a1c1498dcd0099005e2d5856b00f2116a005cc29011a03ec0128c27173614d41a5859f107208540058109023606fc3ba8abd060200544b18b8503ba0b4c04f8033096624fc233815f002e0472019c2cd185214d41a5859f0fea01cc019851b04ea139c27684ef0b7a16d4619823f0f59002e614869b1236023407d80250b3e1f5400581d3059a30a429a834b011a03ec2cf84b707521fd4019851b12fe1484292827504f216f44ea83af0ad624a41b4850b069a191c1a788d503fe05bc18b400b970a07745c58369111206ec323833d00161cb2024c00518521a6c004877f011a167c1a580fb00b200940148369184e2e6c59f877d0fb21b4c2b58187008a12dc4bf80731ee639a46f08505035e1d7c77383110306016c5028949063a014c7e385a90a6a41b48028f8900d61cdc0248cf900f20b5a024cc27167e1df43bf8b9b185214d41a58e69008a0da43ec84b715760124443807312fe373422d82b1017605a203cc0bb14f100a6613877d173630a429a811b037e1e9c55e88450bd201e44bb8b85034212cc49f82d30052135a02cc0091cd20014614869b1bc214140d781830696167c836808d1ee6401460d8e550b521dfc3af895d02663b9c1678949063a01646138c290a6a0d2c07d859f04a60f7425883b30b82128424c876b095e1a7c0d089ed000218f420487d506d21fa42d5405980b61cdc0298fc71f1201aa029cc27167e1df45cd8955139628dc327805300b21b4c22280b1016a16aa035cfdb13e20f443d1813b20aa309c03581630205016e613877d18521dfc5cd834b0b3e196403d804506d21b4c25b856b0fea09e44ea4029854213ba012c1d304a60f7425885c101fa092c04f851d0a4203fc22e401784ea09b41e2400b84f221da002cc23004a30a460f883900b60b347b98009069600a406886bb093e001436c8c271736085401d800b0362039a005cc1f18520d2c36c83011072127c038890d0e22395c734857d1d72002c6e689e90472063c00b893d0e4a0b3c82a8c1f0db202147e3890d20da20e42be8eb907a2401401f83510e361b1c18e806b01d6307c48688391d7200fc1a88ea3100900167738004810b23bc04a403b896e24fc4d1803b02a901c60518a7d13c9018e06c87f70e350016014849f18520d2c0128c1f1072309c002837f12f621cc09c89d50b4205c44f08014800b0024734800512921a14751820e800b307c0128c2700de3f1c41c821520aa00247b98e690afa3ae400583110052127c02d8c29069641b418e806313b6001475c8ea30ead018e1e88fdb14864014319806b2102420c3cf84f10382040c7c487a2807f05240318722800b20e473482391b9a2a1c53a8641000a1844394803f00e20d4442a81f91cae19643ac829a805300948368c29001239a460f857d1d72002c1e88fdb1ee640146f0891b0a0a060c39282cf00521d7c72b895d184e4154180806f1f8e021420e8f89025629d43498dcd0f2601344b786c700a2197c4f88146810b307c012806f1f8e00247348de10ebe395c4ae805b1ee615f475c800b0306141439282cf20da30a41e88fdb200a056c6e6804d0d8e0c74521808507a2049c09b8125025a02242c8859508de01aa042cf8900a327c408189210f46077c075892d003614b40a282fc80533b9c0148c1f004a309c0378fc7173641547b980091cd215f475c800b1bc2060c2828725059e252418e906d00b60f448028127026e049409680890b22165403589db0e3602144ae40299f120f447b980091cd2307c2be8eb9001637840c185050e4a0b3c7738949063a3f6c0128c2700de3f1c5218051173641548368c29200a040c49087a303be276c496801b2102420c296814509e200a438d80859cae0ac43be80a680df01844e5853912f6257a028cf8913e10136028878d0e3500966148c1f1072016c0128c2301a212c40b583dd0b82074c1dd86bb093e0d2c4c580f108920ddc29080ed134900966118f73001239a460f857d1d72002c6148ea3041e1a141678de10a0a1d5c363831d1236164c1ee85c120da20e402d83d11fb640141d983bb0e720d2c4c58c2720aa01340a4808106fe0df41bb8e5700c20bfc4ae8fc71486120c0128de1100a0d844738dcd069e0cba012c02501d619b40ef892d110a19d40378f890f461d747f188930f3a05e40bd81ed0642421c3a78857088619143f587e90925009648d83d11fb64014773863b13b61b7433681df125a221433a864d004a3f8c449879d02f205ec0f68321210e1d3c42b84430c8a05f2037cf9d026e0e74372405b983e306c02d883911c61c3c37086df0532309c3be8b3f173614243d986ab0862231c4a580b880b73dcc0048e69183e15f475c800b1caa07e460d85a910aa11b439282cf1dce252418e906d184e0ccc6e680170e36276c31980a1183e19645cd877d07a23f6c80280970efe01bc7e383691f12290c04287a300b5028660d8c2707ba013660f86591736) (ReplayFast.packedGroup 6 0x2e6c00588390022034400c8015000a308c00880171852309c00580250d36229c03b84b70091005600d80051852309c29a89d700ee12dc0198141000a309c60d88391736246c1ac81a10a4630a46138b3f01a214d423f836f006a1fd417180150126166427281128037127c1a5836f006a024c05482bb13aa11042d08599171600cc0a08b3f0a46147c00a889f022500666118c290a6a00141b58025001620e461381a30022005c24f8b9b069600ec43f8ee7001239a401b8e5503f2306c2d4885508da1a6c342894900e23ae42be905520da0f24018891b007e1d3c00c8e6903f216a442a8ea30ead00664ed848d00320e7c12f4011801620e42be8037183600146118c29184e1df45cd90550a6a41b41e480091cd239540fc85a910aa11b40128ee7006240146f0895d026625240088c23184e00dc60d800b0cb2009448d8839185200140d18563042a1f54046801b0c0a1b6c0dd8368803730a41a587f5009209e40dd835b13aa06d432483af1421004675c801113b6123459f807b1f12047c4f087ff0a721b4c2ee8fc71242006c29a836b18fa19a42d583a9075e0d2c0f3401b8036246c41c8c1b0efa0d640a88077013621840a08156803706b408181df0f8624b400d8090803318cc80280471f121e8a005cc23185214d4002836b00160ae400c84b308ce12dc60f80371836309c012826913361f2416d803907a900660058c1f000a308c6148535004a00e4294400b806e306c60f8c231852309c012834b011a002c25b893f03760112005c005006e306c6118025183e30a400f859f011a0d2c63e8c270efa2e6c29a836b10fe0064024897f0bb613540dd80db02be0d3c0148c1b0efa0294139826b09de0b044c782db001500a605a8433125200a436987d8809330a429a836f011a09640d9401f806e308c0128c1f011a30a41a58c1b184e007c25b893f0376011200fcc29000a31f460d8c270efa14d41b58019003d006e0a2801a807302341b78880806f308c01b80050a4e035c06d836b00a100de0028c23004a0124026847f059a012c29381d30106014c104836b006e309c1d4802b0e0e016401c8c1f011a01fc6144039973600141b5847f107212b402881dd18521684049834b0232185401c89c080b3001423f808300a61afc543841b0e0e0dac1d48b9b03760d6c0af89710c920d3c5c586cd03ba168402c8c1f07da0b4c1d3831b0731016635f891b12461a62029c20906d60734088404d9846074c002852706d600941668049184e0ea4015804b009a014c60f808d000a308c0e9836b00b201fc61440599846001401282cd0096149c024802b03a60dac61383a9009a014c60f847f00b206ec1ad83a3008b01142b1802880b3149c03e839880a72e6c002836b08fe20e448d8659112208541b487d50376191c028809306620464252874314a21cc2026cc2303a60014293836b004a012461383a90056005c0298c1f009a30a2029c075095a014461485a10152175a028c605025d0136002804b059a009423f89f904aa013409486a1023202641c7404d849e09440e9800500960dbc4604049800a308c1b58853185100de0e980050a4e272c611836b075200dc43683550f61009600280251836149c0e98c251396308c1b583a9006e21b41aa87b0806f170401b4025984e30943bf8a37004900de0e9834912f900ce25b82af1851009e5ce8c1f107214e43be802706d6196448d89cb185200dc3b184b10f96193c32387c10066189460f8839007e06e2019c08b0e71009e60f86590f562902012c77d184a2e743758704802f01741ad401591ea1bec202400b93361f22002c005184a00544e58c2700161bac4aa8c1b03a6005c4bd841d14621aac07b85c1125610a200bc005184a018200ac005184a00544e58c270dd6005c4bc897b12e21efa00bc005184a272c53f8610802b00540028c2514fe309c37589551396002c2e0892b1836074c0a986dd01c223bc214809c802b00146128015183e309c0374015802a306c002800a802b30a40028c251396170453f81d30e1a1b7431d825b04ba0ca4611400b8026309a002c00b000a23da005c0150016001447486dd02a6001401588e90da61b5c4eb8c27141e1aac4b889c314321b8a00ac00518360054613877d167e007a00ac00511d21b4c60d877f184e2e6c3be8b3f0d561f6461188450f4e0f9c0d083b28017307c00289d7184e2e6c3c08abb157a2a7c14e400598463dcc0048e69000a30a434d8de10a0a06bc0c180590016281416780491cae257404680fb004a074c6138b9b0a6a0d2c2cf9005002e042408d8121037e1dd455e8845002a15d44b18b8503ba3f1c169809f006612cc49f8467004e04740d08197021a0d3c219826b04e60f12019cc27157a3e246148535069641b4039851b12fe25dc27685bd0b6a24043da80ab1dce0c0c39b806a802f3e247b980091cd20014614869b1bc214140d7818300b2002c50282cf1d76012472b895d011a03ec0129055184e14d42cf906d07a23f6c80280331f123dcc0048e69000a30a434d8de10a0a06bc0c18059001628141678ebb0092395c04680fb004a074c82a8c270a6a0d2c2cf906d07a23f6c80284b715760ea4039851b12fe1a7c3ea85210a4a16f40c381f71202005c4e5876513c20da47e3809f0eda10740dd8a4305160ebc0d98641064e))) (q (ReplayFast.packedGroup 5 0x1b7c3558c268017170c2b089190e4e29b40c6870905b602c413c8c251f8e2a1460d83950aa605dc0058de1066a04c44dd802c801b33b4610850f001a1b7c3558c26801b2f042d08c23096e06ac6148535069630845b58ced00062434416802f036e1fd40d085c3184e003400789d50d2602942e5839510c23072007c6eb1839000e25b8c230b4201cc0018bc116d612dc2d08c27157a2aec611800f0faa15aa007cc230fea30a429a80bb0042008c00e834b148e0ef4072880f02720df402a82790166019c0324003800e000c60e400d98422aec467400b87a23f6c205808708d6072c188865f1486395c08b894913e2040c3d18c1d0352000c7344009800e000460e4003800a003c6104001984e00ac6118003184a2ea44aa86eb14fe002c0028c210012307c1b98c1b121a20cc22b8301139624ac2878681185210740da882d0be21aac2c98535069600040ba800d07ea1c6443083b6801b075c2244003800a3084004800b07ba00343dc87b70f6a308c39c83b3010230a41a58535183e0eec2c984b1121a20cc0158369089220b461387cb00da039421787191736000c058889d030a2db42ac400d800a1caa005cc27000a002c0048c210f6e1ed43e38c1f10662f0401e86df0d2e0fa42e188611229002e4eb8009183e001461088330a1e24342c686df007a309a004c005184221046118009000a30a41a58c2112261b6406e8c1b0056262c2c7805701f60da4416857e8013001461089130db2037460d8c2311ee04546144005984600141628c25001a17241bc8c29184e002c004877b096e294c424400d984600141628c2506f217244e58c290a6a309c00584b7001227dc0068c1b048e017a006cc27184600141628a3b184900266138c23000a0b1406f81d30011002e6138c23000a0b142e483790a6a037c52f851b0013002460d8475002500261bc82a2800b002c0e980050a4e30a40048841001a308c021836b07c2309a006c00b059a001402581d30a4e00344518c2900122104612847f0db2308c02780430a6a0dac0298c27042a217c47282b50db50036004875e8017002460d875e8013009401b8c1b1846002c0088009001617040028c2306d6009404680150801002660f883907ba1704002836b08fe002461483b30e7214d43b183ff06ce12c424c834b0b26020461382b90a3e005417f800d034a024c12581a7004e246c19180af007e0a04279401583d607a4195888080230014012800b0b82308c1b58c2907fe0d9c4408015011a004200ac0250016308c60f85c1000a0dac614836707fe0234440401197820eec2ae400b984600dc60d8005004a11fc6148535184e) (q (ReplayFast.packedGroup 4 0x340078c1d0016163c61488410162309c0b88a310b421a54375834b10190046003800118390036008800b001900464208c1c801f003c4208c1c801f308c003800f1396006c006400f8026004400a86d912261c2c007801700322e1200dc2c5184900666138b9b1839005e2d08c23092212dc5ad81ab00e621bc61487f5099a119429a8a5b005e0ef444b8492802b05c461340138022003c00380d3092a00540098015000e034c0088c1d0016210445080171226006436f89e103121ad4446401980362e144ef8324802f00440058c1d1082005400b8b85171212dc2d080190356308a009cc1f121a21340018b891396004a00dc84112260d1c3558c26803300440058c1d1142210400a8017171216846148b85015a00646128617122621041a386ab184d006624a839301c5005e420800c802b309c5cd8c1c8027277c4f08a61184a1c0416a89ae8023001c0008c1c801f0de4611400d92260d1c344400b983a00140034009832606042e640038012308461380031839002600380051839000e0018009000e33b400282150d9a0c0428789e10369000e0038003000a3072001cee51842000c00385a11782308c25b81ab02d21fd40d08b6b18520d2c7c4800920da2eec5d88ced001a0dfc1bc836b11d640147b98dcd121a002c6108ced0a1e) (ReplayFast.packedGroup 3 0x8c21000a3072000c6d90012308c00c8c27000e1ea43da87b718360da400580010b5623dc2d08003075e307c60e800f002a30a425b81bd0a6a005c1a580fb0019001e36c80071839002660e8c27003230940098abd0022222c00486eb001623ba00cc8411839005e1a5859f0886095c052817e800300040b84015800228c2009c0010a2500460008040801f0304000c0011839003626f829100f20ef2004cc25173a001461088411836238c3d48c27147a01a44aa89cb167e1df4355867b0bde21ec00481670191001e2a58005800a001a000c001000d002e006800b1841003661180110db2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408044008006000000080008000000000000810008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408044008006000000080008000000000000810008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408044008006000000080008000000000000810008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 107, 159, 175, 205, 206, 219, 230, 234, 243, 250] 0x408044008006000000080008000000000000810008000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
