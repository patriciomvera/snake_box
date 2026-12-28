import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d21a433865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4e891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x101153) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc33827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394628a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109159) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619431843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1762744d81b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1021842f851) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1568fc)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459835) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd219422825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc598a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1021e42c839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2c45788f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3346584d)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3184b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12222408809)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439853) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10aa13) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639471863)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2b45588d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x108153) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39462865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842c851) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21a432829) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15787e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c234467891)) (.fork (leaf 0x1021e434859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43584d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a472869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x18620c21803)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc558a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45282d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4781f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc52835) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da334658c5)) (.fork (leaf 0xf61cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c658c7)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434851) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xd619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e234467891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0x1f61ec3986b) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc647589a486db26b463889aa86cb08345ce436392a231bc4aa4361961a2e9a1a9c96112b608921a8c423069f157c291434d8ac62d545ce4345936a0d121a5c9f913e62eca1a4c32113260d164dc822486830cdc10e433b973a157c197c09704a10cb63cc8c550f250c962118ba3082e10cc5d08b3906490cae080810304410ca660087f2864f2cec593852a864b23545518a6a86472e7412d8beb04ad0c865cf898f03b6264a18fc7110e262e742af8ba2863b0e741cd821c86370dfc1c28220863340cc821428b85163a7a18ac28b1d390c4e1458e9a86230a2c74c424f849e36da187c24f1b690c361278db28617093c6d84305849e36ba136c26d1b510be61368da685ef09b46d242f384da368a178c26d1b4109ce1398d8a85df09cc6c442ed84e6361a175c2731b090ba61398d8285cb002c6bd42e3853a3492170c29d1a450b7e14e8d2085b70a7468f42d5821e340a148c29119e50b3e1488cf0852b0a5467242a9852a338a140ccd505520a0466342cb8552330a164c30b11b22e82163cba3168a23b454842c5866612d2161c79918721e5a160c70d0f2d0af636786d117650ac64698aa312090a8e115860d0c010a6607b8b9885173a4c0008e948513020c03c428399f633f4047c617011e2e7a139cd7f045a3602136cd9d1b3e054e38c871b173a054c5d1425d9b1a2f946c7424f9b5608cc6d640e79ad635a45ef8d3e81bb354c06e8d548017002c6b28d531aaa045c0058285053a35940738d151a4a34dc005829d021e35940738d671a96353469f8d331a460ac468941179a522f7469540e79aaa354c6858bd51a19002e15e80e7053a349c1428d19053234241488cf9022e097413682730506093c0059041207e3222005c00b192d093e1278ca485070a246574273850632f2136c2731999097612e8cdc822f0a2c67540e7853a0a140878291052a34ec69e8d291a56349468a8d171a1634346828cf319ca039c140826d198a331c6608cb5022e32ca073ccd5199e334407382a2857b0a74142810f1a9e354469f82ad1a6e349468b82b19a0633ec5e78cfc855b34fc6948bd91a550aa61548cb1045232ca154c26d19690a8e3548b98853b346c1188d1c850b043c14c8d06821f0a741518285050209b466b8cd919a233146638cc1196a043c65942a3852a339a14ec29119e90a6614c8295051633a214cc29119ed0a5666f800319c10a46676822b19dd0a2e12e828519b50976139825d199509ce141827319750a0e144828319590a26144828b207e40f4643428b80163252144c24f19450a1612e828119910976139825d197109ce141827319550a0e1418285207a40ec64242858016324a141c24f19410a0612e826d196d0976139825d195109ce1398281207640e4641428180163242139c24f193d09b612e8ca704da09cc81b903518fd09ce0058c8c84db093c64d425d84ba09b481c9037190109b60058c8e84bb3274127cb951931002e5c88c8a80130024616800a849b0024615800a848f0024614800a84870024613800a8483002460d800a800f0024603800a800b00145e18006846700145e08006846300145df8006800700145de8006800300045dd8002845b00045dc8002845700045db8002845300045da8002844b2e5c5c98bae84432e545c88bac843f2e4c5cb8baa843b2e445ca8ba88437002c5c0800884332df400541ff96da002a0fdcb6b001507e6576800a83db2bac00541eb95d2002a0f4ca3300150796518800a83c723fc00341e191fa001a0edc8fb000d074647c8006839323dc00341c591ea001a0e1c8f3000d06fe4788006837b230400141b9917e000a0d4c8bb0005069e396800683431cac00341958e52001a0c9c725000d06463918006831f1c8400341898e3e001a0c1c71d000d05fe375800282ef1b9c00141738c86001a0b3c641000d059631e800682c718ec00341618c72001a0afc637000d057631a800682b718cc00341598c62001a0abc5ff000505562fe8002829b17ec00141478bf2000a0a1c5f5000d05062f98006827f17c4003413d8bde001a09ac5ed000d04ae2f58006825317a400341258bce001a091c5e5000d04862f18006823b16cc001411b8b5e000a08cc5ad0005045e2d58002821f16a4001410b800e169c00240ff800e169400240f1800e168c00240ef800e168400240eb800e167c00240d5800e167400240d18006166c00040cd8006166400040cb8006165c00040bf8006164c00040ab8006164400040a98b160022053c589001102962b48008814713c400440a18816002204fc40900110276195800481370ca40024093864e001203ec325000901de191800480eb0bcc000407385e20002038c2ed000101be0b2800480db058c002406982c20012033c15f000901960ae800480c7056400240618246000202fc0ab00090176054800480b7029c0024059814a001202bc0a30009015604f8004809b026c002404b80ee0002024c0730001011e0388000806701bc000402f80da0002016c069000900ae03080048053017c002402780b20012012c02d0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1aa259c4b3174912b62568ba4896312c45d244af895e2e922d4c22d0ddd095612a8b9c84af095c5ce425384a62e72173c00705cd096612c8b9c896b12d45d245a794da2e822d2ca6f1741168e5388ba08b43299c5d040f581ea2e62079c0f3173114962928ba68b3f1adc5cc459d845618022c6c6bb173116163588b9885db1ae45cc42df8d662e6214ac6b517310026004858c816b0bb405a8d7301ce35a46b58d750d8e35546ac8d43052a34a432c8d2a822f34a43328d2a816b161416f8d551aa6045c16f8d530b0a02d414a8d451a5a0b6c2a58283059e0aa42b582cb197e2f1c66041179a7e350c08b8294816b34a405a8d2a8b3707bc2ccc2d3054112367a2848d1e8d165e19e833f0439165643e86150d2d164e5d284b316d116466f687a51bdd106e20d821c81f303e45cc42c18f3a0b022c7c32d03121e84112458b939e274c5d9456b8ad6334a16fc2df1ab90f3e1e790068b130f3c802458585be357a141c28319fd152e2a58d0e805b00fc01683588b073c0c1c38f048af738f44148e3e8af32e9426183df081e12ca2bacf4513763d1a03ec35700fa0d622b9c7b303ce08942b7c005044115b673c88ab1ced138e7258e4d1c7a38fc7188c031c5112ae78189631e090ff64098b9c87bf2b7c2718ba2869f0d7c5e2835a85cb2e9421382e189c20b562598c1309550ab65d083070aa2110214ec9b713662eca142c34f174d083e108820f043909ce31586b084db0ff45d3425d8e2e1e3a127c13b056a06c2087c3df13762e7a06ecba1082e130422040db845216da005c25d0ada093c13682911b3609cc17082d50016043c142829d1af635a46be8d29055a036c6958d6b0cd633f206dcd031a2e03746958d291ad635a46858d0d01b61a7c5cc40dd9a4a344c6918d391a9603746b042d585aa34cc17280e71a8d0b8617280e705c2352c6b1800b1af915b60be8dc484bb37646eb856d04ba37222b6c2911b2e0be418782ef82fa370a148c2ef0ada0b7c6b1829105c235322b6cd7905be35746a98d551aee35ac5f08d6885bf0a446a48d47055a0a561408d2e85230a0416a8d3485030b7c2b6856f05220a542b582808adf0a0c680456d8a9634422b5cccf0bc233422b4ce85000e3a1a2b3cebf000a3b0228bcecd12263b3a285cf75143e3dca26acfd709aa3f621e7c3cf2006142c80043cf97420f3c801851720010f3e1e78ba68ac3408c126902485c740ac004902c85c30b5469c82e30a960a1468a42d585c2158414182d48ac3152c689417d9b7236ec0be8ba48aa73ac44778eb284a309445ce454d973a1c5c451881a8a97342c04c8d0c8a9335a46b586df0db208922a3cefd1e1e3c447818f051dee305c7774545844a08c4110454191aa265a294c70d0f29149e4b2896b044914860a98099101e094228fc7930312050c112451d974229b46358a6e82cf2e640af81670d6506263c781890f25146e1cc838f0441146645787110f1d096e12d8b9c858b2e9426f82c48a2f150428ac50b1741144e2948ba68a232e6433188a70d61143e0bc84cb0365142e5928545174d14265cc86b509de141e36082248977097c130826504420e2c25d8bb08a0b2ec4166825f04ad140e47689ae8a032e942658175095913fe5e8823a89f70984099823c89f3053c12844bb89760e341af44f783e601e227acba10986106422040b9816e02e410e44f3886210bc10e44f1973e264c635899489df2e6435a815b0d6113b618d835889d7263c5cf44cf94d22e82262c26104b1018e128825700c612fe131822089731b6c36e8bb289532a945508a9f1546089436a86d7176512967dd8aa71f79128e4f68c4c894308dc5e6823a89372e942598c150959126630586928927242c10f43b991060ee21e7d00120060f3c5948b9e891b272c4e2822487731ccc32588a7077112164198bb2890719cc35e447d9be6382223dce3d04ce38fa23cc73106e511de4d78c41135103ee07d8b9888eb1ccc4384471974a108c26f844c88df265c5cf446d8c4e0db2234c41707110e7e4768add073d11965d2842308bb1384226445b935e310c4d64457952a31bc54c44558dee1bba226c4ab174910ee7f582431fd910e63868224886f24244f644359f763ef45598ab5044903f607e8b98886728741b6442588222e8207bcb9917a603da20acb0d18cd026604c862d1731104e78f8f3084833dfc1208f80880f4034203440d983214aa205c81d1739102620b852487830f0480b440787824052202caa1153e2eca201c64d0d29100620883d887fb14b45fd852287f32a5c5d143e98d6e30d435c43e797462a4c63e8a9687c7191c30043e18a8607d429443dd91c226b21edc7cb0ddd0f665d3855f07110ef65a883bc87ab1ccc44d879f0f2d0f4e7dd84811f790f3e800855320050f2e4ab8c3912a90f06808824720250ede1db8b98876b2e642ef83b4877b1c5c40943b998ce21c21dbc6b1188a1aca1dacb99114e192c35843b38ca21a4a1d7c711043d0eb650c89ac87531e3c62c8790874f25744af8bb28747059c11243a191ce25321c4cba703ea0e221cfc94f18e625321a4c349173d0e2629f852a813302643178b9c858f105c20e82c7174d0df62938ba6866b0cd4198821c86ef2e84220844900d211f4110434186720d021bac4e109c61e3a0e2c9a5038a26aa1b9c7130f1d) (ReplayFast.packedGroup 6 0x13aa394c6270b391c9e50685c90e4b185444986928e47174c3c9813f052915565ce87170c562d441fe45158aaa1452390c97112da2eca356c6ad17391c7e43d84748e3b0f7c257430985920c245cf471b93ea280c202471987be13a44a64703919e17d237dc4cb00820d5a37ac25517d2095a378c21f0db6036a377c70f0be11bb61ef84ae88bb05c422e46eb87be137c4a646e991aa1682373c41d0dad19ce1a9882f0ce51b9630f86bf0d791b8e56e825c8dc3132c09c86e102f606c2370c4cb02720bf436a81b08dbb16fc06d46db8e7e1cf410f46d78e8212b236ac17504391b4e25486a90b8606d2368cba11766101456385a68d9b231c46d85e68d972b5c3d187928d93227445684048d7713bc14a81410d51115e22b8ba28d730b4415041c3929a25440e1851e8d6f1ce439b821e82d704b40b585b08d6b0d64605835c8d671cdc22a41e18b4a078426746b1947228ec10f46ad8c3e20942058c570bd91a9651c86a48d532a8c552822483af075c01f80fa8d4b23342fa441b895a2fc425a44198832106a21fcba10272134418382ad183a10fa351c2fb05e91a865d385430406144a34fcb9f0a8602141e643e187c22e9a346c5f30d170834105821c8d0f00e433e468589a204e40d78bed03611a0e04683cc8cfb0c1c26883568cf70ad409681b08cf300dc0c385aa8ceb196c2ce4673874e20ac1a941bd93fa0fd45cf41b9837206f42dc440f89822e9420782c48ce3130419984b08cdb3c9c79b466b9e0e3c62332cedf1de50bce76f8ef8859f0b3c17946499c86395a2b9ce431cb9159e2148e2c8ac3385c71645539c2e38ca182c3051c1105f60be8de48a9737346f2454582fa377a28bcdcd1bbd141626a85671cb1135621d85611c8910ee21485531c5d10a6214854b1c3110a618285171c150cd65fd853b173a14d4282430585e20c146fa42f182fa0bc46f042898456004c18e828882fb0ba40be8dce8063003c006822900a60cd401843db873225a44b9838f0a890be63d581df0ae508b639e8a3b045a1c4c37c83da85030a0417c42a98502356415484d51ae10ba614082e90876356a1e7c429079d142e28583ce8c8f3ee47e446459f6e3f22321cfb91f8d19067db8fc68c7f3e547d3463d9f2a3e9231dcf63062518e67a18f548c6f3d047aa46359e863d4a319cf411ea518c678f8f328c5f3c84798462d9dfe3c4a30bcf011e25181e77f8f148c073c0478a4601861a3baa145ce63051517fe732828a8bfb38ec72745fb9c72393a2c4ce3b1ca115b67088e228017002c700430f801637fa17ccd5905d10a0617c82811a610be66968d4485c7406417142efa032407a05ac0b51bd10b2e05a8de6801702d40058dea85230b2c6e840b58ada0bbc18782f9016a0a446cc456d859637522b5c2cb1ba50b8e80e82e28783403c1e043cf9ffa0f3a2b4cff90b1110a67ea84288a173f4c21443159f9e0c52189cf7106250c467b7831084833db4120850b1ef109061208f84861b3abc186430b9d5a0c2a17bceab05ed0bce75382f2851739d414542eb9ce60baa16dce7105b50b3e73682ce8acf39042b0ce2b0aa738542a5ce070a2f37c4182cddd05e305f46e542e99ade0aa20bec4d502fa0c141788d911ada0ba20bec17d1b7913566ab843b9a5a3502141ccc105050c6665f828285c70c64171856120510b8e171903086330c6421d8561204d10ee171902e885310a47f484d51fbd10a621d8ff2862b0c547f384d51fb90c5621d8ff086270c4c2858f7c862709047c443118622142c7bd431184823e1a186c30d0622154c75e43118ace3b2a186c5171db10c2e185830d0aa63aea186c5671d910c2e28b8ed685ef0bdc18585531d710c2e2b38ec685ef145c76a42f385e60bdc2a98eb685ef159c76242f38a2e3b4a145c28b05e615b474142f38ad23a42175c31505d615b474042eb8ad23a3a16dc31305b615b473f42db8ad23a32167c311059e15b473e42cf8ad23a2a165c2cb061a02d46ca82f6859705f46e042a985520c2c17982eb1b250aa60be8dbe85070b6c2a58283059e0aa4165856a883b10a45d1841d147a2e822fccfe107be3f8a2fbcf691ece17dc7b383f51ed117de4fe8b9e8977098c25d45638abe158c2818ba280c7018c5ce44f78456025c27b4127845a06040a581268beb000448788e9118514a611586070c01148e3ce852880f308ac040807889ff08ac057809700f11316130813309fe13ea22ac22d08a912e65ce8145098912a654f8aa1097212a224cc64f09310f8e11583e2858f103c1634365968a2e9c5a98b5106ca148a158c00505610d461a88ba685ab0b545d242a38cce1f3415141b58d2a30f434d40fb83662f8c0da40f781ee03ea056c231015914ae2958ba68be7148c5d3452d8a5a2e9a235c46b174517c640d8b9c8bdf205c5ce45ed90322e722f5c815173917a600388b8879b0f345cf45e78002230a121c24315e517965358ba08bc72a4c5d145cf95362e8a2e5ca951745091e1238b5c8b83001448245b995222e8a2c3ca991745093612685868b6f26545cf45b593222e7a17ac00105e916ce4c98b9e888311045d045b1845a049a1e8c3d1173d16be119872e8b5b08ac03c45ab845200c2224c449174110fe21f8ba0888b11145d0444388862e82223c447174111ce2398ba282d308cc0b4406b8006))) (q (ReplayFast.packedGroup 6 0x11ce19587f088d7098425f407788d601dc23949798e1a2b743c88c5d0f290ef61de8b9c866318a42ce431787360bec198831692eb06340068339006e25d24bbc03706ad138e72684e31c4e38c21f4c3e9173125d610e80b90b551cd62ee873512d716f406d496385021ff411241bb825a06ea41ece3d107a38fa4b0c2ab0365256e1ad8c0906b1241e26084ec892b02bc058821c8903120424a8ba304422acc483495587de2ec2016c07d005a08824a3cf4f1f863d7c7d98311126f237c7d0492d82ea242a495c6110449249e5d184e108d5121e2438aa7174519a63348667043d248e0798bd701e9247e04c89a4923728644d249198c16233410f4915922a2e822e5cba30b9e31542e5491790fa1854349490b8996242a48ac5e5189e168a485c041036113b619984ec920f000c112490591d6179a1cfca19073d240e5ce825917a60952480c12d11ff0ad411a48fd87e61bea47dc1310881140e50c850291433bbc7858f0d09563b6c33247298cba1ca240ec8a11039079e6f68def03be079c11045078d7e141a032c1b100ca06ca47ccb99052a30fc1764067846a019c11c48f786020d7a47ac5df052923ce0828107176110265d3853d0811227e5d084c105591a865d3889f08621a84279489f974e150c295852d04020c72350c31d0d41213e1aa8c1306b91f8e2a183cc8ecb08cc1124319973e213c2da41618eca0c640b0476597420c647da8647113e1d9231dc64b10e117e618c87e28bef0c643b2456b8bee18ea120c5f7048113562fc856a859f1e2c16742f78f160bda141c5f90506135472e430b8f160c2a300c78b0c010b2e2fc82ca852317e4148417d850617e40be40b58bf202d22b3c5f90506159a21dc5f9050610ea2a2c2830bf21512282c5f905061412440c2830bf2135472b43058bf20a0c18242f18bf20a0c17842e98bf20a0c17440e78bf20a0c07344298bf20a0c2148e328adb002c2b6450b8632142a1e7c319079d0c5618c83148c7f220431f463d910218f2188c5f706210c4e2fb8f65062523c64408f9091bf22047c948db8c9e194c10f48d9829e16c2015c1b1005606da468c1791749233e0c5818d043923262588bf30969210623d8e4a8a132e6407785d30a1120f6420883d0449230e5d182250d52238c1fc48c18faa1f5c4518ba30e2e06e410f86db023a097245fc2ab02f206c245ec5b518d216ca342c041056a1a1245dcf0307b63c12428c9fb10a122e62ef8add129922de45588a3173a07d419148b59c7a09fc71f48b39ad61b1c6b448b18d5228dc22b48ad946e1aa42d2489f9f863f142528fab1f5d225e7dd88691f7922562658179112312b461084ae911f06f44f6488d87020e0c5d8488b974a132c0b884b0910f021c131823c910b17ac62f83fc861f2a9c2448ba2801717e4187800b1bb60762005c2cb001522065d28f8b083a3e322fccd8d0276363a18cc5f917490a0e18c8045050521de32e86250b3921d60bc887389be12da437c5911b9100d601a84c310db04e40d8486b8e161eac3cb4869958a2b0c11248679ad604246b4416782ce161a330c65d0cc2087a3adc75b1739076e029885c837f076c0df89ae90bf2d245aa852c90bb00d42d54859837a27b242ac59f024616123a1c6c10b8a1d0c61d869490a71b0c3628bb285932e7c16488518c2a13aa427cc3d08dd21360f181d10b6921165cc82250baa142230fcb990d7e187c2cf483f91da2a7218bc31705e90fd61fa8a11173d20ee01c85aa8d23050409e869090672e6431583b683931e74386879082cf07242dc415982b2059a417cba502f220ae26184ac8f331e74385879880df01bc11048298f3a1c2c16148278f3a0892410c9a50ef626bc0af8224903b1e7c3c942a98c5626920b0cfb50c8e1d947e18fc507a63ea47d7415982c2056416f42819c7a20c471f40e78502039c154481b9dc63bda3ddcded0f7637ba40ccfbb158a3ef20eccded03b237ba40bc5d704491f863f08b9c902b0d1423b836d11ca188411248138e1a161c0d08796902326e431089aa901b3e747d747dd84ba1c5c3ee480b9bda1ecc6f748099c26386a403cb9d0e161e5c0ca840a900b2e7438585f1032a1e5a401c13904691ff671e88351c7d05ce0b981630b651fee09c84468feb17b40c783fc82cb11bc0b284ea8fe3025405647ef92a231b44a947e59bda1eac6f747e397463eac1e986411f663f0c3b247e18c4626ac0b985ec8fbf26bc0af89a48fbb04943cb47bd90421ef23ecc5df1731059e0b385b28fa7235c37f8aa50b411f465ce88230ddd1f3e2d4821e8f7f08941a288e113611ef64138bb28f733cf47a7407b80f616b23dbc0ef01aa04a428f478b9d420c24751477f89be12d23bdc8e1135e078c4ab47778ede0d144d5477386a608943b8c8e112ad1dbe62186230eb11db67d0876b9f663f0a3b4c10f04411d962858315078215a4177840705c51d8e41282248ebf386c718441b88362e923aec60d0b390e8e0af86230ac62e720e2cb990c5626ac0e283a30b3d1d6e41286230bd91d5e5cc8a250ead1d661a2822511c226ba3abcb990c56177c2c245bb8b76036a3aacb9d0e16208c2f84191834e06442f8474f8b1a310414a47438b8a1b0434c473b974a05e439bcba50986126a398cb990d7e18842cf472f974e07f4396c5430a491cae5cf88d71672) (q (ReplayFast.packedGroup 6 0xd62222c44917ce1112560c03f070a256a55dc03f09d92ade49b8fb29563243c488821e952b03fc07786a915662e842608a94955f0d2c237497787e625da06ecba1060e037236ac17b0da92ab632482ce920f088401e890695532e841838aa8955727b408c8692955314f42244a9b808a1a4a54cc30706bd1cd632a89110e692a5e20c88cf09592a5629e8307082e1122549ca8103ce04344c5426f9c7a09bc71f4a919c2611ec70d87f0951f0b4c0bc82ab016615f415047fb882e14fc3fd45e78bce087a546ca811732354c45982f0951311ac12d42e985d22a0669486591a5529f670e8e31145d29ee4d68efa94f322a45d944098a7a105c2048bfd0a591fee5d084c30ff529d63e587cd043d09de18d8277111929ce5d2857d14e10ba617480e71166355239dcba5082e15f439d49f7973e27dc23748c9974a130420b88c894e305e4537c4cb095d29b60c286b894d70d144cd89a110a924665cf8319123213c2534c3f918e2161a2aacb9d115e155236ec6550db9299e781851b1e09299616d8e471cb5298e78184971e09297e09d81b094bb0dbc1b5835a8f1727ec3c54999825e11023c5c61513310b6e3c582da859f1e2c16742eb8f160baa2ffc78b0bfd0a2e3c5828a94b713045d24a5987e62e7a323cfa917460c347d981610c8e3e742fb8f99094a3f0a29cca210385093629c824c94af2e9421184b094a307840d38224949f0a9435c476d941a1724349462f9dc63bf42a386031e3a18bc79686331e7a264c7a78641139a1db42fb4a4b974e2d92524cba1026e11fc22348099c96138c2bd8808948f154411a4a45890e0c3c110441d883a2e92329c5d90ca51e562eb879494870d342af85e294832d4431489a4947f1c343d38796947b2e9426581790959201e5ce8807188620124dec91113791f066f687c11bdd28d647089b508b528ce2ef88a7031128c678189731e0928be23d8e46945b3e5c7ce4a2b974a132c36b47578eae22bc5cc4a298a760932511c9110bba25322dccba30b7231e42f14a1f93ee24242514a1b8f86228c626871e942f175c4b9894e942b3ea42288faa89033eec7de8ab50901284e5d2865b17de11c2408c8110eb128462eb87a10f2524ce499851e941f06f44fb86fa925724ac5cf4a0b800a0892504c08701b1281e5d080dd098201a2502c23b046e0ae4047869280d301a42244a038c4e1612495c92b0691260e0438982935f2e7c4da89ae89372e942658179093510de50c843693ff099412f8bb093eb18742944149973a09840a4890292ab0fec4aa49a784c6021c4d3478b9cd20ae473340b58f1602d44f98de2816b02d46fd49f39bda37bc5fb8dda89033eec2408fbc8ca7194c36e45a18b4231e4267442783e2109c46c496f95ae25bc4a7477f921a16ea396cba7063a1cb232dc4230efd076e0bd81da88d311a45d340ad8cb6197c10f405b8c16167202bc22108d6022c026c05700b6013405649f19b92152c6fb8df903b2376c28b49ef973e27f42d948338bbe20ca35cc1ef0d7101b611d805900da0c6a4f5c04501b527a60468234935f235418c48df868a089447289ae906722bc12e47459732289441945fd8a9e09322c4c5fd0b1238f471f8e351c52300c71346e9854e1b260fe82a088f32b7423c41179732354c08b80e68c7f2e843d1879f0e8a1e741a58225157a1ba231ecb990d921aea2b5c56b0c7d0c4e189863e85ef0c4c31e42db85b60bda165c2cb1bf51e2e05a8dfc8c7f237c31f430d91be3e8a185c30b0f160c3477649df86163ba24d6c30b1dcd0c467b083108acb2d542b28b9c916303ac4d64473804211ca456c8b1174522564568ba09027204c5d14765941a277a341cb9f0aa21a0a31dc8a70c751426075850883b702c40ed4703912a2e9233cca390e05117622e8ba48ceb1f3430686748ce319c45d2442b867219e2144c00d051105be028816e862f10ac18b449792d2146c4b987648903125c24048bd917a2e7a464c8c91749279e3e386050c361672207c40f1749152e26a854a86631f1c198432386462e72442c885173927960a9871704b60b4c5ce49e381462ec24f0cba709e614924efc61513bd0bd627982f493bf235c59c899893b723b45d149d1974a0d044e7c4c1095927367af8310938f177c3c749ad935a2e824e1c4d3049926fe45181c2937b17740e149ad8d521bfc2f246f98df216a21f1c60b07c51e563d0879486470b4c19149a783fa0a9c11c441f883e108410e43318c1a0cc24cbc2a50471265605d80bd0439264e2b5863c932311ac481485d9db63b8a0b7c0b102de21724c7c4a5174526361c983971761262e178830508fa07646ed43e5899622344ad40f987ca15d45cf4055973203e45e580fc809b013402a82389313243c488898491e33d2c120c8f11eb6090237ac02100322e7423580950de9017e55d8fbc80bb1bd45ce405b80b6017c11c405780ae017411c46998d2e30bc34c48278f42209a4c2c7d70faa087a4c1c021003e0064235847287cb3d141f28f46821b35ac6b4810d11662e624c0c5070d790e5e78183971e090e4e78283931e0525fe7818c171e09124e486849292a328842ef89508ee328643b8497b973228842c245ed8bda314c2f746518ca218243e3833080b308d402c823a90a32e74713857b0fe338c4723476d91be1db225fc851173d) (ReplayFast.packedGroup 6 0x3cf25f4c08509ed1d76314875c97cf2e8c53485cf16a61482527c16d149d220644082ce891f12442478220880b222443c840497133cd45c44885973a2d44451888487870fc42a183c307d627fc11c4be58c3a1d72585cb0b178517362e6835a97c7391c2b94bbf977e29f21c5c38b08d52f8679a8f3897870d143548bc304492f7e1048af1132e08940028bd48b1b2e64077858c932f0d142788b19011e184428a8997044a001423548c5918a16da16dcb39135d0a0e14182da97bb00cc11a4bdb8a7a0c7457b4bd98d52173a30fcb990c562e8c5a8861f0b3e21543548a690b9e1c3c472850697ab13142a1805687c7189c1f148038a7e200a5e8c6331e7a264c7a78bcf939a2f367d48ba317423e5c252876a8ecb0d143b24bc7974e14f457b8bc708812f2e4dc85b6979311f42a94b4f9432288a3c5c0f1169d192659c878a8acf159c23d8648978f04bc18e4bc58bb21e3a5e1c8e511aa17025e0cb9d16a218ac45788858e2e22124f8c9f115fd2c167868b04977f2ed472340a5814a2ec25dec35312a12eee6b581111ad12ee60f387c4976f0b5c1504b679ad2044c5b3405b80b6087a5dac57b1c511f163e282ce945f042c07780ff11851be65178b9c83ab075437c4baf861a3eca5c9c969071e0b3c57187c597061922215c7c5085518be69f8dc9172611f4002862e92ff3c0c7828a31161523e647488b88d27175447c412b82561a4a450cb0512fe22825d6c94708f6391a56dc04115b52eae0e68dda975308cc11041619e9e3ca44e68f39062623c40b049dd9cbe0baa0acc9dd02b12e6e6fb8afe972f202c4b14b95889e112a5c9cd3f1b9211f44c587e50a912e461bf88f6971f0be46f748778c1a21da4b0cf0b1609186e02089608a53186c29442bd857a1aa21b7c36b06de0d3a1c5c38b13fd2e36100820304392e2e4d682db09c521de3e3887697133c8c271425397f2094a2fbcf0f0c662a6c4c98f2d0c823cf42fb4239846e2f8c11c4b8788fa38725c2c8a7138d2e0e23e85609703251c723847d116a079a56fcadf04a92dfe2b08aac96fb3ce45bdcf0b160a3ca25bcc6a907f12dde5898b75800a258a571cded1bde079c1188b16928f387457145f7928e17da5b9c2db1c3a396c571ce2710a238c45714b719e7223c25b7ce5b05b52db623e8e1d1c612dae01f838506b52d9e08a8bb094530adc514435d86be2f241ae441f974214fc09c84d1083e1102282c505059d1dae32089370ed617da5b0c8a3105121a67dd88691f791be615981b288571c5437c403780a202c42154031806e00c25aec0370b550aee15d83fb1451166e05982a70b351dfe2e8877e91f72e8429f88fa966f2cdc5988bb296b7087c33ac6270ce92b9e5738ba096b315645abc5350a5519ae332866a96ab1f143e3821e969f03541a286210865248e4918b9895672e8c4728ab288f3177c23c45b1826216c25a5cf030e423c125a1c00308d511162228ba090232894408458f858208942e9858e95672acc2f14b4191c625a44a7447791ca11da593c7d7164d2cf659f8bb29677145458c4b1b9bb62c6a595ca2113d904ae0958696965327ec3494b278c52016a592c2b9054a21c258dc54516352c7e1a2861109e11cae30a872a963b08045884b1b88fa21bc4c547ab8f5625e258cc9af12552c5e3d587b30449109e0968426962b2e644538ae4962738f413d8e3e8b1b141c28485d318821632588c12d0b6104fe091813f0f25115e38784568b7f19542df8692961f233425f4b0d95660892585c96904492c263ee822493c728644f64967807216ac1b4835a8f7b209441187bd12ce08922b4c0c70df5101e2b48406813f0d5c1ad809f13c52b264fd8646952723b44a74a8189ca2232298cba70a62156429545378a6214dc5d84a2d8a2a2ce422046478c9a28744f6462f95922a4a271cf1709c618ba2fcc4e30c8d0586271830d02c217e4516498b95922a044c54b0789c605822fbc4e30bed19ae78b866a85072a0456482828c633c5c31844139e2e104a0beca8102f9159e5408ac90acd10ee5408ac90875151654085448a0b2a04564850491032a045648880860b2a04564830485e32a0417840e79502039a23ecac908f910a65648a81085115b6564856c80172b240058e111c490f0627183c0880f138c2034b059e2e3c6a581cac91c1d2bfe5648e0c95373c5c78e45cd8b9a2a6c1af45cd941a1734349472b941a1caa575c1390a7e112a2cac61510fa165409586928b2b21f42ca8aeb03692bf62ed894c8d231a441a2822503a216da57dc34508b52be647685ce95ef2e9c2968bfd0a492bd65a989a481ef0da407b4a9b87ea2a6a579c9a100b52bc65d1870d154a29a2577c29d0bae25ba576c03906ad1d8e411876295d701141fa835695d304bc2d84ae7827214fc2204ae59732192c51287311089063e0c781a707f1291623d8e2690d3291411888688e3f29d438f4ae39c92384c2b04ae18bbe13bc0e145738ae60b6a56fc1530f1d2b6e26881b0948f04c45234ad99732288447a4ad78c4a2ac2569c4ef0a7127de46b89f686ab13441aa4ad192fe3bba271c4e3174640245a9900a89c740242b2900a84ff38dc271427b84fe09ec1104acf973e27ec2d94ac99c0607dc7024841974a132c20d47db973a38a471a884083ef1f6c0fb8b9c958b107436b4ac3807e)))) (q (q (ReplayFast.packedGroup 6 0x2e940cc849f09962da41ef8fcb127a29545ce8e2911ee138c0eb84e709b6372420e842f0862105c7fb803f1ca63bbc5d188ed0aea129448981cd03822bc40e580fb07c600e4020854b09e634fc7ab8b9d03ea3cd476d8dc9052202d47098e1f1c5238d423d8e4b13ba26b400585890c023bec3018ff70996077c60b8a8d1e46025c1e1825b06ba28a425d44e39db6372414880b51c26387c71a847b1c9610742178431082e3fdc01f8e5313ba26b400585890c023bbc77d8603174623b42ba89130996376c5788de307c6145c7ab81de87c7039c1f18a251aa90f8e07382e91aaa34fc2ef8041069e0ad41f1894e83bf11ec7fb8f971c262bfc5488b6f1dc6151c77b86311e6a18cc4c98bcd139a3d3c79e81df17ed0f8e03283da83bf25845828f031e0a25fc332838f04622ee201fc1f509960a945538b99007e075c4ec886110ae0f8c558870915ca03bc0028bd5132d00fe0fa82a5154e354c0738b99144a3bbc76d8dc9052202d40058e131c3e162471a847b1c9618045d188ed0aea12944898ddb15e2378c2ef894f0a2e2bfc54882eb135a3bec0ef8b99114e2bc451282a503ea132c26283db162a192c398835d06b603bc4fe803f17bd077e7918f351eae180c7cb8fa909c6104c2b986330ac2264c23e8bcd1bda37bc4e681df1e9e22ec5cb8f3c91ef3b6c6e48291016a002c7098e1f0b1229547148e35173a11ec725860103ea15d47fb8ba50332105c7cb849f086210bc20e893d174612947d489131f96132c1ef8b6909d22dac1b7836b11ee376c69f835d1e462bc46f182e913fa145c57f8a9105d626b45758e5316de3d5c79a84e295d70a944cb80ef162a2a9e4ca859894ab24f45d18ba507be1c5c0dc4a5383fa0a944ca8bb691ef07d42658b6b09ca13641e188f706ba0d5c51482af150200e42ac86a091ef07d45ea837f078623da0cccb651b920a445b48ba5122621046ed8de3016a002c7098e1f0b123b6c51e8e530782132c256817b0a0224f47e583df0aea30145ce8e2903ea11ec71a872d1e6a392c79189dd135a06647778efb17463c8c79a85751fee12942658edb18ee24445298f57182d294e5d188ed08d22bac1a68aa7134a172c3588a5314aa051c4fd84ea982f180c20986331f523e5c271899316de2f3454889cd17363d3c6f68def0fca3cf40ef8b0311763c3a60acba308d22bac1a68aa70b96303e3588a5314aa17e630584ea83333b6c23d8dc9052202d47098e1f1c6a392c4ee89ad1fee378c00585890782132c2c1836f14ba185c69f819908260ba46f686330a2e2e6c23e8a910ac22dbc5568ee305e6151c4b08b031e523cf479c8f4f1e960c4418985f91eae0902602cba30e2e06e249ecb651db62da44898ba50e06394c1ef8fcb1842138426586d709be3bbc256817b180a2e7423d8dc9052202d47098e1f1c5238d472589dd135a002c2c483c11df6180c0fa855f0aea376c6f184dd09ae3fdc23486a10a563cd47cb8f230a2a14ec7ab84130c66264c791857513f626bc495897517362a445b78ee30a8e3bdc5818f3d1e9e273449b8b071f3a09047a58f391e5225847818f0512fe09dc24b89331466303c45b46f38e221bcc49e878e981f02545cc4c05981e2fe6451890f1222261463b86570c9e21c45b18b5f043e2fe443c817f0f1e175c49c845b180a0d12607c8a3121e24444c28c770de6193c55846f38e221e3c2d485d70de530365cc8ba315e22874534858d0e621aa2603c51708fa29f209fc13f04491d562058c430ea92af655e822490a321445b74c058f520a723d3c7a70f522eca231c46308b217ca440cc230a490a065568281116a22046b58d690a9204440028b12980721f431d4c01855605b45db4bad81ce145a57dc6210d791bce379893915f52e5e7878b02930337b46f787e503ce355417c80050bbe2894310864b114e26025c0cbad1702391c23e8005172d2c762308b1c82c33bec78786310c6605825abc55716ad0d9e5cc85df115e1d120b0cef71606258479e816081ef0d9c07b4b8f845a2e3a5ffca19143d06e65d18b5111da16e2035cba316a20cc40dc821e809f013c0354bfd9c26386c2a98bac97f3228c4878ab10db61c443cb4b8f8d4a19a21c8cf3f1e9d0cee106833a871719a419841dd83ba0b9a13bc9ff07220e2a13ac27704ea22325c4c021012a018a19dcb9d05b20cea593c90304aa02641da492b81e20354495464f8c9e2c9a440cdc9155a22043fe8a9b971e37b24bacded162e37ba2d7c6ff0b5d1d2618e8b888c7f174c3c941358e9204d431f45ff8022003c4ba430b8bfe0c2a145c28b061518062ff860087830a2c30042ef87820bba318ca9b0c612fde54d8f2e96072a6c79642cb85962c0a05ac0b516050bae73082ea95ff37e457f4a7d94fa2e725e3cbc717411a463488b9e952f2a5c5d24bdb97b62e9a5accb59174d2a3e1048a8e881310245d34a7194e22e92329c73f0ca5196e32d8ba4977f10742c084b2916303c44584473803e11ca215ca3b085500c605880308e571cac5cf46dd921a1b72534ca6917451fee3fd8ba0928f1f5451d87150d65159e5df8946859f159c1674bf3973a1f5c31488a3077929f671487db14fa2e2e72f8e5b05d62e2a51fc89b147d17462e982948b7717442dd4bf1810213fa384cba3154a1c245344bed8a7e14925f5cf4f1e6a) (q (ReplayFast.packedGroup 6 0x13409984a089eb2e8409c84f4985f2da45b28af6985b2e942be8a3c9857386c3ed8e37101130a60a9871704a103de5d18add01ed309e30a89fb0d2d159e18383d688530ba426a8de3173638742148567050517262e48acd0ec115a67cb856898471f342ce4a298a862da45b2852a897b12f4257443b887628a247fc08111fd219e5cc8d5510ce1512416c82d0ce500d615a803495eb23b457a4bfd91da28944a64b9397262e92522ca010cae10da2b9cba70afa1cba141c2e909aa378c5cd851708fa2ff4709843b050629142b94875899621d225bc8cf0b3511fe36a84cb096d04de09b847f088530865ef804c91ff04e447f406980d211022d5c0b10b55071650e81c48def104c31942bb8ae20aea267cba10dee28ec267427586fe0e1413a4855971a1cb20e2c85503891b460ed821c87ff0ccc2748b69180d0cc65d086d1165a0cc213cc6130fe509d613c827485c7184c17140098aba0ffc004479b904e1e6a60fc819163e225a5f2cb8d17d911de1a284770449092e14a84ef05790136235804d04410916122824b04750b7e1768c4b05bd0cbe16c832e96fb09045be8f4a846f098c11b4b8b8c022e2a198cba1122a2a84368426984d2223213ec6670661061e0c38be484f309f413c822096af108c5ab4c1d973a0b643f846d39f960c522f7c6d30952184434c45eb8bd617bc6328b9c80bf017c7dd4c1b96720b2260bc62b068a23945a889b0982b07dc0fe8870809b021c02646d197421b445658ba10da22ccc2674a9f8c4e26923e7c7cf15610af654f8aa10579301e0b88a6e980b080410185968fe32e742af815104a1131e70d87f116dd0aee26382ba9803152c2c88b9a97f322941394bd18afa02cc5e84bdf84c22f7a5f2c18104392f7e09b84a097a3061416b86e8979f105c25a44639f52118c7d546079dde18b43038f031e0a28c477d8969135a258c247ce4705d509ee4188a0b04f504466b58d69022204342478a8c87f3173c62b83f8979703ac37f82e2913322642f84bc5974e2d921efc3df17492ee678786308c3f187c5cc4bb789563b6a5dac4170e6d242e15a890a9727105c4e84b81973a2e8c38b87dd02cf0ff42f8815d02cd2dd63fe8b6b916a2a6a3dec9650f7906664518b990cc6177c28c819911ed22fe2618139117d077e40481df10162e6a5b3c53f03fa1492595cba5068228f2589ce131c4e2e7457f875f1701077e7258b7503bd1ec61a287b1053921b65d28af916ca2e9a2c3c9130e05064615a886c82cf161c0b3819104491f663ec897a85032e646aa82808897130c09c85510895077e7258809116a077a4d5c96300062c4a4d4c9ab18da26a258ac87d0cae0f8a57cc03f1742105c2618ae695d727ec32b89e295cb27ec0524ad38f661e42385cb9d11461f0c385461f944a187a553cff715ee14fc5e64a8d96ce35aa53eca330a0d29564768a25117128a62b98bb50505265e2ef84ee92cf229c39e86db015a280a49ec6d509591636075858c86233d2c188493981663002495c8790d2d23de5cc88a714422b4a411c8a717891fbe3868344847f091411f477393be3bea3aac2cd05cd0afe10684fe849b0afc126470b973a1c2c411875486a70d4c3b985d70fdd1f3e11584f28edf1b6c3e746f3899612b2205cc43081500fe5ff803e8b2b18445e542819c4e2e747098ddb1b9234fc17485170501109e0ba84268ad32fdc3188bd089c7264c5e742818c5e158414040a58c9a2caa050c0a10149097636d825d043d127e1058350885708341a8425d8bba228c12e42ef80ca0882171c7c30ec61fca16dc5d7129900fe32b89fb007e278a0c7c515164214920bbcba3168a2be208cc2ef05c503de5d18717037100fe0bb8ba505b6308424f841d007e2ce448984cb07be185443e865713f6046402086fb11fa0d3c2b480cf01ae12fc190890b03660194466813b031e30845d1849f1226132c1ef84e912ce03dc18d84f3114e08c4116822b162e087c36d84e2831f244463b8a750fe605cc0c7411993f6195c01f887d0c2a2e9416d8c21083a244c26583df122e16542e68119121e29d432b842a831f2e8c476818f16160f6c4a7812302421a72271c11d0f2510ae5d1822d15e22ac45f28b0a82ef2e9416d8c21007e0f7c5ce8ba3071606e40bb842a89b71c5455842db85b62d92227c70d0bc50f8e3e188a310e10b6e5b48ba5122628f47298edb07c611ec6e48291016a002c1ef8501099612b40bd81f51082113c6028e290bf60f0401f8ba3045a3cd43968ddb1bc63f2c4768911121e2e3c5588a750cea2f946aa80e70a2e2bfc7108ba3094a3ea42ba8f231fee394c4fd82db182a25d47cb847d1eae29f2227cb69174a244c28084cb095a05ec1f181f51e6a1cb423d8ff71b920a444208ddb147a1b5c729803f1f963b6c05a800b0abe0f642958f97044e3d5c4888c77121e29d4227890f122229d41ef88a307162fe4379444f9c5217ec1e085751e460a446f18e53167202d443e89fb05b62c9c31d892b12ea113c2338d5517363eec7d580e71c42301a1f1cb69174a244c4208b9d114600fc3e184cb0dae0f7c40383e3180912ee47285b887c7228c63b838b0e220dd42eb89390ede0d141d6438b921e0e2c55843c3807213ca01fc03f16c90d7676d8961160a3c0c7828b930cc9077e0f38b9a83332e6456b897a807f) (ReplayFast.packedGroup 6 0x1cb42a1812d047505de0128ba1051e0a7c0bb851507ce060c5b243e7974623b4552870d15ba24641f38c3282ef05dc0c18b6482ef0a3c012829f053605dc2d34183852e0a7c147854f173e2bac2c3417797422e8c55280f101d62d1451b88ad02ee060c5d28b811129169e2d38ba311da00945d08aa5051e0a7c14b8ba715ba1c345788a43147610345588aeb173d169e5d188ed004a2e845b285a712332e8c38685cc8b4f02ac065828f004a2e8414f82970cb215942068b9f13f624644308af28a9f2e9c2af840c82d7153c4e1414b829605aa147c28f052e00945d28b9518a219645d0841d08462e6445385a717451b7636e88c9843e124c4644c5d84521a82628cba716c91e363c6878714d12e565d280bd017613cc5d38b6495d32bc4112461f973e02342a18c428b4f16345cc8a1d0e621aa456e861f15d22e722d1c5a318a2169a3b0c7010ec12ba65d18add0fb223b45f34adb974e2d923a7c8a70b191ca63a78b98804b00945b28ba7082e2e922d8c8cb1e8d04be09c8ada804b0a7c14d82970cb21ca4489802518ba2e6405d8b65174a0cdc6098ae905aa0f7c4e88ba7060e103429e85650b620b544e88ba5025d16c65d188ed11f616e40a985b095d32e7c4fd89e288932e8c227870d0b9a1122097cae9025e2e5262ecb650e520a7c14d82970cb2317247bc5df11ed317662e83331749317648982d510c2215c63083df144210342b2877b18ba2e743f0862b0fea317a630cac9173d317e11285070baa1af262ecba70abe29545d14c5b87be12ca34ac3f3008219f21fac35f07ea0d6c022834f0d291ca614f829b139d1bbe304872880b32e7441886ee8057016401549cf939e2e9262cc3df089921ce2118872827f28cc09f4c579732229c33187d898ab02ac05f8c4f956228644a6468d8aca2d143468ba68327064c0ca87f29897132c1998ac097cb13bc14a81410449074e26581d301f5120e50e87290c4e120a27acba105fa13d20d9c03917ca00b40d94c45921e0e5241dc615071917c60bd8339107505762f8815d07f930e65d2817900912f3e5d284c1179d2ad62e987a10659113e55a844e98672e9c2b28b510a5608245ce49b18c4626e44d84c1f97462d4447685e286e318ac5a883708b3f2e643158a1d114a198c2cf43f987f22e8a3a4cf570e91301e10f88e70bcd2fe647089a48007123400182ec970313341ef84b296930d1447083a090e7132c43949058aca2d2420643bd973a0ef43118b510e2e201c3ee82250d52239454e4873866621ca2d6cb9d16a22e02048c08d120901fe03f80910b592ba610e841915d1276e48989090c73132c020807c84ab0264315825489c73e5c79f863913b6138a129c25304a1036e4a6895901b60e1c62240f386f60de40794881974e220428940c7818e34fa364c2a50d912fd6451847497e315945a8846917392fb65d284e1084612ca343c5df15ba0dca30cc3390d0d167630286190b3904de5d08a49181604da5a9cbed174d15962b28b53174529e639982c1147e29e24f7c9ef06120d5a5f2c03900c92abe23d87fd17392a9e5cc864d143a0fa2165c2cb1bda02d41488dc917ea37ba529caaf173d10ee5538ba6850710ec141476f817e1dba214c16d14a50c16182842888b70c1422d4bcb983e2e7a4b3cbe5174d24ce0858bca9263259c5cc482d926224ca10dc21b10592d5e6198ba4919328e44644137826e2e824fbcb57174d23665fc8b9887ef301c5d2424d87ee0932215c42b174d127e24f8ba68b2b16545cf488b93ee2e7a216c42d04162362206cba7081a17ca2f6c5ed1739105620a8ba6906b0e7461c407b815e01ea205c88b17490cfe5ce840b0be10b7e16f8b9884f720d413d41f383e62fc20edc33f03b50bb61768f44980330044f84bef803a00640f3492b8046007c0f34579808219ea0dbc6c31255012656e8579174500ae223802b036d00be01780490471172e354822511ca172a156cba102721344156444d974a11345f784b49887310c5cf4b01910604aa1a6c1f7069a2c042f941bf837e0892154cb5105512cce119848c965b2cb45998bb29893233c2264a5b9226296c20d45519226210217fcba10aa22e8417f84f48ed302140f9823484c323b438c416984c2074c0b442ed9e8e03e43b4406f9732141c112862105d900ae015806e988b01141ac4683973e0c1c3414c4385f60f3261fc4cb12b530f60fa89ff047504262c281090d79186e265861a95132a245ce4181974a060421882d498772e94260841708350bd617a821c9873020c15f4bbd883a0b5254cc4c115312d1e5b484b493d3244c0524275863609d4045c08b0471276e5f08f50939314545918af6938324245de491f854e150c0fe89e8920b07f42a18066919727044e48bb29193232c48247c987be23223a1ca010e850d865d387c9168e0d822e6cba315ba16e21bbcba104420c0c1bb445b88522dba1d0ca1908b503f648f80fc872b28641d040f59e9a0902014c4e113b5009e014802701e90dc650e8370871b0d3c2e6427784c2098c13b838d072a088255dc4cb0032006c55d46d1856a27a22cbc5970da1222e2748333111501ee048807a93332e84261847393322e82138c47304d609c45d848a9913622a414e4c37942e0d12557c29d155d0abe157823a98671384445476f8e261dba618c2b508d6))) (q (q (ReplayFast.packedGroup 6 0x7d44768f3505d60c2c5b789df0c06104c2a184c500ae3f2c7d48f571fee1f7c1438edb14c63b8c2a38b0305da2e9c2a181f50812105c1ce80bd17250bb65d08f9709c612947948b8b12c20bb477b8c4b1ddd06ce234840d07c21a845d08f97086229141ce84a51db60d042658b8b03660e947a244f993f6029448984cb0959075e5d381f50846153c5cf89fb0946244c37941d5974e07d41698179004a0a820e9cb9d0abe13e2050cba509962e745b98e531c5205bc43e8a9116de220c6e48291016a38843ed89dd13be11ec709856d0bf60c2c3018ba5174e0ae45c08edb00820aec771864702e2074c0eb81d50ad22e740fa8f031e0a0e5c1c7851b009a260c37a855d014115a62a380411eae2e945d3868505b605c40e981d71dde0bb477b896116d23f2c5d38ff717da3cd42b44647974a220c5d381f50cde19fc3478689114e28243138b691092191c3438ba30abe108c514852b0a2a2dfa323cab10c8d2e06337828696ff2e945d3890d13d21132486cb9f121a2be25b9cb9d174e2a3c5d2461f87e6187a0b7c16f11063722599c103007700ec06c4abf8bbe22bc56b4a098bbe2afa486c30909d5194e48686529197040450441ff915e07fa3dac49501b11ebe36a84ae8dcb22bc372446595ba2e8a0ffc5df14421b920b7cba5143a30041748d3f0cde1a3c34480e71aa60a444f6891316d207fc0b782e91a7e1a3c3378a1d03fe19fc34480e71aa60ae443e88a716ca2d8c5d384651bda37bc3da87af10161f944958bef0c4218ac1128a9b173a00144c181f5009a2f544658b3288cb177c35e416f9736378c6ed81710aa205bc20e887916ca211c5b18ba708ca105c2798ba31742080c2aa82d9106a025c0f98b9f09e214344d9829d1852101456a8a68966714542d94b1b9bb616444df4b1798562772528c7db101238d42cd8e268a3b294428e440b8cae2ca214dc29b17450df62898c2506f90b6e5d282db184a102a589c09907590a1634582849613135c26e8bb080af0064010805695bf054c2b285b8932b2c6c2b0491b821603c458b418395622b744768a190306301a2f3c8eb0bcd23d659982ec906723b456e8a228b6316c47a2469f91da246a317cb9f073a1a7a30bc53f082214aa301c6030c2e2b4477d454d91ea2e6225dcba316a212ec0bb45178aca1532242c5df15ba1cf436d847d944223a4558894c85272b744194217842e07d45ce4217890a372410b8d3f05d227c44ca847d042e34fc17481f7090a0a4c3a08e5316de37242a58c0303ea2c4c28b8ddb02e22e9223ecd550c5e145c6ed81711749085e2428ba502f205c43a082171aaa177c45181f70cc62884438862b0cfe1af210bcddb1b92039c4f88517132a11f45f7880b162a085a55cc2e90a2d19ce33985b68a33177c28c8a2115722b7a579c2fb11f92b7e2ef88af0dca070a56bc62b157f289435e4ab995ae1af2516c3090b6d287e5d284cb17d9257e43e8615167224ca242ca1f12be12145d2495f974a132c2568b688ce70c245164485866e0ce45c6421b92be257410d84850ce512c65d284cb096117de4d6862d1df6104c2fb48d39742234c55185a2943f287c5d084171749287e5d2842301ee07d45ce46f98df22dba4e3c1fd03ea0f8c5ce42179c2607f40fa8e1b1ca62e747138e3116de2ddc7234215842a085c0d849c3821a2eec5d48548937f378c5cd45a38b462e824cac1fd03ea394c5b94977867225da4abc05d15bd24c61ef84e10e661e4a201c507080516862d08ba092330f7c53848dd87be271a456c8a708e9225650c88e71349207e71482ce902f237446385e68feb27ec4f147e19c6a392a3cdcab9157e2eca397cbbb16ed1c1e58d8b7e8d3b2e9c104854e84e72e6445782728cb337b46f787af0f6a2eca2fec7330f3502de05b80b90682174617d86fa8b4f185434e445992260ccc45c43e787ce2e9221bc6a915390b6e16d8ba487cf0ccc53942db89d20ccc1fb42bd87e217f214fc41d07be11642e7429b8d520fe2125c24b17310a5e5cc86a9057a1742147c40d143e2e7a122cb9901de17545f2894e80b32e6450e88a714aa1f642ef8911121e189c4988687043d00965b28025173a0164147829f05360a5c16d854f173e091216dc3e7081a159416a83df1746126c51e8913143223b416d882087cf2e7c122ca3d12262baa0e2c4c509962aec5c882208307177406d40bd962204b41224025943200945cf89fb051e0a7c2518913147900965d286590306009414b829f051e241402c829b16ca2e9c20681c5017a265418e833705aa0b9622f86a2850f280421b4183804a0a7c2c3886305360a7c1478025050e28640c18297120a218402c82d505ca0f7c45187e10ef6205c4df4287974a009426f829f051e0a6c16a423b97460f7c27485e311ca1b6c5844025804a03dc5d041298252255a0c1cb65030507165cc88a50c5607120c1c297053e0a3c2a78905004a2e8414d818307be0b520c1cba311da28642dc880f134905de11287630c46207a02cc861052e05dc5ce829f051e060c5cf890505360a1c431885716ca1fd45d3862b173202f402c872f063a0b54172823a80b32e8c02c4183974a05dc5ce828f004a2e8414f829b0cb20b541ef886110c6215c32789fb100e278c2708ab10e0e06e202ccb9d120a01643e8818284770f7c4034183974e) (ReplayFast.packedGroup 6 0x45e58b828a814b045c6e48291016a075408b8dc9052202d402080a50782180472982ab02ce045c05283c11ca60aac3008dc9052201040978ba502f2132c4858215045e077c4f880e71aaa354c05989390c9607fc1508ddb01ca378c06c8b9b07e6202c3f2897516922e7a0efc1791146372414880b51c4229445cc85df0e89059e7098e1f185627c40738d551aa62e940bc850f12162da40b38e271c6a392c0ef8e3d1bc6084c49c8dda83ab2e7444483c10c021f6c7298ba51b920a4405a8e2113e2039c6a981790b362da20b3c1790166177c45182ab0b320814103834114e21c0c0e08ba30dc6218a097cba51ca615f45b28ba6814b045c6e48291016a211c2bd89f102ce372414880b5108e27c40738d5502de002c2c48e1f056a384c2bd80410c961f0c5b48ba507c61bcc265873d025e08545d08b65014a2e7c0eb80f682cf039c6a98b690b3605e45d24117822e02d416584d51bb6039c6aa81d5022e059a0eace5311fe0f044418733114e192c4388b6907722e9c2ef8735174a05c450f8ba315ba07543ea87d708fa26120eacadd114e177c5ce8e2908f617ec5fe856d121e1c7c7094167816a13540738d530596376c5b28ba717a22e9208bc00b02ce21dc08b8877120218041498877174a07541ba8b65174d0a4e7138809101e2e9208bcb9d1112180447d8e2116ca2e9c08b8ba482cf387c2c483c10c0230ac35588fb1ca62e940b38d5317a20a4a355cba716c9059e5d281171c4e38d472588fb1c7e15f407384d511422c6c4518b9918ae061450f84cb0bbe1fdc3ff88011746009456e86ab0dd2059c0e68bbe822f0dd408b487381ce1352407c80f10e62f445d38b6490e721943ab480f96361354073829316ca2e9a149cb690e6635541498ba30c96177c0bc88a310e6108c38182d5122628741ef81ff03850dd60c282a70afa009435c41d58e662d945d38a2705262e8c5d3857d0846177c4518375174e15f415381d486eb315c407837512d1289e5cc8a8e822f2c6c547811709a925a60bc84cb0965240643b88470af60a9c5b28ba7174a15f45478d5301ce009426a8a6d163521de72983c11112286c70940a590ee27ec55880a491ff02d4165829109aa376c6e480e71aaa0ee416d8ba691f72e74714847b0fc10226080808901b122865e88ddb1bc6077c5478e271c692266181834e911338a45ce800b08f617ea434c0990d8e2a9a423c00b1c421622404ce211c6a2022421c32b01b115ee7138b9d001617ec2c4857b1c26387a3d7c78b08ed1a1e39e88a70d0d1e5626587ae868f2b743ca406986360d1c03448318e821cda410c1f517bd207e40f8b9c902704a441047b395ba28441608224853302342a1876881fb0a6451380fc8ed308044804421884223ea368c015001a2e3447f403b8da20ad40998221065600ea2b7c10d177615bc2a4474995ba0972391c30915f11bd636d8c028de705e43a0863a8dbb244c4f646af883612d436b83df0fb91ab650e84a28d5703bc06a88a30e2e17f2177c30109960bba347c6631159075e0eb8ba68d1331344384685973217644538728825304a44a6435392120d4a341cb9d0f862294356466f9bda37bc5f787b310d1199645089608cbb2e942be8c488a5f150c5b484230a5d12de2be84b68c8f25845828ad10cc9019e04680668c3f187c5cf4625973e0fcc3414581973e187c5c6456994b2310a2a3cb9910261c8c112451b9732197431287d889f30a94287441f9742005420f44e39742080c5c6841f85fa107a1d3cba502e22fb210dcb9d043622641d344bd9f2e3e745b48b06894f10c45884483856a13ea21dc4190e6d0bb632b8916857b28446298794857320d4279426781762fa20cec565168a10320b0c1190b0102866b58d69021a1b6453140579062099c5ce402f96d22e94265816f014234fc17484d5016a38843ed8e29173a21f454882eb1096394c5b789df1092210c4238f351eae002c2c4830b174e07d462382b900ae05c40ba817b0bbe120c0b0854303f21a8415e872d063a2e8c2ae841709e6129c3438ba117d21da436e802f033a0bb20b0cfcb174a180c5d381f51fee2e7c7918575159227ec5ff8ab11db61a1c7718ba31f56157c30b829f06a22e847cb8eef0e9205845188bca874b3f2c5d28ba703ea3fdc1a88bcd082e10ea176c27712b50a7e5d28333142507e65d38b6903ea153c2118ba483af108c2a741b389b212f202bcb9d143a075c7d48ba31eae0ae443e81d51ca62e9c0fa8e2902de2a4444180a11a7e0ba426a80b51c421f6c00585891fee3f2c02b8b9d143a075c5d1888910f2311c5d389fb0366159457a86ab0d5e189c4f188ed16c621244898ab10a061a1c265829d0aa20b6c1fb871d129e07e414f41b3973a28740eb8ba3174e220c27c843103662e9c1f0839d07620d0457c8a6e836706cc4fd8c47174e02944a188471086212416d868709062ac20d9ceef188e1fd40508d3f05d2135405a800b02de38842c487db1c522e7443e8a9105d60c2c15c81d51ca62dbc4ef86031e46104c50e81d708d23e5c4fd8fcb1eae2e9c0fa88831fee244c4848edb09963b8c2ba84af0a8e3bdc421884915f22c0c18486350b2a264c5e689cd1e9e3cfc79489611e063c1453189690dea20b202bcb9f1e4a150c26280571e6a06cc0eb887d0572311c2b28ba3174e)) (q (ReplayFast.packedGroup 6 0x2e8c34488f7083a23fc5a88b9d05a2240a1fccb690bae1e242398b9d0f862e8c5a887d10eb62e940b88b9f044a2a541fc85e901ee2e822f4c8ed082e130452d8c5b02bd0ae601b82b88bbb0b4401282a088e72da441c8a19173e195c5d1878910fa1e1c3ba85dd0f022d9456e85d710e22d8c5af87cb0f9a11cc55886b115e227b453488c3095217a438d4839974a15f40128a4e8bd320e42f4421984322cf248bc92f122d24f67928b968ebb25843ae4279973e0fcc04182788fc71dcc3f149399dc60e62271cba109c62d4a481c0250d911f1e5c387c692032e1c5e448ff97461f7c5ec44d19c361342359c1230d6523de32b87f50aa120ae27483f687331d141cc43f9974a252c4a284e9177a0fe2170cba508460b82253cba5082e20aa090c1230242129a30cc4e114ad102e020804508150e4e5d083070c320e4a474c41d10811ace090869a879b28ec3594279973e0c1c29e83cc82e72e7c0b9827891330d044044889973a00645c44035843a1b5401a4851914e1532423c41708462de45d04817868a2c4a3e2cb9d1c5211ec3e2400380063e72400c53f18411f8e2c18b96898f11ec263455b8b222e1c2c88e530ab6286c4288e290f8f38c43b7c47b14c9156e70981548aaf156c2ab8bb08dd323a4094443b956a11da197c08d0fc5004e1978b9c801f2e94009800f02ea10ea2f1c8ab1146095a2d3cee30dd1129e43e85a68197032c05f86b1094d163e3998b608553289415442f39dca0bca296c4c315cd145e0de89ec897b15845c1810d153504fe5cc85df027e15321cbcbb9072e18c2233caf70a4a14b40fb8516885b088c58d8dc88117098c04544199bb61f1a1cccb970ede0e5e5688ef68727087420c899885d31304174438f86fe226219ac179054a0a82174c37f06060d6a147c8a70e66163a129cba10e022cd456585a081bb04ec3808ba10a7a0372120cba30bc60a2c586422385d22e6c57f89f31571074e315881682bf286440941578aca157c2e7415597922994371814f88f6203a001c24100063d2a08dcb991aa622cc2a2406396d223dc5428a7f00c62d3c35840639112211c51b8ba7029e018c0fa8bf280c70554729811b1c2615b447b8eef11123d5c42380991f9628dc7fb8ba7083a376c1658589143218a45f986271c5223ec2af854f08f60e246aa89dd0a560a3c5cf8f231f2e1f1c1858edb0aea386c53d86f31c62104c5328ee31dee1dbc31a89931e6a3cf47a789cd126e12f41208f4b1e723ca44b08f031e0a0e4c1cb8399071e0cd416e806282ab23dc5d28a37174e2a1453f81fd169e2a0c3588801174e1a7c2be822b08460264313862917320b4c0e98b2a829f02645d38629173a07d460e411b82be088c20e8b69023628ac51b8ba7173a157c423814f02aa055c04c844d08ce21f443888ab04a5088e4238629029d057e0af88470c52053a0afca37174e2e942be88471112026420e8b9d0abe0b4c1048257044e14aa0a7c8f7150a29fc5a786b0823728dc08d8b9f029e2e740fc414f91ee211c5428a7f0c522d3c358411b91ee211c51b8ba7150a29fc08d855f173a18a45a786b0823729fc542884711ee2e9419c83370236244c51b8ba713c62da44fc8b8d174a304c51b8ba7074e28dc20e852b1506211c47b850302be2e9453f8a85088e286446f89b713660cdc19c888901322e9c5438b4f0d6208ac520821d173a074c5b1814f11561e9c48187970e82088c216411b82aa1ac408d8c5491ef2da45d284df083a11341998ba488eb220c23a47b1936e1e9c3d848a18416074a444ca8515062e6444482130d6122264448b6890471cfc41148899732211c6208a7f150a2e945cc888914761074450833308992376345854e914302ac5588afc9113137c5108a2290ef00941504617863a14ba2c5c58b104d09ae30b87da812b0b34135809504ad1a765d3857d0d3914be2af81f50a5d211e541869e902f28944d247bd8f7a1d8a1a9ca1906a5203e7138b82901320245d243fd973a228c1fe4809899624f2400cb9d0c521a7a223c913066628640944443888e302c22147ff973a38a423d84d19c62123a0ffcb990cc607fa239cba1174a2e9c20b84d10a7a0c1c2048473178e0e740bd8b928faf2e9c0fa8ba5106a13cc280872c81cf039c5cd8aff13e62eb23e3c8731bc62bfc58d8dc917591e562a58b870b22372208bc56d022d04be2fd86170b121f6c097423b89be08ea28cc64d0a3105f6439817c8edf3c44581475d9e222fda318cf110c61180e4ef86028e8b277c77e46f3935a180a374c9ad1df90bae72482ea8dc739245b742cb8596387a355c2cb1c41002e165800a816b02d470f4617816a38822fdc0b50015154e4c585528ac3262c2b0454b93163872174c2e90a95135617484d481cf039c2a545ad902e087a2bdc5ad174511f63ca8ba480d30d0c0344285850a2e9a21dc43b17490346068847c848b03ac122425d8fae1f5412e43059562301a141c3050505129e068876e836706cc5d2444f82ea129a20fcbb517490df627088dc86eb185c5d3436182162d22149cb4518650a2e2278ba2845f0df45d342158022107a0a5c1f10295084e50e8a9e840f1f1c3ae4205814a3b6c6268a19121228044f6413f89de04fa0ffc8f71731077e37788c883ab1ccc413876082cf28dc1b041178b12045a097c9dd0515) (ReplayFast.packedGroup 6 0x376c5f18b6b0505224621788ce90bb2a6c335c7c50cd5211e5dd86df11e91a6e0a0869a80073f0c25280028c8f1f3c423864710de0f6a42ccae11731215631e8645094a3eaa428c3d3131d211e3b787ce8a972e945cf8ba10a960ab241dcab102bd1f8e38b8add0bbe22bc1d447db8bae2b4a3e7ce271c622e745328b7502a910b626a842c87cb01041f247cb8d561f6a3e0ca1d182d12ae5a884aa8acf3eac5d18f3506621ee44e683131e523ce42b347718f7a1dc2376c18505c10f764da83dc895723b450c89b0872f2ee41cb84ab10b9159e37688f11f2e2ebc1e985668eb7101c0b046ed9e6a3eac79c8619139a2adc32280030eb5159e32086ec80073eac5d18fc31f8a3eec7de88191f5e122400142618a7a159a093c127174209845d2854a8f632da439b426196ca2e9c0938ba1174a05c42618a1916d20fe452d826109650aa647682a88eeb3f0c285831596d23f2c18a476b83b226fa3adc50b062905f60ec817c8e1318cc3dc89930ed51bb62858fc3062b046418a84068d6f191431e83d31f5118de7ce86368c873bbc3168bb70de50c3618686428ccb0c347da463d926e190a31bc9371f69186679f8f508bf73cf431b45898bf61622005c00b0b1115b62b685888a173fdc28543cf9fee0f3a203cff7080d179e5b28ba68ba3107442344e38bce087a0f8c4e3174d075643d81d4817b07c405e421981aa08622e7c855174d16a64d987b08aa718645d2452d8a5a2e822a5c41714950cbe4288b9881a30cbc5cf40cd819a0342126c571049910862108ba0812b02545ce444388862e8227fc8911749113e4508b9c87b70b8c2a9438b8402113a1b0c0ef06c10cee3a086ec86631f8c49f42e38446152a16fc8a50c96175215cc3db129d094e46d87c082fb05f45cd421b882618d210cc0ff05c5049e5b28ba7024e094c10d82db04322e6450e8ba502e22d945d38b69189a2d7c48488ed06c61c644ae863d05bd086e5b28ba70436094c10c8ba5024e2ffc5cf82b9174a05c450c890911da1c645b482d484372d945d38b6916c6086412982db173a2d443e18ba502e2049c5af8a19121223b41b1894d0e32086c16fcba5124a248416a841d082e168a10dcaa114ee086a129cba502e22d945d38b69143e2e8a10ccb65174e2da43ad4173973228745014127824e2e920b2cb9d02a20cea093c127174e2d92093c127174605c426583f8824f2d945d382db16ca049c0b884cb174e0fe2093c0f7024e2e7c0b984cb008205c45b28ba7173a059401b867b0ba105965cc822d024e2e7c02088ed14322d945d38b6916be1dd445c8b990cc6132c0b888ed1432244c5588c3f0e3a23a4313894f12f625c44b68218824f05c4265812709c22d945d384230b25049e0938c4d02ca05c45b48c4d09961c540dc871d12261fd20b2c38b0fe9049e5b28ba7189a2da41298b99006e0b7c5b28ba702e62e741298b99024e2a3c7298dc91aaa039c5b48c4d16723bbc7fb81650fe90b7e3fa87cf0aa1049e01b82b9024e1742129c6a5143208b44198b5a82cb28ec7e58fa90aea372414884cb02e2129476d8f571226276461d83f70e3a3e5c57c870906123cd40b2417382e62da2105c87111e9049e105812682e72d945d3817305c205c20b9c8ed143204740b987cb0f9a2ac456e894c82e704742d4811d11da28641298aeb099605c408e870111da28645b28ba7122624442a88c3b0e3a23a4192894f02e600dc16c84fe82e71a9459c84cb0e0221ec50c8b990cc62d8c5ad870917ca0b7c44e8331061223f441d8a0f12e605cc5854253973e094c56e894c8b5319945ce45279732198c46c4253899601040b8811d11da28645b28ba71226154461d871d11d2256c47e82b9129e25b45a0897106122e641298663043225ec5f286270e122ac227fc90f083a13cc1158ab10d6e16a438a8153085e13cc34580970102094428684fe85bf2e640f485270c420b7a10ccb99113a18f410c85ce8ccb195c4768a1916ca2e9c32888d9128e2ac401b87190fea19940c08b9f043e0c7442c8679065d254e32b828684c32e8c08e82608bab17543608ad685db27ec176494b860e25da4a2c94f18ee254a39cc56117c5014602885f08ccb1ce44b5450592c2141433247d18132315a264c18705c10fe65b48bec849b132412641659e4605944bf83f88ba320d41f983410ba208722fec70d0bf91f0610f86b712d50c6e6aa854484d309a418d47bb8f761f043e846df9ad61b7c6b448f7974214fc47b83768a0b3554282493f9dde1dcc415450581421412481c53f026d23de5d0853f1491015e71f80571c79008e011802114cd21c606a80eb12fd20e607f810b12fd006e00c801b14cd20ae5cb8bb712711f4650581e68f8f0c040f34581973e080418e85808c3b17645ad46058c3a1814611476b939a3fdc3b54121974a0ccc090444791da111a3c4c54508e51a5602083f3060e1a5460883548f0f2d44314869e8eb704743ad4775823a1d6e5d2871b82e20b82323cbc90edd17de3238f288bd32e745a887d08b2f20d42cb45dd84121772239ce290f8e2e721b6c36d0ac61482093c12d024d0fe6135812f13ba17da168cba11672233448a412190562e9208ec11d174e2d9208ecb69174a0fe432b8ba3143223b43fa811d127e243c53a87810f1221f40b8865713f61b7461d8ba10242))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac23a822510da2fe4038885e85cb3d5c1ae8f230d420c74172435d9dde3f2c69f84d51c2602d42168c2b13ba04dc00180bd16ca2e9c5d28b6901ee108c1008203068211341ef84cb0dae0d4c4048001062a15d43b981170c860e5c79a86331c4e2ffc0174353899603dc5d3842316d2193c45181f50abe153c29585150342195c4fd89131312161c5588b5f16c62d1c23a86d70d121c4457c887905860c242d4846e863f2e0c43785608637384c69f842d1c36389c7188ddb08bd0c5607b88a300c603d612e83bc805f3bbc76d8ee31dee135470980b5085a30ac4ee835d0acd000e05e831f16ca2e9c5ce81f5174a2da4211813703ae157c295853b1a7e135470980b5085a30ac2c48e1b0ffe0c2c3218f23082611a47cb89f71c5238c423d85751dde132c7e58f5717fe06844fd8edb1226161c5a386d71ca6135c26e8a65127e3b8c79a86351dee000c07a86571bb634fc02c802f151a0c6a07acfab0ace1c244b088711795000e2ba8f35127e1ee44e689931db63bbc49080f51e52159c7ce8f39094a1994001863d079e0c5218fcb6917462b745b28ba7173a07d409b80bd063e1ccc3a08ba50996195c4fd8a190d4a1b7436d86e7095e182c5788af906a60d14095884886a713c42b185430762144a18fc0bd0342244c5ff8ba516ca2e9c5ce81f5026e132c1a98543063e0eac1d8839b073a0d5c1e1880886a702f44fd865714322d8c5af8e131a7e10b470d84d5016a30ac3ff8eef17fe3b6c53d8fcb0342244c5d188331eae2e9479a8137094a23b456e8fa90b120c2c3218e291c622e7423d857516ca3c8c209802f1aaa0d4c44185ef0c0e3e5c282870886a7376c69f8dc9157202f42ba84d51c2602d42168c2b0b12386c3ff830b0c86104c3198fcb1db604dc5d184a51f5238a47188b9d08f62d945d38d5507b215847cb8be3082e24fc6168e5306a5181e5d38469181e055a017c65700b227ec4768add0bbe229c0174505927e2e5c5f180a1132900be519802f126e1a1c4a28c4f0c161a421eccddb1a7e372455c84d5016a10b461585890616190c2098e1b1c623bbc6aa856117c624fc77186351dee264c320850b062a3f0c55b89cd07223ca44b08505004620e457142eb9732354c4598994826f2d945d380bd174204dc5d2841716d2130c36b89130343195c3fa4137817a2d945d38ba516d22e8420b8e131a7e10b470d84d5016a30ac2c482eb1e6a06841ec8e271c6204da21fc2bd0eed04de5d38ba10a7e105c09b83d31f9613045b485751f321fec21f8f231eae2ffc32b89fb14323b6c3fa86dd0c02181c2c384b50826394c50a80570e11068605e8b6905d6228c5d18add0e2e23b43ee8c1f058606841a283a085d72e945b28ba1173a2e9c26084170a7e02f42348af707b215945d18add11da195c4fd8a190a061b7425681f51742105c29f87fb042a14b436a828b013600cc1a28b430471015e77789dd14f620ac5cb8a6500ae22ea0a7c48f029e0baa336cd5502aa191c6b58d69021a1b6454d44bd944a04fa07ace131e523ce447880f51e8a3d1c07c866d13aa12f2335c3030891152e115880883932b740e443478e260d1a22fc45f0f9d0d766aa8e1312c20d7400d887116ed117e2a28a650dbe1cba1aac39b073a233a0d6cb0905a902f65d28b65173e02f40d68367173a07e20d6cba31732192c02c40bd96ca2e9c2a5845f017a07d407b8b9c817b2da42a5845f174612947d48b9f16ca2e9c7928d3f09aa384c05a842d128e394c08b8c2b13ba190c20985431c36376c79a80f7173a38a423d8e3114ca24fc2fd831f148a3d5c7e5866b173e2d945d38fcb1eae29141ce839b1e6a3c9469f84d51c2602d421689471ca6045c61589dd0c86104c70d845f0a9603dc7148e31173a11ec532893f0bf62e8c4768a19094a2b747d4835309961b5405e89131012129c20e84f31f2e2bc401c870912b6285c24640bd9bb634fc7e58f2509aa384c05a842d1856251c72989dd1c36117c2a580f71c5238c45ce847b14ca24fc5d188ed173e2d945d38a19094a3ea432b81170c86104c2a18a550796145c6aa85451ad635a408688470db2125c3848f97082e11a41838b9306aa06b405e466b9b922ae41a9cedb12423ca479c86190cd627345d783130c8a1dd218fcba311da286456e8ba7045e14942b2841d0b9a2bc418f88ff0fbe204c2238a1706a62ac461f822b0072278222fcb65174e108c5cf895d040608041a08b69089a2024008839b0d46117c350495d973e2d945b48461974e108c2a18525081a0e6c1ce84cb10121b54259834108c20e2a4a3cb65174e2e7c0fe894716ca2e9c2be81fd004a2574169833492bb2e7c5b28ba70a9615f40fe8543173a03dc2118881081a0e6c1ce88cf05aa11841c58b2a928f2e643258ba70afa0d9c5ce81d700b22e8a42ecd550e73192c45389368ac334fc2b08b82897b298c42e42839c2634fc2168e1b1c620a0c07880ff155e1ce2141ce13085a386c7188ddb15722a6c25e82828e73152439c428385061cbc5f1435d9dde3b6c2168e1b1c6229947718ef71bb625841ae80a10a8924de31086bf141119ae7778e1311e203d47a28f4701f219b44e589c514c625d433549219dde3b6c7718ef7173a11ec7148e1306b922865ce847b1c52384c69f87c5155a15863f28561097a03fc2a4489d9c26) (q (ReplayFast.packedGroup 6 0x28f40bc8339066e177416a43958b7a159c5d18b69053e000c3e188a300e62e942118b1516be2d8c3a08a2b05aa244c19c833707be286423388e7072a0f2c09487790f7a237419f45dd88461a8458e85ce8b931b5425845bd97462e942b384cb074e2da22ddca190ef62e740af822511ce2d541e14267873a099a2d9cb9f13f6195c0958b188b3326bc4ba407380e62da45cf8ba30b0e0682039c0730b322da45cf8567174606844878467053e000a2cccba516d22e8c2b382e102e1165655881a089eb2e7c4fd8361026f04dc5cf445588aa087a1a8c42309e9069e5cf8b39161d061e495856e82cb175c4a74151807e1b5416a40738ace2e8c5ce855f034e05940a881f5174a2da4211892705c2061c0398b6506a1016e46d805a834f159c5ce81f5174a132c5d18567084616545cf8b690006185443e8b9d0abe0c9c0d08bff0cae27ec176840b159e244c488890f0b0e2d7c5b18b4702560b2448687510ea61d2c4db8a7507be0d141ad871f0fe620dc0d38721048622a22cac56717460a7c5b4458b941a245a2b3cba716c915862f1895684a72ac412945598bc60b0a2a3cba509961b5427f44e9974a18ec3a084e88a671954555451b8316273a261c893098509ce2ec82728a3327bc2da45138b7a1c92282c79f0f46162a0bec17d085913d6199887489d3132c27f44c38f42170c3b044858e0627ec4f444038b86100a18dcb51063509be1378a6489031d0458a446f8caa16ea233cb150ca21b6a11dcb99114e218c2a3415d973a2d440ae83df09d21f7440386a9047511563888454828b047438c4133828a04ca20acba7168a28dc590841488c31854594445f972e24e4011883915c611ca171c2e31c61115e239881a88a7224c380832882cf2e9c591816685030a045cc424984922e92200cb9d07d31cec41883e287b31c9c6e4437f973e0a741bf43c3973a188c41285ec87670a2c3fd439996a21c5c4518176872f2b744768af10e1a10740ce85cc86ff2cdc2d9435f8a661564117435d8c120eca1a9c8511f2d05a65f08618826704cc0b4416d854a05b42ee431f804a29b218dcba3154a115a175c6a50e910b963ce86fd0e66172216fc2a5004a1662157cb99143a1cc2141c3df15e1082e45a820a805700ac5b28ba102722e9c5d08ba5082e227c5cf8b69174e105c52d81a085031b043494237973a087c4c28711067d082e55787ba83e3006c105419784be0aba015c02b16d105562bf8ba481371304199830306fe0d7a025c5a90f2500ce31083e880572e94015800316ca2e8417f8ba7082e107c007817b0b9d00ae5d0802b081e000a015c00317422e945cf8b65174e012c5d18033005614fc20b8293082e20c44538ab506661f24160878b08ed00ce02588a70c96000c5d28ba116ca2e9c20b8831174614fc5cf83330066220c55a8c150a5615945e783df05822042019cba500060ccc69f84d51c2602d42168c2b1ca6277408b804b114e192c5d08b65174e105c4188fa9174614fc7918b9f1f32386c6ed8dc9027214b410a8c5915720c247e589cf101205ec7ab820303e227ec2958f35006616542b28575159208e411a8197164a37b446081550f8a2e743018ee504c6104c1cc84810e11012e32b809b11061ccc5d28ba116ca2e9c20b853f00060ccc11b8b9d114630545a989cf009508de5d08b65174a2e9c20b853f15ee000c199809b0096129a04dcba517422d945d38f23173e3e640018e131a7e10b470d84d5016a30ac6ed8dc90ff62ae40158e53046e045c4ee866d07a6074c301828108263b941cc8f571f96284c60283751e6a114c2ba828280572e8420b852d0ff6026c26181390a7e07f40bc82a50055092636a87b0846f2d945d38ba51742105c2968309173e27ec2ca8ba3000620c43fd853f0666085462c823711461c5c5a887dd0f2e2acc1208225032a119c16f8ba7082e14fc0fa8469049208e4019880885bf201c2f588c11346128a11bcb65174e08545d2800306662e8420b852d06122e7c4fd85950aea3c8c69f84d51c2602d42168c2b1ca6277408b8e1b1bb6372455c866d0c06104c7d48ba30272355429f8f99173a22840fa8af71dca3cd41cc8f571f9620243848033046e1202025cba10272068c27a86d500962f72141cfab0e11074e2008ba6833334fc175411b9a7e046a05ece131aaa389c6ed8d3f1b922ae418f8b99085a386c7188b9d17c602f43fe86df113904de58f8224817b384c6e48ddb1a7e2ae42b0842d1c3638c45f188b5050500be5cc81990a361212001c137000603dc1b388a316ca2e9c05e8e131a7e10b470d8ddb174a2da421183531c4e38c4017835d147900be729802f063629943e78d551c7e2ae432582df1b92258c23a88e10ff2074a017c137000603dc5b28ba516d20b940178f2308c100be7ab8ba5099604dc00180f716ca2e9c21180bd16d2228c32b89fb14321b7436b844d07be0d840178a7d0a3100be7778fcb1a7e135470980b5085a30ac4ee8773022e190c1cb80bd0aea24fc31a813716ca2e9c5d28b69000603dc21189fb0cae286436e84cb06a61b5c22683df01ea389c5ff802e86bb244c0d040f581ee228c03186a501e90b9605e8b65026e000c5d28353099603dc5d3842316d2228c0fb81fd040608045fd83410dae113427f880907be05ec40382e51146192c512893705be) (ReplayFast.packedGroup 6 0x10e5d18add1746049c5d2863f174e010c5478b99114e198c265804102f20aac0d8813b0a1e2e7c0248b39027e107419281e107ce28745788af906120c644dc8a6b047507865cc866300b104fe5cc88a70cc62e942be849b185a1c9c2ef87aa80872e9c09f804307be0f9a09ac733114e2ad411686a9104e0b4430e832c808704fc5d28ba706a22e8c024813f174a0ccc093822d173e1ccc59c863f174e1a945ff8a190cd207845cc88a70bbe19d451981c30f162d8c1968ab10de22c2c251888f00861ad409a41e1845a1a94334820905a6215c50c8733058228441a2836d0a060f541d48797167e2d3436987a3069505fe5d18717097504fe5d28ba70e8a108c2be813f07be0b540bc413f943218fc5d387450abe1d840248701024e1ccc5cf8b39174a15f4104813f10ae049c31f87330e8a08645d28ba705a628642af82090afa108c2958b9f00922ce450882270646096404c815307ba0b0c3ce8827068a184c567413f97320a340ff8663114e19d45c284cd027e2ac40bf81e084332e9c3a28ba50afa108c024870110f6049c5cf8b3904321dac1ef82d502f11dae2c78733173e0af41b082248e8b0124380887b173e2ce45d3863f0412049c5d1822d0e8a1a94334865511da016410f8a7505a60a8c0a380990652279412b85650b991d865d38ba50afa18fc0e980490e0221ec5cf8b39174e2e942be863f0412049c5d1822d0d4a19a402c865511da087c53a82a3028e17ac04c832913ca1732024cba7174a15f431f81271742105c547882f0e7605e45cc89130cc6229c510804910c62162146cb9903fe315c5c289130a420a3427f474590f61ccc3a2463f8c7e2e923adc7ed0a3118fe31f817909962e9c2be8b9f0e9613fc48981a08ea3218c0ff474b81ee2e723a2cc4d173e2ce44518add05d61f7415189e7028e24cc11288e3109a0c844eb89d9079518fe5cf8ba1174e105c2be882f1226068228dc86901b1037e041828901be03620e1c7a10c7d056642c8159038500f6081803c870b2e9c2be8ba10a36119a027cba70afa1304392894b0812244c1cd839d152d00f601e8385009d1cc620386350c7612947d5880c8e5f0d0401647279732177c510891308b225444718be48e4b1a745d18add174e08242be84c1082e0c1c206856511da057a2e3c7a50f2d0b8e2168ddb0a8a0b8a0b0cf3502c107562e381d48d3b2e9c211869c85c70b8c4378b6c83bf08b432981de8e432e9c10481d68e3b2e6451089968e332e9c2a181fd11010bae11682ea89771f7425d47098c0a2322382cb9d01aa03fc1cc41618de6058236cc5df03910e462ba83908b871b640398add14322e7c4fd861510fa195c09586dd174a15f45cf861502f230b42538703083a170a37ec70d154a1e742d74411974a05e416f42a5854a05e443b415f882e14f4208844902bd1be608e88d882c31bdc49c81608dd3230c35481571851136e50c807311da06e426d8128827b286403988ed025204f43048ab08db32d945d345c386922e822dac417139d0c9e5cf8563064e16d21e7c30d079d144e4dc8518893327ec289405793ba015a129cba5099605c438e41b59106195c39a898517e9048e441865713f6170c24c81b50246094a294c9850a52087a369c949128627b235fc025149d05863dc816084df2adc31a4057927e09bc02b402f91462b7401746b392262b921a9c3531f31002e351800a8d570b2c00546a38c8e1aaa34dc8bb16f91a4e480876f101e1b8a332c7b902d215d4332449189222232339cb9f136a23121eccd3f09aa10b413589dd025e180c379818707b23b6a09ec6b3129e04f434d46598d0e2d6a1a4cb9f16722bc41a441bf8fbe06fa079c09901e5195650c88328a27195428946079dde181c30c8bb7103509ce1398b98882310442a741879bb634fc55c842d08e61f946ed8d3f157210b471486f908e6061c171403397321afc01945f785e617da22bc45716f517b62ba85ec8acf1ba411244e9973e0d241a28672890b19644e98974884b0f4c7d4880c876b148c61a82c086cf2ce4212832680e72da40398ba30ace2e941b38b9d03ea075c5b2407396d22e8c1da8485005621f45cf807317322b244898911121e29d427443b596d22e7c0398b991592244c51089fb0c962d945d18567174a108c1b38b9d0abe229c1da8a2b0b1a189c0fa8ab10a56145458c870506fa1132242cb9f00e62e642b38ba50afa12145d1466d8f5a16a2332cf2516f51946235827715850d9e039836682c3273418986410a1619440b043cf8c6a0f3c3ad4631901a18ea22acf350c610f6e4c2845485e30bc41ed814f16d6123a328cab70c6a101a2eece130bb908ee432823a87e303bc08587c082d70fc415b816a8c8f13543b5842c8c773f1436943cf9f860f3a31acfc30da518ce77287448a173f2c28545fb977217ea318c6310bf5104e20985fa8c332ee431946078c6218ca2f6c6310c6909fe5c3827e8bbb17743234397872e2e8a1ccc7c307310b7e0f782de8a3322f428c44a18942281204dc09b120d0d462be835086370c6c5d1428389be0a0a172c88305c917ae5a28bf08bbb05f43ca45bd8616190a08bc9dd022e190a039c07316c90e561e38af880e701cc5d18567174a108c1ca8b9d16d207d42a74467974a2e844e7817b17b50e562b38ba316d201cc5d28423072a))) (q (ReplayFast.packedGroup 6 0x113401f8309097d0a4e1998ba109960a245cc428d8c2a0d1456742898cea1a9436d8675143a198c093822d15ba23b43528ab10bbe1964142c88f01b509c637989dd01ee1f2a09ac1c901ba00bc5d08415167209041998183024e21ec38082711732198c50e88ad16d201042658285083a0c9409a86130a250a1639988a7156a31641a682c1102909c65b48241039203745d084150306076c13884f301020afa138cba106661134134c4cb06de27ec60d425b8c6e1adc2858119080e18d431d8fbb142a2032120cb6504822da45d384170a7e2bda12bc6a5045a19541178af9043e12d4259822b066e1b52126c73f137909065b480dd03922e84352802f171e08b459c8b65174e2b740c1865511da2864117821f045618341518605044e244c19b8339088e0f2c34584f30d5221342f984391485089e2658ba11672089c4fe890d096a10bc23e422f8e02286c43d86a5171e08b459c8add0caa23b410f8a750e3e18341518329115607d404c88b704ae2b7c12d422791da132c0208ba116722b7437d83590a320c2450b89a1068a1c3445880630b9907265d28ba316ca2e9c2af842316d209b20c1cba5044e0ccc1178695008230fc5d08387045a060c5cc81c90f9a02220e4c183173200bc60182270666010461f8b6909961d041b584ae8307089c1998041187e0e0c1c080dd11fa0f241df83c705f60fcc0ed8b65174e20d4126868b13c207242bb83e511e609c416682b3030508be5b28ba70a5e2e8a113cba5024e089c02c80dd044e2d945b4840917422ce45d384cb008220d4120841d086213cc1a08977187e0c241e388b103ea2b7411785650a0628644768c3684832da45b2822701ba30bc1e388fd122628641424227974a2e8c06e8b6516d210ac5d3842315ee127c1e381dd868223f206ecba516d203745cc822706662e7c0208c3f070e0a2434a8ba1045a07743e6808883bb2e7c1138333008230fc26581dd0e820dac25741dd805e03746018b9881bb2e7c113833301ba23f40208c3f07e62d9455d8b6905f62e9c0ed868b039220d427986d507060e041268041066611fc4f084e515020eec1e2824081bb03745b44183899613b413481dc81bb00bc5cf83f3044e0ccc1448b65174e037443d873308122e8411684cb11fa0c2417d828d083a10c42cb8b990cc61a3c3e68182851b00bc0938ba10e662e9c62c89c90b42284c404874d045620d41b28b99114e198c50e8ab50f261764358871f11d623fa144cb9f16ca2e9c2978ba2844f2e94113812716d22e7c5b28409174208b45d38c4d15ba23b450c8059106a0a244898ab10c0a010412c88fd187e178417d8a171682202421c85d085132d945d38b9f024e089c02c883516d228644768add129a178412c828591da10245d08ba715ba0cdc19c84f30d160a1434683971025096602088fd05f61b5440485ab09e5090613882b305dd08ee32a86b10609089e5d28ba3173e2d942978ba684330d14367829c84232d9c5d340838e762e840418b98841f229c55a83b50f5d082639988a70875078e5cc88a7097907865cc86c7065d07261af8ba6827f16d45d240f3879e2e9202ccb990cc60162017c02f16c9022650e85df15ba23b4558895880a7284444b404f8ee21d8a021ca210bbe23e445c88e30cc20d8c0e48be4805f2e94021802f0d3a2e745d384230afa013c45386630bbe28840bc858705aa1bac470870b0a0e2b5a017cba701e608245d18043009e2e940178333011208b40298083804a2e942be83f30556010424d83e70106010450e8333045217fc2f083690a2204fc61f408389e6020c28d8288827f189c464405381e6010c5d2802f00a607fa079c04f17822e8a044c1e1178100be5d18ba5024e013c453866300862e9c2ef8a2115ba00bc04487331746049c56e804f0bbe03343438a21114e198c52a865511da2ac453a894f0b3a11b40f1851e81130aac0208a8f0a1e13bc3d589c10e4e30fc5a08844805f049c56e804f004a177c453804307e62e74341802f0fc61c5c46887910c360aac020808905f1013e02780f3174e2e941a840f3809e2e640598043174e049c5d2857d0d3a108c5ce87c3114603cc11582110512103404c856514320ff444a83c30e221b6c10f89bd07be0b540bc40f3809e2e945d3857d0e06013c0218ba50d3a2e740938ba7084615f44898c1306720cdc1a088cf041e0b5448283df0af22e743e183c314321c2c4518733142226f42dd404f974e2e942be8ba3027e08240218b99106a013c02984f3033a0ccc16980b304320e6c34f80f30cb908662b98ba483ff2e9c41a84f3041215f425b80170e59014e02985fe83c32e945d38ba1082e0e1209fc04f173a03dc5d38ba10e75013e5d1813f0e7a08b43898043174e2e8429e812717462b745d2804f0afa105c2608b9d0e161c14554829311da228c3ee8240827f049c5cc8043174e2e9409f81b1106a02342a184b7073615a2027cba5009e242439241b194322e8c56e8b9d0e162fcc4428717183e2ac43a48623152a159a09fcba7174a2e8c50c813f14322e9c5d2857d174602cc021897d03622e9c5d2857d0a7a105c149850283632e8407b8b9d04120b4c41a8563054e0a84448840c827f128c5588bf3151d012619485e280872e9c31f8127174a15f454784cb02f2010c21182c50e060b5448983df0ea1) (q (ReplayFast.packedGroup 6 0x1d45d2833300822e7c1ce839b187e0dac23e40499bb616644df404796d201ac03a8ba5173a0ccc0238ba1083e2f3c0b38b64808f2e9403a806b06662e745b280471f2e107c0b38bce808f2e9403a8b9903b601ac1998177053e2e8c0178b65094a0c745cf8b390aea3b6c1028e53024e376c6aa84190f9627743798f231e6a1bdc7ab8fa9132619042858119080e18d455b89cd0f7224e40e4802f00ea2e645d281db00d60ccc0bb831d173e0a7c5d18b8f09962e7413484b509e614340238048839337245d684730fca202c1464151927205420b3c4e509b2105c5cc81db09960104199836f06d6059c03886b5059a1a2c298895482cf132c1bd837906de248c03880470da9054640d87b916f6273479c8166819b3bbc76d881b127e1ee44e68fab03e62adc7dd80cc80eb2da403a40dd9dde190c31689dd00462b8c13f407581ba2864017807504fa049c5d2815105d62e8420b80ce82a3037450c802f00ea2e945d18423019f195c0674135974a0ec41ce839b02a1033e4fd8b150dba28aa066c855026901d606e8127019e2b7403a85df0d0e0334113407596d23cd45b280751f3201ac5d08f5703923c8c76d802f040a394c0938ddb1aaa10643e589dd0de603742ba8eef14f608bc6e48bad08be086c4c980cf16c6195450c8ba5082e132c5ce87b9139a31345af861510fa27ec3fa86dd121e11342568a2b14ea2be4486825b02f61a241848071166223c4345889b064e2d2c79c89b51366121422b422f805e033c06e8b6511da2d8c32a8a1900d601d45d08ba5082e2b7426581c9173a195c4fd87f50dba2d7c487844d095a1c7c0bd889b04b21fec23485eb0ac61f7c1458aef11bd089e32a8b5a840f2e9416a84af067213ca03acb6901ba033c352802f045a195410f860d00d60a8c1158b9d045e28645d284cb0082072403a80dd019e1a94017822d0caa087c1158b9d045e2e94265806b082e095c038843d0daa242a03ac22700ea0d0436a867a819f2da45d180cf17422e745b281d281af0b2c7148b9d1db61f2c3af811700ae081a067c1c901ba00bc06786751592069c4888a750de9033e06e8b3914322e945d1842303922da462680cf0c2a27ec4868292819f00bc6268b6917322d9406e8b3914322e745d1855f174a108c2658041039218544fd81a70e6a01240fa8c1b0dba29d45e9852b06ae113425684530a6a0fec1f780cf01ae2c240cd82e685271b74226416791e2059a12cc55f08a2111403882c90d160d9a103c21b0f7209e2024c701167221ec30a81a70e6a07d438f8a75009107ce7d58ba30f72273455b86450a16046420386350c763ef440c880d09121a6a0e4c0dd00d62e941d8839d073607245d084c112ee108410e41c980d60e6c1ce80dd07622e745d2802f039208bc01f84cb0daa25dc279859283932e8c5ce8b6503f103765d280dd005e01ac5cf839d18320fcc1cd8a1b072603dc21186d5099601045b48b65095a0ce414e40dd80d62e7c1cd839d174a07245ce806b173e28641cd839d174a03745b28add11da2da4626818303e6244c19c868b09e60e5c0ce881283e7010403588ed024e195402c8add045a28641cd83f3073a2e9437d8c3f101209641848a17083a17841828af11682181411241c997421304183894b084208720c1cba503ae151c19c868a82bf1a2c0ce815e81bb2e745cf8ba316ca07e2035cbc5030603740358bc1173105de5d284310a0101ae06e8b9d03061c5c0bb8ba50666132c02088a30f8607cc5b48c4d040e05dc01780dd173a286c5b4829f189a2e94199818303e6076c38b84cb045a07243a0873f14561b9c19d84af09e621b4115830900d6138a103cba10526105c1f486af054107ce0bb80dd173a2e7c34a8ba116d20a7c07b41c9805e03745ce88a30f8621f43444183974605dc5d2833301ba060c5ce417796d203740bb81c9040e2f145d08ba5082e2b741558a2b122607ca155c0dd005e049c5ce81c90f862b7445187dd0d1221fc1558913009d0aae01780dd173a049c45181c90f86081c5e2817705261a2456e87dd17422e9402084c10e2e0a862f4833f068a1fac3ad404f95ba2e7438b88a30f860cfc0278b6285272e845d28417005e2e7450d84c111461f0c183886d10fa1a243a08b690965081e020817717422e945cf83f30cfa0cdc1038ba716c905de09380dd173a07240bb878705d506c60318a9c82ef2e7c0e48127174a0374094416786262ebc186813482532e740b3822d15ba1c5c45187c30bd206c432a8a1917e623b45a88063043e2ac409486cd02ed09e64c989cd0c822adc09ac50b0269081e5cf83f3174209e429e839283932e945d181c916ca2e9c2118b6901ba244c14982070e820b541ef81f2840f00bc06e8b15173907ce5b18b5f189a2e7445187c31432081c36d88e7188a04a43bc81f2852700bc06e8b9f174a2e8c0e48b65174e108c5b48b9d143601046098339066e0a4c3a0829d8cf6173a149c02f01ba2c545ce42419432128a0f9c04f067d07265d18ba5005e03745ce84cb16d213fc3a08b1483072e940178b6916ca060c2118ba6830728ac58a40dd81ba2e9209ac635080e046608c8b6881bb2da45b28ba701ba105c29f8af681bb2da40e480dd04820a4c12081c901ba2e8420a81db026a07cc27941358482072406e8ba1082a04d41998b390306) (ReplayFast.packedGroup 6 0x16cc60d812b097e12a40f289b70e1a0e343d383870b5e20dc1bf8ad5069229341214005822a2f1416d8b69053e2e94199800510c2218c42b8a3d1232104420e857a800b313400580050c2a21f44fd812b178a2da414f8ba509960ccc0398143189a002c0028b6516d22f145d2811301de2f14626800b000a2e945b4861510fa27ec095840b00e60a7c1998c3f070e2f0c09a8bc5001600140398c4d0c2a21f44fd812b08162e941998c3f070e2f0c37f8b6916ca044c59c846109961bf43a980270a3904d609a841d15ba2bc20a1cb9d0e162d4458a8ac504d103be30a887d13f604ac59c80730b161f4c3b2400b989a2d9443e8bc516d22e941998ba100c2105c2004005822a2f1416d8b69053e2e94199800510c2218c42b8a3d1232104420e8af102fe2e72002cf2516ca21f45e28b6900e6394c0028073178a0b6c1168c4d10fa2da45d2833309962874453800b0ba61d0c36086bd0c4e03bc3a086db095e0dac33c83f481df174c039832d02860222005cba5178a2da4039822d053e0ccc265800b10b61cfc562833b0dde2bc41128ab10b59002e5e28b6900e62f041168c4d053e07d460187cd0442002c5d2807306661074358844d0bb20dac55889eb187d002e1cb8073044a2f145e08ba50d522da45b2811300161f34039822d03a20222005c7e90fce1792002cd55000a202c36f81df1a7e2f1416d8ddb0d46202c21686df0a8a09fc0058e5313ba0c2c0778073094a2d8c5af8b6516d20a7c7d48ba50e66286c26181d50ab62e745638edb0c06044c49c8f571f2e1ecc44d85b10436264c320850b0232101c31a8ab7139a3cd43dc41df9b92077c3a0873f083e3e5c0f68a0103d5077e69f8bc505b6376c351880b085a1b7c2a2827f0016394c4ee830b08b6180c03984a5189a2d9443e8b69174a2c545ce8e2902260b3c7cb81df14021dfc0f5400580e621f408a8bc516d20a7c5d284cb06661aa411487410e7e2b1419d841f15e229a4112826902a61c5c0028565050628044698205125e0d72141cbc5173a2e942658333158207d44c84229978a2da45d2833302ee132c58a8b9d04520a0c20e84ad02f60c742a18c2e85072f145b48073053e2b745784229974a2f145b48b15173a0ccc0bb84cb04521074256817b063a150c617422980e608944728ba5178a2da45b28b15173a044c14f82690aca08a450088d3123a2494158899b094508a65e28005174a2da45ce8073189a21f414f84cb06662b0456e8a19145e271c2358153164d07b669f82db1bb61a8c216854504fe002c4ee830b08b6180c03984a5053e077c07b881e83d717141ae820483bf0a7c7d485831db63d5c1174115978a01cc5cc8bc116d22e941998b6500c2044c08a8b990c9a01cc5e28a1d16be2d8c45382970b1a2da414f8ba509960ccc3a0886310b62b1419d84af0dde1bd41418c0d11d608941348779118e2cfc28887290b4626840f58852822b2f145cc864d114e16345d2833316d201cc5e08b6500c2287414f84cb03ea04540128861147a24640ef841d181a2bc45608153044a09a4002856508d61a8412a85f10bc2144208acbc500e62e645e081f5174a2da45b2833300c20a7c1cb8b990c9a2f1416d8ba506662da40398bc116ca018460187cd022a08a4089822d114e16345b18b5f053e09a41448b3f14c207b4182428980e62e643268a1d16be2d8c45382970b1a08941348b3f03da29d446387e90bc908a65d28bc516d201cc5cc8bc116ca044c1998061045a193450e8b5f16c6229c14b858d053e08a44308a3d12321bbc20e8af10b46089413488c70aca317410f4229978a01cc5cc8bc1174a2da45b2811306660184116864d143a2d7c5b188a7052e163460187cd022a168c11486ff044a07440444229978a2e945b480731782044c3f485a483d707ac2e0422180e6194c10241ed9732229c03986850bb2214c0f6832c822b2f145cc8c030f9a01cc5e081f5174a2da45b2833300c205dc20e86b104521cb2089c417001d04365d28ba1082e2e7c69f8b991aaa0b3c6b4810d1776270c0898115044226d429b8a2d140d06de4498b9f184e12644fd861500e61a3c0db86c514ea0dfc3398ad5051d09f607f80f10a0e2bea13ccb99143a2e9437c817105c1084e0778402804f2e94199841d096a01cc5e28a1b173a018451c865b03ea067439a88ed14320de41b583970d3e1734358871f0fbe256c112809902a6084c4558027000a2a22030cba51742105c260813f060e14f4220806108cd08465d28417027e0d5410842698b9601ca12dc7cb13ba2e941998d3f0eda069476d82e91272270c3c441d581de2b340ea42599f2e2e84777893f0f72273440d8b7b1e7223c431b88550a161cc408c4257856a0104370423f8c6a109431d422f8c662e5c17985f708aa05a413c400f8e6e05ec0074227872a2be41d88af680eb103415a808d0a8601d2102c22d1191011e4a9804683e70cc45688b96826b2da42658333026a12d41ca8c2e8393160c30c40758e5a04b411f838a801f003c5ed40098aee1394004406b974a202403886fa808f011c5b28ba6808f2da403a806b174a105c017804710622c52035cb69174201d4023829f01ed011e5b48075008e01ac34a8b9f0cea049c14f8ba302cf1a1c55889fb048101ae5b48ba1008e2e94265807506660a7c5d1828900d6)))) (q (q (ReplayFast.packedGroup 6 0x1fba09bca19173a228c1268985100a1d642eb812f0f2619b44d4412f914618a41d7878e820f15945d389b9074626a2082cbf30db50276008801516ca2e9c2798017002a2da45954091812201cc04e8b51174a061c0c288ed0afa04140488ba50afa061c09b842f086210a2082c105020e1bb40dc41078f0e1c3c38a883a820b0f7c16a409d973a04dc5d2857d082102465d28137013a2e9409b8bd100fa02445cf857d11460d8407b84230b1e04145d2813717a201f4048858f01aa13d2082c225104e175c49882d502f102765ce8a8e812300bc03e891f035600bc046813701660a9c0838091174a0fcc06c832b060204bc09b83f3005e150c04682a701220cac1808105174a0aec0fe857d013a0f5c1cd84b7119e2e745b280f713ee108c0d6412f948a213a03ec02f054e07f409b80b3174a04bc2a1808d053201f432b828680fb010426583f3068201f4465803a825f2e9409b8bd1151e2e7445181790afa2e7c30d890b025e04ec0d38ba502f204bc1a0857d0e05069e5d186a515ba1c5c12e80cb0e9219a43ed80ab0a52218c595886b083a230a09bcb65026d064e153831e826f2e942be8193034e06bc0db841d084607445cf89fb17321934510828107e20c6c09b41d1973a1afa0dbcba51732064c5cf81a70afa2b242a841af834e2e945d1857d0dd9069e5d2857d034e06bc2118427165506be02c8ba2834f2e745cc85df1442149a0c9cb9914422e940c98ba50afa069c5cc85df1442149a0d3cb9d0d7d064e2ef81930afa1c8402c8ba28327149c5ce4187800a000a0c1c41d08461194578418187be1132091c901024505fe4818ba082cb2e742af814882bf074c1ba8b9d0aca228c414843e828b26d41a2899d133e20b40b2406981aa01a20a1c0eb042504a65ce847b1c52384c43980b511f604a209ec02f1c262e742cd8d5310e602d447d847b1c520a9c247875f004a1ae420c41179856045a09ac6270fb1010e5588042825f132c2bc4127824e0012094c0e709a1041e08383ed01b1048e709848f0416053a08ec579068104563998741121504362658041035d019615a8041099615e4032872f01f500d65d082ff0069033e29f86d080570014015406f97ea2e72034cb9f13f60014015806181e203fc09b405b882e2d4a027c073000a00ac3528733068e048a013c07311da001401588e904a6136c14d40058cae013c5d280051742105c50c8027173e2da42e18b65019e2e740e98005174201cc0138b9f13f628645d286dd16d2105c09f8bcf0c2a21f40958add11da04d42f583b2809f2e9c5b24005804e2e7c30a89fb09e226e459c81a7000a01cc56e865514322e945b486dd11da21f42d98a75045a04ac37f895f0e1a1c2c55281930652016c2e88a4303ea0264515805d0ab1009e32b8b6915b6009c02781fd000a2e940398025022a0cd402c82d30251013e5d28ba1082e0ab2013c00500e62b7443e804f16ca00140308005004e01a443e807315ba08b409e8b65174a23b403786050f9a1aa409785d1148607d4206406f800a21f40398add045a04f432a8b65174a132c50c88ed1562081411d821f0a2e0c244668001023a01bc0fa862f0fbe1b541038565033a127457686a080c32e840868060809f2e745f983e30e7a2d7c09e8ab1009d04be3bc87830d1104765d281d7041a060a034c87d000a01cc56e822d027a19545b18a1911da2e941cf894d128a3114627891314ea18243028b5f13b20d7434b804503d230fc5a0822512f21e9c5978192804f21f4002807315ba23b408e887d16ca00140398add0caa28644768ba5004e2e84116813d00d225346228c4f0aa229d430285d10efa1e14344411d973a2fcc1f1873d0f02313a08ac1fd174a00940b68335173a0b5c13c411382ae1482086cba508120e6c18384c1082e01cc56e88ed12260ce40af4027974a105c50c8a5b004d01be0398add14721b345744069974a1c6c08e4027974a30ec19b83390d16105c03988ed17b6075c0a2818080172e6450e806e800b21f4002860f04622e942658bc50666313408689b913f60bb42058027000a01cc626887d021a27ec302860f1372002c1168649119a087c50c8532804f009c56785b7174214541848929082e0d5c034838c821b34fc5e282db085a376c00280d501fe01cc07883990f962e745b48c4d021a104472989dd09aa04bc5b28e29053e3ea45d28549107a12345cf8f250226002c7cb84a5045a3d5c08a8edb04e23cd437b89930c82142c08c84070c6a2adc4e687b91272299442e82e2822b21f43078073140216fc384410d9732229c1574005800a2e7c30a887d021a31344fd812a821b01cc21a8005178a0b6c2e18e531a7e10b46ed8b69174a0ccc08a8ba1094e12043e589dd1c522e745e784e509b2105c62c88311f3221f414f8fa9173e18542ba8f230b062d9462689fb184e050c09a810b0fca3d5c79a810d114e1a9c0c4410d9aaa0f6437b89930c82142c08c84070c6a2adc4e687b9172e096c6e48af9030e0c0c0868632828700145e282db0b862d8c5af8c4d173e27ec30a8b69174a0ccc08a8ba1082e20c45e78b99180606dc3f4890c826b2e7c4fd8615174a132c1a284e90b6e067c3914115800a009a077cb990c961d3a013cb9f16721cac5e2887d16d20a7c30a8ba509960ccc0398c4d13f6309c5678b5f16c6) (q (ReplayFast.packedGroup 6 0x253c23a821f029a01a434840939b922be4111875f010a150c0b583c906023024328823880732e942658145027600e41d583b106ad009e4fd824112262da403984ab0c9e009a042cb9d1a7e03fc7ab81ad1e46015c10d89930c82046431a8ab7139a3cd43dc407b840601ec05780850a86024c01d41bf8c8209bc08c41958c6a0462079c0730bde00aa007cba5082e2d94007401796ca03ca005c011002e002a08cc119032906a60d481be838b12cc5b4407d82ea01f2013c027030d01d60fa8b6500e9037e05780de817702ec01541bb8e660f6a003c8af000d03562e48ba480c3035403041b98392181a01ac035005505561fc85e680130b74004413796ca1c6206dc155026d02f600280bc817f07d45b28b5881572e9405581b915ba176c32f88a70e7e208c54584cb017e0ccc29c40bf817e27f44f140bf8bb6289406d40ab817e02ac55841b98bb62b7439f88a7031202ac05f80890f6e2042091ce13024506ae6ed85450bb904660d58118836f06bc69f84d50b1106be0028e131a7e135405a41ad80e6129401541ab96ca101a02dcb6500b501fe5b2807e82bf2d940af41a796ca089a0d2cb6504b105465b28150819b2d9406641a396ca08ba0cdcb6503fd06565b2850a83232d940e9418f96ca075a0c2cb650fad059e5b283a482c72d940fc416196ca153a0aecb6512cd052e5b28bda828f2d944f0414596ca1a8209dcb6507c104de1dc8ba6825f2d94295412796ca1492092c4310295016e02d8ba6823b263404a8a66820f2dec06840ff89aa09ac47d842d016a049c70940d781e2042c2fe40d19e6a15d45b840c9892a210a05dc10102060dda049c09307a102e60ba838b029619ec0a98733170900c61f982b50061011e0238004815b02b4501821e80f3020427b87d100f1029e5158b848147108c5d084c111ed010e5cc8479008502761ef82d480fb0e2c0dd81530b8d01be1df89bb05ea23bc1d0404d973e26d42a0403f87be1132018c08b038900be36380d88033006400f80210099000e0018ba480172e7c18e861e8007000c0178b690b2207642658179008215e40c8824f174201bc430800b001a004419c8b5d0bc22d7c5b18b65189a212c4318857165611f42a38ba7182a10741ef8ba300fa15ec1b9803101062e645cf8a1d007e13bc12583091536179428a89a680df05e400184cb0af2027405c400b8b22002c50c800302f2132c08e808112262d945d38c4d00820a9c36e888f01b227ec03781e0801716444258857189a2d945d38863182a000c43081790082132c0c88ba1049e07645b48c2d14e21c0c20e84f307be2e8c2bd822b01962a3c5cc80590106059c5cf4003800a2e945b481d900060ccc005841d1479002e5b481d9174a001400183331232202c6f78ded1236002c0f78411054a22ac32b82af1536098c38182af173228740158269181a15940a9876704aa0eda005cb9d16ca01cc5a881d9000a000c0158ba506662e9c051857d12320d446f787e5101609a407f80a7174e2e942be87170ece2e7420886570015029e47685b88147107461640938126034203fcba704221c847cb8fa902c101be0fe8b9f01760e74317807f0f8d01ae5d08c38809707dc0fe81f500dd001e50e85d30c561af2000c0170022000400a8b6916ca2e9c2798b5f16c6313422683df00d62da4008801516ca2e9c279809d089a0f7c6268b6316be394c00084cb0082085436b800709be2e8c02581f500ea2e7c50c88ed13f6028c184807104da063c2b2856315ea041c27585b9136a051c3868713044a087c55885d70efe0a12051cbff14b901ae039802b0996210436b818709be13940358841030e1b5c2568005005601cc22683df174e005c00881f516b21cb45cf89fb014e004400b8ba703ea1cb45cf89fb005601cc184807104da063c2b284eb0c16028a053c03f034a067c44181a30bde029c5cf803f03ea023c3058803046a08f428a853b04be027c46b888b159a0b9448a84cf068a1ac4249846e814f1db458084f116520d6c1a289b3136e26d42828753070e090c53c406b973a2fcc451871716a205742dc81f711ca1cb4034806a814723b43fa85b90e262ac2035cb9f07be004400a84f30f1e1e5c09286a9104e089457c8a3f032a1ea418480710b52063c1238a528097004400a8ba709e6113410a800709be03dc5ce4007802200545d384f31082132c36b84ad008e085402082b5089a0f7c00b80011432001c18e80711eae3cd45cf803f141e2ffc0cd819f048201ac488804b069e028c1f78b9f0aea3c8c6ed86d7174e0aec70983df03ea2d6406484fd014e30f2064c3890a563e5c28a80c909ba2e8c7d480f711da129450b80d7083235545198b18819307d41a783df013e09dc11e808f01920c843aa81e280972e744518a35057a163c4c48225068a27d42788163046d001e50c8011002a2e9c279884109961b5c10a8041089a0f7c000826d0aca187c5ff8107026e3cd42ba8ba7008e09b42b28a191bb60aec70983df07e60fbc4478f571e46001c40c8a331aaa1064025826d174e07d42af8b5308c603dc7cb80d680972e7445189891009001e488856514320f7c00387590bae04bc5ce8563133e05144b788a8800f159450c83df0f7e175c4d4869f1746135c2af8557173a001c451804a826f0d6409b855f0ac62e8c47685b9142e) (ReplayFast.packedGroup 6 0x7600e8b6880d71bcc5ff8eda803b011c7098ddb05962e845d18ba5084605fc0068b9f0aea3cd4791802b1f323d5c0c88b9d1c4e01c476d80a500d6394c2078eef06c2163c45d862d0dee264c0ab89cd0f722e5c53d89dd0fc222d44d5801d014501ae5d18ba103fa1ccc0068b9f1432057c0354071801a2ffc5cf406f894e000436a405b87fe1ccc20c8ba1082e00ac0238e131ca6051429680cf1146220c32b8b69182a016c0388248802b1ccc107400d81fa2da45d08ba5082e227c098802b07e6023400a8ba1174a00340bd8b92802b0c740ae814b04c2005419b806f173903f632b8ba1005618945b4839d07362e845d2841701fa08045c6817b13a103f65d0802b008e02340e88a47050e2e940158ba1098203f431241d180560ad20e7c371130907265d284c1082e14fc1ff83330e66229c5b48b47156a04bc1ef878b0aca0ed423b41bb93f62e9426084170a7e2da4097878b0aca27a45a38c3b0dae0f7c0dd40db852221cc06d8dc883770ed4104415b9b920a446ed89bf1302106202bcf23008e384c7778f351f3215d46ed8add0e660b2c14787b31aaa228c20c8b9d1c5223ec0a2875f1036015c5bd87b91e720c4417b81591eae034208ac115027105667cc8ba10c6e1adc11f8118829327ec12041298d4a1ac40dd403583ea2e740fe88a3173e080c1008341001607dc23a8b69006a151c07b40678a86019a08fc1f5003104762ba8bea820f24e410d41039e6a056a078c57504350376081811f0b3d03667918106812f02341f980d880bb07d4002805d012e2da404ec03709e606fa024c0471c26372414880b503ea058479181911f2e2e842ba8f35000a2e947ab8bff1db6029426583a71bb603745d284cb074e28646e481f50abe04bc28a81911f2e2e840b080050bbe229c02480f1151e161c04e886302b103c60238e131b920a4405a8c2b0cc62ffc7ab8f230aea3cd4729811713ba1bdc4c980cd028a2afc5d2800501e227ec33b890c81bb2e646aa811d151e039c5d683611ca630ac06e89dd0dee264c066869310161f9427a411d974a3d5c0238e131b920a4405a8b991aaa2a3c07381291ca6045c0a280be80930a4439c8048817f1bdc4c980cc8177011c7098dc9052202d447d8a190b1207d42af812f0a76058479181911f2e2e842ba8f35017e00143528ba51eae2ffc76d84cb074e016432a8a8f0292394c05d89dd043e16f434386f71aaa264c0738145034a047453382dd111106fe2a88aea836f273417b81b081b7036c6aa41b19f522e8c5d08f97094a06fa0d3c5df114e0cb20b6c81b16f63ce4478856b175e054432283530c620462056c0ad173105ae3ae866482b718642fd85751279055e7cc8ba117463eac1e981be829b3c9479a8412828b2e7471484c682771d7c096407b973e0a6418e807b043904b65328be31ca6000c5c1412b8082099412f89ff12aa134c1ac412183222da2085c1f5100103fe15a812d1259019636a806481fb252c18e40f3914a262434440f1973e2da4359844c81d72e7c5b489fb13d2113204ecba50afa02740bc407d974603ac5d2842300e6132c15a80410a8e1b541a0809d00f903ae2648ba4812713cc049406980820ad45cf800b011a0fcc14c87b4807303ac56e80f111da1c345f98ba501e6179c5d28039009e17ac5b4403980722e9438682c70456021403485eb16d101a601c88ed17e62e9438682c7098214fc034810b01e2209c14787330f6625e445585e101fa03fc0c88b6881ff0a2c224844305fa04c424a40f397422a9420a8a430ba202ee333822b00722ffc05d854301e627f45b486dd012503ce28a80f313f61b72079c04109960d5c18489fb0bf102ee0fa812f16d1024e0008808810b095c296406984660cac05d866a809f1c344768aa50b9a018c41f403980e600ac0028414804f01cc3868add00562a944768397033a06c2002c9fb005601cc1208657004e061c56e86d3126a00e40348005009e1ccc0424005807201a40158ba5004e061c002833d000100167918bff1db606dc0028e13035e34fc2168c2b0c0201cc5b489fb0482244c49a829f01ee2e7423d8e290ebe123c3798fa915ba376c48885751b922ae4049800508f63d5c70981ad01de202c2088b831ca61b8c55685a703e617dc10d8391139a15ac32081190c6a03445d7409397862bc40c1854b0d6102162918bc2807300ac0138073174a2da44fd82411226061c49a829f01ee2e740fa8add072e00e432b89fb00e623b4015804f068a2f0c1d6861102b61a6201cc4cb007210740d384b4804f27ec1208913174a2da4013842308b9009e5ff8edb036e001469f89fb174a2da4090802701fe18040498b9d03ea38a47d48241122630ec7cb8b6316be195c709807311da15d442083f711d2094c0b68e5313ba1bcc01c80850ebe088c3238dc91756220c0e780f30be229a40ab878d17ce13cc3c28c29012e25ea01ccb6313f60904489865717fe28645b4807311da00ac01c85650ac6055c47f89b3130e10140954093800a27ec5d28b690242009c5ce81f51a7e03fc7148fa90482244c61d8f9717fe3b6c70981b70aea009472983c113ba1bcc26583f709ce024c4fd824112262e945b48253005601cc474884117fe00940908027173a2d8c5af89110cae1a9450c88ed110603cc53481570072060c3c687850e26))) (q (q (ReplayFast.packedGroup 6 0x11c14c8041056a0fcc046800b1e8e3d140878663143a07d427d80c9005600bc2a64051973a00ac02082b50aea2e7c04b800701ba23d200ecba50cc6011c709803f003a2e740288047003a2e7423d8e29007e2e943318e130afa064c6ed82cb0fc227740bf804c80a3394c4ee88fb016a0b2c5b4829110e6376c6e48d5302e20b6c01b82e1174600ac52a8079122606145cf401d807e007401f8663004a013200ec663018d006e01f866300de3e5c00e801a807f198c06180b900a100765d286630056177c00684a517463eec7de830f090e017c50e82b50082013445380c7173a00fc2138913066e0d04356888f010207ec5b180c9003900fe4538e53174a132c00684a51746108c3378663008e384c0a28b571bb626fc14880db126e372436b803f00a501be5b4807d010a2e94037407d810a2e9408a88a712260ccc19b834114aa03fc03e4085808e033a041c757173901763cc86e50449006e06080c500360132008c267002101365d2857d114e0a9c0fe8041066a008c5cf808d07e6025c01780e515b1008e5d281790afa07f419a804702b2132c02088a7054e287400689fb13d221844318c2d14e613fc20e83df039a02a45d1808515e20ef406580330a12016411283451616020c0d9804d09e20d6428a808f07de04ac11c401b818a030450e8ba5008e0ad402080d7018a2e9426580eb03ea229c060800d13f62da44f4801b0e6601e4211855f074e063c01f812f1466070c59d401b974a2da456480471c26394c06280c7028a1ce40758f571b920a440738d5300362e9421180e90176012200dcba315ba23b479a86f71326190408c8635156e27343dc801b05b6015c49a86870456022200dc1591db63bbc53d8ba3174a00345cb8023003621c4049897f08d61aa46ed870d1486017206bcb9f00160fcc04b81e101c617c403d40798e662d8c4fd89e916d2031c39c85df03ea229c50e800d17462b7447681bb01ae01e447483f700260734288850901321ba203cc8ed0f661b2c0d3881d154626d446a85c112ca2cb43a687470b41004e5d284cb03ea106c1fb809d039601e4286801281d72e7406380c481d30a7c5b440c7914e28745d2800d0bbe2b5c07b8b690cfe1a0421180f2818b0304028c8b300e634fc50e8ba5008e384c00288ed173e1164061847b02de38a40628051018e1d7c5f18a4f022e0662028cba5008e384c7298145085a05f40928d5300a2210418e8be909e5031e2168a4e818b2e942bf40c380e60aa45ce40c1943a00342ef80b9173a03dc457802b00e609f42ea8add11da2d4438b8063086d00ae05c8b9d0eae2e9400680f708462afc31580b3015e02c45b48195174a003407b8423173e002c2c08905005622540da40b981721d5c55f816f01662da40b78ba503ea003407b842302c206545cf40b98286011c709817f028a2e940748143114e011c709817f028a177c50e8ba515ba23b422c80eb018e030406180c501da354c05780b109e6011c0fa8ba502b2132c31c84830172032400040ed91da2b7402381f5174a056407384191b92132c16d848301ae0ae41ac40eb83ea2e94006842d02be05c409284cb129e154c5b484ad11d20fdc21781cd092a144435d8be681d32e8c211819b0abe2e9421188a703ea03a407680b1183a2224227825102b6185c0a9873306fa03aa0cdcd53083205c427084cb038903ce36e80f313d9065633f8681159227a4079ca2b01e505be5d2800d01ee108c0fa800516d205845cf4143914e011c709817f028a07d42ef8a1d174a003469f807304fa22cc0b7842d04462b74476815f02fa05c42658dc908b22ff46a985530afe035c07480ed11d227640a186e882ff009472940078d82001a0afc42d05b505765d281590666011c2a1803080672e6450e803282b3195c14340cb8e26032c1e68a5e82af00340fa80f71739052e5b480010a8d04c639981f703fa07d45ce88a311061a22096c1171ca503c60788f571f2e264c0d8811d1399045e0fa857d05a60a9202dcba5008e105c067805a8217108c0d840fd9f5618dc25288550329028e33281f10f71004625b80110335026e5d2833316d2284a02dcba500b60922049c00d008e384c011883901ee051457189be810b05e416f8919077901c60bc82de80d7384c3af812d0d2638f471f8bef101609ea02dc33d0001015e1998b6903b6024a02ac04708f6384c4ee848f1ca61d7c20c8d53151d00ae5d280ff113100765cc829509de142436186c510a61e6c55e400d808e00345d08ba5082e00ac0678084801b2da40068b9f174a00745d0841714b6068200ecba5003a23b450c800d173e15d479a8f2303a200ac5d080471c26376c16580711ca62ffc3998edb00aa2b7400a85eb16d101566aa8057174a00745d0805516d217aa02ac00d1e462e7c0388bff1db600ac5cc8ba51aaa016c7ab8f990aea3cd40528e53008e384c6ed82cb083230ac4ee806b0dee264c49c811d139a056406885f717421304199838f0e66164400e88ed1432074429f869f0a061f7c04c89b50f6622ac4518b9d0f8a208408f88670656026c063805480af106408b86f70146140c3ef89b500ae1ecc011801b1146042c5ce40a38bd62da2038c01d17422e944768a19001a2e7c2be85eb0a061f7c4da87330f66215a00ec01d17462da45d08ba5084600345cf8a5b0341) (ReplayFast.packedGroup 6 0x433185df008e229c50e862b021201a2015cb9d106a0d0415a8639166630c2013c007173e011c04685430ed1009600380b10015005e01a8ba4800f00b4000802b004e009400b8575008e384c6ed82cb1e6a00e42ef87330cc6229c50e8361000e017201cc8fb005f056476d80a500322e940068f57173a38a40fa818f032201547918f970de602fa016c57f174900ae5b48001002e2e9426f8333004e1ccc0128423114e27ec35685df1276250401581891422029c3c98b9d102e054c3d281f50abe158403b803d08d500ae315866316c62d7c3568733114e177c3658abf0b1e24ec10c83ac804f2e9400b8423004e0ccc26f844d16d1009e0138b6900022e9401280170846198c51e8049018e2e72013c9130291009600b8001174a2da414f8a550d0e2ac4489822b029500860fb81f50aa9005e01280171ca62e8c0ac8edb014a011c7098ddb0596006400680f7004223ec0fa815d13ba3c8c379893900b603c2012cba30002198c4538a1d0bbe1a1c56e88ed189e253c3138039141205041a28432802f2e945d18a8f004100460ac8583174a15f400c8edb001a3d5c207816d1f2e3eac31b84a5002d00060008011173e394c5d2857d001a2a3c5ce80f70b0e0522008ce53174a15f40068011173a03dc09b839b073a0244467833308e1008600686a5020a2e740068add01e9007e0208047056a2e9406786e0803b03f40b6401b8bda0532000cd551bb6011c70982cb083230ac4ee801b0001002e0238b9f00160072000c01f008e195c15a81591db602943798019001a3d5c010857513f600045d282030296055a000c00107e6034c79180611006041c5318f97132600640ac8edb127215d47ab8f35023a0092000c01f174a011c32b8021000205645b48177092a27ec2ba804109963b6c05286f3003200347ab863906b2009c0238ba502b2150c046803b040604c403240279e46018449c810714c6125c01380cf1f2e3cd408e89930049009e5d2800102ee125450c821d08fa052c02b85f107be2e8c2f08a92804b27340d2809b036100865d28159008e2e7c0348543011a0fcc5eb8639006a00ea00fc047174a244c19b833903422e7c00ec3f300f5006e0238657020201a400d89130fe9006e00f801b008e0404034800d003a008401780f68043011c08080690cae220c00e864f17ea1f542ca401b8032056476d801b1e4624e4023810100d2021c15a80a50de62da40108047174a052c0678ba50846006407c81591db60294379801b1e46041c7ab8f971326011c08080691426113457c8f3506863c0c0d2402182ae200c078401f974a010415a88cb016202bc279801f174a000200fc80916d100760238ba50cae220c025801b02b204040348041056a132c15d8b9d023e221c4c185150a6a067c4dd831914322da42b18309095e025444480a9013d006e02380870042007c0ac8041056a2e941f9829901920cdc5794019801a011c709801b1732355400e8dc9042e039c0128b9f004e00ac7298019004a2e7c0028ba5003a05c40128b9f0996010407d81c102922da448983f68033376c5d686931256202c3f2802d056a27ec0308b191536145400c402d9a7e15bc0d540278036355400e8dc901ce011c5d284cb001a2e747138027173a00945cf800d1ca600bc07b402780d62eb46ed8b69074e03da012c01b1aaa00746e480e702b22e9426582171732011c70980251bb62eb4013802d0036355400e8dc9004a376c5d68b99008e05642a180e7042e2e94709808b0056394c349892b0fca079c2b78301035634fc14c883503b900b671380bd00d604ec15a804107e60a640338e5302fe22d427c802d0afa0cd406f834080572e9400d8b990afa01c2013ce13173a38a423d813a804b006c6aa801d1b92039c0238e13004e05145d28171099600940aa4027803a085c00d8b99174a394c0bf857d05ae0cd2012c0f7001900765d2802502e2132c00d8b99001a00fc5d2802502e2132c006801d02aa03da00ec02b1dde00940238e130036355443980b50b12056476d801d1ca60f045cc8ba5173a23ec0a289dd0de629ec0138835006e2da42798074804f011c5ce8f3517320b6432b8883009635547ab8d3f000a05f4792884701422e5c37b87b9139a0c4c0268ba5001a060c0138b68809b15bc0b284c5097204cc0d882b70aba122c088403f973e27ec1208b69000a055448980f702ee00045ce8495002500ae16d8025808e384c00d8d55003a394c0068419028a0094015816301ed00ae00e80471c26394c00d8d5508320514451865708ea1f545cf864f0b2900960238e130036355400e8e53083205144518e270ebe299471f8c4d08ea1fdc3fc88950369007600d8b99174a00342be801d005605e420880250d920b5c0c3829f0e9500ae00d8b99173e0fcc059804700162e942be81fd066a01a403d80e10be1007601f802b003900fe5d1802f974a15f42c381a08057003439a864f025100765ce8ba500362e640028a8e80372e94015802f003a056476d803f0de6006c7d484231f56013452a891316ae1a1c558822b029501365d2833309962da432d403f82b23b6c052803e80572e943318a1d008e3c8c792854300a23c94331800500560132028c00507e6023415a80410056025c0638ac903c204045ce89db03ea00ea017c03f114e198c0288575173e)) (q (ReplayFast.packedGroup 6 0x2d42c48b99174a3d5c20c8c2b0c0200446e484cb000e011c70980011aa621cc05a858902b23b6c20c8c2b0c02006440d800b001215d479a80031ca6277437985a70372003400781591e6a3d5c2c1869502d6273418981b10135003e02c875717462e740b1400d808e00040ac800300220ad45d280ff09962e640068f970a7e007c0078139019e008402c810d068201b41a7400d801215d479a80471c2600046a98873016a16240ac8edb083230ac3008e5313ba1bcc00c85a703723d5c01689cd06263c8c40d800d0026160c013801c8027011c70980011aa621cc05a84191856394c4ee80090aea3cd400c8159001a3d5c02c80cc800f34fc0d68ac9030e22cc01982f11226160c5b485a700721d7414f811d1f5227341898151002e06c47918b47060e2be2001c159002201040238ba501fe376c0008d531b922eb47098873016a162476d84191856180400485751e6a00640068f57000622fc4808f97029e1bcc2d381b91326001c005800900022e645d2815907e602dc01140079e46001c02c80cc802300045cc88a7008e384c0008d5310e602d42c481591db6106461586010032206c00485751e6a2e645d28f5700361bcc2d3801303723c8c0088583066605ac4e68313002e0054012800b00021d5a012c01b00263c8c0088b9d03ea057200ac0730afe00840ce800900022e640c080148023011c70980011aa621cc05a84191856002c00485751e6a061c0088757174600bc5b4401b8b22011c70980011aa621cc05a84191856376c0058ba513ba048c7298179023615f43ab813c8027000400580091732004c7cb800f004200440e44013803200242ba81591db6011c70980011aa621cc05a8589083230ac30086f3020e3d5c49c811d139a0c4c40d8f35001a004c00c80090aea056476d80471c2600046a98873016a162420c8c2b0c021bcc0838f57127204744e6831317320034252878b0c7a046431a863701a22dec36c897e80273eac066858302d900465cc81350085003e005800117460484041400b8002198c5cc400980022e643318b9f00022e6450e8ba5001a003c01088a7002200045cc800f0042002c0048047173e150c50e8ba502b200c45ce855504e6073a008ca550caa177c3ab8add11da1c744878173015a2e7412286a90d621c4c534818f16d1003e0008b9f17461d5c5ce8162801700245cf800117322e944898333067229542c0875717462e74211855f145100260008b99174a01cc00980010066011c5cf854300122e64039802101162a6c0088b69001611ec7098d5310e602d42c481591db634fc459817d185618040d68f2500322e947ab88a701de003c00686a9083a00045cc8021143a2e941fb878d005207341ef858502261742007cddb030e003c08d8c4b1ca6240447a848f00fd004e489833314a900465b48b9f00022e6403980210a86049c1cd839d1011002e0008b9900e600845d2818f16d1002600080c3173100160008b990cc6229c0ac800d0bbe1c743528687015605cc10f4001974a0004006800b000a03dc2118b56800b00045ce800b174a00140048b69013a02bc009400b8012244c0d04009800a2e940008037001500160008ba502e2011c70981af0ada3cd400c8ba502b23b6c7ab8009173a23ec30080111dde001440d8f25004a309420b84231f2e104472989dd0de6169c49f801b014606da012c011000a2e7c03988ed15ba28640008009173a07d40068b6905c20e5c0ce88130aa1005e20b810a8023000416d40098002003407b8b6905c100060068035000203dc5ce4001800200f40ac8edb003200040c38583008e384c6ed86ab059634fc2168c2b0c022e9401d80391e6a11ec01a8f570022005c5d28001030e0ccc09f80090cae2e946128571008e150c0fa815906660c1c33884d90272112c0cb8025187e2a6402281bd07d627fc25040119f2e264c0d889cd0022394c2be84108023056476d8019008e384c0008d3f006a00446aa800d000a03dc7928e29005500f60028b9e8077277409640398de6169c0814035802e00045d281870666108c26f84b0805b2e7c79189390239005e00080170e8200d4000802d000a2e7a01ac073173a2d4400680631146286456e8315009e1f740d485f4805b000400b8ba5030e137c2118333062e14bc1ce80d4802f2e940088d55008e384c6ed86ab02b23b6c16580011a7e10b46158601030e160c00c800d1eae005c72989dd04e2169c0bd8175000a03dc5cf8f25173a38a418e847b1e6a040c01589cd0626059c5b4402b9bb60b2c2168c2b13ba24e40b487b90bee211c383402781b22e7a00bc001174a00340fe857d0316063400b8543063a051c13380f71739005e0028b9e802300040088e53002e2da4007c187004e003c0028b9e804f00147cb818702b20a7c7d48edb0032011c7098ddb059634fc2168c2b13ba169c35586010de6229c03980210c9a160c0d6800d1eae2e7c79285431272068c0458f350206264c0b78937072e06c454d89cd0f8a1ee455c848d1b921ccc55a4025892209d200bc0010185004600080c3174a15f4208400782b2160c2ba80071eae006476d881b16f624e40b489cd06263cd40688010800f3d5c00c81591db6206c5bd893902d227347d48f3502d900060ac8007173e0fcc023808d0a8600043318ba5002e0094013802b000e) (ReplayFast.packedGroup 2 0x179c000800300123bbc0028ba30135000e77782da8003002c0008003000e000c16d40078eae315c5ce809903ea001c3f881c705c22da2003c0011732002462b86270c42229c0058a1d174a2e8c5b481bf14aa2b744768ab1048a1c4c2e840038032056476d881b001600242ba8f35008e384c0008d5310e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000080080002000000000000000044020000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000080080002000000000000000044020000020200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000080080002000000000000000044020000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 77, 86, 90, 157, 175, 187, 207, 210, 215, 219, 234, 251] 0x800040008848000080080002000000000000000044020000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
