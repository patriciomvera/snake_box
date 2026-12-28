import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2b84f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d2394718c5)) (.fork (leaf 0x115195) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0xe618c29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x6604c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c718c7)) (.fork (leaf 0x17626c4581b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21dc39837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62d459893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b43282d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2b4558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc48831) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x10f1ed)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4c821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e42c839) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d452895) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xda19426845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b7)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da344668c5)) (.fork (leaf 0xde1b43584b) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1131a5) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca35462845)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63d479873)) (.fork (leaf 0x1762bc5582b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d42a835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xda1ac3284d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d22a453889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1541a815)) (.fork (leaf 0x1101b9) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a473869)) (.fork (leaf 0x16629451883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238460881)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c48851)) (.fork (leaf 0xee1d439833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c4578ab) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21e434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a859)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca19431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea35462855)) (.fork (leaf 0xee1cc33857) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59833) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762b45588b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba35469895)) (.fork (leaf 0xea1cc2a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b454831) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2dc53827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba1340e80d)) (.fork (leaf 0x1822e45a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232463889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f821) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c69857)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c234467891)) (.fork (leaf 0x1021c437869) (leaf 0x123816))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x17a2c45682d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x16625c49883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bf)) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622bc54831) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3446684d)) (.fork (leaf 0xd618c2582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021e43b839) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f4768bd)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x10a163) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1be33c658c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x114a27)) (.fork (leaf 0x1722c454889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c64869)) (.fork (leaf 0x1c62cc51883) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220430841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x87)) (.fork (leaf 0x1722dc53897) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234466891)) (.fork (leaf 0x1e61d439833) (leaf 0x124818))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1141bd) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 29 1 3 (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1578fe)) (leaf 0x1822fc5789f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1da39471865)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235464859)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x72064)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x14227c4b88f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4748b1)) (.fork (leaf 0x15e2b45588b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431823) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235469895)) (.fork (leaf 0xea1cc32835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1c22844f891) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3646b857)) (.fork (leaf 0x104a07) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc78881)) (.fork (leaf 0x1ea2e45a895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e2344678c9)) (.fork (leaf 0x10a16f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023846f8d9)) (.fork (leaf 0x16625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1822f45d8ad) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bb)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c32863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c4578a9) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3946686d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6585b)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea19422825) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a2cc52895) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1161ab) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc35863) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x13e26c4581b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1d432835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2d459893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1da1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722a452889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c629c51883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f841) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x85)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc31833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba16c2a853)) (.fork (leaf 0x10e1bd) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b3)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e635469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a432829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16e2cc51833) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762bc558a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f62ec5589b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21d432855) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622a453889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2344580d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x14e29451883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021fc3785f) (leaf 0x12b826))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x17a2d452835) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437831) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619431843) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0xfa1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c457831) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3344684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c6585b)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1822844f899) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c69857)) (.fork (leaf 0x1021e43a859) (leaf 0x12a824))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x20230440841)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219431825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ea1d432835) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22e454889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19e27c4888f) (leaf 0x130830))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x16e29c4b837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x20238440861)) (.fork (leaf 0x1171bd) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(bitC h 29 1 5 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15787e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x6a054)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xea19431845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21dc2b837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762cc5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x202304588a1)) (.fork (leaf 0xe619431843) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1181ed)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1962ac45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1822844f891) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3646b897)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722d452835) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c2344678c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622b45282d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x116a2b)) (.fork (leaf 0x13625449883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b9)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c32863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1622bc56831) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394668ad)) (.fork (leaf 0x1161a5) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee19c2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d432855) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3446788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622a452889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11518d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b234464889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15629c51883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5)) (.fork (leaf 0x16a2944a835) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc5582f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb215c2a853)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da3a472865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19431825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1be27c4d897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa3144a855)) (.fork (leaf 0xee1cc33837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x121812))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762b45582b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d439835) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15229c52889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f821) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023f460881)) (.fork (leaf 0x17a2d452895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437851) (leaf 0x123896))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b45288d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x202384688a1)) (.fork (leaf 0x1a625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x63e)) (leaf 0x2023045e8b1)) (.fork (leaf 0xe61ac32863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0x12689c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c457891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3345686d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6985b)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c69897)) (.fork (leaf 0x1021e43a869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2e45a895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x122894))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17a2b45588d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(finish h)⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x10c163) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d432855) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762d459893) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xda19416825)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c54869)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x4f01e)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc31833) (leaf 0x124898))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1161bd) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x12581a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1101e9)) (.fork (leaf 0x1ca29451825) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xca18c22825) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1dc39837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de37c6788f)) (.fork (leaf 0x1da1b42682d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762b4558a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10e1dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762cc5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1ea1d439865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15a2444688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c48821) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc70881)) (.fork (leaf 0x1722d44a835) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c43786d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625c49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xce19431843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x15623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca1d432845) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021e43b869) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622b45582d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a324628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d42a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x109145) (leaf 0x1de33c5786f)) (.fork (leaf 0x1d22a452889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11b806))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23a473869)) (.fork (leaf 0x1662ac51883) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c841) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x17e2e45b897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c234466891)) (.fork (leaf 0x1e61d439863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x10f1bd) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b5)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842f821) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622bc56891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1b435863) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca33462845)) (.fork (leaf 0xd219422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c53867)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762bc5588b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224447889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x720dc1a833)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe619c31823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d432835) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109151) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b448831) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x11f88e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de39c678af)) (.fork (leaf 0x1722a453889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba1540e815)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15629451883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e460881)) (.fork (leaf 0x1ea2f45a895) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e234467851)) (.fork (leaf 0xee1d439863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2f45682d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822f45a8ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8b1)) (.fork (leaf 0xd619431823) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10d1d3)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e22c457891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c22844f899) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be3646b857)) (.fork (leaf 0x1021e434839) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17a2e45a835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc3582f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2b45582d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba15426845)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a31461845)) (.fork (leaf 0xda19431845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21dc39857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b42682d) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xea1941a825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x5d03a)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ea197c5290a1d0cb61b88be306e50cae7c984811f290ca67ec853b1fb50c9646a8c1511a50c8e0dd851486432e044508c4b113d07867f481e11fd50c7e3538a56863b2044189431b8ea61d440d34317856a2bc2189cb2d0d4e1dfa185c91706150c463ec8c3d0fbd0c3e3a7874b034d0c365fc83d2861724540d34305838208ea17ec6fd185a1bfa17dc8db11ba2e5217cc845113d0bce5968aaf0efe1d3c3a582b5034e217452b42f196422ca45ca42e988c62f8c23242e5919a312c46542dd847a2dfa16dc2b5044108e611c8b7e85b31d1c16bcb2d0efd0b5648c81a685a71d1c5c442d1835e0acc42a88d2859f134c26a86fc859b075c39f86810cf50b2e5888af285931a940d342c796fa1a8c37e42c5874a0e840d642a58d820a920c0c18116f90b0e5a08b0915322d7215ec009168e2aac5938b608577233c62388d285732e2457c8c5515e90ade038824d01810ad64fe89ff034d0ace46f88d9035d0ac620a8514855725cc15542ad86aa0d5c0d142ab92ee06ba152c6a313fe19ea151cb7d0e0e30a438042a18a9a142214ec351069e068a14cc33f0676068a14bc06701790a56171821c85230d141a181a2851f402c80d41fd83fa39c2146c1fd1cdd0a2e0fe8e6c851307f4735428783fa39a20f2c1e51b0d0a160f28d84850707946c1428183ca360213fc1e51afd07a60f48d7884fb07a46bb427b83d235d213cc1e91ae509de0f48d7083d707ac6ad427583d63562136c1eb1aad099e0f58d5484c707ac6a9425d8416340a12ac20b1a01090e1058cfe846f082c67e423383e23382101c20319a108c61018cce840b0814661420f840a33020f6ccb3041e07b46524223841e3282110cb2b10c2295a10fc2dd094908761f083d284330d2c0d142138d3a1c12106c6630cca2e52103c84714d221e2100ce8310c63a120fece650002399a0f7c99707de0f5a0bec17d16f900b65c08301005a0c220f5cd4f03ae35420f4cd6d0d5235ba0f3cd5d177a357a0f2cd7b03b635f2005c00b1a5634ea005c21303d2082c682820919ee081c673820319ae08040f381eb03de07f40f2800b2032405c633400b801631d20f2c1e5190507f60fe8c8c83df07bc64d41eb83d632aa0f3c1e7197508061008cc883d3082c10481f10406081468b8d191a12340c6798cf519d6338c6688cc3041a07b40f48ca3194a327c64980c919210836659820d195d084e68d8d28841f083c64781b11921083e0f48c92841b19245bd420b99f2076467d420983e2081c67241f18412082c0f881ed03d232d465b8caf1946329464f8c93018e3242105c205198908261018cd2840f081c1028201198d081e1018cd4840b32f40018cbe8407332c0d98ccc8403079c0f88cb883cf07ac0f38ca883d707bc0f58c9883df07f40f78c8a83fb07f41009017202a3192100c00b18e507f60f28c8083e3079c0f68ca683cf07ac0f38c9683d707bc0f58c8883df07bc0f890152026318a0f8c00b18e107be0f28c7e83db079c0f48c9483cf07ac0f38c8683d707ac0f69013202231820f6c00b18dd07ae0f28c7c83d3079c64281e903d6403c8068c5c83d7002c63541e983ca31e20f3c1e703d240448078c5e83d3002c63641e798f607965bb8c7680172dcc63440098012303400541e38012302c00541e18012302400541df8012301c00541dd80122ff4005400780122f740054005800a2e9400341db800a2e8c00341d9800a2e840034003800a2e7c003400180022e7400141d780022e6c00141b380022e6400141b180022e5c00141af96f22dd45c841ad96ee2dcc5c741a796ea2de45c641a396e62ddc5c5419f80162db4004419d80162da4004419b9582002a0c3c9e70015061643a800682ff21ac003417b90ce001a0bcc833000505de417800282eb20b400141719052000a0b6c823001505ae35e800682cb1aec00341518d72001a0a7c6b5000d0536358800682971abc003413f8d5a001a09ec6770005048e33a8002824319cc00141178c52001a08ac627000d044e312800682231884003410f8c36001a086c619000d042e30b8006821317c400141078bde000a082c5ed0005040e2f5800281ff177400340fb8bb6001a07cc5d9000d038e2e9800681bf173400340dd8b96001a06dc5a3000503662cf800281af166c00140cb8b2e000a064c5950005031e2c980028173001c2c88004816f001c2c78004816b001c2c680048167001c2c58004815f001c2c48004815b001c2c380048157000c2c28000814b000c2c180008123000c2c08000811f000c2bf8000811b000c2be80008117000c2bd8000811315bc00440878ab60022042c4e90011020e16b800481030b54002407f85a6001203bc2d1000901d6167800480b70b3400240598516000202bc2870001015613c800880a70454002405182260012027c11100090136087800480970434002404982160012023c0db0001011604880048087023c0024041811a001201fc08b000900f604480048077021c002403980b60002019c053000100c60248004805b011c002402b808a0012013c0430009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xa0413c82671ac5088e0978d8e841f08dc23c847d0462083c11184928b1b3ee45588fba8b1727845bd416d96f62df4402865302da1bfa070c1d7026603f407045898002221c42e88348b0f2dfc09482548b0b06cc2fb85f28b0706cc032805c8b032dfc40684c4887b10f44c783d685db0004176457f96fe2d34262439583ae0e52227c1b300fa017220bc1b3089d101e23f8416871b06cc033833700b90026004838c87870f0c5be435f93c20d7a1a7c009069d081e0028206854b075c152423f880e2e1a040cb7f04762f1c11f407580ea0204231457d82ae2ee40ac431186222dfa049c1d9012515ee3808b7c8a2314445c445098a122e22289c513171115e600388248aef1c0c5be4575800220d22b9c00510f115a60f185688ae31f6c5bf456f8fae2dfa2b6c1d90c550af64ea82bc85270004149456b8006177a2b3c8a9170115964538b808823075c07041dd83ba10422b1c1b300b90c061808b80804b06c4012418383062df217fc2ff1701128e2518b86893b12745c3449f893e2e1a2b0c1d70cf50c1e1838b8086070c0c5c044a5894a2e1a2afc8a1170115760f18b5c8ab722945c0455995ea2e222abcaf9171115560048b608aa72bc45c445518fba2dfa2a7cafb1711152e57b8b888a8f2bcc5c4450b8a162e22120c24116fd150e32a8b7a8a8306cc2f9452b8cb22dea293c64f16f5143e32b8b7a8a1b19445bd45078fbe2dfa281c65316f509b63ec8b7e84871f545bf420584da090c6a38d1b1a5634c468f8205013f341c04f8d08848734ac121450197122cb43a3845889ff36f43898dbe89fb0cc4162837689f7107c0d144f9836221fc2e285a484272df4385821289eb2df4151813f0e1e06ba279c4a3170d124e2498cb08487090c69a432986523f7a278c3291fb911f623e8cdc88f311e467644ef824a04b410c44ed8dfe2df2275c8a3170111d605081bf08e913a676b83271db111d60d9833f08e9139e70687951c1d13965c384b31562104c25144e39e4625e479244df8e4206a40d780050359137672583511c91135e70d8e0d17b2383a26aced711c23b62267c36900fa1dfa264c3d1176e0f6a263c80d0fa9131631b87d4897f17245bd44bd89a6101a25ac2d506820f5a250cb0916062e5224dc33107ad101e2518beb09350e7e4ba897117290d464098b7a84ab2dfc127823a846707540e981a28417101c5bd82098c26193a0fbc351171107c65be86a7081d07ae094823a83d303d40fb41e7836216920f2c909120a069a053c3a3073e2e4a005c1e7094207940f482031ad607ac12a8233001607c4104820b1a96353468d84b51a0e34f40538cd8896b338467a84b51a1234fc675864316f512d66818cf11a0234546928d2b1a6d08ce1198d111a36348a12acd1b04aa349469c800b1a9912860978d9483cf369c6d284a103ce365a250c2031ace09f41428275825e364a101c2750942090c69c820304aa349a250cd49048634ac69a42438406346c691420583da3432101c1ed0466344a0f6c243094212d41018205092607b225ac47d19bd128623c8cee89272dec65685c9195d123e72b80071cb1122674880051d25121e74f84871d3e0b9c750448797022204750448596f63d3c4f08f5089073ebc20c8fb089033fec0f18ffc84bb400c004900484ab08cc68a825d08f20824679423384aa120423e8232890311e4678447d99b201cc66d412f9b12362c0978b8688f71a9c4038786845f38341178e0e88f333a41b48cea88ef3b447728ee71dae3b647658bf11d8511d6034805c88e707640d642ed857e0bb414944718f221e3c159446f9f26121c7ca446d96f6181c32881130f0903fe5be8701027e03fc0d7413f96fa103c09f870088cf2df440886a1081d11665c48af118a22be210cc3470431087e5c384d1043d115e2878b88825704ac3658b7e861306dc0dc81a2805b2e04184802d08ce117c040804d035911565c384bb024a1272228c11f01da06240ad444f83720172226c4b3083a117a221c47d08fe06b204cc0950132068a21fc4330862068a21ec9e116f504365bd8653021a193a21dc5230836145221cc217035910de03880bc886b093413087d6885f3e4c5368f94885b26144c581ae83ef07dc5d681fa883312d45c3441781de0ba2207c6fd16f910365c384a317de1272191c54d0645102e210849c881310841c742d592360b52202c7450e86220c0d343ff875e1a9c59682b514ad0fc65bf88090e8e1f6a1f3c83f07b314e41b643cd9782060a1e4c7a117290f1e1858af0878b370c6ec421b9c1a086c70743c38d820b1a1dfc9d7135d0b5e34f82d6877b181c3c2439d8d4a0e721ddcc130cb10ee65bf86c30fbd0ed64308aaf05c90ebe408860d0e9e0c4a11dc23b16fd0eb62448b9287532cb434f877f0f0e18340b5839d965a0ad41cbca5b188e297a1cac6830cf50e4e5c3849b17fe127a1c7c49b170d077e7e181df1f890e365a48b6087172f5411d43899e460e9c79243859f263e5453c8a7b035d0e0657a8c3d15f50dce1ea8bf507a10bce35382f286d318545bd43659df63c3a1b0cf5b03ba3d721aacfe506a90d7e4eb834907a10d6e20d850a83c307847f7435583c23fb21a9ca7517290d462898bd30a1108f65bf823d17a208e21a7cb49164e203c5b0434594b2316c52e43438a5206ec28743398e72)) (q (ReplayFast.packedGroup 6 0x1b6e78d8f2c80bf017c2b146d9970e0bbc34546d7826e08e236ac0e301ba1432042c08517251b4e15981af10aa2352365c3e507a51b06423855a8d7f17847b786bb1efa3e2c7cd46bd826e2df235dc59f090a07842d0827506aa0a1235cc03706411ade3c881ae8d6b09cc5c946b387ae2fb41e946b19bda380231ac635170d1abe2758c3f0ab51ab62e383b48d571e443c246a18f22182c3c2469996f6276c5bd86130b8e149a34ac09d07ca0f5a2d4c5a903cd1a4e34d878f0f0d05ae0b5814d0f0d1a462958c1b0a051a3e5c38129081b2e1c259840c8d1b14a4285468b8d162e1a265c4cb094d1a2e09b84db071d1a2604b809b0345162655884db11950c06421858883a32e0425d80350601073e0e881cf0bf51a1e34f87868a77148c29d468582ae2eec0ae4683854e0e841ba467b9562134446545f5971215340fb40d585661e742fa40d381aa034c5c94571848630bc2b84679838e07142fd467796fa2abc0f846758d9e1b340d346738c6a2df4338c6d1093919be09281a28cdb09bc12240ff9196233c0bd80fe8cd71b2436381a68cd316ac0f34663805210da311c0970c45105e1a58097082d196e073811908210c1e1818be1060d196608781130a850e5636383948caf06bc159885711a9195641e85748ca712c431a46518c0e1e4431dc78918561e12300c9f10c75065e04e86008327064c0cb82c48c9f093404e81b5048919165348a6b035d180e30185848c8706fc0de85fa8c8320f42c443cd96fa0f340c0453b8a76151a31dc8410b1118d624e8bc9094913ee20e84fa886f096421b429b8c3a185c036832c823b0a6c14940258052026c08e80248c570b04149462981de056a313cb890a52071c22b434386862e22312c1d1039e068a311c25900ca02f2310c29f0525187e40187e30ae118760c4818d0589186e26180f30c33054c5e181548c2f06240c681ac8c2b01c41b6461197020aa426183008c0309bc127811b0489105e03e8065082d17fe20584b08bfb18b42a045fb85ea0bdc0d145f793ee27e40d345f585f61e5c15943f587ea26f45c0417982f205d452b45f39e5a0e222f8cb7f0d861f9c2a845ef96fe1b3c31f8242858708b40f9421f89622e1c209821e83c726ec0f187f1058517b60628baf017d0a2e7b58f47051517ae7938f36850f0a1c78c45e99e063c622cecf031e29166e76e8ef28403080476345999d663b1a247ceb31d99121e24784868b2f384c71445959c2638ba2c9c2771bf916466f48dfc8b1f37a4701426384c6376204ac0951b69137e6cd8db489bb02546d744899b3636ba143c2870b3a3c12143c27b0b363bd213dc23709ba3b7a11bc20109123b22100c201046e09ec1438e7a8403080475a423789be08dc2cc8e4089bf120c2cb8e2a890709fc2ca8e1484ff09dc2c98dfe84ef09dc2c88dea84ef098c2c78dda84c704bc13f8dc4825f025413b8db0812b098c0978d9c80bb06cc04a806703960172240c7190342137a1cecb7f0d9e203431887d486731b344f981d70d461a1419c4329812202341ce422396a22a1a0f6c1ed1a62088c2418d4484c707b413184811a65077e0ef83288b47077c2d1459f8b3e168a2f3cf911f4117967c78fa08bc73e447cf45e19f1e3e7a2efcf711f0517767b88f808bb73cfc23c45d99e423cca2ebcf1f1e6517567908f308ba73c7c79845d19df63c422e7ced31dd1173676a8ee88b973b5477545c985123afa0fece3503f916e671b81fc8b6f382c70f45b39c12387a2d8ce0b1c4116b66f08df48017002c6e845a78016373a0f6c5a703da343a2d3cd0b1a4109767f9825c850b3fc412e427d9fe63fda13acff11fed080e1018db88463080c6db400b8406002c6dd42058462367a101c5a704ea0a1413e8205040635a22d3c2311b4516961188da084bb3fd412e41e19fce0782194cfd70651168e7ea832889e33f4c27845a19fa213c20efcfad03bd167e7d581de89273ea424944859f4e124a23ecfa508f911e67a68478851b3d2c14643619e920d842428f5486c30d847b0459d9de2166e76d84dd9d8a12261008eb085133a0414442839cfe0a0a140ce7d0501121e73c827a84030a1c24384891cee0804743448989123a52243c4871d4507f672381fc84f3391413c42679c86099a247ce3f046d0a1e2cc8287091e38f426e8e4c891f123c72d45999c4e165e70885959bf6164e6f385919bae163e6e0827f9b5a09de0978d9884c7350c111412f890604bc13f82771ac23504131412f825e3632241cd2f0903342c68e420f993e083a147cc9d041d0976147825d0902400212ec25d20110a3e147848309023ffa241c25d200d077e0ef8fc109063eda0efc1df1f95124e2498fbf09063ed2249c1df1f9111f623e8fbd09063eca23ec1df1f8d11e623c84851eb111e61b08f64851b0a342428f56851b0d847b1428b851612147a9428b86c23d7a144c28905160804747428b89123a72144c4871d550a0e141828904023a32144c4891d350a0e2438ea885030a0414182011d150a0e2448e988503121c753427b84f60a041008e888503122474b427b890e3a920fec1fd04f6137472a427b891e398a13cc28d04f213747294279891e3982133c28b04ce13747284267891e397a11bc289046e13747274237891e3972118c231050608146b2827a846304bc6c842238446) (q (ReplayFast.packedGroup 6 0x28c0d1442591fe2e22211c423084a068a2eec0a10ac516962d285dc825f04bc13183c50e2e36a23ebcf2906c31f5c79c83608e571c3c395484990121f82423c7450e86069a421c021003e033241fc80916f517ae76b8bf11db10a2e2f5828a8a232e242858bfb0a2120f64eb88398b8e233a173cb7b13ae149a0fdc2e711022e0201ec1f5007a07ea41bcdf909ce380470b44398a7201c40ff415f805e06340af4215842a10e241ac33d106714a428a457796fa1a7455784ed186215da331c3e50136198a418cb7f013a0202397c90f1226069a393c4af0e5d135e70e84d71bf2380221dc3350a9a10ea120c241176a08e2362c9ef0c8a297a315c4290c5513e63938705035d11be36284f8875b3e4c7ca846f07591fe615a87f8905f12c45c04817891606b453c8816905b1f547be482b824a206a414c2a7104f0dd45d7836e904b0a9c0d6482390121dfa410ca611852296a40dc4bb1035207e3a38b2d15f9207600183b10359206e01a8154903303ac0fa4817800606ba40acb81055200b2400c9f71001204e073880584b207d2400c8830ca91fde3fb8b7e8ffb0d443c347fb93de1fe65958afc8fef201c2f847f58c7e0b523f9cec31dc23b8c26a8eaf0b311fc61f283410d651fbe59685528eaf2dfc04e8756899712a426541a986620274200875c834336f46df81a1035206b23f5cb7b0a06306428747e583ea012c0fc47e38b8e140a160c333058204723efc07d07190d6e5c4852306b500ee020803b03e5049e0938154862f2e2459683168c4f2e243ef84330c4e10fa3efcb890a52144428981c50521189e14886268fbb34ac0f647a985321b2a334c6310d92170c334465f96fa2abc163865f05c91dd63ba836a8eef01c43d485390eeb2fcc1b647298a520db235dc1db035d1766157877b0ae916362c6872887f316341fc87771dce3be477085d8840b1dd46d58b7d1b2e1c5c1028db31b8d176e2c686ba8b4b0fe42ed428b8eee0fe4145447d8b1a11f21b0c3f906c1121e3ba85a489071bd424342818dea0a02107c775041e120c71742838dea0a0a2e4c6f50b9108c63ba82308fb71dd41024095841e1dd404a42038eea080a11bc7750dea083c11b4201841e1dd437a82008b271dd4107859284ff1dd4107827e84f7083c3ba86f504f63bca26ec20f0eea13723ecc20f0eea120c71442638eea083c131412f8eea083c09741ed8eea083c0f642778eea083c13b8e028b5b002c2d642878eea1bd410782868b3f16342cf41df8b1a077a2d1c58d0b45124e2c68492890b163424245df8eee177a2eec7770bb90a361fc828c88f30fe47a084788faf1ddc7b647d58eee3dba080c101082111860d68443054e1182015c1550056056a09ac131026a068a263c4c716fd1f1e0948b868f8b06bc322885714b91f0e127812902a91ee6558838e8187030c5d380c08dff217437f47b7921624340d347b3965a1cd6585873487570eac3d8c0770359186e01a82590c351ebe19882c506591eb65c384db02720e3a3d5c5c7155e232a1d9ce0d045a383a1d5c3ab07662e4a3d4c0710a720daa24dc3e5093502065bf824d01011e9e59686a70f0d1e961f2832c8f4719144f783968f432dfc3a38b7f07e2202461787d48f3b12ec094879b893a300c24f479793a226ba05fc0bf175a030a3cac03507e610da386c5390e191e465bf826d0aa218c418d478189d23b2c7568eb68efb1e04619877e8e4720243a287228ef721ec43f81a68b4f0274126808087ab0b8c1f4830d861a0f52005c7750b4e002c38b8da8801708c40054777970e3d9c2108f688eeb357407a8d5e8ee718bc30685408ee313fc6cb476f805212cc3b6c0f302a91dae5758add14ad1da604e86ca8c530624314476587fa0f72164cb7b0c0e11b43bf85c305911d8e33186fc8ec31c6c34181ac82ff05fc52f475d87ca0f72319c62f0c66069a064c0c9018e149a3adc54301be149a355c6070d551d66200858b05661afc32b42fd85fa2df232fc85d034d052e0a584ec80bf01e402f417f82fe295a28bc53f0a2e145232ec65f0cba2e523abcb7f049e04a416e4755970e04a43a9c4b309391d36177874188021322360cb8105661b040d7473f80a206b22eccef71e1a3c6c2ec473997020acc0d788470acd1cd64f785588e672cb406846ef8dde159a397c4a917251b5e5bf826f0dad1cb61718b808e571c2c0d747299f1a179c35d8f9b1f3a0cac7c28f888e1b01c438647279c1a1e7c70744718a6615a21dec2b308e20ef2392c2b311a91c8e306877e83db346c0f6428f806e02f2107c28f006e083a38eceb71d95009e060802701791c6e03683a506591c5e6de81911b7d0ede79183b71e491a160d68617005e1a1238acf791f111c4e6de87211b7d1c466f28dec8e1b03cc0fa47078a4a1452382ce0d0f46383a216cf23085a3c92381c0f308c91c063c2814b0efd1a6e5be869b0f12054427646ff907615d2270c4e116f9072e0e481cb03451bf60de81bf03451be62de88ce8def36f438c8dbe8deb39cc1578e7487f33d0c1fc8f448de709441248b928de319f42b046bf8b160aec2de8b7a8bb317642f985db1e76177414686be8dbf1e3436f46ef981e1592376c58b119e1bae2e38b7a81a31e3c34340cd9a7e34f406680d103591ba62b081a6855706bc15586e190aa25ba36fc7931729) (ReplayFast.packedGroup 6 0x15da390c7190e4206ba080c0e7020125ce706893b1c1d25c63228a61072e215c4b5c69f035d25a6073841092cf0d240fb468d97120cf4346496581e61f620a8c3310529052e0a8814a92b325640d749638402166a4b0c0e90f85257e5388a77172925064688c1311a924d653c81ae91cf239c0d7489f84d60b722d0c5a106a91f6629e8b0b08bd147e1a4874c825f250428f409f926a027c09743f9913e25041fc45db9282176a2cdc89f0b35083e04f8935041d174644f85d086cb227c1b24095813e0252100c09f126a08022c9c09f126a164a13fc09f126a09fa26ec09f09b91bd604f89350fb1098e04f893504c507b604f81ec878b24d41e24277926a027c13b45ad926a16b2005c935001637846fb4287913e24d404f86f5050d07864a081e086ab25041aa495d913e3bda4adc9351bbd177649a8ddc80f3227c77c406180f201842ee425384a6062c0ad495990ae195c60988d087770eec2a1495793b616f4369478f93b6170c46546b790c22982231c78f0d6d09ee0748410810f03cc292845e810b118c042845f010e118a0e8cb8107d2074211bc935113e027c11b859b129209ea4aac1cb032d254e10d8df88b6b38646f285908b530cd445140ff8b8e043407f4225844a2e4a2cac5b50b51130e2ca826682ab130c0aa495181d622e23f1cb7b13ae1f8a4a7c08300a606b24a6c60d119923a608688e885ff2e0426182fe90cb2e244838864929317ac76149419fc22cdc7f141959c0e135a0c9c193032a029a29dc523171214f429d8c5b0a9524ee1168229035924de0e08510926b374c0e18dd492632e1c25d86348e932e24291833d0a15070e0e1874916fd24be04e83e907a524b65c483490a9a115a494cb89067a0d6a47ecb8911fa144222bcb8908ae14220c2c18516f524962a68706924713ec24e41858b8e0612490c82d1f1523364438889034d19be096866e8b2f165c241405d80fa0cdc02e482190ae23421cdc39917660e6a0c2c58b08022abc42b8821030a2332478c3f311e1247e5c3841b05c1247607580e08fbb027c3ee48af9bde38044574917851a3b3a487c52308360d6c5eb85128e0712cc38143438a9a0cd41a1470788360d2438344579802115a481c41b0a2123f60e0874916fd23e6309896e91ef04a447ac4bb093d034e069850291e704dc33642ad826604e415641eb96fe092c5bf81c103d523c61548776824f00a409345e7876226142f348ef806e00d42b248ed84ce385c71648eb806e1592417c0e908bd00fe1b6803f06e91aee38c84ec84cf1bd413344838dea120a13cc6f504f116e637a85b883fb1bd40fe42378dea08da100c6f5040109ee37a827a8bcf1aec0d6458d90fa20bc5c3451f9f0a0a247c5858d0bce3de42ed8f75085e3e6a28cc5190a3e220a474c9d701fd22165bf86cd0b011016442840491cb0f8419883dc91c7092c33648e1965a1a940bf48c997122c4447f8558918f0bbc26d839285972e2448382ca918b03cc12586fd00d207d2461cb89169a24442a9447f81e211fc23248bf89c63c4a388ce1b09ae139c38847fd85ba0e2c3fe48bd8a4a15241a481c10a2922e629c81f4884310845c348b7970e12ec094849c909b2df4444884c916b2df42e3880d027d22ce76b88f11db122be10d8e168ce72e1c25d86728d331a644088b7a8a4314842b448a99112171446548a794ae315c52c43339f263e5453d8332914b2d3440f45618d4a1582451c34d0aa51bd671d82611c71080e37a8203114236ca101c2031b9522866de8dbf1b562f346d4489f9dde0d3477643339f260ccc7ca489d8bee1ba244dc33d0d95226629e8b0b06e1225e3308667035d0416082813d034d04060db842b02012256038825903ea2f3c0f9489386a2202411e48918c261d6a446c3dd07da0f7c5c9429783461a2414b488b8c5a18c40d34883831e062c5c94881935207ec1e94879826e0912211c2330846104243bcf0b1f363c6c7c58f2d10a220b243acb7f013a093c1c5cb7f07160b721f5c3eb170121ce5bf824b0dfa08ea438cb7d0b8e20ea336c1b50cd921be1b0886d9e523cac2718f130b3921ae5bf824d013208ea434c07103e9219e5bf824d013a08ea41dcb7d102207c20ccc09d07a906560ca819905891f5670682291c1d16de40482428a232e2429285108b6316dc2d88e0d1c1e38145ec8df88bbf26d448389ae88f309340e0824487872df455783c2850311e42ef426784ce0a02118c2311b951bd61018dcc8bbf1f542ef42898faa3dfa141c2830dea0a24760481785063af2146c2831d75028e79e828c8143028405144e1956e138231cc63916f5190e126864303e91ece126809d026e19b230ac5390c291bfe43d86fe8f3b1e745c347358e6a2e2239dc7b317111bb620086ec8d7f100435f430193e20c021f3c83b07cd19ce3398b868c3f187c5bf45f98e7617e42fe465397122c2c4f78af28c8327c432042e1970e0b8c32942b787ca0ada160c2e108520b02400c919100111be2d5846e8667123440b42ed883a0ccc14f82ec848309045bf46af8d5e2e022b8c57116fd0c1e1838b808c032414300421f843e2e1a26fc48709bd153e595854e90cb2c442a5485f885210ac0d14859971210fc2854855971223fc595873490a712c424e48519e760a32207c5c7081d213e5be880701fd21362e280fe8147)))) (q (q (ReplayFast.packedGroup 6 0x1a2444d46718e621d9c31d42f3970e0bcc06986710692096408f849105ea19e432d85fb0d1201942b18835070e126a338c6350965196e510865a8c832dfc119825485e72e1c06982f3141a12542108ab116fa2dec4088349099228642c585e70d9a171c37f86751116181630685268aef276c35644978b8e0432179c32301a628345c382f301a62e1c2a48349106a19e40e2862b0d12226a179c34915622864320871916fa125c179887116f5125e1a4874d15622864320871916fa125c33885c716f50bce40386a70d9e19d4423860505e615dc3bf467196fa201c33b88cf0d9e0acc423814b0f4e11ec2bbcb3703ed125e558874d0c8209645be86a70b16132424b84910aee16fc4608645068a1ada2bbcb7d100e1a9c33b84ed0cea06cc2fd80e702b615dc4f187208c832df440381fb0992162c5bd85c7079e18343168526879f2df42e3887b079d14865be884f0ce212ca1e7c77b0cea119a069cb8701a6106a1e0c9d7101219440f543bf8c6e0efa0f5c2b30cae16f415d40d3970e28344da8a1b10fa07ac12c84d30c821364266811f10962ac450a834903ee2cdc29f8b7b0c6e275c4048a2309220f041e7852100e225a405e80d311de22b42e188a7108e1612051cf290145288e08f849d09652886073816302b524c617189308b0b1a7c35282b30b0a069a474cb7d16f620344eb88e890eb2dfc0948874943f205c7674a1d805e15f2504ca0916f9286e5be8b871432201c5068ab116f618dc32085c710e20b9c306867494332dfc09485b8942f2df440386cf0b8207c2374c6750dd125a606183c109661272092c12512d107ae5bf809d03d5285658589bc8203049408043238a520cd41914a1386d20e62507c257131d282633a8a09034d28360e88b869413171440381f083a32e0417181d0903b2cb44b846b783ee2cdc35388a6850b2cac35b427584ea0a1205bc81d016d281e34e8a58929b2dec4a682e6906f20dc15f4a059a7e225c69e4a0396f6184c4ed80c912fd28063468c05065d27ee0f6848893e73b3c4eacee511ed0cbe19e832e83f314a403881f88e3f1c7c5ca49cd924a3c6a437c5e910dd26f64f788a48b1f37946f6858f13a9256e78e8f2c834b36f40d28dbe8907123c26a89b8845f379413f859712a6120a112ce0d1c1e08bc112494f937a36f2462cf9314da3e52211c0170026108a2e8c015001a23122dccb7f0382219a141c5b9050507f60fe82828b9316e42e4427d83fa17220f0c1e104f909d60f0827480f301e42e8492580f23c3247bc0791e1508c6118895a8407080c4ad42799c6609e22eecdc90bb913f61f284fc918f21f44e645b78b6e2dfa262c4c516fd09b61368b7e8e3327c438c434386862e220ddc1bb124922f647b8b86882b105445e48af918e2e1a2ecc0a5015617623d9c1b50f6519a643f8668872b1d0c4f986a507290116022894e820b22bc2da40d981b204124fcc10d056527de352882293c334fc69e89e10199257e4af8f949047184c41149f58a4a142a471c8090eb51bd608d88e289071bd4241409380de024a4cac9951f2527b65388f9490ef1cc43f045db9c2e130a133c5e11dca176c03c8876843b0cf410e420f841e099a4f5c0d7034d27a61e2858e825f3cb4097498f90a2263a0acc15b174e0562102c2050bb92576771895c93cf139c70b49e5856620f228ec4c10a3a0fb413285688b6f222c2db45f98c1a17e2422c84511b215924c2c65101a206ba07ccb37165a03e222bc4d5130903e65c4834908ad037e07c80df09d911ce7c98f95070a1234245847293c70acc41049e1800a225a05bc0b9016602dc3e244c5901213120abc18b02ad239e1448f8a848f091c12248b39dae3b6445988e6936321743d547f39b2e2df46d58717136117ae4ae85eb0fe509565bf809d04a9276676589b8907f20fc4ec49dd8dfa09124ecc639013a090a4eac5b50436385a4e6c9d70c66177a4e4c1fd0b9226121fccec309aa0fe20aac03502a924de49b8b8892cf2e242a48966938f38c413c49c59b8e17724dfc6fd12d1146e28d8514937b12046df49b99dc22572187cb89165a0c3c22c45858c0a16124dbc20d0c8926c624483c489fb01c427e49ab838a071c0d149a186921d024cec037006a157a4cac9811f2904be4288f29025d264e4bf8b7a93230f146f7415d81ce05724c7c281025f0d84097498d878a16422f3c87116f513c67918f25076e179a1aac4f106a9262e75c8eca8bcf262c2f349898b22165a4c3cee112ba3c1a27cc973000a13e24c2cf131c0a1c447188279051a380470b85cd1d9e38b4772826700f23adc2e883f99d960fe22dacdef1bf220dc70085b493073c5c3eb42bf9c5a099a149c2bf0525148612d85209303122c24681ac84af3c2478b83891e51055e12b815692ff222c0d385c303cd0fee12f83fb0a4125f630785f884db20342638c3504d925ee30181a689d313a4756490f911604322ddc3ed0ad113d62cc859a88232e2419e890e87872df42e383c281d703ac208421384262df40d785bb09e90a861a482a092f3136c5be481d985620723b8cda90ee22df211dc1c30e8e08ec1258b7e8ee313743b84975876e06b41d8cf2307623c92420c1c512d11dc61e28771013d15564ee8554903b02cc05b8970885b3c8c79283b7103a10b238cc84110ba15d22bbcb7d0e32) (ReplayFast.packedGroup 6 0xa760798804827322bc0998139053a10d429281c308361d1c28544c5856a158221ac43516f512de0788229845207ca21ac34900b2268431b84b70abe10d420d84c5026e027443c84cb04d609cc20086d8898b01644d0855f09891b6628b888c858701ac16146b5901221da345c907142919661b285d28beb20242fa45559662155225bc1c1096d03de3f680f68beb1d142b844238d120f4a165c26b0d690ab636f878685271cac384405980b20a4c457841f02720862149c05905de136c3d6838f0266086202cc05917122d34177874080b3106c17784db071e0ab4099805908020a4c344875c80b30bbc02c41f797121cf45a682ca80b307dc5c4842300b210842808b4d0e820d2c28888ae8b572e2439e8b110add06de0db891c8a1b143c60f850c8b0b068c184891c8abb2e2428089ff13fa1b6444587a08847136c3c48b7b03ee2e243a384230a0227fc4fe86d90b6d108e0fb8b8909b62d343d6838f026608643a040f793822d0c583855c809b01340f940e581ca03dc211455f825622ba288c1390e4108ae3778b80844f08ac11381ac890b1c5c4e244059f4612120fbc1f716f50d760e3858283ef07dc17789a083ef106c31b868b03ee269428841f78d160d242fa880903ee2cdc1778637055e136c47e89370a222d145a589a9133e265c252891f08322e041ae85670d4a1e1c32c80d486bb18dc202899f096e0d72202cb81136a0d242fa880903ee2cdc31b82af080a26a41ae855f0ace1eb40e181c5038e16ac0d18001034e161439144058ae210144d747c58a8a2e4a288c511126e12da3d5ca6514ce26da3cec11f11e90d761b3835d0a1512de0e188090ae10fee25b83fa8413202410441e983d215823c4c12b071d1d0e4f68f928e4304cc0d1468b88361d1c3908b4d05de136c345838f025613145bd43dd88020f72390c2ef13411c1639e87e70aa11bfe483834d0e811afe46f86be8d6f27f437f456f8a96316c2a345518ade307c2a8469b971227bc28041058fe6041234bce1704f119fe2c887dd0fe519de7ca8473144a237c4a04661966a27da320c28d13e5179e76782ea8af71a5c33f889c85d73c4c175456d96f6202450145218c261e12284c3290f6d13f6711810689eb14743448b9307bf0f7c1fe83d6878321f439883c089df24c41ea843108661a22062cb87018a12cc5e48259090218a4270c53909f912465c48b4d10c9120600d848089070bdc320448180320074342410982ce04221fccee500f108be117859307f1115e26a8eae87f3139c2cb43598c0e15b2175cb811d5a135475b8ee500f20fe20a5cf1317023ab40a58483139a175a0bac4b30211052e5c08ead090605fc49282571e3617cc4c7410984961202083cec31bf22e047568456818b03145be8ab310e22dea062cb7d020e052c33b874717120d643a18b870212070c0628ab30d4e1b3c33a81e502ee05d40bc8b370a1212543a6849082972e1c5bf8129020e070c12a4107820e2df4559887116f5041e1758b8716fa052c36786770d9a1edc5c480c509de2df436786cd0f6e2e241ac880715661a9c27a8103020e1dfc59b81f70842138227acb8716fa1b3c36687b717120d64559867502ee05d435b84950e9a1242277c4b30836021a270cb7b16fa1a9c3c485c70a561a6c06f81130f89134620d840c89232dec3d5858b09910c7612c881a85d719dc0a58b7d1566242448286750bcd052e0a58b7d156621c45bd416b8efe05ac3c3429385d60a4a0a5cb871432052a0bfcec309aa13d20b5c10f02d5052e33b8b89120e03145bf8b87156206645be8b8916fe1f1c4868b8704962dec40887a7063a181c4838b2d069a1a9c5c0874d16fa171c276814b05661244059817f12b2036c15a44918e4212cc240c0f302b503163ce80c50e8e259c6018b86879f1c141d9894e818b03140e88b86859f2df44038b7b0c6e171c233894d11d103161678b7d0f3a12041e7867706b2201c2a481f7018a13bc5c342cf859e19dc24083590a9207dc1e7cc03170d0b3e5c0867709022df43ce84e115de24344858ae70cea03143308b7a818b19dc270879d16fa2434485848115ce2e1c2688c03079e19d456e8aef100e2dec2e3883f018a12441af846d0a4103165bd8b7d09c219dc486890b09022b9c5c3879d18060f3c33a85c708ce25fc3db803715de20fc403888b03620b3c354857b02520d6424e82f504660312330cb7d0b8e119c2db44818cee13843ce8b89121a2df4485867510e22dea1e7c90d079e2dea062cb7b04962e1c09488730afa017c2c1806509020da406286610a55229e25980f30f851e763ce8c03170d1e765bf809d170e1e7425945bb8b762e1a439cb870252127417a82f7137e17ea427c7470ab11e765c38b7f0b0e04a40df81bd0bf612723b6c79d17011d9e12c876c82d7297c0bf816b035d19de5c381d1170e034c5c4876715622df45bd83af16fa21c450b8676908f0f5417180970136248a3b3cb8716fe04a404e84b30ce61d965bf824f02521dbc439467385ea107424e462b8dfa21aa173c6eb05cd16ee17188b689df0b8c25d84550a6a1274277862b0d122dec2bf83d48a6b0b8c339425d8a6a16ea0f0c1e104b91c665a683be8c830bd432040d381a6106c25980868d5b0f7c3b246778cea0ad437f42f383f61272069cb8701a60bcc24a84330862)) (q (ReplayFast.packedGroup 6 0x27146f7827713ce083a083c42b08521a22082cb87023e12cc339408396f619143d585bd0a05016e5c3811f099a12b424f4039899a127a019cec3102e179a010cb7d00423f345c384b3023e2d3420d84f309b2133431a867301e6056412981630692106c33c81250a2e13d2010cb7d170e047c25980211eea27bc5a68673006630f401c805b1c461f4412787c1013a020c508810505ee25542b08107165a07ec259844b09f604bc3e181b3121600dc4bf8b7a820f13cc062845b02b2059c37e8878820b093c5c3811f096619cc31a83930896112409389550189020e04e8b870966047c423884b01060274127884b170e047c259867303f60bdc4aa8b2d0ece05d437e8037048a156c5bd816711b2237c2798985088a0802041c635061a112c4e186b90f85016e5c384b316fa047c4238ead0ce60414146805b170e2df408f8471096619cc38b8d970fb636ac6d989c50fba1fcc11685b480b71b6445784d51d863cd47d18d970fb6080c00587171b5636cc4e28df30b620afc0fe8eb70b9e11dc03c814b00b6020c17b8b7d0e2e36ac6cb8189031a34ac11684e11bf20a9c06689730b2e346c2c9408381e6056202dcb87023e12cc3398635083e132a01ccb87023e12cc36c89ef115e23fc5958861025e00e427982f3156207bc1428a0b0c8a237c35780dd11a100865be8b87023e12cc5a48b4316f600847c98f950e8629dc02d88df0b7a083407984b316fa047c0ac81910ad600dc3b3405b88e603cc13c4021970e12cc02d8b7d023e2d3442386d91f0a22bc3398fa3050e3ab46cb87db0406002c5be87171b5636cc4e28df30b620cc469581ed0fe637bc70384d70b9201b401080190966047c79a80f304a6096412e84710a720ecc0ac818f0106027404b8e230b0a041a041c49b07be100c5c98227010607fa143cb7d170e047c25980f302b206240c68617054e138213cc18d02b104165be811f1b2e1f6c10187171b5636cc4e28df308e2041471189c70e2238146fc822d882e1612082cd970fb6080c5be87171b5636cc4e28df30f6637e47028d2b0e2207b408282788447257c7c9405b83de2df45a18b49187a2e1c08f8033096622bc36c867311fe2cac097863505ee13cc558805b16f507be47f8b2b10c225dc5bd818793b618244b7405b91fe2cac09782f310c2276c3c7894100b607ac15a88dd0366183c0d1896f036e0e7c40182d6825f108420d855880b72184595855904420a1420d814d05e61c9201ccb8705c6247c205855880672df45a68ad1158e3f3402d8b7d170e047c5a688af09661b643398b011f462d245a18223007204bc0c38b95154a162c7c28d970fb6080c5be87171b5636cc4e28df3162237946f68e0709ae2c2c25980f315a23f347ba8acd0a7a047c79a800b0b62186c3b3825908e23ab40f7802f08a217240198a7112e61a147ca8285010600f2097cb7d0446162c5c3811f169a2c2c45784d509661b647c28ec30ce6365c3ed82030e2e36ac6d989c51be62c446f28ded1c0e135c0798ad11f9a3dd429e8f351f46002c2d8861b0ece09642388ead03de00bc01b845102b6172401981910b9e25cc34281d9007a0c2437e8df91c4638044e38e17051a0afc7678b7b13b6304c175856b0709016e02d8b110a7a080202dce230c362df45c3811f096619cc36c88af0e2e365c3ed8dab1b6627145888fa300b60afc2c787dd0fe5016e5888ead16163dd429e8eb7025e3e4c7ca848b091a13547618ead1b2e1f6c1018b7d0e2e36ac6d989c51be637946f68e0709ae271c1468ecf1dca3b2c4dc8925001616c42e485cf00f203cc08f8f351a36096423880cd0d0a1f741db83b3007a1fcc2ea83090b4a37e42c885971a56016a097c4d51d863ab46cb87db04062df438b8dab1b6627146f98b111bca37b470384d7138e0a34767800b0b6217242e78f8516163dd46288f3505d6218449f812f12dd08065c3811f02ea092c259867308e2027437e829d048a01940b3843483eb019414e412f8c262dea041c3090dfa13f201ccb7d044600e202dcec31d9626e449282010b363c2478e8ead02960a1c271812e8073162c5c3811f169a2c2c2598673162203cc563853d187a186c3b3825908e200bc228815b032207bc01981ad007a01ac18481f3045a1ffc2bc86470f0900ce58882590b1612cc079853d00fe016c041896509f601940fa803900660e644ed8b7a83df11c412c84b30ece03cc232845d083e13ec157868900ca07d401c83d103de07ec47542238b162e1c08f8b0b096619cc36c8b1101e62b1c5668b010a7a2d0c62588d911ba22c44558a570d6a053415981d904460964015422393021194542845d083e088c1578aa1153e1d9c12c84710d12267427d81ef00ca00e40fa4721854e185a221c41308861c0a2c2c4fb0b091bbe3cc80d48db32e1c20984d30945191e3238b7a82ff3ab40bf46b5959a2b1c530465590ba1952148c00d0522157e03485628abb2e243a387ee8a171d1c2a944cb8d120f9419883d289872e2459588c281032dfc0df80808983070c040447184b21dba21ac4fb09e50f16260847084ff2cb4303878a841f1f742438db3138a12241e2858f1bca09fc107895309850c4631c809d0621097e3ea89e080b30bbc02c41398c6e1ad202ccb7b00b204e412f84210a01097e09c80590ab90976257825f04b9) (q (ReplayFast.packedGroup 6 0xd4e5be858b16f618c431685c70cbd0d1631b8b7a864b01c42144307866a151a181c6a10da50b5e171892e856f13ac62085648483092c4ee423d8c720f94186422189661b620a7c6390dea053a10fc8df057507be1cd84a31562295a0f3c6a70525062626686ee829f062419a814f0c720f945bd863707a60f5c17a82f704660cbc1c3838d087e1a320a7c639029e062410f815117020cd40f38b2d0f921efc3e98129049e1d341ef849b11360f945bd858b080607ec35f8221066a2cb439986ab130a0ef40f5800510ae0aec1928ab1097e192416b861d0c2e14640f742218856117403880ed078a0dc210fc63716f5053e0a7863716f5053e0c4834903ce2cb43e486390f7e1f3c1ea874d1702106c2f38b7b11161a942b082d90f0e19243258607029e0acc15d81fb0ea9079e4ff89fd11162dea0c4cb89031227fc4fe888b16f506260c486390de906263e487d317122cb445185010aba155c29e818916f506360d184fb04f5062631c81e7052a2e045c48b2d09661f243df812907ca1fc4365869503f60bd417b858b043e1aac39982b303d60aec5588aaf097e192425182d709f606240c684fc843f1d8c37941e78c6e2dea0b6c8df0df1035e04e82b68117022c2e18b7a811722240b6891113a2035c5c389af169a022c5be8b7f026e274404e81e70479022e2e2888913a2218455788cb02da244406b89af169a2dfc0458b81170e087c1108b8105c60fa412042218d4e088206bc99701ad079e5bd83510c26149a06bc08b17022e1c17180d7156222f418185c316f5035e44480d7170e05b40458b8105c60fd443089d1060e12ec0f340d7970e035c5bf814102da2744430808b17020c9c1fa8345165624442dd831504a90d161208b86864f0b8c5c340d781162e044448b8709761b3c5be811f01ae21844e8858905c6127a181c16d13a208245bf41e79702232c46b81e7064e0c0a18ac1c30e210c1e2e18b7a84832e0444484210bfe04dc0a084b116fa12942e28aaf11520c540f38037060d072e59583c7186e154a0b6c08d011e18cc5bd41158566191434f8a6281930e24794409388421a3a045c08b16fe22244e88911170e024c5a38b41135a03245bd85c30252045208bc3310eb9045643088cb05de235c46c88df11ba236c5958b7b022a045c1c94115835e061c30481150a1d045e46584db0cf62df434e816d06a60d12064c08b16fe02745bd808b13a22e1c04989ad0192035c5bf8aaf16fa04dc309852706a208f2064c88913a203242e18b7a8193079c3ab835116f6184c0644093922227440498889011e02344d7863316f5024e5c3808b0ada022c44489d103620ed417782f501262df408b85c316f5045e5bf809d039604dc26088df1376265c43089d1165624444658aab0812182c26b896f0482045c1198783147a154a204c8d911be2dfc04e8b2b035e035434f824d0ff90ed60458b7f13a20ed40458b7f013a265c444886113a22cac488813709822dec2e18589081216e42a943b596fa17140d483b48adb27444308b7f0ada22240d488d30b862dea388c5050aa515b644482ef11a6170c5bd40938b8a0ed2045c0931112023c045808d0ad9024e5a68911111221844e88b2b011e022c33a80d716fa2e1c08f85890e22108420d80930aa51c4627984b28127070c39e86f280f701ec049470d9712106c49b439b970e134c21384a2858f2df42e38aaf058d0e661cd839906d2202416c434f95560d3a13bc9d704ed18a617186288e0b221416a434f93be0d3a379c2590e191bbe29f87c48daf03bc0c481588d7327d45c446b785660aea35ac5630d4a202426743198b160c641724231846236f410187db1b2e2f2c6df44ef89de2e1a262c847170d098e04684c4824b098c092419d833a1bba148c1c7052119564f886548ce71c145bf45f58bea2dfa072c00f01c908261048b7a8c531e745c3432f865e2e222f6ca0117110e064988b8684cb0e045c4422784ca089a1f5c91b07d503de54c80f6836f107c0db450d8a1a2dea2a8c55116fd179e48586b68a9f24044be443d87de10f21e3c54f1711007604780ab17122cac1e34019803a00640d045df8046007c0d0456d8ada069a2bcc0370179072e5bf81cb0dad1196232857902b516d6250854a8b372e1c1c78bc50949142e2858b888adf15bc5c443d985520f622c6c1fb0b1a18d22c7cb8913561a3213cc539053e09e22c2c5fb1135048609089ea8b03276c5bd457b8e7a2c342ab457980561cfa181c037060513f61f2806709ea030c1b880430f6113d61f2806706d9138649d80ed03e5135e5bd89db06a209bc236870105a112b6294833d06d901be03783a506e1123639e8b0d0ab1122e5c384b1083618d223bcb89165a213a239c6df0e6218ea22ec53d0a52155a226c4190939112e09486d116fd10d643e89e48857093429481c110d110a60e085290fc90fae3a7877287a32e2439b8b2d0571049609282be878b009c162439f943a06b20f7c06d06e100fe08f81ee805b00fc01642eb961a24443fd42bd90160af216bc1830d520f3414e4287850e2dfa14ec8090ef90a1e33a858084f303cc226427790fa177a113c3f70789083e2598960841b37b4703871084031bcc2f641ff896603cc30b811f02b107be2598628831f0aa41bb416393860faa0a5c08d0af504963ee84871b66) (ReplayFast.packedGroup 6 0x2e1c17a811f04b219e438380f304a61424377868907bd07be5c384b282af0d3447f890715de2bac56e805503d20f0c40486a505b20da45c381d7011a0c142598b8709de2e0420d811f0bd6043c1cd849d09460bcc2d381ef02d60ea42fd84cd018a07ac3ac886311be025c157843d0a1e0e441ef88ef07da055c37743c3970e06ea182cb7d0d9a2df440682c683d328645c3414196fe092c182405595ce241c577890d12160d345758add0282015429f8b7a80ab2e1c20d87550252120c33580548283241c1a687b7028207a41e182d7170d0f0e5c08b870252120c3348b7a83d305045c3841b0ea905064858aef15ce24345bf866b0b6e2dea02acb8716f6070404e81d707be106c29287070a2e15143528141101207a423c83c30b06015439386348a7f2dfc2d787a08a3714fc28d417f82fe2e0216dcab109a60b6a148c01305210a160a6828485f70bec5ca8aa511a91a1e368840c8cb72ac4557821516f914463dc8aaf0a222df232bc0710a52195a016cb8105520cf40164657838a204a328c015001a26ac0fa462f80e2204a2f5c3490e9916be5c385af0d4a2dec31b863907aa2e0444585e7093617ac44d46178692226c0e780c68bd70bdc1f283490cf214a4038837106fa0dec1ae843f106916be5bd86370c720f545c08c1f165a16bc5bd8639183e2cb40eb87510b062dec31c863706921b2a2d7c88b0936226c3a385e707ca0d242c186790a5201c4219883506f60dc22b9c5af0ae606ba2c1c3490bf619e4267c4cf0b05166607a811f03221b8c25981588acb0f545c0887b1362162c24d411981d20464417872102b104461f7899907ad042e08581110f090e861d0882889af08ac26b446580fe1192284c65b09e513de2f4886c83cf2abc40381e689232df45578a08831b19bc0c6445f8bce069a03fc07f08bd122615980d50d0d050609b814108a712245be444f96f6222c4714439971223fc5978264883318dc5a68276874b2dfc09b886686eb100424d40b3816602b440386a705250856259811f09e503c607882150871032678085e901910dbe39888090ca1085e2f589b880f7085c1d2807a86af01c445c42e78da213ca103c529084e14520c1c9b912ba25242cc40dd96f618bc30682e6818f0bd42fd868900ce113a034cb3511f1018e1b782ef09ca07ec1718b8107c60acc15d806906de0d5c1778c47156213940fd82e317020f8c5be82b3057612fc2b2806303f60b8c5c086550366031c06e81a70c8a0ca2031cb2d00c607ec17782bb0b7a2dea031c1af0d821e8c002820708321aa41d3811f0b4e018c0c1406996fa047c5be835700d20b8c5c082b303f6114c1ab80c701ba1914284837488a7114c24885bd16f5124662382e317020acc0fd81af0d82081c1a283a709ee1242031c4f70c2e018c248456583f60b8c5c0865503660acc22980c701ba069c322832888a71abc20c841b023e169a1b7c56505de13940fd82e317020f8c15982bb08a60dba2b4cb2b0919114e17781fb057616f45bd436f971227bc62382e317020acc0d7820706de2c2c493847686df0b8c5c082b3188e06bc10383a7000a004c17b829917122ac45be84bf023e2cb43d186a90306185c03184b30b4e1124222836e86eb0b8c5c082b3188e06bc10383a703f6106c29185a7068a114c39c83ef06e915965bf81fb05de0b8c5c083e316fa04dc0df886689cb2dec0fd82ef05c62e041f18b7d03d6047c272449186e20dbc1f782af0ac90f8e15982bb155e16fc32b425b8a6e096c1f1856883ef2e240fb8c5b0921182e19a860a8aab2aac4078b4b0aa90f161e28b7e8a432cbc290472b823e102c259472596fe0c6c143438b82520e2a38ccb7d1b5213fc3464711841a271a0c3c977030d1bee3b885908b9b0f9421145cb8b9617344a48ece8df31dec5c046f58b8e2abc36686750db3275c42e88cd11951226557887088cf1f7424443c9908a2e020cec6cd08cd035646e88db033a0f2406a46d385ea0bdc4d546a183f61adc5c04211966e0842348c6610e5d1a3e2fd84c88d1b36cc4e2460596f6222c30281a68d070fa42114563814e209a166c0670ac507a616681e884d309a41388b928cf721f438c464b861625b442d85fd034d18965bf880d07710a865c48625054119267028e1a8c671dc44c4461d9d8613544ec42938d860a4a30cc43f0645038e071897e8aaf1d1c2ab46118a7a01c41b6460b8a9220ca0eec3fd03b9087e2de821e8097012c027815a84231aa410888228c132024309870082fb12fc55886fb02f917fe3488b7a82ab03cc0aa440f881e2df22e2c9fd10ba17622dcc53d0a4a15ba2d3cab109450ac629182b08b132e041f980350c21153629183350a9a14522b6c7471045159e198868283970ad40e5456190a62e1a2a3cab10b3514665bd880d0c6e0b9a281c5230ec103ee086850301f606ba270c3a109c20b12287c58b13ae0f5a275cb7b13b6082226bc8ef0ace106430c42b18a920ac2087c787021e1dfa252cb87026e22ba147c3e5051d127e37e886688bb13ec170442b9562218c18c442994f6281a204c60b12ee25ba1fac65101a20ef44ac43c78782202406843c58382169a1dac747109109461288568871b0f943d742dd86a2201c16e434588322ac4251423d8d420aca0a7c14f0c721efc3e78345047a0b8c1778b810936))))) (q (q (q (ReplayFast.packedGroup 6 0x2e2459588c887ff2e1c08f88ae85630ac413f43fd971227bc185856886e710041b943dd965a0fd21b9c2ef06e50cce1f2868905de0f72133cf8511660ccc13343e983063c1a1f0cdb30e71018e558865b0726107c03185fa81a32cd406842db83861cf43a44285842a196c15a828505b50ee655884db11a90e9639e8b88824300dc59681210f0d0bae39e8b4d05d50e1e34487df087d03f617780fc85bf26e42fe411d85be04721afc5930bb50d1675b8344805b106c5c084b105c600b21aac99113d1029e05387a4868b160c3ae41978662065a0e4cb870846107c31a41978ed2065c02e81c90bf50c065c487b70b550ac648685aa84ff0ad4280427b970e109c25e426d970e106c3a94239971227bc241423386aa3e8c23e421b8552148c1b64207834619bc23842018c522e220c7c539031d07564f786eb0d35074e40685f11b2e17720bcc45900aa2bf20bbc21b11d90326064836082e31084261416589c63c4c78b414d96fe18dc136413380e21ca208cc4b30dad04560f78de5041903f65c384db0b35039675b857a819f2e244d585ec8143027431c83b8810f12cc36b8502808f2d34340403782ca04645bd841b02ca2174000887b067a148c04380471282247c08a8137040e1454050811502ca03942f3833d0836148c000813710f62dec42e80471282081c28a85a7095e12a41a2891f13fa023c055809d07ca03f415785d90ab612d401b840307fa1c4428b8201019e1bba07ec5e70c29028605080fd026624640b8822b07de0f5c1c382cc8267179c19e85230b8a13d208cc91f170100b65c0852307c200b208ac85d16f621ec2f38087022a0abc19e83e50c2904564fe857515ce09fa07ec5fb0a21011e0438523067a2dec20d81650002023c07e81370382145459b81bb0232246457782b10266027440483a90566045402380ea826705945bd808701fa07041d24119837603f40e08137074a21ec42e89fd0aea223c0e088d911be00040478747101219ec08c88090e8e0cf420d85230a2a2cdc08786a901d6045208cc1af05620ea207ec5e7067a09fc57385c50e81021e43d8b7b01fa106c0b289fd10ba000408f84b30266021c25985e70a460cf420d8001176e1a2438d8118810f021c48c89ab15de2b7420d865b1282237c29182b10a9a1dac53086a9029a05e413d818d05660fd42e8811516fd021e2e280868267106c25982f70c6904c675c848e81fb074c098817703aa04cc07e8b810d7e0004344849a81fb04cc119813116f6074c5c08177165a27f442e80fd0cb6106a119c13100022bbc0b2811f03aa04545bf81c110d5081e282823305ee1ee208acb7b0c0e2cb42d788090736044c34486170f0903f608a8940808f1aa407e804702f2043a099c4330266196a0bcc351101208e2099c165001e04c45968001040e04cc21981790d52210213fcb7f0b5e1e820e9c131069a075417181d3086611520e9c00103a504c60988b8103aa000422582e3086611520eac85d0156023c16a8601060220045c083e100e212b20b2cb7b02ca13dc1ff84271069074e17183e9084505960e98b7f0b5e0ffc21381c316fa2abc2e3880d13fa217459686a7107613b4531853502ca2e0443d89410566181c13f81130735074e1ff8b7d00022dec27b854903a6075405085fb06be13422a4c3ff084e20d227bc54907fd13462e38aaf10ba26c417281fb0ed90c7e596831e87ff2df45bd84d110ba2abc04783ff064513465be80a5155e2dec2e384d1086615940008688819313dc064405390122242026c0530099027e04f898d1086253a225c68907a904ee09d844b16f91d8e5c082e30b111d8604b87a88e33177438c8d968b5b36a42d6475d93aa18442afc9491d950cde094824b048901f603e83370abd07360e6843a8cdb106c25345ff970e17ec3aa443787ca10da295c52b0bfe284a214ca59085224d22eec4df138a17744508466826b04d4126866c8ea31cc43fb428f80e20a3a3a7c597034226323a2c9e911da0afc10d86c08e830f9430a473f86e2009c3d847398e2e2712397c9cb136626ba393c71713191c8629c88948e230cc43b046eb9616015440f4207866a15244d582068dc7119c4c646d993a2244c4b746cd8dd60c62360cdf913191a065bf863707e119565bf85af0e8e090a314c9ab087907b60f689c50bba22844fd45ad84a636cc2ee87191b2e27ea0fec5ad03f9025612980948c233b9c47b45fd9dce249203ccee700f1172e77289248b23205c2e54583902e3b42146c28d0b9515ee1468ed0857f386415f4231846237c22a2c2311be5002e118800a8407080c6f8453f840637ca284c2030015027e04f859089df027c6f744df8fba137a243c7dd090d07b60f684de86a710041a941e78d86079a063c331018d072e0e58b8889a302ac36c414b8e96052a10ac215170d06a617781a8891b13445c344838af62e2223ccb0b0c210ac619a82b0887b240c5c443c38c522e1a1ddc48d1711098e3a5826287370eec5bd43918c1a1d142fe431588420c5218ccab1063104c643d865481cb04c4072438b90fa1e5a16cc9ef08ed07f62d881fc84cb093c1c541fd8e2207f2129c1ed090d07be6fc84e70c9107a639880910d8e1a0413141578a7a1494132405596f62e1c1a6890b121a241c02a81e902ae12440f7811f0836128c266849d0a3a) (ReplayFast.packedGroup 6 0x4dc25985a70e622cb41e38b7a81c70f5424d833117022dec2c586cb101207ec39980e281d70fcc0754139821201d458689ef000602745c3837507a204dc2464121895213342514109970e1c3400140eb80e2086a074c80907e901d65c3800300ea09bc09b864e816312bc29983f704a101d6075873d000602745c3810900ea03ac0f4873d169a03a42d780b08213054424d833117022dec3b4880906de07ec399865b0eb103a607480eb00062e1c0d482bd0b1a2d3403a81e9165a1f9c39e81e316f62024334836f0272275c1e3873305aa0acc552872f05761b7c239860d02420c5a074c2e1170102c631e863f0fea0c5a03acb870212000c09b8119049e12041c6806707ca1c4429682c506621c6c34282270966085426c85ff041e03a4058815b00ea0774441410981d604245c38003028a02741ea8b8101962dea084cb87000604dc259809d042a1d5408282f7021209020a2c0eb120e2d3458888a505c227fc4fe8b81118e2dea075c0030e1a2e1a071c3bd0575000e1ad8b870006038c5a683d50136025c22e40e3800623c4071835b16f619cc36486c700062e1c18082e30915038e30d800381d62dec0018b8701c618dc08840e386b603ac0018b8701c62d3408840e381c60d6c3d08b7a82230f941988417036e1ddc2fd829f0b9903ae1ad8b7b1702032c071cb870006041408f84710459034e33a84c6810f12cc08f83350a460e841f2808705362e9c2be40479d5a2e0476184d50c81000e5c3811f04420d6c5c38b7b00061f9c02380d307aa026c04b845c81a72e1c1ad8b7b00062e0406587e7008e0cc41f2871b07123c4c780874d1d860dbc39e88090e6622cc7118ead09ce37e469582530a1216cc13e85cf06ca174c59683bd01a63f3479a8fa3023e12cc08281c903f6038c12983310a7e1ce46d9874101e609646d582af09ae189455780a10dda0442071c1ef138e245c4ea8f1b1e5a214414082671eea2a4c071863900c6143c15d40e38a0e1b742ad82af0e81034e5c3835b16f6000c3f3873d101216bc3d08507169a2b9c2f580370cd618343388390819707a417f866908bd000e001835b170e12ec08f84c5169a247c1c3400380062e1c19883e50e361d0415381fe80070d6c7d18b7b170e047c5c084191e6a0bfc71184e71bf2365c3ed85090b663ab413e871706de1cf4404873311663e1478984b30dae278421683ff1d86179c2e781d31c46139c6fc8d970fb614242d98ead04fa2dec1b7835b0e7a202439988b3170e047c5c0841907fe3b0c2e78b2d077a179c1a784b30dae10b44f08f3505fe3e1478985af00aa0d2420d851d04da196c25182f307ea07ac3ac8941099a136406980030b7a218c68d84df090a14fc0f789c7122e0fe42e980cb16860ab469584ef106e3adc30e834110a20a042f080e31b2e047c38b825702fe08bc6d5817304f619e407540e386c20a247c58f9b028a3e5c7c48f791eea116c0ac818b02de0eac01083990a561ed435280e28197273c2de85af165a2e04404873d0e660ef41a782ff162205e432a83f1056a290c3f480cb053a1e1c36f86af0c8e066c2b541d39f9a074c69581ed0a7e07bc4e3891707f2174c1e682b115c20e747618ead0fb607b429f81ef138e245c5c08df90e7a346c27788371d6e08140bf822f1b561d7c3d3439d8a0e008431885c70d4e2abc21d86e88563179c25982ff16222024596873d025e11dc32d82f313fe0ad421383f483a73f341a78ec31f462c447568b8109ce37e46cb87db0a1216cc1b7873d10121ccc4598b2d1c46074c0ea8179056214fc7ba84210c620e7443f865b07e236ac3f48467055a26444e4443b8b321c22213c88b0b290f363da867500410e1e1c3835a87872ac426d83c6870f2cb439e886511e10816789861d0682283a0e7cb89039e24b2043c11f0902021a0e9c1d304090d6e5c384b31712106c082863505ee0802149c69d052502b605684f086833c4c2f98f1b0b96157c2fe4329856620840d742ad9f2a1d0c1c288df02da25044e78a2f146a0ab2183c8090c090c0e1a0830685ff24342fc42179d723b2c10b42d988ae258a057ce0f0f3e3832056c0ad015e22ca13dc49b012e1a3a11cc025023e2e1a119c449088a13d20efcb8913de15a2012c4bf00c62e1c01281050459018e0ef8b8716f6304c2e185bd1012031c5c4873d04662b5c57086ab029225c41d480628467031c5c48b0d05b22e220efc0c7028d05265c384d3082608520a3cb89165a08e2063cb87023e031c5c3867904d903e6304830280a7014c5bd40c7818e16f45bd40e18bbe2782063c0c717022e1c07080f9170e10ea070c33d070203841e140f996f6031c5c08b87023e09ec07c833506b500d65c0803507e60aa42c48be905fd031e0638b86828b124c0ef823304e903e658689bd0b860dbc16a86450651031e0a2833d01f2031c19180e1886210cc24a85cc818f051407c84bf023e00945bd85c7079a031c08f80e0818f10c421980c7099505162138b7b0b7a0dbc0a28ab1125227bc40e4145842a106a07cc4bf01f200941c3832281f3051426d8ab116f61cc41e380f8828b085420d40e187ca0e3c27982f5028e05140a480e1052d11f62aa86370d2220243098b3507160f1c4dd89b3154a11ca1c3c43108660e1a213cb87084e182a012c2f70049115632e85428847)) (q (ReplayFast.packedGroup 6 0x2df44038b7b01ba0442102c7170dc507fe1c480a283ef11d42fd40218f7600820f7c85703cd061e0c38b8683d31a9c557870883c709a41238b9283bf0e244ad41cf860e2dea0e6c8070d4e2abc0b541cb8cea1c22003c3ad000e088a037c3310a7201bc2b381ac833f00c40a9419b81221d2c18b41878cde10320bec42114ad05066f283b7076205043a740879bca020c6f68da916fa365c2338086828302bc3ea842c825f2dec16780dd0de904ae5c38b89087a19e4136411b96fa0254088c3050921042610b8f06820b2df434e86ba81ff3dec0cd40cb9d860b6411b40a796fa03fc5bd409590ba0ad4557831e81172df43538aaf0b8e204417e40879bf2380447683cf0e89020e243871880eb0a9c3bb406d828a09d2034c249113d019e0018b7f013a000c5bf811b028100e62c589d7093500ce5588392805b2e1c2558038800b299c53280830c0e1152001c005000600cc47d802d170e12cc08f841b16f600cc00180050b1a247c5c0841907fe0854082849d15620bdc1508094805b2e245a685aa800b00cc0018005170e042420d83a4800b0014019800313a221845c3811f096600b45bd855500ce2d34488873d077e13cc3b18227099a13641dc89b311ba01a40438b8680d315bc2508071000e0cc40534067970e10440018b350e622dec5c38033042a0f0c3b1402d83f621f42c44005970e00145bd87e7005a1cf40198b4d025622ba002c003005a2cac0198b7b0c6e1cf44888b4d000a0f94430808b00ce11f4036861f039a072c30786d9066201a2036c003000a00cc016806716f618dc4888b4d071626cc0f1887d011621844e983e5069e2cac39e82fb033e2c0c03687f9067a183c03486d880db24440f1872f05e216d2033c911169a1cf429d8b8105520fcc5c3810909620b8c40a806d0ee9017e38b868c80bb1c5c02e402d800a2e2429187e70066000c19e8b7b0c6e2e1c208841b125200b41b782db0a262cd408f8809042218241e1823f115e0f0402f817d0b8608d423e850710fa265c3de80cb04560abc1c188268067000c5c38b7b00ea153c0a484b300661cf459588ff162204bc1ff82e10c6a08545c081fb156221843c78067030e0a144ab4033970e047c0198b89039e09b203acb8700660442034c071074e0cb2019cb870066047c4574033970e12cc08281df00062cd43988b7b170e276c43088230cc220240fd82e31702032c03a8033147a196c2e1841b084601a20efc635083e1a2419886ca80d3276c43083e5066207a41858069074e077a0f4cb890da624a20efc071065907760a2827483a717940cb832b1f09064e7bc8192825704dc095855083933b0c2e78457051906e64a2894b045506de14485e283370a247c64197905a178a0c9c82d1f19062e78e8f2e830b3c6c2eb41819e363cba0bcc5090b6505ce28485b08017002c2d841719f9a167a0a5cfcd0b4505167e685a082733f3c2cf41359f9e1682039c0730a8103c65a68b888037006c07840d381a62dfa093c66b0799047613f8b888233004c3b04109883605c207ec0ab029503e619d811c80fb06e403e40eb8f362e1a074c75116fd038e25c825a81a3024413140c78bba13ba04ac9db043e1cc459a80e880eb05b407c4005800a2e1a02ec095138900961b285d4800b000c02e800508362e2439e8854800b0f9402e80050006106c220841d0822077c175834d004a0bdc0e4405d81fa01745bd800310c2196c11c806793b60b9202ec381170100ce4ed88d2804b08cc27d4005804a000c00282ef16f6202411c814700ba0342002c0250e62000c59a8147018e16045bd803309d60dbc3048639000a1a8444d402596f620240018b35004a0f9403382ef047203440ef8075069a082c1ed406787ca000c59a873116f618243308025066208e427586390f9a18c414a888107fa019c5c040d187ca0cf444d83db0c72082a065cb3501a208f203acb890c7218b431887f100e9019e5bd84eb0c5a18e44ed86130a1a202439886ab077a0b4446986d50cce216c4bf80c303ae019c2c240758bee0eea012c99f000600cc08f802480c718dc404857080bf274443e86b680bb274c019cb7b0c6e0822002c3270439000e0318b870826018c5c380050006027420e805d026900165c380030162018c20f841d013a0014071873d084204dc596803301c600140f48063170e106c3f38421169a157448d89190fea19ac1da8b7a806700cc0a884cb09360cc41f28b8103f612542fd8b7b0b16100c10f80671012032c4c2832d11b206140c9837d00be0b3425f82350301017e186850f00e900165c3800300be065c0024033813a0dca002c05f06622e1c0018f3501d63f346cb87db0a121c5c071873d1f0a04dc6fc84e7165a16cc5bd836f10121ccc45981990d2a1da43a68b811d5a34ac2c581fb1d8607b41f1821f1f460acc29f8dab070a261415d81ef13f6001411c85c91322346c7ba85cf1c02046434b80cd06be00ca02fc003049e038c39e80eb03ee2d345c38063084204dc1e88b2d0a7a16a420e83a1013a2ffc08c84810d0a0b144138447024e13ec37e805e81d7018c5c3841a81c72e1c0318b89083501d60fd82ba80c7000c5c3806304de04dc32740638e62000c04e8075170e04dc0318109165a04e4071800300ea04243458b0d13de0f443988b4d060603ac5c08b870272) (q (ReplayFast.packedGroup 6 0x2cb438b8b7d09fe04a4125805717120064483809d048a0d441a683df05ae2e040d28dbf1b7a06ac37b84590842021400c845913de2e22042c0f3114e12cc557825d05e6021415981d901c214bc13486a7021d0216259842107be1bb41eb816309e623bc04482af0109015e049871716fa13fc09487130dee006412581c3038206d40de81bf04ae2e242108b2d00ae241c1a6868f05ae02742fd858b17020b741368b7b0b8e11b41728857035d015e0e08b89165a095c21081bf037a070c2a580f30966081c3ec80570241024e00c82730382095c0494273808209cc09488670126099a139c01900820bbc37f8b88803314e403883310032177c16283e506e109be44c807708f109ae038802d049609e429c819f0ba2081a12bcb8903862cb422c421d93b61b820fcc529066a0dc20ddc747165a152a0c4cb89165a154c13384c081bb000c6f28d2b043a1ac438b8256802b04cc0a68b7f1712004400a843f01ba18d425940dd800203720a6c13300822e22099cb4d16fe048620e875482172dfc094849e81af2dec4eb82c902160faa019cd2b006501065c3802d0382093404e8121067a14a41f281f900e20c9406b813300821cfa090c349082a070420d86b902422df45bd81bb01062df41d784530cea2862090c121013a0d2417186ad07f609340e0887904d604dc38384b1031219b2090c349049a02740e0887904e609ac09b83c516f62e04137841b04ba05341ef8121172509be20d851a84db2ac41c7426797122cb4285403d807a0382077c0ef171108164ea8611129208120fec20d03f903be596855680a312cc077815900a20ba2027c3310e990126024804e84cb1bf440c81a284c7127c5bf425f805a1d04379829f0df907de04e802d049a01c41f2833109361e940cf830d06fa07da12dc02d037a18ba027c04f03e5095e6958b7b1bca05dc47684dd015f02bc12f419f837a2542023cec3008d018e5bf8b4d00c505e60bc817309ce3794101415d8c460a5c05d866f0062057205fc259005e067c05f425187b6166c55886ec808f3ab42e78046849f1b0c368831c849312cc3b342478a72110a05ec24d00ca02f210dc279040d0806292865082670f940994003805a000c5bf412d970e04b208cc2170232086a0a6c419087904b60168b7f029a2d34001812f08361034176812d040105360168b7f00062df41238b7b029a106c3434247805a2dfc001812e847f106c5bf880d0d0e15fa11ec98b03070b7c2748182841f08443c0820e806b0cc401a8b87170200b45bf800307e62dec097845305c60f4c0068535013613ea119c171046609d20e8cb7d0d9e21320b6c98b02a706542748986829f03cc0a940d996fa2dec40680a6805b2e1c0d48b7b170e00b4045812916fa027412782dd01b22abc2e3810502e903660168b7b011603645c38129049e2e040e885bb088e206a06cc02d16fa2dec2e38453155e2e1c094809d049e0b741f28039043e0b940b689b107c608d442b84630c0e053c06c82650c7508d65bd85c7007227e441c421f83f621f418640478e3a2e0426a8659008e1b6c11a420b8ab20ae41a686ca832f2dec2e38aaf03d626c4487418b832e2e1a0a0cf01130e05020b2c613165e0aaa070c4b301e6119438140c78416031c2ef86f713c101a67568b811d86135403440b196f6275c24b408183861f2c2c340698e3a3c4c16f818500d22144088406d9e260e244c140698b4a01b2033c95b02ca062a019c4dd01c100b601687b3170d00b65bd8b87005a0f9404e8375061a066424d81fb17021afc019402d970e019c05881371712000c04082a9013a0cc417082e30842239401683d1080614f458880690ac502065bd8b81094a275c43e821f006702740338b890e6e2e1c09b800310ce224c04081bd07ba17ec01940e19a562dec4c680e101f9065e20d856080f701ec0d6406d9242065c036414b87123c4c16f811110a20a044c3814a84732e243db873a846f3b0c50f822083c324344858490814b0d1410a85a50bc205c40f08145042e0294490423590a2261c11a41dd832607720a5cf170fae08b2036c217029601b20eec22d03ba3e14195422791ce17940b8822703c108d678b87d7050208b2119c217028907760db81dc845b239c2f2817104ea089e0a281ff842e086c0ff871483bb05c410b81dc844721444908216825f2df44038aaf025d07fe2178f748017002c0c0c05f0a8905de1aa81770d820afa0a0c5e903be07fa047c6db03be138c04740a590a21b6c0c0814101490886761820f0422081622b871c813f3b0c4c5809e83370d9c780419582620fa203cc195117e01e2084cec3021104661958f850e29029609883e91e2d027e16f84570305025604f84570409023e780898680c30d2c0df8060811b2e24046819a8107023c0528094801b003408c405f890e017c041421d8b5a094c1f0421b9f3a10120a5cf9b0295085e7cd840482733e8c09c41719f4605c20c2c3f9030901e603c8184842b0d940c2421187f2174a107c0790ba5065603c85d4818f031c0ca420b932206520c1c1830bf908160c18f08813f26e47844005800a2dea011c09f0409006e011801a824304845c3406380c62dfa07ec7270df5024604880fc83fb271c0fe81c88413379442183b30c65017602e8082840b2df46d5820482233c4c1c486da81bb) (ReplayFast.packedGroup 6 0x16c2f380bd165a02e434f808113fe1bc205ec1eb043e0f92039c1b30c1a01cc13240b5872a08e2004cb4d01a60fbc3dd87d10f820c445c380b1017a1f4c61e830d07aa07ec17b8b8108de179c004846f155e2dec2e380b506520434301850f034e075c10c40b5816a02e414940d3969a1eec3e887c1062209345c380b1155e1f4c1f28151061a2e040fd8b7b051e0f2411a85c7016a0a4a05ecaaf0b7e02ca03fc30512f50026004807f0f6d02c65c381a8814f00b40df81f4813314e4230405b96f6181c02d8784806f00dc5c34093901218343c2408196f620240d386050e4616f44b54037802a00da031c8090e8e2cb41a78489057500de038852900c60cf41f2837100ca020404b843f0126020404b80370006195c2fd409389920dec28a809881030cf403280710a52018c1f2837111360f5c33c837b06fa1454040843e80c7018c049803700061a2c04c86f280c7029c049874716f6071c0e281c10132018c10d40a7806e000c3794099866a019403883e5083614a40e381c50cf226ac3478621053e0de41bb409380822dfa01bc03700822dfa03fc0f5054900de5bd80410e8e2df403f8037047e147a03fc07f010b0c140424089833a2df2042cb7d075e1242002cb7b069e07544048b430009020604b829080cb003c008806480ff0cf400a841706461864218843300cb0bdc2e6406184b2038202dc1130735015e0c584b10816154a00ac01516fe04a4020886717122cb40de81bf0bf6015c4d689a7062a1d5202bc057002a2dfc0208b8910ea04a404e823b0eae0d445bd806100b600545bf812910ce06f40df85fb00822e2404e872b031204cc131866280c32df4189860700c1016e02b801516fe04a443381bd037e17ec0208b8910ea2cb404e823b0eae0d441a6890712320f9407180710a721ab41b880d70746018402d82ca80c32dec5968b7d01161f8c3538aaf04d6037c3624057802a2dfc0948867037a06fc2fd80eb0965005602b8b7d16f618dc00a8b89169a019404e807f00c227f4040406180c200545c48b4d04cd0196042840100ca045a042c015171201845a680850842099a042cb7b00fe183402b8b7d16f6203431b80b113ae02140e8801517122d340328089010a2dec02b8b7d0b8e203437a813e811310d45c08089110e22dc392408996f6171c4eb883d119605ec07d408580ae2abc5be401580ae04bc096804100ae2df45bd880d0c6e0194100841b0d0e0d2400a87470afd005620d86b90d0e070c1218015030d02063a3860d01a5018603f81031346269c4cd805716fa2dec4068081010a2464030867503522abc05340858102015c5be8b7b00fe040c4d2834d1712010409682870002195c199812e8103015c5be8b7b101a020409e82c6810301fc0818747171204b40e180650102015c5be807f06d21d1c5c48b7b101a0d3403281b10d9e17040f88547086210cc21f868906b902060d381e500020f9432b832f00e207e4344837b022d01fe02b851916f9006e3318309003501d6079872080cb015c5be851916f60bbc02b860d13ae07ec5be83051362124202bc057023e04aa030cb4d101a17bc382405796f601841f2805700ca096408f80f3096601d414d815a80d3096408f8451073d019603087470cc6015c031825e80c32d34483806104ce2dec31b872b04ee1cb2030cb7b00821d1c031806104b2047c0aa406188322e0202bc34d07960d245c48b4d0e56099a02ac4b301e601fc381403380122e1a00ccb8109aa3b0c7568f13122e08441c44009920e02741a680570d95001e483834d09920b5c3a6890d121601841a6890705ae2e043a6809d0992001c04e824d11e61d1c5968b7b026e224c2c585c708da0e4c0b786cd03de05d2003cdab049a2dec09b889311e6100c18683ed07be0e4c55884d3099a08940328ead1d8637e447f802d1bca006469582530d1a1ac4101820d0d2e245c596858b121a242c3a382c91f0a00245c084d502e617242e7890708062dec79a805501ee19a415a87b7061e0ea4352839511c21f4c3ac816b14ae3dd45028d1b117600cc3f585db0cca001c034406582ea11c40908167048101865be867516fa2abc5c08b7b16fa203420780610d461dea030cb7b16fa20342c58b8106a6036202bc2f705ea1bf4126802d06ad00a648382f705ea1bf4126809d048a0d44131834d05ae2e0402a8c5116f62cb43a380ef004219a43db81d70d4a133c2fd40198e2e2df45c3802901c60f9400c894f013a06946df8dbd03560cc424d8061061a0f7c20185fb172614c412d4019970e0cc402b8531025201946df8dbd03560064014809d066e09c429b83df03c5006638b8b7d003204a403282550f820274040804117122cb4353810e80cb06f40df85fb00c9015e0ec8057170e1c5c5be84ff049a00b4094847101c2107427d86fd03e9015e02b804117122e1c4f7801904b6027404083e500e201045c4802d1b7a2cb410586430bf6050c05e4065805202741f2830c80af07640d08041171201c41f2833104dd00a600c8029169a01045c4402980322e1c01482f5029900a65c3812900ae18ac04c8029086d015e5c3800f021500f603286b480332e1c0208b890252006404e823a80331c5c5be84ff0032021402b8129005a219c0798b890252092c13381bb084214f401e4019810a194c00c40859712)))) (q (q (ReplayFast.packedGroup 6 0x3ee00081dc81f3000411640f78002052a010c0010041020e000808281eb000408d8b8881e3000408640e780020472071c0010871038600080fa803b000400e40d180020342048c0010121037e000869a81b3000418b40d78002037a069c00101b1033e00080d6818f000406940bd80021cd205cc00108b102de00080b881470004051408d80020232040c001010101fe000807e8167000416940b180021092039c00100e5019e000806680af000402b403d800200f2022c04506d501e603c816c81530a040544045808a11a2054c8e70bca07fc01b40a18412253a047cec317023ab426a871d011d025607f821680bb3c4c5c084d51d863ab438e812d0036214403e404184a6080c1068649015e0172000cb87002a2dec19e806501c22cdc089810b16fa2abc0208b7f060a1a9c39184910002217407b80cf02f9022607883d480fb3dd40c981d3023200da03dcaaf0165011e09782d30c12048201ac809022d00b678989750db5009610a88bf0049006e0bf809500d9004e3bd89408017000c5be80e3001600b45bf87e70d860e9401a8b7b0b8e20343348625014218b401c865e80172dec0058b8702de198c13c85390036011c0b78b870016198c13c801b16f6004c3374047808e0764030801309f5011e0b78b870016198c13c801b00262e1c25980f304b2056c0018b7d155e198c0168b7f101a171c27d8105170e002c028800316fa2abc0b7866304f2006c05480e3006a0acc41c807b0071006e25981fb001a13ec33782f28017002c071802d16fe0e940018b7d006a1b0c3f38b7b0b8e2034334862501ea18b401c865e8017365c0b7800b001a07ec0098b7a8017038c0b7800b00362e1c331885f0b362dec023810105321a3c0018b7d0b8e00d418c85cd10c61882023c00316fa00b45bf880d0b8e166c55883e5074a00d409780890d26051419884c904a2162c43f887b039d006e0058b8703f617ec080802d16fe000c5be880701c604bc1d28aaf017a02c43538171028e2dec3c9878d0c9a13b44ef89cf00ae1c7c0a6400b970e2dec0b981fb05ea02a4009807d03b605bc5c38f85005a388c0018da91a36119c6958b7d03022dec06389c702e60bd401a8577071203e47568f1301c6019c26a800b04fa096479a8b7f0bbe006c6958b7b00062df4557802d1c4636a409280b71409006e0238f0101de021400d407d81c62e1c5bd816f02e60bd4337807d170e17ec07382f50cde07ec01a800316fa2dec0168b7f101a171c19c8aaf04b2162c0cb81050966056a03ec49b00f5004e0b7803500062df4198802d16fe20345578b8701c60e94009809700fa09ec35f81508153198c12c807107ca00bc0ae407b858a0cc403883e5005a2dfc01a8003049214e403780a906ee03bc153807b010905ce0b7800316fa0cc455784c90b1605c207cc16f0cc62e1c0018b7d006a1e54171816716f6025c14c868f0d06171c20e8b8705c603e4215859a811f0b7c047416f802a2e1a096cec3013e262c04740e3970e04b419e806502de05c42c580e304f505c60168b7f00062dec50b830516fa171c01a82e510ba073a0b7c003155e2df20b6cf01071200920b5c03b018503a600180e916f9059e12c80e71055026629c8027018200ec04c416581ba1c72095c019022216942f0812a82c713947c24113823e044a0a9c2df040a1c7478080591d8504ae111803681c7004c19e8529038a038a090c42513b604aa01bc037024205c20a8c03507ba2e220a6c3f50069031e0f680c6828b0ef401a4143841e088209fc02d033d023e0478110803b020400e410982a6042209ec23d013d04e60b6810881d300b407440b38b7e02ca09ac8110d7a224a01bc03704e904ce6d58b7d000637941184037828a00dc09a4007800e2e22042c085171100ce0198b88825f2cb45c4412b82ca2e22093c1e11711048601b8138804300845c441178a422e22041c0831711044e01b812a821b049c5c440cf806e033a085c0370685040e3258b8881f715b45c440f7806e163a068c0d1171103d61888b88812302445c440ef8bce2e22071c03710b1038601b862681bf1edc5c440d98f422e2206bc7911711034e3d18b88817b1e9c5c440b9875e2e22058c3131711028e1858b88811b24545c4408193fa2e2203fc90d171101ce4858b8880cf27bc5c4405796862e2201ecb49171100a64ff8b88801317a443780670146089c0c98f8503a60cac1194007970e00540148007013a002401b87470ade00f40cc8b810bce1d1c0148007013a002418683ef00ae1ecc5bd8aaf17021b0c182880d116a19a42e3888b00fe0a8c3f0821305661b9c37282f880af06645c08009006e2dec1d78669023900f65be81370f662cb4280808d00ae0e4c21089fd1702134c226830d07de2dec40486691116069c1d487230c060e441598a271486251c49e8573064100a65bd82e31702179c334831b001200dc28089ff13fa222c016824d05ea0b8c17b8b810cd204743db85b900e500261268c3d0fa61eec3e087d1170e00245be8003026e0c443d9808115622cb41c982f505c60bdc5c086fd0bce2dec334803d16fa04dc5708028807b02c417b81d70bf6086401e40b1834e1c8c0398a3d02ad02063dd87d10f820c445bd8039170e2d3405887bb0fa21f04188800916fa0f545c087b316f619a459687d3187a) (ReplayFast.packedGroup 6 0x13ea00ec539019200040028b8700120f4c00e82e30d6622041eb80f31c46365c3ed85dd0a7e04544e38df902f20a0c23380130b220964012806b02d500967ba8b7f01923cd47618a1f17021354756871d05be162c0808443132a3e1409580b110c2102435f804716f5007617b80f3096609640388539001a07cc27d8499009613f2004cb87000200145bf800907ca12cc0798539003a0004079825916fe02cc01f810916f900763888259016602fc015813b107d0066789807101920f947808f351d86262c462803707b205fa00bc597015e08ba004cb7f01be04045bf80b30172002404080290b6e2dea006c0f3096609641f280710a720ba405f80c3009a015401d81ac8013000400280f3170e12cc7ba810116fe02cc05c84211c46365c3ed8d1b0bba14fc08a89c71bf205e414184670026164412c8de501923cd409d802b02aa13cc75680c501ca00240cd82a700a20184066897305862dec695803501fa165c098811300f2169402e847b12f100260008d9708ce00140098b87001a3e146fc80011b2e1f6c0bc8e230bba14fc08a89c70506096409d81551d5a0a345bf80c90966040405980b9084213cc079802b1eea379479a8345004a169400480c90966108409d84f3156209640aa8ead170203cc015802901023dd479a807f0162035c33a8f1301b62df405284db0cee2dea004c5b900aa01844b983b7058611ec5be867f09b6165c0ca8008802737940008d970bba388c043871702ed00260bf8008801b03cc5c384b316fe05242098b7d001a0b9c23582e8801b2e1c209800501e612cc12c8b7f016620fc1f2840700e20262002cb8700160324027400180022dea001c011002e0bd43d4400196fe02cc0808809170e010c00086a7021e171c03d8aaf03ce031c0e68857084210a429c870280032e1c08c8e230266346c6d5805f022a271c5be80031bca010c5bf80c907ca2e1c0598df903fa037400e8f1307120cc402c80010b16143c31c80d304f613240eb81fb05c601045c080190cd202d2000cb7f170e2df40018de51a3636ac02f8e23026607f46fc804301ba00741c48115138e3c4c02c801300a61de4002800d0156075c3638029004e000413c8688804f14e45bf88090166040405c80cf004d00360218b7d1c4604cc68d8dab00be04544e38b7f170e37e406e8003003a37940fe83891e26016400980530ef200143068041001a034c31880e6801b0324198806500c60324171800d08b900165bf810100ce0104002839680a701b40218b7d0006388c0998d1b1b56017c08a89c71bf22dfc5c380dd003a37940fe83891e260164020836300a6004a036c10116fe2024059877f066201c41f2806d16fe202408080b30e0203245c3804316fa000c00e83311d86388c0998d1b1b56017c08a89c71bf2037450f8de503fa01c47c283e51e6a18e404b809b00b61d6c29388b3070a170c19680b51eea13ec170812b1d5a054a036c32d066201c41f2818f0d4a2dfc5c38b7d000600741988d1b1c4637e46d580dd1bca017c09981fd022a271c1f280b3170219a407780d1016a222c2fa88810031018e37c8018800b01b40024053800601c412c80f3023e12cc0af84e080833b0c50f8f8501923cd478088f117023ab426a810a803b01c41f288090166040430486130cc2276c198801d0c72016c27580530b86011c0d780a3043a0e9c196401d8166218406483d706fe0104046801d01022204044857507ce2e02020c0b30cc2010419640438292018a020c9db0162184c05981010c122024445844f00b60aaa013c33100e20f941b88b7f01a618e4074807107ca09840608043004e004c1b68077035a12da009c08f11e22dfc059803507123c4c6fc8d1b090e05e47118b870232002c6f28809019234ac02089c7050607240478f010cb23b0c080878701263cd45c08ead0cd2135448b80e117022dfc5c380b30232040440487850c0e1e1c049869f14aa1a9452782b3002503867c280f50d4e03dc6d58164811f2dfc059810110121e1c049808f170219a4068c6a501de069a047cb8701920b8c1988065001a022c22e406d816618c405a40419a36010200ccec31d5a1c747898f7517021354334803d00ae032479a80b30202245c00c808f0b4a214407d806d130e3c0406b80ef034e024c1c880d50371018e0458b7a80032dfc5bd80ab010a2dfc06483e506622dec404810101660464044800b00e222041eb850f0a72000468d8b8109aa3b0c6fc8d2b04a605e47118ead04fa173c6f28041138e1a9408786cb00ae034406e8dab0b8e018a068cead1d86245c3638f75170213540648f3502a6034435f83850cfa058c0954001970219a401e805706620f94059810101c200d4309837f01aa0cb41bb80b103720abc1158939128625bc07181230002040a08cc0c9009d045e15b8b8082130964080807108f614e411440c9802a2e1a04ac15708fd00de08480c90b3a06dc1458095006d044e0c1809e821b3c4c2c88659143e262c07b410b8e3a03da02cc659046e016478040a99e0204e44c581df01920504054410585be01e2044c001011102d600080b4808f00040234035800200d2031c00100c62e22002c001000a2e22003c001000d03be00080ee801300040044029800200a2042c001010900ce00080328203000409740ff8002049a052c0010149)) (q (ReplayFast.packedGroup 5 0x1408086a716fa04dc34f83e500060cc401c8695043e098c3ac846d00b6170c3e9862d01b100465bd81c301660034418813b08a5003e00081a8801b070c059886680130bdc008800f0192132a002cb870002001401980f2800b00540fb8001800a36a40008b7f170e047c6d58149096603cc041815903222dec55786a7100e171c05b81ca800b388c0008d970fb6346c2ee853f022a271c5bf80b3020237e423380051bca004c004863916f634ac40480251d86016c50f8023001a04f400b87170055003668d80051bca2e1c0008d9708ce004c5bf80090c72003400e8025004e3c4c71187db0bba14fc08a89c71d86287c6fc81790506164400c8143030a02b40b640199a3600146f28b870002365c233801316fe002431c80c9001a007401280271bf234ac5bd88090166040402d80231e6a006400f8ec316fe03245bd8d2b000209646cb8f351c4637e42ef80ed08a2005c5be898b02222144140801b16f604047c28107010a00a403980810129006e07c801b049e114a00fc02d10a20a0400f8df90002365c2338b7f019234ac6f28b7b101218e4059810100b6008c76180131e6a388c0178717002e262c00d861a805f2dfc0648b7b101218e4059810100b63b0c69580011b2e119c0098f351c4637e45be802b1316006c017816708960b02017c0830109007e03e80f91f0a052401440199a3600146f28b870002365c233801316fe002431c80c9176e0cc4006801d004a009c6fc8d2b16f62024059810100b6008c76187db02f2388c2ee853f022a271c1418f351e0204441c48851050201bc0ed801f0bbe22cc00b810d0032091c7c2402b96fa119c6f280230142005a014c0b3020202f418280fe804f37e40008d9708ce34ac5bf8b7b101202cc080805b0046388c3ed85dd0a7e04544e38ec3143e05e4141859104b2032479a84eb0b02182434c85bd11662df427c8047023e1c5c228859713c2262c04f80cb020a02a47c284e501d5009606483310e9a2e1a00ecb87096500360048bb700022e1c12c802f00e202ec01882590966053a004c009005e10da004c3e5000200140798b8709662dfc12c80b302020034012801d170e2dfc0648009004a0f4c1718b811102003401e805704b202cc0388579018600a403f8073124e24cc495802701e2045c1e48b7b0122237c06a81af112e0d62014c101017900763a080710a72112415380c303e6007449d803b00d211ec5be402780fe01cc0788992804b0d2c000800516fe2e1c1a3834d001a03cc25980b3020219bc1038159083e02f400ec0f304b201c429c80c303e60114024803b104900365c3800500020074331800d067e) (q (ReplayFast.packedGroup 3 0x540fb8199170202743b280070012000404e8003025209043b286fd02ea00540fb800d03322e04002816902c200840c685b9014d001e5bd80ef0109000e00a800900022dec00185c716fa04dc0fb801300022dec00185c716fa04dc00882f50725000e0048001001e2df409b8015013a000c131800703ed004e0038262801f00540048001013a003c09d86c304c6000a007c6a7000200540cc8b810022003c5bd809d026a0404557808b03d204dc385870f001a043c19481fb0725004600a8101002200045bd809d049a04d4009877f06d20024038800308ea068c09f4013800206645c08011156200245bd809d026a) (ReplayFast.packedGroup 1 0x2002c0018b8706621d32000c0750001000e00a8b8680032e1c0008129002212cc00182f5083a129a001c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000800000800000100000000400002008a000000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000800000800000100000000400002008a000000020200060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000800000800000100000000400002008a000000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 85, 87, 91, 101, 122, 156, 183, 207, 231, 234] 0x4800000800000800000100000000400002008a000000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
