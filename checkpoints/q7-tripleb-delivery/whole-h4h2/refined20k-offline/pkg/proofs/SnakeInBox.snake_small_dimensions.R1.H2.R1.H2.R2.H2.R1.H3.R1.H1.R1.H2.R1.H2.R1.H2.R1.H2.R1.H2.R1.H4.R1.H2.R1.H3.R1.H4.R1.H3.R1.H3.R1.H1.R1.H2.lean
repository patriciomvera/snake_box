import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc0d7a2f2)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf85e925a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021c437869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdd5b3364)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x134838)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61bc3686b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x122814)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x103e00260)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee19c2b837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1298a2)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc7d8830e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfedf625e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63d4798b3)) (.fork (leaf 0xfa1d432855) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe35bf37c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394568a5)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x114621440)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124818)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1622bc1882f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x109e0c416)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf05d9256)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb7d68236)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x122e3e272)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xde1a433847) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc4581300)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x6a054)) (.fork (leaf 0x19224444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfbdf025c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac5786f)) (.fork (leaf 0xf21d439835) (leaf 0x145683504))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239464869)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x123816)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x1a228448889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x106e06262)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e434839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xecdd2254)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11a804)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11ee36270)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xd219c32849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcbd9031e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x19a2b44888d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1308b0)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba354668c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11762726c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x142854))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2744a815) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10ce12266)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e4748b9)) (.fork (leaf 0x104a07) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbcd722e2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x126645274)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746689d)) (.fork (leaf 0xee1a433863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12e8ac)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x144681286))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdf5b736c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1722644a889) (leaf 0x2b3))) (.fork (.fork (leaf 0x102159) (leaf 0x110619430)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23a472869)) (.fork (leaf 0x1d61ec3786b) (leaf 0x140850))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd1d9c244)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1a224447889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105603262)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x106a0b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xeadce252)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x138840)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 27 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc9d8c240)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xffdf825e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe45c1380)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac578ab)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x115623444)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x13e675282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd8daa248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744c895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10ae0e41a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb9d6c236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x124e42274)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846c8d1)) (.fork (leaf 0xde19c31847) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc658523e)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfcdf23e2)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0xea1cc32835) (leaf 0x146685508))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3544e895)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11361f26a)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63bc758cb)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd55a3246)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xde19c17827)) (.fork (leaf 0x1a625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x108e0a264)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xee5d53a8)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb5d64234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1398c2)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21e434867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcdd94242)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x13a2540e815)) (.fork (leaf 0x13e2444788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x102dfe260)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e634c59873)) (.fork (leaf 0xee1cc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe75c738c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x118e2a26c)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b1360)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10de14266)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12d82a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11d88a)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128649276)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 26 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b23544c859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11e80c)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf95eb25a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021c436851) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdedb624c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xde1ac33863)) (.fork (leaf 0x1422644b889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10fe18268)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14224447889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x131832)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe9dcc252)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x120810)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12620c09803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xff5f725e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfa1d42a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe3dc037e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x17e2dc578a7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x114e22442)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d632c5586b)) (.fork (leaf 0xfa1b42682d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2744a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10a60d418)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf15db256)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb8d6a236)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13a844)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1a433827) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11f80e)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x72064)) (.fork (leaf 0x19226444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfc5f13e0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x13e2744d893) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x111e1c436)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f63b4758ab)) (.fork (leaf 0xe21b43582d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd45a1246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x340580a012223846010) (leaf 0x152874))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10760740c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xeddd4254)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb4d62234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11fe38270)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca31452865)) (.fork (leaf 0x1d21a433865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x121892)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1025fd260)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc33857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe6dc6250)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8c5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x117e2826c)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde19c27847)) (.fork (leaf 0x16e27c4c897) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x10d613266)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43685d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf55e3258)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbdd742e6)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13b846)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xd219c31827) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc357f2fc)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5b036)) (.fork (leaf 0x13224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1e61cc31833) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722844c889) (leaf 0x2b7))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110e1a432)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d61bc3582b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd259d338)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1a224446889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105e04406)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12a824)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb2d5e2ba)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11de34270)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xcad8e240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1005f93f0)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21dc33857) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1288a0)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x10615d) (leaf 0x1368bc)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15587a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1338b6)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbbd702de)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x125643484)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee19c31827) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc758723e)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x640a813024043084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12f8ae)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21d432835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe2dbe37a)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x113e2043e)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd5da4346)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10960b414)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12b826)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb6d66234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x121e3c272)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d21a433829) (leaf 0x13766727e))) (.fork (.fork (leaf 0x10813f) (leaf 0xced96242)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1035ff260)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe7dc838e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1378be)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3ac728ad)) (.fork (leaf 0x108a0f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdcdb2362)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10e615266)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf75e725a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xbfd782ee)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12964b276)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 26 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a859)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13c848))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc157b2f4)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf8dea25a)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021c437831) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12681c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd219c32863)) (.fork (leaf 0x16e27c4b817) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1348b8)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x122894)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x103e003fe)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe95cb252)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f63cc758e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11b62f26e)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d639471863)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc8589310)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x11620c05803)) (.fork (leaf 0x1962ac45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfedf63ea)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe3dc024e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x114e2226a)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63ac5586b)) (.fork (leaf 0xda1942682d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x124898)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2644a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10a60d264)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x149862))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf0dda256)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb8569236)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12363f272)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0xde1a433827) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4d82302)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x6d05a)) (.fork (leaf 0x15226444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfbdf03de)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2bd))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x111e1c268)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239454869)) (.fork (leaf 0xe21b43584d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x123896)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15a29416825)) (.fork (leaf 0x1a22c448889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x107607262)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e42c839) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xed5d3254)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb4561234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11f637270)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d2394628a5)) (.fork (leaf 0xd219c32829) (leaf 0x13f84e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x121812)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x101dfc260)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc59873)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe65c5388)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da394668c5)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11762744c)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae2644b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10ce12422)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43a85d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbd5732e4)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x126e46274)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3546689d)) (.fork (leaf 0xd219c31847) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc357f23c)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x5702e)) (.fork (leaf 0x18628c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xfadee25c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdfdb824c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22644a889) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd1d9c336)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1422741081d)) (.fork (leaf 0x14224446889) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x105e04262)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e43b839) (leaf 0x14785e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xeb5cf252)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb255d2b8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1388c0)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xca58d240)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xffdf83ee)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d432835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x128820)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x10215d) (leaf 0x13683c)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd95ab248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x133836)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12c828)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba56d236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x125643274)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde19c31827) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc6d8623e)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12f82e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4748b1)) (.fork (leaf 0xea1cc2a835) (leaf 0x144858))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x113e2026a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1b43584d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4246)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1a625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10960b264)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xeedd63aa)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb6565234)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12163b272)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1d21a433849) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10613f) (leaf 0xce595242)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xea1541a815)) (.fork (leaf 0x15e27c4888f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x102dfe3fa)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc33857) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe7dc8250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13783e)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdcdb224a)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x10de14426)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12d8aa)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbf57723a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128e4a276)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 4 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1a433863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11e88c)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12e82c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021c436831) (leaf 0x1438d6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdf5b724c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x1422644a889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x110619268)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d61bc35863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16224447889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1318b2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea5cd252)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb155b2b4)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 27 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x120890)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xff5f73ec)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63dc798d3)) (.fork (leaf 0xea1942a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe45c124e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1622bc568ab)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11562326a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10ae0e264)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf1ddc256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb956b236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x13a8c4)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x11f88e)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfcdf225c)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023c4778b1)) (.fork (leaf 0xea1cc32855) (leaf 0x146685286))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12781e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e2744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1358ba)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac718cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd4da2246)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1328b4)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148860))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xee5d5254)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb5563234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x139842)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d21c434867) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xde13c1780f)) (.fork (leaf 0x19a2744680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e638c59873)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe75c7250)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3ac668cb)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11862926c)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23b4758cd)) (.fork (leaf 0xde19c2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdc5b124a)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10d613424)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021f42e83d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf5de4258)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11d80a)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13b8c6)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1bc34867) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc3d802fe)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x6704e)) (.fork (leaf 0x15224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x102151) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b22844c889) (leaf 0x2b9))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11161b268)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a472869)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd2d9e33a)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7a0d416825)) (.fork (leaf 0x16228448889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x106605262)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e43a859) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12a8a4)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb355f2bc)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11e635270)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21a433865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcb58f240)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x19a2744888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x130830)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x116e2626c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x12589a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10c611266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e4748d9)) (.fork (leaf 0x102a03) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbc5712e0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219422825) (leaf 0x125e44274)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1bc33827) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc758730c)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfe5f525e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63d4798d3)) (.fork (leaf 0xf21d42a835) (leaf 0x148689288))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe35bf24e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11462126a)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63ac658ab)) (.fork (leaf 0xda1ac2682d) (leaf 0x141852))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd65a5348)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1622b41882d)) (.fork (leaf 0x1a626c49883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x109e0c264)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11b806)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12263d272)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21a432849) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcf597242)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xee15c1b817)) (.fork (leaf 0x13e23c4580f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1035ff3fc)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x129822)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3ac728e3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11a62d26e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021c43786d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdd5b324a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b23542c855)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10e615428)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043e879) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf7de825a)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xc05792f0)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129e4c276)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22f22a0c3c30c0619042fd453586e20db41d145238792123a290c7e90a410cb6195832d07190b7616e87c10a431fb41d2451f92d21b7a194c329064e0e3228ec90d03be256c0ed42dd92221ef416e87c086370c6c18b838c8a370bcc17c83a28a33361c6cb4497892e2f8a28bc49717c1145624b8bde8a27125c5ee4511892e2f6a208c41115ed143e2088af48a1b1044579450b88222bc2284c41115dd107e20f8ae88a0f107c5734505883e2b92281c41f15c5140620f8ae08887110c56544ff88862b2227dc443158d13de2218ac489eb110c56144f380162aea278c48114d513662408a6889af120453344d389022992268c1c51491113e2278a38899f113c51b447b88f628aa241c47b1451106e50d848308362832266c483141101de482807686470c8c1c644cb921e11ac25cc28705c9128e34b86090cd912762f585ed12410196032838c892f2f5c0008bd8892b1bd437b86f90df60e94249c79b0f3e2482243c82910560e4223fc9090cda263c33544459482290c033c57100ce244203ac58300ea2432221cabf07862b0220fcadd15be037a20ccacd12a62b3a209caf915f6044a208caeb07ce2bb20e6caad1556252c54140a5814a2a5a005c00b154e2a5c207800b085e120455381cd14b629ac53d800b0902071455381cd15522a3c5488a8314ee29a42438a58881f251c53741cd952e294449e8a528017124c0e6848114da10bc52f847f149e113c51f84130822106420f8443081e002c6ca8d93139d002e00589dc881f103c4f54443888627d220fc41f1405106620c8a12882310445114413888a28c20e6c481085e0714227847b14fe2a045378a6b14b629745298a4b147228ac24a841b0826282c5068a0713f607344fc44959436173450b4493890210bc0e28a93152a2a0c2428a7b14d62974243ca49148224e452144859506250c5374483890627dc1d389f88907104c4fd448194c20f14531442f838a11fc52641c58902120c217841b0826287450f8a171416283450389fb038a27e2241c47b145912062278a3a88ff11fc23d8445145d11fe2278a3c88f728940018a26889f28cc1d78a34888b10442178a20882310642088a108833107c20c8a00883f110c20f89f28887110c2228d931b222732222c00b13b5110e20789e8885f104420d8a0e8823106420889fe8833107c20c89f0883f107c2178d911b1e272a217c00b13b1107e20789e68837104420989fc8823106420889ee8833106420d8d8f1b1a272220dc00b13ad106620789e4882710444f684130832362c6c489c48833002c4e94413881e2782208c411082636346c589c68827002c4ea441193c6103e48289de801724044e840098012263400544058012262c00544038012262400543ff8012261c00543f3801226040054007801225b40054005800a24c400343e7800a24bc00343c5800a24b40034003800a24ac0034001800224a400143c38002249c00143af8002249400143a78002248c00143a5920e240c48e43a3920a240448d43919206241c48c438d9202241448b438991e2002a1c3c8ef00150d4e44d800a868722640054341912e002a19cc89500150cde449800a86632064005431d8ee2001a187c76f000d0c363b6800686131dac00342dd8ed2001a16cc767000d0b563a4800285a71d1c00142c38e82002a15fc73f00150af63188006853718bc00342998c5a001a14bc62b000d0a5631480068527189c00342918c4a001a147c623000d0a363108006851717e400142718bea000a133c5f30005094e2c8800684a3163c003424f8b16001a126c587000d092e2c280068493157c00142478aba000a121c55b000509062ac8002847f154c003423d8aa2001a11dc54f000d08e62a68006845b152c00342238a92001a105c547000d081e2a2800683df150c00341ed8a46000a0e8c5210005073e28e8002839b146c00141c58a32000a0e0c0070a2e00120dfc0070a2a00120dec0070a2600120ddc0070a2200120dcc0070a1e00120d5c0070a1a00120cfc0030a1600020cbc0030a1200020c2c0030a0e00020c1c0030a0a00020bfc0030a0600020bec0030a0200020bcc00909fe002a0bbc4f70011053e27a8008827713cc004412989a60022084c4d10011041e265800881e7121c00440f1890a0022077c3c5001103b61e1800881d70a6c00240e985320012073c2970009039614a800481c70a4c00240e18522001205cc28f000902ce146800481630a2c00240af84a60002056c251000102ae1268000814f092c0004091848e0002047c243001102361208008811703cc002408981e20012043c0ef000902160768004810703ac002408181d2001203fc0e7000901ee072800480d7038c002406981660002032c0b10001017e057800080bb02b4000405b8122001202cc08f0009015e046800480ab022c002405381120012028c0870009013e0428004809b020c002404b81020012024c07f0009011e02e8000808b015c000404380a60012020c051000900fe027800480630134002402d80960012014c0490009009e0238004804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0xff61fe89148803100448a4133826624223fdc12d121104c609889088bf70f0c2fd41d983b224320edc1db12190916003824483bb077448642e785ce243a3fcc83d12291fde41f89148cd719ac48446658cca2422336c66d1211199e33389088feb210448a47ef880a23f2177c2ef121d0b96172890e8f8b002447f4561906e245227dc3af0ac1135e00484fc88f7243437b8570881f242434e88870cd5025627d8095156a2aac2f28aac812b1f1426b8a97081e135c54b87c5012a11ec5448a7109a617c422284cf09061ea42668a051266281a207ca83150e103c23d4095812a29ba315cc9b0c563272095c12b12110ade15782b707191f9e26080dd08311f6608680d702a1172e29985ca8d3f2cbc34f8b308ab3156448a47d587a60e3226fc00909be13f23e7c7fb100224823e6c86f136e219a3d4c7a91431135e26b8a9e895312a46ad47c9895235623e2c4d7154111162228a448be317c452a47c39a6e11e469c446788ea119c48f47bd8eb21f123ddcc4905f6312a37ecb810dfa2e0a352cc9b0fde32720c0c6a503020e9400283a28f732ef41188bba8f6f2e3c5c88b8117062dd44b58b6c8f6b1ff449046e78dce243239dc91312820e52357c2870855170e196848e8b4b244429a891106220e6c1a7452591a6233449043fb922a09ac25383fa89e713040eb43b192260e5c1d8839489b3041410d821489a324342c08548890b11cc07d845089031dd42958788888719043238390846308c439d890c877b068c0d0838c87770eec1de85810ba110be116823d0f0d0e0e1c187ef12210bae175890e883f195432b8390883311dc3574411874e1492066c6510c960e42065c0cb019a24220e2c36f06d6247a052cc490616312a005c4190f6a104420f844f15b6110c26c84d100160714217848115762aac55e8485014a29bc55685a5148502965248a5d014a29bc55685c314a502965358a5914d229f454780a5154513462688a7709e6073454544d989e6073426c8a8f154a002c55e47b588262c1220ccb19162e1ed4583841916111ed62278ad70a0e143c27fc4131605113e27f87b509ae2a9422784d915211ed655c84d7153e2a5c55b8aad129a2aaa26bc44f151a2a2c242847b883629ca227c41b09a229e220dc4d70f6a1edc227847b0f52106a3dbc445148d1ed62f88a568f53243c50b803d14291e965e4800717951e8e601800518091e7e4878c1112260ad4609479b99960f0466647999a5a221469744a98952355c46c8d54895312a448a47839aee10146bc44f19afe00246c044d989a229f427885f1085e296a268c4d90f06111426847838be229623bbcbf705122fd20ebc1d712191dc6069815d02ad07ee5c081fb170517c6528807514a517be5558aad0be217bc1d2402f8a6e2404017476f92220c4c12e834e8edb235c35a88c28ed70a0415782548ed314b4337476380020a943b14767861e0e923b2c8f5110221a23b1c25f04a91d862b486de8ebb21f443647498b2e149c29247478f5a159c2b047458b2a165c1c8474190f621b239fcd11086e344a39ec23f07491cce3dd89108e632434260865d00f7243403d870980de0e8a32ec90d01aa1972383cc9b193a17e440189108dff22ec4dd88c286470c7c19141df83be2432378c05b00aa06c2371c869135221c236cc8d912291abe14384208d5b207c41083908cd319a4484424b8baa092c354c5df0749116e0c4818b0719114e229845b123d1a8e49d81b48d2b079406181b68d27127c0f481b28d23036c0eb468f922a11641e883fa8d1b24541e583fd086310c421983a287cb0f941f1838c8d17115422e891e8d0f243c1e082ee8d031e643d183a4853b001409481090539092e2ea824b0ba119f63de89108cf720e448a465d83ca077203dc1d703b601ec329c1e7074518f63ff8805074918de48a8433018a1002318c287121d18be13f8431084b10ac4ac84248c5b1aa43568920895335546ab84a911ba2442315c7f90fea0e922f5c7370bd518a64ab81548c4f15cc45d46258ee61e22174c2e9121d188e59a8b4a8c432e040f58b828c3f1f14488461582b225640a946138c0a17ea2fbc7950bed18466a083ff1a8517e664d8373193917de2f1881a8beb31b464145f399ae0fcc66c45cf9ac2173a2f6c6f1121917ae38f859911f219142c487188b17162c6b545cf8b1635a21e0c3c1121d17162e285d68b9b0c2418787868b971c7c2cc85b88b8b26542ec45b192121c7c2e2426d84da16c22e2c645052916c63ae8914852b242433482950ccd169e2d38908851b0a3448445a98b2a15822d3c29b053219922cec90f08e60baa2c8c86d138621aa2c7c6990d3a248221acd11086a344a254cd550952355a2c6c7f71241162e6b284031acd0a36146828f0cc9162636486c7072115ce3d885728b0f17444cf85d28b0b1cdc2cc85d08b071b1436183908aff1c7c2cc85b68ae71ebc1c84571921a1bc44d786e88ac716dc4cf85b48abf242433389a70cc9157647188e71241156e18e83a48ab31d6446a883885bb0b744884557884e25dc21442d585aa0e422a9c90f05da25d417442ed85da243a26ac40309a90336066861112291546484871f0c8a15322a7c74d0f11153648485331106199a2a5c0dd08da05422a4c90d11d61b9a2a3c3c30d72180c2fd454581ba10822a1c6b911b6) (ReplayFast.packedGroup 6 0x1e2c11f866892b3243430d86f70ddd255e2ed899d0ba9255643d89538eb208e63c482390f21254629785df0b7925362ee85770bad252e22c8484928f24443ac88e10cf9250e299888b0f1115f62be84fa9283202c29986d98ade1c9c2db44ab89561b620edc23d047216e204cc5dd0ad216ea04bc09701320e320ecc1d912ae076a49ec4b5098622ea3f2c2890fca0d7249cc9090ff625440994933922209a41b6834e9263045c08c83228c9314a42084643921a079406889168c7f1934324839084a701d403985d084a3190c31f8390800f09441298006925f0f341e5838c925b0e3422d8926925702f4494c0d90ff9249e05e80f70ff924962b585dd0b75248e48a87f50fee1d5430683a486131fdc184867a923b1d3c3a5416d8c8a1c620b3c16702da14d248dc8d71179246649d834c922f24340ee893f03bd18a631481528fab0f443ea43fb922a0324231826b07f6260c1fc490b84ba2002483c285100124161308800920705740b0853491ff035c3fe48fd87c20f7c1c648fb82ba05841d142bb91aa207445e42b985720aec1c64825904a209c1c8485b994e32a42fc8c8f108331c463d483f8982036c210483d99e6341a41dccf31a05144e6738cc30a2520e664f8cb2906f31dc648483198ee322a411cc4f18c9207e6118c388f4b308c61f479f8f4a1e7a3dccb8717351ed65c38ba08f4713bc5b8479996b62dc23c1cb5b16ed13262648b4a87e70fcc5934777961a2c9a350c3f3164118465868b208bef16a44208ca08b53144441f8c8c8a23144441e8c788a23140c41d8c668a07140c3dc8c508a07133c3d18c3a899f16a426785030a222fb22d4c7771849133e2d484cf10722eca2d4c509106e2e72284c50110622e22280c4ef10462dca277c4ef103e2d72277c4c90f6a2d32264c4130a122cda209c3f30a022c8a1f9c4f508262c3a0c0c80907e617da0bdc6a102f6060223ec7b10aca0ebc35d857d0b5100ce23e803284e7132413943ab89de0eaa20dc41b10b5120e20d8a9b09061e6455944f5883613d43c18a9c8953184425448558c222152423c84710a923ce6878d1e91e3343468f48ef9a1e3472476cd0d1a3923966768cfe91bb33b467e48d99976145a468cc99195922de64b8cac9167326465548ad992e32aa455cc6d190922766228c5a9137311c62d4899988e317244bc50d185d125e5d38496912b2ea424b489396fe2e4a448cb7d1725221e5bf8b9491032d4c5b3400b80162d0a43bc00b1681216e54d84f48837216c20d8a7490b729c454444f19ade13c2287cd6d09e1141e6b78d7289ff35b46b94095812a2caa266c0951651002e04a800b1659113e2668b10812b216c27f850f0a0e02542278ad890b7133458a4857899a2c4a278cd7109e1162e6b1858a8953354c25448559aa212a23e4cd4f0f9121366a687c88c2334ac30848479a5218423d4cd270f511e6e69287a88be3348c2f845179992145a28accc70a2917ce66285f30f3633422f9c5f319b92106644883f98ea20f6631883b989a1ee661b87a38eee3082286cbf30a19142e5f8850a8a0b2fbc282479f97d6140a3bbc5110f3e1e8c5f4877717f11e8e3d18c068f3f1e7c60a44979772125a27bcbb709ed134e5da84d28f4b2ec42674511907214443d28baf0f722efa3d2c7a5179920e65cc8837970a20c65b7882396b2207e5a487b59666142658f850188262c2a27acab10905104e3cc84130a1214045688aaf09e9104e2098afc8f332a643c1ca711509111650384448a33281422244f18a3213c43c18d7c89e313c46c245198a321e643c18d7a8f3313c46c146118c2234fc3cc8d348c2318446a447a98f5234f43cc8d328f5318446a345f18be234ec3cc8d308be318446a245178a2e1e6c66a45178be6338228ac5150f36334a28ac5f319bd144e289879b199d144e2f98cda8a1b143428987771801144e3d18c0e8a1b1e7c60e450b8a1614343bb8bfe8a1b1e8c606450b8f3e306a282c5050a161ddc5fe450b8f46302a282c79f1831140e28185050eee2fea282c7a31811140e3cf8c16892f125c28187b9178d140e3d28bd489ef145c27b87b9178913de3d28bd289a7145426987b91785134e3d28bd0899f144c26787b91781133e3d28bce899b1334286809515aa1412266c4131601120e241850b0a0613dc569448388262bfa222c4d30be211142678483099a1ea205ac3c3021a035c05a47079936327438387b4880b101447a88fc8d5f12d4357476b90de11e4487476980021daa3a4c3c3079a02fc05a474792121a6c3b446a3875e1d1a34ac1e501861a8c34a4631874e1d22309c8910c6210aa12fc3c30c250956000825f0796095240dc3c30216036405a4743875e16a227ec8eb11da151448644a389462422237caad0bca2aaa097c36312ee0d92004c46f00120ee426e84fc81eb16e44cc85be818b0f9c21980d302ba031407a412d921204b44a7812e81270f1404946ef8dde2432375c6eb12191bb6376890c8dd31ba44864007800e1d0a337c66f12110d1e1a389108e9700043a5481987fe2272401c83b1229100e20188f289f3101427c4395872a244a2c9c3c50b251efe3df891080ef01d403b4801800209523e0c7c11221155600185548ffb0f0c05a4349869224421a5c34b12210d3e1a78910869b0d34488463387ce18ca1fcc3f91229))) (q (ReplayFast.packedGroup 6 0x109c4bb8a9e8573027c15c41e583ca194a558c319155f126c2474429884202e42144aad922a182c33d4aab84ba0a7c2f447b797221edc5b58b7492e7243c175897305d12aa61ed890693df27bc4eb83a4954f10e448f46398c7218c2348c90d09821a42552ca7919f125be4b7834a954715ac1d24aa188da108254fc46d085124a608689288ac3032c2b04a9d8d8223ac463436186c625cc1b04a9b8e6a1b9a4d0c9a112292a6638f80bd12112a5650f80030745268640189a10fe92a4e001837707452a4606c8420951f21ec50b4a19922a0e444128a18861b018c1a542398f2208e418683a49233202c409891106220e523b7c31304ba24643b746a98bba1aa2546c12b01021fea4cdc5d513361762041c1af010606ca545c0cf0ff9242e189828512152a2607583a2950f2424307887d0ccd00f601e890e950b166c2dd4a8192120324015c02b020604aa53fc4990c1128ce069815d02a92726412891c9333202440889208f7f244446d8a088df724444cc87be8a33146451989c918b231ac62986fa91b328cc46c4513939228cc28945f18a3217c22f9ca330be5215e3e188568f3f271c3cf44cf8f86271c22284cf187d14164e385048a131f0c22285091741142e4e3850a912f271c44b44cd8f861332227c7c3089d0fce22287c307e502563e180948a2311144e387c30a22322a3d1c7c3088a1e8a280c7c3088a14022d4c445138e1f0c2d44503888a1f0c4e3850318c91a8622287c30d4129f622287c30a122e6a264c7c3088a1322209c7c3088a104a27ac7c3088a13d20e6c7c3088a0732277c7c3088a13bc5bb488180162202423c519108d12a628c84a890ab146442a47a98a321ea23cdc5190f3523964e488e491bb272446e45159466145228bca33197a145a53dc9c919d129e64e48cea8eb720443f7426d8eb609b44884a7781b61ff253ac38d064629ce142835c94e31c744d84269922a0e8c218826907f900c60958031026129be085810f071929b606e81dc94d7252410a465192220e44531874d0cf9165e2cb86510c91046608b8119071929a635b86b5121a08ac4a4821494cf18845c74a65837614ec12549b18e6e193c38c47c18f7e26c43e04a638f561eb41c84a6188da03640a84a5f81c60e8a155cb8103f22e0a152c2a505560e3252ec6c111d622ea52dc93d09822966360890c94af2ab42f28aaa94ab166c5374a53922231cc2fc848294a320941c887511085293e4128877072129360888a4b84560852524cd1b1a023412523c9090a4e291639386669487344450f8d1285ef11143e184130c46132434f8b1c85eb0bd417b891e868b1d6c1a280670cf9290611580dd02ad28fe61a890f18ae316451ec7bb187a28ee60f8c269473314c62a87bb183e207a518c58b109a173c518441b8e6a1afc20d49899106262251bc3b506220d72517c87b10e121de48a88d50ea219ea005c7c310ee28d4517800a946b278c58349c999c620b467247c3959a032c56745198f86243a222c4450a6e14624e3c9c713922442519ccc1102632fa518cd7509e128be2278094945b0414515c46b08a128a634f8b08944f0a1c512c46b0841288e04d8912944320143994a1f90a621441d24a1d80ea16041b04a1b922a183450cc74f0cf5174e14383b506cd15e62bc890c8417082c11d85d2840f175c10385d0942f24541d289230eaa0c3c3c84a1591d62612509c8eb09860d9a508c5df0a5e2544507c9970b7125a6486857512d128362f085e31241282e2ee85750bb52826488875b0ade19f24ccc9990c3d281e2ee85750bad281623684509407052c0a384288e8715ec3a14a018e4e14cc2b1485d90c6217445d49ff9212222c307855e880b21fc20249fd84c217a216cc78b05b21e224fdc03908ee037408781508947242431d84a28bff0e4406686170bfd27e61308915103a183413145e985062002131c91504c621ec33d45878b02161a2f3c5e90bce24824fbc3b50e75264e04483a28df731a46408c930df519be18083a28c1312dc24744a392121a5c30484a3132619ba4fac4351a3127ce6828d1482e72cbc0b98b3093e3034c219855693df2e043808b8293db1a7c58e86108943128427c448398f6323c651441b8af61b9a0e6c41b039a120a4f5c2ab054a272a4f4cc271879279e59786a71661279668888531a25278e597816516610df664d837d193917fe24385fe93c333d468249df8e0a0e924eecb5716bd274e4e9890c93b703240d749a9888626a24e8c82913a127664bb842693af2e043828b828c7b326c31e8c9c85231bb414886e6849f187c127867c93ab245440e875910f60a624e9c61b08f527463a6874a939f0acc156838c939b06640cd838c9397063c0c8838c93932f941368be6938f2f943ad8be6938b1d6442149b5922a207443d860d0ab126a62fe85fa934f23ac2c084d105221bb24c2c8c1138622fa37dc8d110b6236465b88dd0a2a261237ac6f50df526562fd8390931b0a1421245ff872217fc2fd46fb8df624824c5cc93194d26262218868930f037c373498591da33ac4c28cf91a1234621c1c38307452616423879b0b16213427f85cf0a1d260637c83a492ff1be42c9497585660ab41de4971910625b63c589b10f1925a637c86ec8af31be42bc86ec83b714bc3c581db047a265c2de42998cf60a643fa45318a62) (q (ReplayFast.packedGroup 6 0x181c56a4bc9968a29543508623146a13223dac7b509a5022e43d881d10d10166075808b0745010602c804115692f1e48680dd122d2f1640e8a2e819f02240428132816f033c05b87fc969303245a44a59898229625a3cd5d0986357a0b4cb7b0f6d059e0b38169038910be2dd89910b7d08f6217823d136e1e3a0fac1f903ea0e8a5a2cb45032a2d1a533c90d16da2de45334bc39a0a328c4be4bc1954a34225dfc53506912ef640f8bbb8f721e7a5dcc07f0116245a5dbc83110712ed60f283a300c606da49fc365127e0d9a5d9c0c101692ec6487847305620b925d7c81307292eb652a8a9714ae104a0efc1e503bd13d652a84f4966f2d845ba8b3697572b146204ba99222202c2b78732974f1dcc3ba839097430e34038835c973b245443d87f489eb295c27a4b9b922625241ca4a9191fa0a1c5484b998ef21dec2db4b958caa17ea5c9c0cb019219ea576c39915d901ce039835e9723134c5c58b9e9713021c1d14b878326139c4a24b8580be075a4bec5f319e90d7e1ae897d06bd2dbe5b788ba96ff294c2f94b7d830e29aa5bbc34700aa0d3a5b8c9110ade2dc25b9c0db0e91134e53c84d28f3f29e43cf44f794f213da44aca791129125e53c84968a0729e42814b719222236c33e4b6f935a23125b3c8c9141909de13b880096bb0a1c357807f08412d6e4018309057a0e92216c0dd0859011e022804706b914f601e853d02a1013e1b3804f06b92d6625a84c311852d5646d87a7117d28fe6218a3e8e33166438e8718969b20842cb49dd971e1edc37e89dc9697126425a83210326123a5a4c4a7035d2d0e25588d7035d2d0621d843d07452cfe29e859e967b2cbc3558b30966f18845c54a95887a2a5259acc49189602943374b2b965617ea16ec2dd12212cce00283a4952b10ec54a4a25944a11ac596c07f08552bbe1128aa38462085216ecaa305b91fa648887e915dd2cae06f8a24965305fc0c286350c0a18741454b27904e097a550c0dd154107a60f481e3123d2c8e235876a9643037c2fd4b1f8d721aec1c84b1b98921a046254b19921e11dc01d82e4962f037c23b8420962b11dc487454588ee1512589caf11175263e11581110a9524ee49d898f124929e65d682251755025653c809512c22c9204ac095167925865978b31163a2582588cc6115e2317a2cfc59f0c910a2e4128994848f091c1458390961f12ac24488c287bb06241ee8a7692c7258c0d64b0d80522c2e01381329367207448a427984f220022a2c4b70a89200e48a880313661fda582c0fb02a12c0e0b1815f123d2c062b384fa80a30e8c0f2806300a2015c55e80929307106423b82871306108a57fc91306220ed456b4afd96121ddc4848b3913c52b5e48982a115ad2bee39a85990bad2be6118822b0dd905b647c87350b3205b257bc8f9083e1cd457ac5990e311fce6518ca50d4a321c418458d8fe61632579c9090d2e182c336472f8e5e17842ed4af1864a244a577c7570df518c60c186308a7f14fc17242e98a7e0ba2576c3a1123d2b5e1cd83948e97298c3a5493b8ad617742de43db87b60f743964171836a24ec0db416982d205c429a4631888618c24b5cb8103ea2e0a1a6c911069a24ec1a74945928a0852449c8d5135d221e449888717022e0c5bc8b6d12d62daa56ac91511ae19ea126c3111225004e2dc824d0b6d003e007801306460a041da835c935f22f44d788c491cb030440d48dd98921e8462545178a2e2392282c51711b9134e2698504899b133459e4a79812a2cfa472ca7911c9143653c8cfa8a17142c4e3850d18612b3e2858c2c958b142c615451599721452396c09f158911e623c890e844b0894396890894a323545284a718d5a2b3a3a5c1970e9527260cb89c8949f293c48a4a658b3229c24fec2ad062e27f2530c80b15ad1316475890d098a29b2501c1b914c92766487828708f21082053c10d14c102460538091065e0d9a0a5c1470296276450149a7934e2432553c3cb13f927463b989d084c7098413147e589861f92495c0f7125524161e582851209242e1578ad487af1dd41eb42a7854e0f6c48546398a7a18e239fcd111a261cfc5534aeb87a20c4c130876892530f7449447c18f82244220dc41b12191d8e1e5831f050a1d8a480c0b301d2108a137c26d120209ba3bbc8570eed2ba618883b5050e0d92573c3110ba52b963a887c695c7220c16c4ae18eb221ec3c44adf813a244a56ec8eb11812b6e1ed83dd07192b6601c82e495af15bc3ac88e10f8d2b561ed85e895a732dc28a44f99056150a232c46509f12b4610e8217123d2b3e1c880cd0c3a1ac42cb4acd910614cc3c44acb903a23544624ac98f4e236c563c6b514292b16050838c9587244c1dc84e107292b064848527150d165e30385fa87af14f42cb43d587aa0f5c1c649438eb2250a46cc8d911b92afe209862313c52af6024804d036529ee65185f394f632d42f948499092344a55dcb2f02ea2cc20ecc1d91219015e02a805b03650146028805703652ae639a8718949309b43fc48df94921e6a3f7c8df0fdd1d2e35687510e950c166258c49060a243a41cc8390a2524d64848133126a04c24d2c6ed134a1baa081c0ff02060e3215ac2b5121d2ade48485330e5a199a55ac0e707452ace0d78053036929164868b6b0dfa2dd45c54977921214cc522465388da) (ReplayFast.packedGroup 6 0x18422e7cc57169512a667b8d051a361e6c25484ff0b9e143a410c0f914951af641086bd0c0218645ca45f196da1e622e7c5cf0be2345468b8435107733bc41d4a95983e207a356cb5716be1e0c3564a91992a329a40fc7a517c230d440f4a7d96ae14045dd8bdb14f905ee0bd8b2e888f2f0c68a418981fe0622195cd11152a344a008c32b0bd10036008800d1521065e0cb817d088d1d2e0c1819f0e9505b638f816c9233246448948e5833e1b0c5944895879a063c472450b912a142a24bc4970a15225e44a88968b17125c44b45078b16141a27fc58b09fd22ae5ef88aa969b2f7c6404b4b97be31fa266c4cd16a1025604a8b5089ef2e9427b4b3b96762d3a59fc8f917f517fe58f85fe831306246104a6996a62442335c66b12112136426891094070f245a5464d8c9a2cfa318c17d0c6127f61b884c106220ed4037828706d11dbe3b789109393060c4e449d1832a29a24a3c3c701f6116450246b18d622d32359c5650d6508f64a38910845b08b411e4905879627f23f9c7ab13a10c4e18989048f73280c5ea42478fe6294a02cc05b00b107460e882468f3f1ee43cf4a9b819626da407c90d0b022a6a13ac27510011fbe40787ee94fb29f43cf4c4f9882315a61fc063012528c646c8ca714612cde0eb804d03b904b6162812c940730fc59b45098376280a269c50909a526de48a887b0eb219ea3c7c78f136e1e1a5bec21b16f9267610d8193042915de2bb859284971aa44ce824a93b712644ed486b8c461e0a3dcc7a30c421ee21bdc37b10d52bf657e8b4e97c331545f0437b90f6195432b8ba706f530fe61f8b8a985730c44d7487f963a278c281475b98560d9a394c8f510fe1ca43ad4c4d8d521d142de4bd9850e2f62625c4ed09ce236c45e4c49923a0e42623c3e716693116506842e987f1bf45b6432986521e7a61dc9390266032c33d4c398be62f946514c3795062c244848a9714ae144a241c4830be50f562868d0886532ef43dc41a3834606841de83d5065230022e2c6a90b89306e5848909163a278c60d4b4b89ce2d2a438cc3d18391ab65ea862117150dee356887086eb326c64e837506f6247a0e2c311038a0d9a619c3e107be1cb2618c8290b062da42434ba3974613da612c0a106463092617cd111682344a616c41f0d5a21ba539c4b5071a0ca45394c2b809e2ce60218ab4937f2ce45a7486b90d626fc4334c25813e1cb41528906984703fc5b94ba186462e82449c81d1125301e603879e984302f453b417b82f62cc20f0c06f03c130766298be09837184431149f7809a016c1b049ab92260c844fb8912856b0ad448946bf8d7e2da2438c86d135621c24a7c1b1129e06ca60cc9090e5a02f46054c178c462d8260ac2810e59304e54b8a5709dd2ef631187988e130c4429a87088f93312462588dd0f3a24822e7c7c90b9d208e5de882297732ee45444c1186222e6a607c6dd12490c066248301189528e651c8be096a723545a94c0d8eb22e72605c909043603e449a4c09962200144f74c0796d624345418a971806295c53e87b90dfa2d5a5eacb6117a92a06484821b150100ae015890897ab2dac5228b7517a91c261b3836304f61c22602c8d5118d2e7e5cf84d295130d9c0278a8898072a0c54b8a570f4528c656988ed154a342468c879b14613006140880097b3013c28d484d8eb2235412746979a222f64689466b8d2e182c33547f398fa323c3f9884d19451da63b4838c97ff24543ac887b11c219ea5fec7750b111f063dd8c1e8e87207c411444b8fda1f02224c4870dfd111e2c187428883111c220844b089a1124515890e97f716244d8452d8a5a177c07a4bf9845624320b6c6c102d92fde3618bf58c3a17ea14ac9090a66220c14a4af3921218ec43e8af297e708a410b821497e31aa407a4bef8eb21cca5a6c64b0c3a2d32096c2c702592fb63d48a30928f15bc4a34beb90161d643c44be98142272a5f3c18714992f961be83a306ef326c1bb8c9c947330d44878c29187a28e23e2c8170f892f8e1e288fa9527326c64e837d152618f25b4c5670e852d4e3ac867c968f089410a4b458fd20b72510c56b14410f7605e83dc898f131c25b88c4810f089438f808696232e040fa8b8294071aa4501853b133b26742ed4abf817a1ff253cc3c5074929564058650844f08641138214938f086411482148d671acc3a1444590721114426c5f918e11da619487688f8721342e745f79002011c1c64513968a295455f4445962229545a28a790a26271c22287c30bee32ca28ccb11168e146217bcb4514aa0bda411cb111045133e5a28a5514f2133a284ca55168a1422455cb11115517d658885f487e729541f94511962229545a28a790a211e8e52a8b450f45140652a8b450a0116a65888b4514aa29e42d446a194aa1a8253eca55168a29f2264ca55168a1322209ca550825073652a81cc8c472d1431144ef968a29542774881968a2202005cb4500162d4c5b4458b968e162a2e7cb470b9d2f865888c6896a32d145a84b4f968a2d3a5efcb1118d5251e405894693031bdc4c04503968a2c4452a8c350a0528c65a3885514612f764168a0497b718845b540879212030c49a808703692f665a083c5143d2f5e04d891297ab2e345ab879897a7009c1784bd190fa19144344bcf910a1fea5e6cb4108452a862608aa09797)))) (q (q (ReplayFast.packedGroup 6 0x2c2e10d85810e72152426886f316fa061c0f588f9093606d254fc619135106c603181b08d5724242998d2108da037c1338bd108fe1aac0b583a3078a0e942e6890f14932a9c524890a948f29040b9c1730dd526460fa80c303591a9e48a860711ae28445ad463394220e922cfc0630359071e37586330396071c4298a9e84f3096413c4385910a348418683850886242229ec9910f19136647d83a31616054a1c2c977061b251c48a875515a903ce488849f070a0c32046c913013a0232059c775083e167a053c9990f1502364898d21011a0ac4487408d92261e9c48887b115e21ebc26c8b9b10260e6c487877512263484511852907b60f5c2368b5d110a1e24136811102fe1d142c0890b0e5a036404683d71a421dd41d384e904621cd4053863101e62422046ccc1007a073c29e808d02aa08d410289290196046c23f8a4712121a9c0594cc18e5a34841ed877502fe1d141d384e90c9218c420f890901e6081449540a7807a08c4053872c89b3243c1da891285d3097448541f391ae248a079c9cb09b102ce079891112260ac427483b10a5202cc3548aff05b102ce48985d70b7a16e41e08067044a2e6c29f82e9073a02cc021891f03e6127c0d94549846208ac2a44cbf8ad2164a65ec1e903692f460ab802902a12dde031837106950d8e487847700760d8c58c4afd903a2f4217cc2f915f92b765bb8b39069d077e0ef890c94bb2b744e08a5c9977183c46b87f69973243423b80dd02a200dc63681e50a3b01d428e42558506095265bc90f076a132a556c8f91361156e556855b0fe932d613e85449967325446888d911da211c27887c30f3634646848aa515a617e4653449b8956126c4614cad830e086c34a4cab835606e434045bf81ea16fc2dc806710260d1a652c09d122532860c3810b018223fa63fc87b0dc52d464df869f15f92cb6596842089c7138c4894979921e11ac14182e48f731ee435644ef89de2e7a4b7cca50be50bf617e81e88f2b032c5a846f58c1e2b52029c05312dd1a3e0ae80d102ad18fe07d84730c45125606f863e82832454064868e827f050409f82e486c725e4173421f8dea1e5424a4055844a087c2db404980aa01241b14a6781f231fa4b7c91100b625bc64f42f990ae2c7459282f893bb2d7c5338b7b13b9327e02d80530691326601e84ca86d313041b44c97910a220c0984c9182fe3182646c3b5050e013a606cc0d1229322e15a808a93672a2421889b316b113be27a8857164a26fc5b084ef0f72134a644c8850ab13216299888b0ce110a60ab842911f52d4e4058b5297b7244c57383b506220cd41ca4bb38faa2eca0b9c0df02ad03965978b3102e60392390c44310e5025e04b89128c47058401b8628880b1c844678404894324bc212446188c21282280c3191625134e27a8857164a26fc30886230d5a2d5c28084d317b61ed241dc459145904566808cf71a0a346c42a84ff0f861ea408a883b1a2d1bd637a8797092910ce40585330b690ff61da803700720c8c54440c7818e10cc1fe4c2191aa308203dc64305e601ea279c90d01ba13ca3d0c79d0f41320e29986689843209445e466f861619ba444c8bd118a06542624301863e3082179c2f306011fbe44487ee990309f42114c7f9606055a181c1e5060607a25a7c0d702b50c0613d82ee814b30745a78301014a2c445dd49439016250a63cc5811219023606c80a7011a05525f8c71f17e131de0f281b098eb1304143842c97670e3422d8bb297f723545fd4af58e3e2bd2413c91511161814413855895bb1b0456e4b5d82222d72086c10d071a00e42a54b5d89d21142072c16b074502c607280b0886f10e421b891e816302c42114a31984e28fc6218b4b1132324c45588d1146127ce25e8237001107de1d1851b006e0bc208acd01086a27ca086c115021907ce0fb81f307450be617c8a35137d212625a8b5c8f431e8449043ad90923442139c273075931be14982bd0dd131b601e803b0ba131ae48684b701ba075a536c90d096e29b24f6c0b101c21a1a17cc777137e27b459d400d896a003203dc07b006e0be44b9410d821a0e32634c53311062e9c3c44c67903a2a720f6c1ed04e2298a5c5cb8b09ed31963808b3303e9012e025812e98c711dc4874c618c3218041454af78f5a2bda62fc52f0bbe16e2629c4f518a531762c086ec975308942dc49b993722ea262dcc571155300e5418a971806295c288cbbb0dfa29f2222c5110889315653e87a30dfa2eea49ac15d1269314e3bb89be98a313a44894c478eb21e4a610c2ad180105ee4eb82ab02f521c659a83c5163517b61e1872c85bb17b416e4741921e30d43dd88708cfb2e9c3a04011855a00422f6c7530df5159e2b388d50eb2202c33e83110eb22354351856700ea29a42f687c697f720944d749ef93de000c5884b7190162dc22f6c373025d141e2ba85ec89e3141c278456d831a2ac2225c2890fa60d9a127c56d089508e612782390c3d2f8604e89128a1306e42844515994614525efc6a9085d1c6e1158b7c8b771c6c2dd4bd5959e31025e1cca50a292e966238b1a8ed30f943b4499580ea0d7a31fc63f132904060808abe96a715ac3f687c687bb04041ee4b51843606ba5a7cc35121e30a440f8c3d183e1eec60e450f80ea0d9227fc4ff0a1d2ca62b3867c948b29145cf4a4b839a) (q (ReplayFast.packedGroup 6 0xa44868d21121e11cc07d868f023a032c1a884d902d6049406e8b048013048c05c803d016615cc14583c301be055c004818700a102e6690847301ba2c12030c915019211641aa835109b205ac098833d02820fe45d9843f01d202e401c838507720bc2004cd2100120964485400988b60e340308693070a12fc004416b80c2062c0d740e38f4e24444de85490ada00a44868d21121e11cc07d868f0c7e2bc4071806300c20e8c092816a81c7244447c849b0436348407d868f068e0d2c071818700a105ae69080dd160904962a48d21121e1e9c48887b115e21ebc01e8039016615cc1e1838d04b2242a091c473074e00e414580df1609047608e857307861ebc2a48589051e220c690890f005224342b6863f01f623e423989130f4e24443d889bd15e208ac511868f0b46083c101872d0e3e14cc09186030a81048e24d8051000a096435485be823b0a3c0b588831a42243c014890d0ada18fc07d87b10f5e152420f847312260ac43d3891115e205fc1d387750a561684208803d0c5205940918125023a05741158a2316ba1f64107809f0e5a1c7c3ea80ab015a19c40e589150b3a204c30782b917690a3e4418d21121e00a4486856d0f621ebc2a4841f08e6244c158828f0eea14ac2d08411007a03ec314812502ca244c1158b5d0fb21c7c338860b122a0f44396428f8ada1ec43d78549083e244c690890f0ae616242fe89a9051e023448a871f1909167e48488830a6616c22b6c16b1212220c3d887af0a923484487891305621e9c4888af109d2288c38f85330b6215b42a889091a420ac41e186050e5a2a9c48a456d83960ed45d745499a4200a448687b10f5e15241c88ba70ada2424318803d131d15b6690891300522434088871a8a932bc43d389111226243c014890d0f621ebc2a44541822a110c29987270a8219c406f816502ad04564848443110604522a4c3c31a42044427482b10e362f9c484872d044a110c44185330cce18145538914872f00f42a54385873a0e5c581438384da0d1a1aac0c9094e258c5a4435183ce167a19dc4e3096e15b2174c27900a105ae0b58d2108be244c154826884d732741be838282eb244c26e83b9072905ae014890d045600a448687a715e205ac489891107360d3469082a9030e243c239817484bb177c2ec41758c860ed41aa836d06e207da0b5c26b121221f43d787b108860cec1c882e91226348415487a712220e6c014890d15e2099412e8527121e11cc0ba8029121a1e9c488825d0f5e1ec419d8391074e09ac48484430a4e05cc22d82e91a42243c239826510fa244c115871f0a9a19a4065872d0222080c06b8bd102ae05ac5da417589d21cb4088822b15860ec45f380d717a2055c112866902d605d41d180f315a10cee3d389111226348457883c30e5a0974154839b17360d441a642e986760f0c4898d210f4e2444578872d05d2243a19dc7af0f620f5c1c8430d89d20f6c515426b95e2244c69082a90f4e244448a839b1736129c488891504d60e6c1a8834e85b31adc46b88c2806300c44c942b981ce0d32134c11109d20f6c50241f98562243a0e5c391174e1d1429482d90d5216e20e3c03702a506c606f842682e724243938a86822b180c4bb40c7807a1922046c3c709d20ac441d4029811a15cc1e189131a420ae469081110f62023424385730f5e160c48984e90f4e24444de8af10052033430e8bf50196031c48983c311ca24544878aa70e59031e4848947122a29c458540298f4e244457889131a42288c046857307861ec424387af0b0632c463989bd014602741ed872d0052244c1da890e80532e6c409839b005202742c083c30e5a34841ed80a3022211b42438583018e34842748947122a09e42368b5d110a044424385830c3231843008549083e04540908165023623ec10a81c7037a06e437b870116b612ac2cf4115822211b452086eb057a1fe4136890b121d031e0638d2109d2251c1cd8c1f102609e42368b5d110a04840b0811b11f60f1408a86a700c607d40d6833b1216243a08acd210b02044408a82670dd61bcc39a871a822b160457c8b83150613d442b809505f22d9454b8b1d14ae2f245b08b7b0f6e002c443889711f60f1458d89e31a4211b45ae81251612304c3dc84f7158a226c2fa837d09d2251c6778885022205cc06f81511a0200f408a815d0236058409086e50496243c1868283162e072c5da411596d61bb43d187350f6a2e5c6138c03147e207c5a58c7b1166325446c8ca715a62a9468488f3022a0e143194115972e2c6c69084e916ae26742818d4b106e328c2f98115107230d42d4417395f2348408886eb172a2df2063ca41018e348427489470736204c1ed83c30e5a09e42368b5d110a02740518173078a1a9c10d8d21022211b41e2806303f2243c485828304da0cec17781ad03661a0406582050f22055c4328b2082e734844bc803d121e00dc088846d07461dc411881fd0a92092c0b98267070905ce4878979121600dc19d833d13220e8a063caf902e500a64848443153e242429982791a4211b45ae88850b02044401480c701be099c37081b1110a348408886ab027225e20d8c155007a092c48785cd1491031e12f8313122900a648482791a4204442368af9148e1aac37585fb0a82097c4c780cb122a00a40c381e5094e098406381b104d1) (ReplayFast.packedGroup 6 0xa16482872c838f05840e340318062244448982850e5a2252142c261060107761da891883972444188893281eb096c13a40c18bba1fb42bb40318062280c4894031922600c4484816d121a03d4108820f01821cb400083d70bd503d65eb8913006224240b6890d0e3e168c296864511f20844107820901ea0374650872d000216240e5882b0dfe130c0ee81e70b3e220c29583a5000a0504236876a8397298c1c881cb160103d65eb8031121205b42d18211041e082448789090e3e149c07a86450b3e1dd43248bf10b8e17240028cb88063244c04f80a10422083c2d182030192202c38b881b0e5a00c432b87750c92243c01e828308ee0ed41724031800223e4360816d0646241c142831304b600c453184e3137620ac38e8b5909420fa41f683f10e0900c647c86c102da30ac15d8c310f7e12ac52d8ab309420fa40184717921a1f9c48745538a522b8213bc25b04ed048e58685530086048a382cab300611bd62b78a848183030453b46f3963a2a0c52b8bc88dcb14bc29b83a517c630ea370ca8f12291aae4888c730bf228c2317c43116822e7213fc3a30c5e09fc48a842b11aa20745a08c0c8d4f11ac1ec86ae8a4712d42914693922a202c3ac87a711aa0a6419d8b448b9b0a6c3c385cd0e791a3e48980a38136028c4a0455781b2155a33dc2cf04d119d6219809b122510ce4a087270ade267c2194673921214cc4ff415982ae24dc0ac467193ce29e407246678d822ae21dec3bd091d185e40e86168c7f18ac001826a8c67050406983a28c53020c5df46198f56308230bc8d7072d182e1548b5c8b77222c2dd460986422c4a301c90f077e0a1c58c45fd922a183c43e83088bf71c5c38a8396863312ac46a8609063224422ecc231045631e42e845c192220c4421f45bb8dea24522dcc5f30bf2328a2d8c06f187d16a640e876c8b4323ac2cec7a7103a30122ccc0df01ba1b9a2b6c80b0a66222c623425192120944333456789822e8226ec4dd0acd14f629e87908acf0edc26b454d850e20fa2a4c0fb140907e60fc8cb68a27243400e8015030e1cc217bc2f70a2624222a0c733101a2e6a298c62113ae2432295c5990ad6202c2ee85330e3e1702266c4cd165e02542278b09160e257c59843a9922220341d4407b80f6243a277c7ad0acd138e3608af685bb244440582dc89b3063453f433b87b20cea186c2b1061913260c28a9e810f1c74043445b899213ba0bec53112110296052890e81c71adc0714115833e0452059c17d016510fe5bb8910881f32ec48a440588b23222200c2b119150fe6408840487c711dc63a42f385e6243a127c24f12210f3e5b88910872f230c4de88bc853f26944864255853e09521c2c72b0fdd0d563828c6486a3234c394401187be0042135c26b19350be65a882f8869b006400a80e485db007c00d80e485c718ec3ae42bf81f2290215cc91104ca0db41a6428f8bc216ea098c535127d00c620080310261095e441863b0b21019640e8c7e804b02bc0128064805b0bbc01682e480d301a45c241cb80ea13ca0c5c3e70c5505d60ba890e8303233c5b3417597b20a1c177416b85ca0544056805f0e59059628d811c8283055c5e88b88824b24f420c411d921e0bb449b82ee8053095c13b40098052002448987a712222bc469083d70ae60f0c487872d04c2242a014c11d0f5e1ec400480cd122a00a448488830a6619ac48989bd013a0f5c051857307861814396847f0a9a103c15f872b024a22944648b270ce619dc33a87c50282092a092c02912122454302881d0f4e24445788d2104c604920a0c9210fe220540c041259216243a08ec7af0f62002406689150052242444185330cd6207448988af113e02741eb80a30ae61814593830908fe19cc33a824a81c723e453240299226348448782b10f5e1ec400480cd005224343d3891115e20f5c2b98487078613a4082818704360ec409287af001232941eb87a7122200a4486858911f21ec406687370e3226f4243849b0b322bc44898d21121e0ac427483b10436061c082857307861cb408e887b08d60f6c553828312160c34136845d08aa025c07189130562032c3ca81b5067a05d40f440e385161fe430b8851076a038c125412596fa089c117872d023a0f6c18682831216117422a868b03d2127c257812504c6229459541258196181c0da4123807e04ca08ec915094e2454130814081c700f44bc40b99a2a352c5f640978856256c2134009805224343d887af1a4215242b680fb023a348448984e90a9200244de8d21121e244c158856d15e200a448687b10f5e107c05c80e30ae6025c4a38914823b121c69080b304560e5a04bc3c30d6e23e44898d21056221ec46b85970c0e230c271811d01be00f407d84730fee19ec184829304da048c48982b10e76025c17183e31001048e2cc871d0d5208ac21781570ad205941d2852f18be1dfc2aa411d879e252a071c03d016502e6690856d01f600a4486822b0a9501863ea894a801300a4486822b0a9200a42b6890d1a4203ec3d887af00121624059803d0a9500262b68029121a3484487847301f61a3c2a4811d11f2244c15887a7122226f410d849b01c601843d380290ada24344898d211222038c4de854911f2126c3d887af083e086c487847301f61a3c31f8af100121e9c48889bd0a9223e424d856d0436))) (q (q (ReplayFast.packedGroup 6 0x2c542cf887b013a027c48781bd03720164108820f0412168c10181890e5a273c1418097143e07cc48a890f0b3e0f9c1418001162a23e443d80dd09fa151421080c30c9e0f5c39b886f0b12223444786890e7a230a061c00111f2071c0a8803d016616242ce8313161e0ba448840b58aca2e9a055c0d7124d024e018890f00b2084c108820f0412080c48980a1013e02d448a881d07ae167c48782b1122a11ac228845d08aa21ec1f381bd0372038c47c8189071a00041418589012e287c049839709562354488831b04f2242c1d8805104da00b43fc83b9015502d648a846b0b3e071c40e82b108a221ec1f382bf0a96046c47c803d016a0e340008283016613f42c4859d06262444485827904da2ed446b8298815b096413a40ab819632f2049c69306762442040c7550749016602c809d1225016647c8031122a244c049805907b62bf202cc0930102244c06188f9105a00c448a8213042208242d180ab00b21c4438a86c10d8e24341ed80dd10d2219c43c88750e56255c2f085e30b5e1574208857315961d7448840598e3202ac00d8913018623e44168031122a083c1018397095623544888059036e2acc1d182650b4902ae049891311f200c448a80ab0e2a0f6c04540ab8b46030c101820f00622454055882d11f20e5c5a180670e3212ac5598081101631cc4888b570f222a0c27a8857012a2d8c54b8a5707e60be44ee8c370d5a13dc60f8ac51102221c285890913c62c240498cb11226352c108820907b62c54690808b00ca28bc3878771085e1cec2ef8d01121e30d42fa8c4105bd024e489808104260ad40ee890e8103030c41688f9010212ac1cb86c90d8e17ec4898031122a21ec5d383db10d1020648980c311f21c644168031122a084410782090b46080c04980ab035e019c05687130e2a195432b80810ae60e4452e88bb123a0f6c48687df0fc60dec06e872b0ba102b6018891510f6024c48988f9105a0f6c43440ab8062245443d882d0196156402c4093818600c448a809311f21e9c15d86c70d922e9a049cd010e32083c101891118e6016455981b5035e019c04983c1102a205c4878477186a1e442d1828f12260f6c69082b5014232c438c8b57150613d442b809516c62a5c52b83f305f2277406188f91a962204443882d006233bc48a82130422082443d83f90ee61dd42c48397010223245d38c2d0f9224841e18341075a223418d8b31163a1bcc0b58ad70d5a00dc60f84f70c66225c562801f113a1ccc2fa8b4b196631ec60e8c3d184e134c3248b088127083c101871900b206bc03381b51566340448983db1a420ad465880c311f2352c3c8882d0426168c0d487af0f622bc420f8ba7162a25443e6890f07861b1c3968397015602b40948c1f0c92024a0d4c1a90d8e1b245d341a9818623e4018891514ba243406e820f04061c6402c81af00ce06d4559891112260f6c0508791105a084410485a3072e22ec04088cf1192130c47381d700ea21ec5d387730eea2c5461683c30e561cb418d85850e1217440558141141a1c2c002833717320a2c0d4409396ae220454184f510ae02545b18887152e295c1f982f913ba225c61a890f18e6244447c8031042208242d18909161230dc4f186ad09ee2b1462088990bea0b7c384803d0d1228cc04942df94ae33bc48a85dd14862e9462b8b4b196631ec60e8c3d184e134c58e888f111a0602094c911056a0ec4489839b0efa2b0c1a7857f02522424605846516050a2e30087f881870a2c489401b803e006c48480c311f6302a145c0a1013e23f2060c56b018106de6058161121106ce0d981b709562a6a0d4c6a90f221c6410785a3040610bc2df80670b6614bc0d783a5124a016648980a1013e23f402c409385ca0bac0a9838b15b90166489809d00ba1cb405680ab0002027c011891101420c6c38c882d006224541098211041e08242d1820307b60164387870b0e1a1c7c48480c311f20e5c25589130196168c487847701161f343ba81a907160474172803d12ae16ac040828b01be1a140ab8093098a22ec5e387db0b0d06a648784771226032c1ca83470782019c0d4808105be0bac01e8c6d0776147202cc8f9019624542a88059095617ec1cb8bfd01150166487847711f2244448a82e108ee23e438a86550cae193c20f8573038e15f452e88bb00ce243426184c50692037402c42e18116199c3ba890d167e188c31481a9178d016602c842284a3242443e852704a10b7e56e82e105be054c0ad83d70929024e0d48c9f16720d22029c91100ae018c02980928f4701ac1d1479581be05623c8c09b12251dfe5d380648ebb2bfc487473d8302255a39dc90f186a2cd444e4733921e30d459a8c4e8baf178c40a85d68e331adc38c472b807a11e434481508e531fd44d187f88e3300c448988f9013e028448a88fd0c2d1c5e4f184d28e1310bc38585d4806300c41e583cd0e5a244a034c0690e591c161da87088c9314cc2bf4165921e0a840b24615898617ae29a85c98dfe24422e3c4c3161d15de0a08916815f191457a4023815e008c1c6454f9016153a295c569085d1286445860f12ed00c64898031013e243c44a89ce87d305b4486402782c2009a193c03d0165009e49c80270c2902ee05d8a8a806300c448740818f6215f2035c08100d60562044c08900fe0562189c3271625) (ReplayFast.packedGroup 6 0x8241078031122a00a448980a1013e243c23c841702d5021e172803d0b0a17543e681dd00ea16ac447888d02ba29a40c08af102b60d72029caad0c9e23e44878401076a0a1c071873705de0b9401682f3007a1cc42c285d5015601d42f2835d09862c3c37f8053010e146a0fac8f90d921b1c3bf41f380520f6c489406980a2082403441df963a2424584871683ab0ac40ee41b3922a23546064069801e01a206bc05101ae00c448a820f0412168c050809f02d501fe30989d908f201fc177802d01d22a24055873082d7193c47c8401103a0ed4143816b01560d7403a858519321f320b5c3b50e6e24340b5825319321f320b5c69114e9057647c881d0e6e11e4447888d05ca00f42e885d500ea06041af815b94b22d620acc4b5155d035e04e89128187032c2b089c10ff101261378273075100a6489890f02b200a40288049122200c448a890f103a23e405585a30e6a030c43d89090422082406b41598fce243206bc3b5050e11dc2e9835d120601d463682e51762054c15a86e28053243c0618909013e08441078029139e036406b4029818624241078029121e1cd40618909076a168c2bd8c6d02d60992014c92b0e5a000420f8031122a243c40e88f909861b0458785a3013a00a439a815902b60124488887b04220824333811b036615ec63685d103f221bc0ae872a836706cc1938390836700c448a881d11f221ec1da81f910de022c23c8ba705ca0f0c60a416b8986057606f81d50835046e0188915041e080c1e186bd0e5a046c180833d035d056e4878031122a02ac1da8b9a82b3245440e88d716b105462cc812598da054208dc21300a2077401889150156168c04e8735140e21ec1da8a990e5a0c04140826d065e04741b2868100ea1e1c2d68afa80931b040188915121e207447c80510186084410188d50fe626dc06581250f5a138c20f871d08022d640188915103a083c02880ab076a080c20c811b13ee01240d9411b8062245440e88d5136e032c05580d302350496360881d11f202ac1da86bf118e107c09284c3080211dc09180d3191a09fa08dc051076a0284108820f04060a1c40d81230ba6297c2fb40ab86220c841928159122100a60618909014200c448a820f023600a41908323064a05640554029921e083c10980510542030c48483b50422080c1ca8399074200a40188915121e014408d82a1076a207447c88d50d820a1c23b8b59165a0d9c0278129084900a648680ab0e5a00a41808281059e0b4449f87fb11f60de402784bf1605056647c8892815702ac486412981d607da08dc90f04260ed4488831115ad035e05e87fc81a303440ae81588187243c059c7e707d100a604f80a10e5a0a941918028812703640ab811b0ff901663aa86a880a3035c48680dd00b200c448a82130422083c10488f9103a244c487847700a21c5432a86570c8a193c2b9890901860a2a028c90f08ee244c04f80a104ea23e406b890d01ba024c02c8031122a084410782090b46080c20080510e6e038c0b580b300a2083c02c80d71226243410886c90d8e07d40f940b395ea242434a892d050613f4094803702c2056a028c90f0062245448988f9080211dc04d8275103a035c48680dd012601641098211041e08242d1820317a2054401e81df00a2243c23b881d11f2001413e89ed0d52092c34384fd0e221c2c07480e70b3a0a2c217842d15e2019c587834880a3013414786c70d6e079426280510f5e02cc2b94051918a2b2c255891104ce01420efc2090422035c48680dd121e054423b8bd10062245448988f9080209d440e809300b2084c10785a30406077c388828f04fa13f42ce828b12222bc413c82510e59077e01e8c6d049601d400281de851f11dc48680dd17a2013430b83970956077c0f28abd0f4606d2026c90d01ba2f445368c6b009a18ca145c8bb0632231a13ac09d122509463d787b1078623fc54c80ab0ae6032c128426780d606d212cc71d0a5507d653b80db157e032c2a841f38e5a00045d3864d07210626187853c82d71cdc28489110f4e235429082dc81af00c448a80d702d6244446a81f282d7035c3d3891081af243c06b809d1225035e47c86c101ae083c109805911d6203c06f87350312084410485a3122614040fa8aab15ae1cb41dd87fd007a2a644d8816a83eb1b0402c88eb11f2244c06b85a30e6a02bc484880f01be024c13a8031122a21ec360820f0426016447581891226027c39a80af1212035c40780df0b021bb41088203037606fc3aa8259122a1d54002830f0fea1fe425580cb0dae1ff40da83b5139e07d212cc53d0eea096448984b51561096652e8573157e099c39682590ff109d612583b5007a099604f8211041e2afc39689cf05062c541724259850611dc50f842683eb048c0fa41898062207448a40d7841e084c02c88eb0d8200c448a8203121e244c050809f11f2207412c816d0c2e035c48484010d2a06241c68283025223e42008b15076a00b212cc4b7156107ce47c8c668127024c48685810e6a07cc36082908307060c5d3887b10160dec05985290f2611e401e8beb05f60baa0f9c09311d624320d4c03d02d703640a8c47702a1030e26184c50186075a094c81d0b3a0c4c48882790936014206bc8f90e2a195432b86268127024c48940c3809a10a2049c031122a207401889150126)) (q (ReplayFast.packedGroup 6 0x29642e389090b5223540e38771122209e419783a3157a0d92073c02d0745035e544842a81870a1c1e0804f01860d9a067cbcb122902ee0c5826a815f226461a8c40815713d430840898aca158a043cb25137d0216394891480fb0f3405d4069832a1b0410a405d8a662b8a006c4770019015e34d8554808f2de45c740339106320a010c90f050e12d40238020805f00bc04e8912805f2c54017891280430f8447e802300420b92017c051121e0a1c01483c100622454108820f0412027c03486c102da02ac48480870062245402880690156028404f88fd0d8223e44878287105a00a41e0820f0406193c071840105de0b94016802f191a130c2e386ff00ae2af45748910805f00c448a80a1013e23f447c864f0802014407180ab0d820a1c41680290782083c1018089007a028404f805117ae0f6c0718031122a23e432784010d82168c556816d121202ac39a828700ba20b401483c10422083c10180750bb6177c2d5802f0982070c0e9893f08462a2404283e7195a06d41d2891109561ffc3ab8540805f01dc03e8033029200bc26186e70d0a1f32017c4231512033c00d802e81130d7409784c30b8e039c37f83a3122202bc5cd408781120f6c050809f11fa23e46a58d21152e20b46808031122a130c20482d90dfe3444043408986ce013c04480c30846017c4e740af8666020a034c8f900a2243c1438029078200c448a8211041e08242d1890d098201a403a806f01ae1cdc327840105ca00b432e803d0e621c142ed8005122202bc35440d7921a13044878287178e03740a0825312020e4c17740af91aa275202ec05117ae2a0c27a8857012a002c68080290782321c0188cef122a084c108820f0412168c0de81ab078a06fc2f789131962028404f809d07b623f454b8d211a9617741f982f916ca221c02e8913162a193c04e873711f2177401483c1006224542d1890f050e1004172803d1416176c4868075098201a202ec6f316c205a458a80af00ba243c61a8287166a059460f8259112e2d5c356873b0a6213dc5628733188222ac28c8c3d184e077c3da816d0be1030e4878287023a11dc073802d00ba0e8a057cd110d2e10345e8405d803e1dc4069890902da15da029c0c3122900a64898031122a23e402e864f121e100402883b5013a038c40e80af00520a241098211041e08242d1820307b60c342358c99110a161406b84c314b2171c2608a5b02b612d4556860902a2243412188d500a621cc488839502362e9a06bc0af12260f6c018891511f20174327890f080201441da80290512083c10480d6815f244c018891511f20174327890f080201441da881d013a027c05080290512168c0fa815d1226027402e873711f2168c1078031122a0144050809f03ea02bc484802905120f0c098892a82bb0c8c0b588fd030611e40ae82e5122200f437f858500ea1f920c1c81d11f2193c3e6416b91f200c448a881d00ba193c489809d00520a24028820f0412168c3e6815191f2193c20083b5103a01fc0ae84c3096a1722098c81d03ea23e432788fd0f9a23e4327890f08020ed40ae89110eb20aec277818314c5035e03f80d6824b0ecc1b5893e81d72cf43384093862204c2043c911163a1334005890913c62c242278b25137e2d9444381cd18362d840b486ad09ee142c0288c87006233bc109891319622bfc04d8c1f15062b143558a5703bd0176489805d08da0144014828900622454108820f0412168c050809f07b62a8448686c10e6a243c0fc83b5061a02cc01b8c6d103a23e4055890900ea1dc4049812f0fca29cc2f5405d80a200a41448031122a0844104805d103a23e448980eb15e2021c0b68909024a01442d18913010e05b448487350d8203ac578802905120844104890f076a11dc0e387710a6a284c574807502a1049648888d502b61094044890e810f168c107802912260274018891505120844104808681d7244c04e85a3041e00c448a802905120844104808700ba00a4144805111f200c448a881d14b610944898211041202ac0b68909121e02261da84770112071c544405d91f220b40288029051200c448a8211041e08242d1820312262c54050809f013a23f404386c102da02ac39a890902d6022c32a8657024a0e4400082d30c321cb452d89af1222017402f80eb00c62d0a075cb1502ae099421180eb11f504962bd86a31222049448740eb81d62872043cb15121a2f1c27984c101ba01bc03a84230282099407482b5121e0ed408e402980622454108820f041200a4416808703e6243427984c101ba01bc1338357049a2c544888bd1084623543ac862e84cf0824108808703e62434107805109e601bc06e84c1178e244c129890e84cb23e45e2808b0e561c4c2e84253850e11dc2e9842301d605020f9c051010e244c04e802907b600c448a80a1013e23f410882090b4607ca092c477038e1dc429a8ae715d2107403a812484a300f415a8287076a11dc17241f382da242405588f90e6a1b044168b1502d62f1404586550cae1dc44878287076a071c0f985d118da1cac0a982e7083a1d6a0f9c0750af604bc1c885350e9624420b5c771056a243c14383b5038e0b946368075025e18541ae4087810e027448940878b46084c018891500a200a40f989130e6e23e4327882d121e0a1c1da840103ea2ab404380510b46) (ReplayFast.packedGroup 6 0xf161638368877f183c6424363921e0a1c1df8362877b1eac46a8ae4865324345b6862106510c9e1938cf485ab173c51e82d4877718845c843b396ae0bfa1d5c74115290ea66148c35147230f463d82d3192a23442828ca719521a946438c8e874f01145ab89dc873f07bc3c6439388da10b21c5c80b14d10d0654b846f06810dee688884f1a25091e643824686f32cd448742d185d60b421b5c90f076a11dc07d814d00f501ce14384c1077e01ca1b4c2d505d730d461e42e785d625ec17343658a520bca1abc9110f5a2ca21a7c2b108e62d721a4c54f07210cf6143846b078e025c19e84310692244c1da802c86930ac44894347807e2f4a19ec18712260cf42358287078e025c2a6808d12121cb448983b500de0a1c180831f01460fb41f786f106d10d0660b8a2905010cf648889fd12250cee5f48a6a866f176c4ab850e84ff09fc4df8b3b12c202aa199cbbb01ca2ef217fc86b17220ae431082fe864f17cc31f8ca286332a5c52b86a081270ed400c827b01250c4e15a8b9a861b0e7c4098a00860f2ef451a829084cf243c13d8266860703e438d42fd88f211cc437409788d6025a0f2c88b1389055e0ab830703c9055e17e830282a71c9c339403582ae054c06980350a690bfe5b58bbc85f324345b6862105ef2dd45c542f394aa24420e6c1cd137e2cec4b08a4a85bf0b7c48842e992122c1c34f8c5285c30a0460b89e3160d0b7e3ac88e1137208f203cc88100f10b66372890880ef01dc1f942d598b22d2a169cc5916990b4662c88aa859f315c5a640af959e02ba163cacf18850b1656280ae85732e345cf4095812a2d8a157c09516c9002e04a800a854b0bdc3c1429185ee1e62140c2f716c109fe27a877684df13d442b41cd839a1dda12dc629122108263b5820883bf040c0ef41fd8d8632420fac27f1221057631a815c82630ac409841a3832609ba0c2c5bb122905de11985d882eb067c26441658792136207bc0f703f904ee3d681f4815308c403a80a90bb504560c281148233298c62540ed89da244a068c90f054203ea03cc88700f101fe36886cd0abd01e6068849680ef073442b404781ba260a022c90d16d61bf40234027900a2e92010c0210052243a010c045004222e445889bb0f4e2bc448983c30e5a243c14083b5096a11dc6468c33004e2632022c0210786244c04f89cf121d009e596802d136500863d3811914c6244c03f80210f5a2bc44878027056a0a84405852915c2280c48a40279226243c1da84b5050e0d742e98c8d09ce2f844d58bdb17360114076807700f20eac07c83a711fa204c4878287076a139c01383d7023a059423b82c5058e05d43b84027896a0e9c1d48529174e0f5c09d8177029e2b8424783bd122a18dc0d1820504b6009c1d141fd81b21d220bac1fd15190156405852900a90466010891301f21c6a03fc07f1226280c413407f916a22c43d687ab02ea244c27387a70042198c45a86591162298c578811910d20ad4487809f076a21bc23c8291074e23f4487884900fd05d60ba82b512262624158890e82eb298c3238a63121e244c27383a7004222d445889bb15e20ed44d58b9b0b3614b404f88130a4e24ec2b186d900ce1ecc10d819313b624544d08a1f0d4e23f4357887d0ed5046632f891309ce0e9c0828405013e0f9408c82b1121d0466228890f08e50086487890900420a44273891280432bc448984e70326008424c85228043244c273891515e21eac3d687a7116222d44848913076a0a84221887d023221bc23c84b5004221240ba41199226243c1da8af112120a4415083950142027c152890f022e04643b482810582113417742a5921e24241488af112260ed41508395013e02841f2844108a20b1414382ee85232bc43d587ad116222d44878913076a0a44158839510261eb4152849915e2064c29142a5922a209c3ac8c68852326245d38193104e1264291428f922a21ec56a428b92220c4415c4289897a135a13fc8e117dd09e619085228483090416a422d8a5e08b42da42759a22344c428843b01d624244f1427383ce0dc42d8426f832a061c50a890c84730a6411c426b898612d445f4267921e0bfc177426588ea135a130cbbb069a2cf4604425988ee03ea129c26d04c2033a126c0cf174d084e48687390c3a1342108c2830a8908264348203856a03ea0fac6c516d107ce1ec84e503a5077e4e68b730719074e0c9815883872b6c51341b591d6160c45d418b941e16f20c1c5e10e461bd20b6c4ff09d613c20b5c479007a03ea0aec61d0a8d056e38081eb1219056618a815882a330d448780af113a1f045624131856a31fa08dc2ff05f903ee48783b50971039e4758c5c81c703ec5ee8459103a245206bc90f05020abc17240d193ba2e8a061c0f901a102ce43d874f0c49020e2c18bf8810324545ad829701021fd2035c90900d624d2017c91510161d644928c5f05320e92014c8f9005200ba03fc4b502e900be01787e7121a05b4484820f12561cb44894029922601441438031122a00a41e08211041e080c1048213055a0c7c1ca802f060220740598913103a0c041e082ad063e0e5414380e30c9e01fc0ad8a590b8e23544888279067a0cbc041836510f62af459180e680ff193c40e8287078201fc43d87cd164600b451280d6816711dc3f380c301662434261815b096a))))) (q (q (q (ReplayFast.packedGroup 6 0x243c48a889503ce202c1e3808d10c22424566826d06021cb22a5c90f00720c0404f838c894f07841f1443f92120324099c21b01f204ca194c0ed0a95079e4898911121e245444a89050e5900e6487847700720acc07d41e18982061c11580dd03ce0782075c0eb065110861cd8c1086b72d5c583827f16be2424152841306b32e441558b5705fe2e44298842083b325441d241cb92220c44253843f03960e8a049c90f05620ed44868473176225cc1ad8359012607622cfcc1d0756007400b80eb14f9167660f8c35121e0ccc1a682ed13ce2cf4604887110450cce54b8c3518060cca2a7c7730a9d029661a82b913d20292281cc351756243c15c8587184e140c27d4599813a244a2c2c09508e914b63d3813b0a59151668084e28a2b1b8c3ba81b4890b0b4c2424503987a0292242c4e310821212266c5330b962ea410a434987ae2e9c1a440b9907a12e405c433395060cca1bac37513150fee10e82f484271b0c109433396ae1d0c00e801516220cca019c63b0e4a1a6401943a98b9e0b5400e801516222e421bbcc6305dd0cce52b850286332a0c18c4027984e31c44888c35190e33c451c83a908a2009a0e6c915094e0fea013c915086a3404678891118e231ec6478545193632741be8027099a073428a874316ae0df41bb85850665135e2e784d68b132f5468085548b0f316c16887bb1475112609d84488953242423184a88b0b10944b58a928aff0f5c3f9839083bf027c05081de8afb321c228848f09a515ae27384948a8f2b4c6438bb7077d12a60c781910ec62a041c643bf99ee12e4175851709510ede1db83be8937245421a8cb119e231ec2aa86a509dd125621a8837092a2b4c501849b0d4a151a24dcc8705d620c446c896f0935151667885448ac32454501850c85bb148416e455f99ea12e42a6846f09fe237c23241df8ec6077a2abc583142915566588913122a10d46788a0309f5154668084d28a5b121c0da40b99a3202e226eccef09a513165ab827514862ef42988bba897f29ec1c044bd94f60e041ea8cef086a13221c0ccf50972153419384c483e72b4c28b852d070207ca202c327097d0eee25e84dc82f705ec1dd840514520a922a6cd0111e107ce67a84b903e514ae680873f099907ce68081f311e234142378d1b0a5512a668084a887770eec0bd454b9962134a2a2c8b30a89151e4598a7b11b2126a2a2c5050a2a14322a0c5f909dd05ee5b58b75121a2e440bd82fe8a5b2b4c28b84bd07aa11bc68c852b897e05b2293c8eb16a9148e43e87208a3b220c221820880db24141b8838d00da2ba212ec53904b9127668284f11a3612fa05cc49d0171143e28784f08a3313a44a344e3990e17e4271450d9a021432287c46519ea1e6c6828d1a8a1b2454678843509990a261dc84e10511142e1e68477125e273c56c450792121c9c019450191062e9c37144fd8f621ebc5d3898889b3173c26c44fb984e0bac22884d289c722b427143ad93c2346a1bfcbab190e0b5461382eb187a23642648bc115a6262c1d6845082df2cbc5988abb01ca05bc1bf44a991e212a227bc743106d0ffe422881886eb0dd41ff8706810f021c13f44478f421e2a05dc6970176111a27ac2930dd50e0621a8cee86ff0dfc1c0891e864f340468c8d1b1a22344c4f28d05087a0c9a271c8d909c513ce2fc84df91662a4428284de89bb11bc26e44ef91662a4426941cd891e20c42828bc30999021e51a808680ef073451a8076899323c4264449b99ea12f424d89f5098b11bc26244e598f61212271c98b09bd12162478c8f11b2121426fc8ed15a611bc5e084dd89e2346425f44d9915a135e4c584d391b22b4c266c8ed178213262378d19098b13fc25fc79b08c912f628688ee89731434685449d954a23ba24dcaa51a15125664a8ca8891f324c45b4485992632a2005c00b112111d6005888688df352c42344699a962152232cd4b0f85107603384fa85b314cc16c4417882e245220dc4c3179908de25f8236877f11a420e438b883624320abc727077d046e1c589108127046c0ab401f803e024a0fec19f03f90a9614082a487cb0f94487428184fe0a02041c19f02fe020a019c03312110fa61e3846d07d101de03b89be84230f7c1084457952a31ea17bc90d16d61bf417b441d8976137a1f4c4570c1508de11b84dc875b0df41f4437b875a0dec24e841c8843279c59e842088a3321c22843e388620f8a228c85b05a6324a175cc87116e22b464985f918e20f62169c2eb05a50d861d6837b124101be037837106c1113e014890e864b0c8419282ba889b0f342ab444186420c944d7442d979e30ea214cc290e810346487847701a1109e529897c884b2e0c0ad8b80803b007c00e8378838306ac0dc8b1a802f06fc0e08b1a802b005400b837888432ccc072441f983e2a543d282d2848f091c2f94223922231cc2fc8bb6839f073c04541ef844607bc3c3441d9a22344c1d68a43109e179a20dc6f90a0d0e7e111839e882f287c491432d8aca19f20b2c32d02c9096612c890e8823236c3d387c6800f001c3e7440590d60eea0eac1d51225100641788330a790fe61e189ce87db26041f642f985f21bf45c542f9982e0be21f9cd111a260eb4427899887df0ac424243ed8ec20e921f4c37918390f965ea82d487b3309c1e240478982011a1e4c2b100c1) (q (ReplayFast.packedGroup 6 0x11c648280f70e5910fe2508908884f21c427b43f98a662804059856508850c7621a8cee801f003c273891284f320dc2dc425b8bf22a4211cc5f9116507be405875910f625543b3853c83772884488400f921e00a4007415b82b6277a033c0030376317c4a8826d044a019c12d411b9222008408d41af974e154a007c27901f2001440e891310f609e410d8b87001e244c6198158801f24443ac880b0042235408d884d06ae187c5c9806713b606bc0d989d504721224487831d174e0e9435483c303de003a0aac161006e05520ddc1bb03de092a007c99d0b361cb411880a912ae003a1c1c813101616040dc81bb0782092c36287b1073e10741c143c1837206ec103824b07820e7c29c8baf0e9e0fe41c84413983e001463d8c7d18e60ccc17f8b0887f706ec103824b0fc21f6c29c8c4887cf0ad40ee890e87970ac41d883c78d160fba1c7ca57152e2a0c5af807686ff22543964345960e24242cf8c1d163a19ac58d427984f2139c489427984f2001448483451222209c1734349952e2c1c4848b5715060a442ce4345922605641ef83e10e590c2e60f8b57160e2dac148827f16be2dd405242ff9286209c09d8ba684c32d5c5838b6b05222434484826114f909e648984e71226126413c42e79222250c3ac880b11aa0d5c5d342e582760d2214aca83152e0c641834255922a1d8c44a872c846f11c411b4217990e309c17583d9187a134c60e898b06fa0de2075c63d003b22b410b401796ae30741d5801d002e03aa10bccf1122a10d458d84d683cf243411581870c85043e541810e81cf039c4864165920a1cb2087ca5706b503d6575872c8063109c6824005800a244c48a890f112a00e41918030807f3404194403184aa1cb2013c21707f50046340878e800b243c002803703ce11dc48a8913050e096417382b5061600fc021843f0a6625c2002c915121e244c002810f12ba004401389151226004400280f91212079c44a8165138605d2013c3b5050e225448685130ace0f2c1f14011800a03e448a891303ce2424087809f125e009c008891513862254484817503cd009e487895d122a243428983e2800b24540188913122a225417280390646243c1da8a03050e0a541818b6b011a34844f18a57000a2a0c1378b570b0a307c5cb858b03ce30d404a809d013e25243968165152e273c285890501ea2c2403b82a50502104c1488c71162227745c582ff07ca2eec0a88bab0b0e009a19cc90f050e04ec23b8583090e11244c484c314260ad44c1804f05de034c55a42e5852a001448789151226079c0468d21013a25242b0801116110a5600289151226079c48481651226001448a81e7002224220b2c89500720c8c48783b514060a1c29988830a9e202c23b859b013e1cb449d89cf0a163004177826d09021e3c34083e70cde0784027890d0986160c2244011813e02844978895121e14cc441854f1016280c2a5826d090214b4253890c800b2a0c1378b570b0a307c5cb858b121e244c61a809501da166454b8a5700ee2d7c4ee8ba302a22eac1e38d210b12244c5cb89150b320f1c6908a97138622540f3837f122a244c5cb8599078e23d447b80ed002200144f1830302ca243c44a89050e590596638890f122a244c44181e70a66153c486813b088616043d38d21150609bc5ab8095152e295c03b89dd17462d7c44a880b08ee166c04f80a10e5a273c497828302ca243c61a8c1f17562dac5ba83a904de2d5c2c2858b02a217d44868ba704262c743508359177a0294680849a82cb2b344b6859104da0ce42f4838f05ca0bbc01e879d0c621cbc2b58920800b243c48a891303ce2254405859b013e0284396892f0b46079c40589151226166449d816518e22a0c52b8a97172e0d6c58387a7110614cc1e38d21196203b442f8345030e08ac53584cd044a2adc2ef8563052a032c1d2806705ba001424a45a3959a09b4180437f86fe0c0c0ba890c8b13242458489e306062eb41528b6b05fe2ef42c380a50b12158618189e319622e5c4878915112a158463889050e591586678890f150609bc5ab8585183e162c04a8a9714ae01dc4ee8ba302a230d45d58b5f175a0bfc2c38c27054a2dac5de80a505a6079c35288b311b231ec5488ad30ac105d609d80390646243c1da8287110614cc2a7880b08ee166c04f872d1276273c2858c0105de09b4240878f18d2160c0ba868086ff244c48a890f03ce30d460f8a8304de2d5c04a8a5700ee27745d18bab0b0a162c0a88cf106b6161c4878533076a00e41bf8895120a1cb21bfcc71112a0c8c5018287196203b44058c1f08ee10d461a859b013e1cb449d89cf0a163004177826d0f1e1a041f38d0106fd15ae4658556892b12ac63b4345986a2a0c1378b57012a2a5c52b807713ba2e8c1f2890f0b0a307c2c581511756161c152891503ce33c44868b6b02760a445d380a5042631ec58e859d092905964878895120a1cb2008c1e70f4e244c48a8895101612640c988a30022032410d89db15661cb41a2868c8023243c48a8b970b320f1c6908a57152e32c4076889515062c1c1ad8011120a1cb2008cc71186a2a0c1378b57012a2a5c52b807713ba2e8c1f2890f0b0a307c2c581511756161c1528915112a079c4058cf101421cb40b28011121a2dac136813b052231a4052821318f62c742ce856a878f) (ReplayFast.packedGroup 6 0x34844da832d18e617e4110423f88f6130c4ca42219962244c5cb8a8304de2c7404382af008a2e8c16285f5115a134c4c583d9148a305c04e831880df0f6c489401392260f6c0094023922a235c48481850e4e17f42b2859517bd004e41680131226008c23e81850605017e48a887b0132317c37083a5174e181c184403f849e317c42f86e08047004c007891511ae243456387af0f62008c1eb8a708047243c416801312263484054800f122a235c4868ac7013e166c416832d159231cc5cb8c1f0dfa2a0c1378b6b0016162c58e8087055e01143d8818513c603e404e8319182e0bdc16285f5148a0f6411c8c270b021ebc35a86170fb607740378023103e0f0c02f8c7b0ae6096c23b815504ba00fa105c5690bba15e4577842e82af245443d8779049902a6007832d121a2b246398b97183e1bf4541826f16d6002c2c58b1d010e0abc022891511ae2b1c3d8818513c6244c07c809d0632305c17b82c50bea29141ec8239184e16043d786b50c2e1f6c037881f18f6096c0b0406f94ae2a5c48a8b971506315458487270c1e17f4221815707da082c10d8aa28027243c416832d122608fc48a8d2100de004c0a9831109820a1c2e98a3706e601d4054885f07ce166c11085690bba02642c9818b0da61dec147422191ee24541a888d7049e089441040a9922a054c489882d065a0a1c2608a3700e201d418885d306e621ec46b822103ba166c011802500be02a40c485690bba164c36a842e84432454416832d06e6235c12186e10ad217742c986d5150902a61138287098228dc03a83110ba60dbc09283b5013a000c2ef853b0bb602a439c8bb9042a08842338422849308ac5e342438b36284211fc90f105a2434690806f0026003c1438913076a2e5c60f86fd150609bc5b5800b0b161ad448a86b10e720cb42fc8311190e21ec46b8cef013a2a5c52b83d700ee0abc0228ba3058a029c40583e718e6166c2fa88ad01aa0624001853b0bbe06fc2ed857b1432183c6808b0906520a0461a898b148a2eac16a423b8a5e2844116c0b30e89076e48686b50ad217742ba86f912d2164c1b98a1281ab24341c586831415029e489891502a603e404e8477050e0ed439c88f7065a0c441a888d7014e0ad442f82510b3603ec505814d168e093a053c0f9065a245443d88d70b36076c07e86e0802723dc48a887b105a244c46b80a7060624240c2843f0e4e14cc30785fd081e1aec2b2885f0cca0d4c36f859b07120b0c4cc8012814f23dc48a887b105a235c48686b5014e243c48983b5001e20b419685f9190e2e5c541826f163a021c15780451746307c07c809d14ae2a5c18c82e1148a035463983d9131611d42c582c5184e0b1c16888ad121a0c44677828708ee05845d7809f0046017c0aa81bf1a020ca2053c909030a10fc39385330c1e17f4207856510be19941f686df06a60b0c11f8389014d06fe6888d13081210f4544403f801e24546778697007d05861438913076a33bc07c800f065a0c4448a859b142203f4521803e81fb1ad42b485dd0aea1be404c8593044a0dcc10a8a1315f103565cb8c1f150609bc58e8087055e11d42c5804517460b1452b8a9706320b845228c27058e0b4445689e3001e24345b5891510f633bc4058bff0d1e04ec065860716122e9c601895315c2107c29b898b1a020ca434b8161026501be007882d065a244c1888d21122a21ec65888d7172e03540328153056a1dd43b983e7121e2c7c1da8ca50762230c2cd8395152e0e745088241037e130c4878ae706de01bc591846701fa089a06ac82d122a235c06a822d0606244a116c909030a1c9c2fe85650b362f7a06ac91510f620b400788d7121a26bc35a80d5196233bc007882d065a08b46398b97183e2a0c1378b1d010e0abc23a858b008a2e8c16285f5121a24542d48d0109861ad4489831111ae278c07c809d0632305c52283d909c63444689840d087a102c203890f076a32340aa89b281ab24240c28727047501be48782870622130c03783b5005a1c1406a841a837f1dcc48a887b1006248c5ce8607037e15a43bd8c4c8483295c48a88d70eea1dcc58f88c3098622f4487832d06a233bc60f8a8304de24345b586fd0d6229c414388e900160d94120824306ce34042c58c7314020dcc584827f05020abc0b482f7148a0b141ec85f509c60dec4bf8a42847714cc30785fd0aca092433283ed047610ba116cb97183e2a0c1378b1d010e0abc23a858b001e0cb448a8cb11226235c677856f10162ffc3ac868f0c0e242458489e30156027460b8a97182605a452b82f908b60b1461382c705a20d944868b6d10421e7c112859b083e08b404c8a430a890d9640589af027606be0d78a62865b245446b8911047a15bc4058bff0f5a181c5d3836515c1093e48a887b18be285c1d2892310b20c24422884b0c0e0cb4622417d9212220c393817d00b9076612781d8851b242448686f70b021bac441828c861f242448a88031116169a009c01303b60e920c2c909122a06143a7849883b324441e7856f10161d4c0ec4189922a248c1d2875503110566187840080bb14cc393805d0911046e1ce822108c1003e4898a03122a003c08d84e702b20f841ef872c823724442b7811a893702741c743f992120fe421f44999212110c21f415382a6242224ac6f9197d12261d285690ac5))) (q (q (ReplayFast.packedGroup 6 0x3f2085cd01086a138a07ec90f01fa011c00140ff8456244c06e847700fa27f41e6810b17a20f8a07ec035121e03964898003001e0394489800301fa348422c83ef07a60f4439640fd92262e5c001809d183e2a0c1378b1d010e0abc23a858b008a2e8c16289e30632305c5228c27058e0b4452b8a9716d62434238891108662c2462a881f1a021552072c90901d603942198d21122211cc07a83d3069e11341f5881a81d7027448940e5960e24245cb8c1f150609bc58e8087055e11d42c5804517460b146438cf119622a5c52b8433050224446398a450bf217d41ec88ad13162364569850c817f2444638856f10162544075407d922624143964035921e00d40238002806b243c0078035121a1ad446b88eb117e1ec43d7849912260b7c2388002806b244c4a4803480c331541a682ed039500ee4888a63047900d601a890f0006011a01ac90f1226000c01a81d50142027c158806107f100d6487890d006a0a1c0a989130e72000c01d880b07ce07744888065055a0c4404f872d0206039201dc90f121a003c01a82870d62054c4898739076a000c07e82b5174e159409d86b301a628044888af101fe02fc03e811b076200ec3b68a1306de14d401681230432119a07ec03500ca243c143815301f223dc48683d702a61ce443d8351121e000c01d8a7102a6243448987390d6a243c00180010e9e14f410f872d0e92037c37785710986229c03a8a370479039647b83d702a621ec1a8890d0d6a244c1da87490076037c538874f0a7a087c2b886ef00ea130c1ae40a787ae235c2b78a630afe2984179826b06e6112a01dc90d0d6a15ec35980d3114e261c3a440359226243c00180e5001e2e5c0018b1d1226027454b8c1f150609bc043831914ae0b845228c27055e01145d1890f16d6243437e800b0b160b1461a8bab0b0e0bac01a803b121a0ad43ba877310be244c04f80a10d6a03dc1438477125e0c8c069872d072217a42cb83f1036100ee01d880b08e2244201dca83001e2e5c489809d14ae2a5c1378b1d010e0c641708a450006307c61382af008a2e8c4878b6b121a1bf4005858b058a30d45d5858705d600d447b887b01ee034c01d85290f1220d4053403b9226000c07b890f163a003c5cb809d152e307c541826f010e0c6452b82e1148a309c157804517462dac48686fd0016162c1628c351756161c175803511ee029c303803b072103961fc81dd055a225439640d3922604ec0b28910814f244c001887b06a21ad446b8471122215bc3ac81f50a7a210c1988387043e0d0c49087230dbd00ee000872c806b30d461e8c1f150609bc04382af008a2e8c5d58a571a422dac486890f190e235c21a8cb112261db422084c3130634040698c8d06f230742288ad30a2e13241ea8b7f048e202c347874307f22c244f18c548027028418d872d0002242c12983908007243c00180130fcd000e4898949121e244c04e8035122a2434489873907ae02dc1da881d10f61ad400988d70006348415881d50b36284406a841709960524329400392260ed448a8035121a1ce4007881d10f61ad465888d7172e000c0ea859b142203540c488610075000e48a816f121a003c40e8035050e244c1da81530e720cb4188887b0026235c5cb80a903b6000c05340b7922a207443d890d11ae286c2ff857b13a5000e1f381dd0b36027c0c489cf0006177c29d80b70a6a0cda054c915103a32c4489806507ce00ea01ac90f122a243435a88d710f6207401a88eb0b0201bc00789151226207448686b5006a235c56387b102de0e5c276809d0b02002457888eb10f602a40ab859b013e082c0c485df07821f6c0ee8231133606a44e7406f921a06e40de86f709ea248a01ac9151226004c40e832d10f605bc48688d706220ed401a84e9056211cc1a781d50762166c50883f9138e0a1c07e8417085612b425d868a806b24540078913103a01bc27684db09c200d2037c00f122a244c009881d065a17e46438a83172e093404e802313c62a5c52b826f163a021c18c82e1148a01bc4c58c1f121a1bf45b5800b0b160abc0228ba3058a309c16382d104723484072816103ba0ab4495872c81cb0a1c6908913076a245440e832d0622243435a8cb111ae2e5c2d48b591426323451b836d06e6039403a8adf044105be08980f9087d059e6888c2f08122cda009c9131292004a01dc915121a1ac446b89af15e21ad41cb8a970476090201ac90d122a16a446b86b5072e130c4d78af1065a21ec6908cb112262e5c5738c8d076a0a1c23b816f06e6059c1af8075044200ec1198209022600d2110cc1f121a1bf4541826f16d6002c2c58b1d010e0abc0228ba3058a24542d48d0111d20d446778a970632295c60b8a45184e0b1c168806f09c60cac1bd849480df09bc58e8087055e01145d18c1f184e0b1c5b5890d07b2107c6398c550d1e2c22009c013105a245446b860d100601bc42984c101ba243c1438477084501be4878013001e245446b890d0d6a20b43068803057a0a4c03788eb158e1f74375406f972e307c0098425150609bc5b5800b0b16003c48a88d7121a1ad4416860d10060a6c59882931a0227944898cef190e0ed414389b5065a31cc2fc806f1a42088439c823f12b109366438b97183e1094541826f16d6002c2c5800f122a235c306880305362cc468089e519de) (ReplayFast.packedGroup 6 0x5fc00e404f92260c0c007804f122625246778b97183e2a0c137800316ae16142c58095071e05a45d182c5190e32c4002890d16d62dd403f890d122601f40018b57071e2dac5ba894919de2e5c60f8a8304de16142c5809502d22e8c1628a57152e001443d800f103a34846808cb10436202c46a875903660bfc4ea8b090522140c6888851087603e423b821505b205341018ae080ff244463985f90bea22b461a803191b224442fc8c731a42321c6808c1f17560ea44c58ad306522f046888d1313ca23c421e8851087611bc43889ef09fe2e442328c270f3630f468d8c1d006101f60018b57071e2dac5ba890d009e244c4a48cef172e307c541826f0b0a162c04a816917460b1452b8d21190e34046588005001e2c744f182950572309c16382d105d6236403f891118e617e41ec898b15a60ca45e08d111a2623c4428843b08de27bc27f8bbb00f901fe15c8c1f184e0b1c541826f16ae16142c582c505a233bc52b8a97000a20746908c871a0232c446a81b305fe27545848333186a0294281824708a23444569843d10a210ec1df887113de1112027c913060633bc5cb8c1f150609bc0018b570b0a162c04a838f02d22e8c1628d21190e34046588005001e24345b58b750106013c4888c73186a17e42fa8bab115a0ea446c84e31316344468989e515a610f4428843b178221c44f788f100fd020e0018b57071e2dac5ba890d122625246778b97183e2a0c13785850b1602540b48ba3058a295c6908c871a0232c410d8005001e2c7407c8295042a0ae461382c705a20bac46c808919de21ec40e8d21050e34046588913183e23540d9855906ca0f0c04182710a062d641048d11087a0ff2044c91118e617e41ec898b09c62b4c6888d131782214421d88f113de11bc5dd84f100fb2a5403e846480ff2e442378c2709e230f42328c1d00fb1e6c5bf83ac809f307c541826f012a0e3c0b48ba300ca30d45d583d70ee6160c489881d02622dd467785850b160b1452b8a9710f6348414383b5190e340465888d51126156417f8449064a2d640f68b091426013c189876b175a0a4419a802d02f602946388c2f184e161c16984e480db1e9c46a87590aae1dcc02ec81d11aa2d4c0d989d503dd015646a87a70fae187a022cad31a22344c39f8bc10876214418288f113de11bc5dd84f10e86119441b83270f350076002843512260ed464388251a422d5c18c8bbd1a0232c460f80a5007211441918ad30a2e23b423784f108ca1e6c68c83d5048e2dfc1998bfb0f562c2428e80370671000e4878003008e0074022805512121c9c299863b110601743344061922231cc2e7810a80bb243448983b507ae1ce4219805d090e244433b856506220c341898b9b0562095a02ec90d0d6a0f5c24386b30af622a4373405592260074001890d0d6a01141eb8739090e0ebc09d86b30af6244445486e7120a037c08187490e59011648789131292007400189131056011423e848710521d1402e8061104211c402a405d801e000c489801d008a11f4414882d121a2b24488890500ba003c0018913008a24345648471122101764848883088625dc065881b0e590156488856f00a9011600e8913103a20b43f3894901c900764898949003900d61eb847d0ade202c46d87a7072e2dbc2a18b1f0afe1d343e88410803b243c01a89090e4e007402e81150c76128c022847d174e07540be4045806a0174007801d121218ec283869d0e4e128c4418533022a00cc1a8847d07ae2e9c280857302fa23dc404855d0a4a01fc45f40358006017400e8035008a308c03e404587ae11f4488856f1016236c3d38651033e17fc2cd81d8806b243402e801d0e72003c48686b507ae084c07385730db62b1a00ec05d000601b400e80351212045419e89130a661c9c260807d079a036c4ec8257174e0f9c04440359212244c0518910803b2e5c60f8a8304de017403682e9055e11d42c5804517460b146438035001e02fc4898311121224340ae8727076a18ec251801d056207541ca80b50619007648487270946244c1888287076a32c460f8c35175634842fc890d08661ce463981db1a0217d400e40b5816a05f205fc06d121210cc488406d92260c0c680800300ba003c489890d011a348407b8435172e307c541826f013a295c54b8077055e11d42c5804517460b141438739076a321c01a8cf1196202fc5848433186a00e44888c7317560c6c03685f903b617d45d284d8817f000c02e800f122624340468d2101ee02740698b97183e2a0c1378a57152e01dc15784750b1601145d182c50e721ad41eb8c87006a32c41408a45184e0b1c168859b08e21cb406a80010bfe02fa02ec91312920172075c47717a205042188c8080bb017448740619212000c21980ff1221017602e8003008d0176487800f01fa243447586b506a2046c48481150e4e14cc441847d0b022e9c02e8d21001204441468ac710ba2dbc46689770a0e05f447b86d710122be4375862d0f290176007890d0d6a03f4293811b163a00d46788003086a34045418b07015604544848b97183e09bc04382af08ea162c0228ba3058a31cc2fa8911121a2dac65889130006003c0758a9714ae11f41708ba7148a309c1ec854118f62a54601806113ce2cf4409805c8237003c48686b501fa149c489891108e2000a07ec9131292)) (q (ReplayFast.packedGroup 6 0x2dac1a48c7d04b62b4c28b807f04f202f463940a3983e2e5c5838a83152e043c613826f16ae025413f89dd17460b1c52b8c35187a24242cf82d3000a025c2fc89130b0a162c16282d11962028c48288950e59034e1b083f3045a175a05ec7a7112502d60028097047234046908a57183e2a0c67782ff11b231cc63d825b09be2b4c6888d1304ea27945e0843d14fa23c4438874308de20dc20284f08147001404b82391a02348452b8c1f150633bc17f88d918e631ec12d84ef15a63444689827513ca12f421e8a7d084d025e48882e70f4e23543618a1480fb244c04e807d121d02064898895120a1cb203ec91300fa13a40018045172e2a5c583810f121200145ab800f02222fcc40e8081112a03d40ba89108103295c60f8a8319de0bfc137809504fe27745d18c27058e16142c582c505a20bac65888d912260ac414383b508d600b468084e9054a321c4888c73062217e41ec83db04d20ec41ca898b0fce053c5698b6b17820a4447880a516fe33d46828d1b08d205b423287a91a2a30bc39f84bb1919015e2ef8cab00ad016639c8909111614cc059863b07ae1d143358391141615ec34085db00b21e1a03ec003008a2e5c658800f0063307c54b8b071506043c6138c3504de2d5c04a827f13ba2e8c16385850b160b141688a57054a001448480311a023484541826f16ae0254583827f13ba2e8c54b810f183e309c16385850b160b1416882eb14ae321c4848005086a011c5b5830b08a22b4c28b807f16fe091c405875902760d2403e8b1c8063307c6138c3d05d633bc17f803100db34046908c1f05d6321c67782ff11b2244463985f907b2262c2718ad31a22344c4f28bc1087a21c44788c1d08de2dfc287405384f220dc1c0404f86e62b9a022c90f1226000c10d8005001e166c0278045020a0ac4274808d14d621ec4a280a107b608c4515845d08aa028c284806d07ba089c117872d0506025c040891106360ec448581e9086e09b4029817081472e5c60f8a8304de000c5ab85850b160254489804509d2126c0b48ba3058a0ac408283db1456117410d894514ae2a5c050808d19de29ac235804f1a0232c4002800f163a278c1818bf3046a24ac18c890d16d61cb41d983070506309c16382d100ba2444639831b07b20f2c1d8823903f61cfc46c8bbb11da2a5463d825b15a62f0468c846902da11943d48d151a0a33d413c887f1612049c0b88107021210aa040c81d0f4e23543ac8b53143e06ca036c50907b60f5c23582b1121a02d41098581122215cc040890d11d6086c000877313921cb43af8101017a037c03681708103160c1c88557076a039c20e84ab129e0d54143802c80db056c3744067983e0ae4613823911b2035405f405d8f4e1d64036877500b90116489809d1226028c488847112260c0c001804f0b36086c002800f008a244c07c8a6b029a11dc1eb890d042615cc39c887b103a03ec15a813100ce228426886850cfe21b2033c3d70b0221ec40e855713921d3c3af87e105321712022c00316ae0e3c5b58b75121a33bc0518c73172e307c541826f0b0a162c04a816917460b142fa8a57122200140078d21009e3404658891304362c7407c829514d60ae411a822907b208e446c806701da136c61a80a518f6096c02284f280cf028c6398c1f172e2a0c137800316ae02541c7816917462dac5ba8a57163a0a5415c83d90436244c07c8a6b04620c64027890d19de16142c582c50bea34842cd8d01013e0204255800f172e000c0028cb1122231cc60f82b9184e034c11c88d910f6244c18885f901b60f9c03380be81b724442fc800f172e000c0028cb118e6307c15c8c2701a608e446c8913017e244418880050706019a040c00f172e000c00280a3122231cc60f8a8304de2d5c2c2858b012a0e3c0b48ba3058a17d45b58a57163a0a545ba82b907b2244c10d80f914d60c64027859b172e32c46808d2119de307c15c8c2701a608e446c8231121a23ac5b5881d122617e406d80e5046224342c0887b103a22bc3ed89a701ce25340bb820716b6020412881590749039645f86c30d8a2e9c2c08b97183e0fec05f40db903a26bc1cb87af0f621f6c3618583174e073c0bb40d581a618aa032c87b103a01943b9851481a710944f28bbb08ae150205fcc35014a31ec54884ef15a61a5c26284bd002a13da051c003000a003c02789130146000c002800f0eb2013c3d3891300ba1dd4036890d060502d61eb88d50eb21e9c5a9887b121a084c475858102761ce42ab857f0a121d7c1d2861b18de1ba414b8a50814723543d3880b060603dc486813b142a1b0c3968ba700022b842948582811332c45488ad311662364680891309de12f4195883713fa31c2027c913000600141da8287009e041423582b109d202341ed8a2b08ba028c40e81b30436244c0828a6b07b6027c05084e917e608d4495838d0646035c5cd82ef0112052a051c91106220ec4051404f9226027402740a389d20ac408283db1456115422e821b14d60a1c1da8bf3046a0f1c25681c4811303bc21b403181da00c2041cad30a2e01fe1ea84c901da0eea03ec8e518d1013e001804f01920a1c48983b50436001407c847701ee028404f872d064624bc4e789f104ee20041fb83f515660e8c47d83470269007660f8a5716ae0a5415c8c270276001446a881d06ca) (ReplayFast.packedGroup 6 0x2402980090572307c61382c7014a0b4c12d808d00ba31cc11c8cef186a11cc088803304be340406f854102aa01cc13c81f280671ebc019405396120ccc029405b8b360164489808d19de001465880030326061c486805d18e62e5c5b5818f0322273c01b80ed013a278c60f8a5716ae2a0c58e8319152e0c1c137808716be2dd4052841310c2016c5848333106e09e404a89dd17460ae461382c705a6096c5698cf509720c9c2c2858b058a0b4411c88d90a9a11a427f84650f52068c464887b11ee23d46808913011a33bc23981110b0232c410280a107b61cb40e3831b0bd202ec136839f0a7a1cbc249405b834612ac0c98187121a244c046805d08e604440c78191139e259410280a107b609a43968771038e0c6c2f480ad024e09b41d18acd00c6204c0d6805b06950166489809d00b100ce0ea803280b3000c0c98187121a2e5c02c4037921e244c04e80670006244c541826f16ae161460f8b970b16025458e808713ba2e8c1628195030e24340c980050b4231cc2fa88eb103a22ec3d880090f5e244443d8cb116d62d7c5ba8a970632295c18382b907b208e401b844309fa0bf412f8c35014a340406f8c7b04b6011413c834901f2055403984f3002e33ba01bca8304de2d5c2c28c1f172e162c04a8b1d010e27745d182c5000606540c3890d000a168463985f512222dac5af8b7514ae0c6454b830705720f6411c8c271962242458489e31806207c63d825b15a6145c19982790326061c48688eb032a207445d8009006e33bc2d089111226241401c89ca80e71a5c61781c10556208a033ccb1000606540c3890d032600142d08c73183e2e5c541826f16ae025458e808713ba2e8c5b58b5f16ea244c04e8a5706322a5c18382b907b2244440e88eb031e06444e784e9014a31ec12d8ad30b0a162c16285f5047222ec004807d13c6023467788d9006e09e41998b090b3633bc48685a118e6307c15c83d911d6207445d87b100121ebc4888cb112262dac039890d0b4233bc475881d11762dac6808c73183e0ae41ec8009122232c448980670bbe1f6c0b5899a80e7148c68080670fb60944039407d950609bc5ab8585183e2e5c2c58095163a021c4ee8ba3058a000c0ca8187121a064c00285a118e617d44888b6b16be2dd4489809d14ae0c6454b830705720f6411c8c2711d6207445d80091962098440f8c7b04b601f41a4827880fb32c4680804480e7177c4cd40038006243a022cad30106145c21a8cef006d000e014800280870cac52183710bbe0cda01bccf5097215342378d010939009648887a711aa0b7200fc98b09b900564e088c0801f0c5c48540038006003c00a890d122613a4526821d0b3604445f98045121208ac4878473003e0ac400281d5076a08dc0f384cd0126179401b8073062214d413983b1074609ec133811d03d2247c07484b1093e135200fc00f002a243448984e9121e0ed40ea82b1008a24240018005022211cc2cd822b03ce13342f2807d003e09cc1d1803701ae25cc3968043169d003e4898949001d005e44a8284801f003c0018005008a00940398c1f002a24343108b9716ae2a0c583827f16be2db45ba8b91184e30d461e8d2104de02544ee8ba3058e16142c582c505a2244c48485f9013a2a5c5d68a570522005c1698239121a18845dd81e7045630d44878b6d196234040238513178e33bc1bc81eb11b21d0c63e80890356030463980be8103244c44a816480e72074484888b0a662444173880b0f4e23543ac8b530c0a19040f285cd08fd00964878015121a244c0228003000a01f40398c1f000600544868621172e2d5c5418045160e09fc5af8b6d16ea2e44613826f012a27745d182c7186a30f44848bad002e11442c2858b058a0b441758cb115a6145c489890f001e001403e8d21013e24341158311121e007c1da87e7008e11dc5e38289050e1cc467781e3024a00b42958025043a085203ec3b5103a2424445853312220b9c40588d50eb20f0c302864103ca11fc2e6884d03762bc460a893e802b244c04e801480cb244446a87bc8067243c1da8745056216044458533050e07e408e803d00ca1cbc2b98080802b000c0228913002a13a4002890900fa2394487846b05620ed414381d5193200ca03ec003008a2e5c007807d002a01665838a83152e043c60f826f16ae025413f89dd17460014484805918e60f6404b8a57184e30d461e8b1d0b3e31ec12d82c70b0a162c16282d1047220746808913121e0ac427485811962222c29983b5050e07540fc811d0b3602cc1ed803d0fce1cbc5b5834904f207cc0048065010306d42ab88f710c223d4464844680cb1dd43184015921e000c007807d008a005202cc88b0a66202c3d388d50eb2153c2408556806701641774015983e2e5c5838a83152e043c6138c35187a001448480971a4209bc5ab809504fe27745d182c70b0a162c16282d10b02295c658888b0a6634040518b1d11ca1ce41eb80330c760b942b98c7300ca0f6407688f711ea020423b828711d624244458c1d06160d1400a88dd0f92078426080dd0b1a232438184231682100a040cc7b01a615040408cee814734040028909012e17e460f8b97160e2a0c54b810f184e30d461e8d2104de2d5c04a827f13ba2e8c16385850b160b141688a571962167c1698239014603b405a8435008e)))) (q (q (ReplayFast.packedGroup 6 0x4e009820f0005004e00181930025008e246848b062a06844898975076a1cb45cd80910601004e0098912803f2a0c13f8bad0681004e48880130006063c0b240138002245440e88d70026242429987270c1e0c3c01140138b36244c001801305660ab44e540139226007c5cb8003013a0f5c0c3891303ba00045088915076a244418888d70026207443d83511a42000c0ca890d01521ac439c828711ee076c05b803f03120e944cb8ba7061215ec0cb86d3114e0a7a00fc9130006007c15982ad1395007e00f81870005007e4f1802d0b3631cc5cb8c1f150609bc58e8087055e11d42c589131222027418c8c1702d22e8c16285f5000229141ec8239122a235c009881d0006065443d890d11d616040378c2716d632c469081dd0b02000448a88d7158e11f440e8a1100be1c9c4cb8b0918062a5463d825b003e177437c87cb0b2500b600181870b36244c001802d05660ab44e5402d996224442fc8c8718e62e5c60f8a8304de2c7404382af08ea162c1d38ba3058a17d44568001121a244c1da831113c6004c6908003076202740ee8b9b06320e741218c17148a0f6400e801f0ad21be42ee85751402062c2c9853706e6174c25d84ad1606069c099401f99de245452185508027004c0c980028027004c489401d990e17e44c54013802624440018915031e03d2007c2b10a3213a42398967148227cc0cc819b13f604340af8adb06360a0c00783cb076209b40bc84af173a10dc1c94013856213a400e80e3000221ec001818f11ae24440ca8519003e0ac400e84e901c6000c000887b031e24440ca861708fa218443183b50996166c0638012803f0c441da89190b361cb41ca8243001e27e413180910dba2d6404c8861142d00762748001056207741fc4017963a295c14a40118766278c1ad4009898207241ae40018002083c00140018006083400e8d21122600244878003031e06444e781dd186a005c0c38b6b121a064c541826f16ae161460f8b970b16321c04a8005194a096401c8a9714ae1ce401e832300ee166c5af89dd14162dd45d182c51756007c0018039139600040c783d70322243c4e78259028a0a1c1da811d027e001440e8187121a25943ac88d5027600dc21680cd072214dc0fe8010803f34041438913076a32c44888c730bf2020402185f5075222cc00f401d8012244c48783b5050e000c0c78191139e11ac01682ef03f200f400b8187121a25940028195194a00e409f814d0e72272c19183b70b36242c1348b9b01c20fd40a780f101de0124048832f098612b40978337123e01d42f285df053e0d5412240178012000c0c789130322243c4e786030062278c5cb8a8304de2d5c04a8b1d010e27745d1818716d62d7c5ba8a57052a0ae460f85850b160b1461a8bab0b0e0bac6138c3d014a114400b84e91a42064c076890d1962321c0028d01008a091c5bf8333003a01b458440319226005c274890f0006061c4868193172e32c40048030802f34040048913121e0ed423b8003031e06444e78287005a005c07c8039040a1dc45f283231736272c0198d2113c6307c5cb8a8304de2d5c04a8b1d010e27745d18c351756061c5b58b5f16ea329452b82950572309c05284510b0a162c162858705d632c45698517121a064c0028041006e2c2419982470a8e01fc63881bf067e17a2020cbab184e11441758cb115a6145c6438c7316fe151c039807e806f0014001881d030e24340c7817505fd00ce00b80090006243c23980f912260ed40c78191139e2594143803905de00b44e5832315b6242c1028269173603841db877108ba03bc1d18c8d095a0f1c58181f1048a010402540178006061c5cb8009121e32944868193196200c46588b97183e000c0c38b6b16ae2a0c1378b1d010e2d7c5ba8009121e329452b8295014a24341a48247121202544ee8ba3186a2eac15c8c2708a216142c582c50b0e0bac5698517000a243c239853310f6063c4898191139e07741da8187121a064c658828700720bbc01689cb0646242c134826d07ea1e243c78cef05fe21846558cf5002e1a5c05c4017990e088a004c003041e002200ac01511750026019800510f6000c0c9881d0012061c48688eb032a1ce41eb85810426269c3738573034622ec47b80168067027448940178b021ce434186850cf2166c2ed824b03021e5c1ff4009921e000c00280330006244c0c78165172e2a0c1378b57012a2c7404389dd1746000c0c38b6b16be2dd4489818f0322273c0c9803701da027452b8319152e0c1c15c8c1f184e0b1c05282d3002e1e9c6398c7b04b616142c582c505a208e46588ad30a2e11dc61a80091a42001467785f9076a0a1c25f802d106e01cc6808540806724443d388d50345005e00189130346005c5cb8a8304de2d5c04a8b1d010e27745d18003030e2dac5af8b751226063c0c889cf032600dc076809d14ae0c6454b83070572307c61382c7014a0b4c00288d518e631ec12d85850b160b14168823919622b4c28b8477186a00246908cef0bf20ed414384bf005a20dc0398d010a810026541826f16ae161460f8b970b16025458e808713ba2e8c1628003030e2dac5af8b751226064c01b80ed013a295c18c8a97060e0ae461382c705a20294169823900b2278c43189c3196224340028195011a33bc02e841311b231cc12d8ad300b6) (q (ReplayFast.packedGroup 6 0x244c000886107d200e4527402387b62a8200ec00112222bfc487400b8552117c13440099226243c0058001001e12a4677890915062e5c1378b1d010e2d5c5af8a970632295c00889e3030e2dac00b890d1612144461482af13ba2e8c03c80af058e0b440c780051a02004c6388cb10012008c1e282ab0a623484195804280172c7418c8b97150609bc04382af001e2d5c4ee8ba300f22d7c000818716d62dd41ac80af001617d46388aff121d002e0058913031e00043b1872c8017244c4878cb1003a003c00089eb172e2a0c1378b1d010e0abc5ab89dd17460c645af818716d62dd41ac8a9714ae00ac1308c29058e33bc0028c871a02004c1da8c7106d2123c016831f072a166c409893b006e3484021832b06fa262c1d5800a80870eac2be4037863e19ec554402d831e1cb200ec00f00022e5c541826f163a021c1578b5713ba2e8c18c8b5f030e2dac5ba8359152e295c015826118520b1c677818f190e244463985f906d222b400e850519622b4c3968429054e2dfc690855e8057244c0078b1d06322a0c137808716ae2d7c5cb818716d62dd41ac802b000227ac22f826880573484487800f196200044f580f919de063c5cb8a8304de2c7404382af16ae27745d18c871a020a1c23b8013076a0284638804106460e5410283990742071c3b88be5115a00ac4c584d31a22344c21c8a89082a299a015cc3507c9003e000800f04aa244a007c02b121a003c023890e801f00ac4868037049200b42b7800f1386235c021802b121a0c0c489404392121c9c307887d10ee147c58f803f8c8e2b0201bc02b030e2432015c02d1226000433a8909005600dc677876301ee1cb201bc03718e22e5c541826f163a021c157800f005a19d458480ab1212278c60b8169174611d424b86fd01da03e4489802b013a304c5c880af0bea000c4e3890f190e31c461482c706d2123c48980ed00020a841da80231a42010401f8af1047900fe076803f0729010611a84bb04c900fe48988f711ea321c680800107320e84409873f03060dd4194402b805a19d44898001005612a4677402b8b322e5c541826f163a021c1578475001e00b401b8675161202ac48489e3182e05a45d184970dfa31c4658891301da321c000800318262e440578c290bea0b1c1b4848f11b210a42288c7b15a6323c4848cb11226006c10d81a7032227ac0db8be514f6157c690845f0a9200ac56d4009800224240118d21122602841da8477050e1eec5cb8a8304de2c7404382af161202ac4f18c1702d22e8c23a849718262e4405785f5190e000c61482c706d2123c52b8a9701f232c46808323040a07fc00481c700d62dac5f2803b899e262c60e800b8906002a011c9130542008a01cc53f0c6100de00780ed00022bfc487403399de00c63b1837e805b003c076800112222bfc487402388be09a2007c90f00020a1c23b800f032a26b435c86bb0d6a2e9c48680470982037411587e7122a2cdc0eb842313f620b40b7857700e206140aa843b15b618bc401808b0f021e143a786cb0d9e07442db400f80021eec5cb8a8304de2c7404382af08ea340461a8363152e0c6452b82e102d22e8c24b8151005a3484011891519e210d40238a4517aa316c00780010f762e5c541826f163a021c157847506c62a5c18c8a5705c205a45d1849702a230d40118915008e29145ea8c5b19e200b46908031039a0002018c9090062000415083b5084100c62198030801f24444898433000628e46148cb1001d00c66578060804711dc1438001103a246c578891305420ed401182ee805b000401680010546207448d8af1122631441da839505ae09a2016c91507d2244a011c2c91735007e489801392922bfa005cad30a2e157c18e80828003000448740039212278c58e8b09172e0c0c60340018006004c00089090b362502001c00b041e000a005c003030e000448680030016004c0c98ac88017244c0058003096a0a1c009880b0002236c010848d076a0c844ba81a10046282405085f68017002c489400f990e1212005c013121a04ec00783d7090e34040018195000200b404688db01f2002c10080ed02322d643258bf71306032c09b8149192e0822005c003032a0004009800f121a0ed40188cf1005a023404e8b97183e2dac541826f0002243437e800b0b16004c2198b0904fe0abc1d38ba3058a003c6588d21000606540168435003e291461382c705a213ec0d28081018a31c461a8216806304ec1eb84870d62029c188803a801f003c0c38002801f000c0c989131a0202745cb8a8304de2c7404382af074e2e8c00780130002243456489e30d1e2c240558c17148a307c61382c708ea162c16282d105d611dc0188435000632c46438b6b1a4203e46018a9508a2020c0d28081018a31c463d8205191e071c61c403180060004009890d032a064c016c91510f61d644708ac9103a244c067832d005a261453084c3009d00b640587ad035d003e001802d0336003c48984e901420f22007c02d1226004c000800311b6066c0cc82b709d2038c07c800f065900b6018802d122500c60468912805b00b4009800109d60ac4071891510f61d6404288db05321564405886103de166c607402d8002004c486802d0326000a016c02d011a244a016c913122a1d6446d82b109d2038c43d80cf06c9004e009820d0005) (ReplayFast.packedGroup 5 0x1e9c15d86bb0ade242400387a70016243439381870c1e0e1446d84f905762b2c43e88e711c600445278b1f002a18ec3a38af30cda14842c7880707790056005890d103a131c484822b01ba222459b80eb022614cc0b9401192121c9c01f400f921e000400380090f4e236c00582bb103a00d4150890d098e065411580dd08ee03e4444828901862cdc15f89d10282023c28d81630242047c058827d053a2bb416d400b91d61ad400a40098002243c00f8910800f244c0048909000e0014219800a801300240008007122a077c4864009800e0014004800b11b615bc09d800f0002243c07689150ec62bfc1eb85ed05e5003e005813b0012003c1eb8486801f243c1da800105420a1c00380050016236c2208b9b00020b241bb40079226001c014890e800f25244878007121a130400082a1076a061c23b822b00f5001e487800b001e04ec004828700460004005800f076a0a84143813b0012086c003876308c60324008801d02560b341bb40078002007c1da82a1050e002400b80010542002c007813b001223945d38006802f03e400b813f023a0c7c09683948047242400ec8e5174e0ed400082a1103a0b8c23c82ef05f615b200dc14d01a1001e43e88e50c760ed4143813b0e72207446a82e30c721d9423c888d111e05ac5318391149e0bbc3a8865b0cbe198402b86fb000e156a00cc76306fd005e07c821b067604f460c4011813e040a007c913121e0f6c00082a908d60a1c1da82ef0022045c498800e8023000415483b508d60a1c17784e9059628aa007cc2505822e6a005c90f1226244400980008013113c489809d1226252448980010066243c5418b97001e09bc58e808716ae2d7c54b831914ae004400b800318520abc4ee8ba300f202bc16382d100020024484800b1a420c0c5b5890d01f2086c10a8bf313c6006c5848005190e34043dd828708ee00746588aff18e20da424780431a22344c4f288510876006200ec3b5054208d400d891107360c4414581f70b8203cc1b884a50ede0bd460c813905e1006654989ef0075005e48780231a4232c40048b97150609bc58e8087055e003c5ab89dd174601e45af8a970632295c00880af1a020004143847705420ed457f8c710bea005c0008031003a04ec0078001076a0a841438005023a0bec4138ba70ad9005e4868b6d03ce037411580470c4207843f3801719de07dc5dd80191852059c16383c50085008e487828700462434007800510fa0ed41438001103a0aa4236801d11aa002409d802b00020ed4020800902222fcc1cc82a9013e028401b8269071a114c06c84ad038500ae5cd831f08821cb41e189290196))) (q (q (ReplayFast.packedGroup 4 0xed414384b50d5e212423b82a10ba6323409440078922009a002c021103a235447c8a9c8007000c02880068007243c001890d0002002448a8913001e002c00484330009003e0ef89088017000400f89108013166c001890d008e00440078909000e002c00489c311ee23d43d388d50fd221f44058759104e14cc4ea8065004a00bc1ab8ba7188e1fac39284928023007c000400f8006243418189128017000400f89108007001c005800315920012001c0070016235447587a7130a000c39c800901da000448982a10026329412c801b0fd200f40a28069044a086c2cd8af30495000e5cb8a8304de002c0038ac916ae025458e808713ba2e8c0088b0901562d7c48489e30766244c00480ed013a000c61482c700021eec15088d511d61e9c4c280f9032a086c10a823114720b3c2c0859b0bae01e405782d1001e348447b88f519621a946808013003209646388cef007a31ec397836109dd0046003800b11aa23ac3d389850d861b14008800112260a8412c803d174e23543d3863107221d443a587d30df5004600f80008017000400f89108013244c487800b001200140038011003e0002008c7a71596202c3ac8054801f0a84274845f07b628b2005c009001610cc484400b801624540008009000e2b240ef890c8017243c004800f000e) (ReplayFast.packedGroup 2 0x164898003000a0f841ef872c800b000c00284e703a5001648980050006280c48a40059226000c00283df07c21cb2002c9130002000c487891100120014050819309ce002c1508477096a0a1c1da800d0832034400785c305de050c0038a6a801f12d420c814701a1002e11a84b307720992004c32108ee)) (q (ReplayFast.packedGroup 1 0x6002890d0002244c48782a10006063400384b706d5001e489890f000600144868211000e0f843964007813e2434115819d08ee084465a8a6f0099) (ReplayFast.packedGroup 0 0x809b1225))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400600000000000a000000000000080008000000820800008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400600000000000a000000000000080008000000820800008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400600000000000a000000000000080008000000820800008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 47, 53, 59, 87, 103, 157, 159, 205, 206, 218, 230, 235, 243] 0x808400400600000000000a000000000000080008000000820800008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
