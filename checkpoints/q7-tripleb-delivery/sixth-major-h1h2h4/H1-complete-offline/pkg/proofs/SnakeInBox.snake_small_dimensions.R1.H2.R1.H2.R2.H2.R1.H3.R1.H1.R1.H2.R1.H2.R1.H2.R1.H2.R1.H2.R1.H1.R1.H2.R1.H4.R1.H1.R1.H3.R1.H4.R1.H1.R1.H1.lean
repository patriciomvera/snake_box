import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x1422644a889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x123816)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437831) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2b452825) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc4581300)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43683d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb836e)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10616d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbcd722e2)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c6a859)) (.fork (leaf 0x108177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee1cc33863)) (.fork (leaf 0x1622bc5388f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12589a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3646a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a452889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xcbd9031e)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da394668c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128820)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb7d68236)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x104147) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x124818)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10615d) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1622bc568ab)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144858))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe2dbe24e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7506a)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1d239452865)) (.fork (leaf 0x13625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x10218428821) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1d239c728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe75c738c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da344668cb)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023846c8a1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb5d64234)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd55a3246)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc658523e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba372)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc35867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104139) (leaf 0x6704e)) (.fork (leaf 0x1c629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11d88a)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45788f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcdd94242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15623445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1b235c6a8d3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x11018f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd219c32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd8daa248)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe3dc024e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233448851)) (.fork (leaf 0xde19c2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x134838))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e29c4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xdedb624c)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x103145) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13225c4a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd1d9c244)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x1298a2)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c22844f899) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ea1d432855) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd45a1246)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b9370)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x5602c)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbdd742e6)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c440871)) (.fork (leaf 0x1de2fc588af) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xca12422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x121892)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4780f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd7da8248)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120810)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6589b)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17e2ec578ab)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe35bf24e)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ca31452865)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e80c)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744d81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12681c)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10d197) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd0d9a244)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xe7dc838e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb6d66234)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xea1942a845)) (.fork (leaf 0x1da2f45682d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd5da4346)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc758723e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12789e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xced96242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba3546689d)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc638a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbbd702de)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104177) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc5588f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd9dac248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235462855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x104151) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe45c124e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc357f2fc)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43a86d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e81d) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x107145) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x1722644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd259d338)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe9dcc252)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x110a1f)) (.fork (leaf 0x1822844f899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023846f8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb4561234)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1942a835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2c45688d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431843) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c436869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc4d82302)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b924c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10a16d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea39471865)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbd5732e4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x133836))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc5382f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xdb5af24a)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121812)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1288a0)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ce394718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb8569236)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107147) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x124898)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc29833) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2ec568ab)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe37a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x79072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3b472865)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc157b2f4)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xdd5b3364)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x101153) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe7dc8250)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a23346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f891) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x202384688a1)) (.fork (leaf 0x10f18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb6565234)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x20230440841)) (.fork (leaf 0x17a2b44682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239454869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd5da4246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc31853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa25449815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12781e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbf57723a)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x19623445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe6dc6250)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba56d236)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd95ab248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce31c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdf5b724c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0x105145) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1422644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c336)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe95cb252)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a2334658c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x14227c4c821) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2b45288d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x145683504))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x5b036)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11d80a)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c45782f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142854))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcd593242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be27c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3446688d)) (.fork (leaf 0x1da1b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x20238460881)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e639471863)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb956b236)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212423809) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd85a9248)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de39c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x120890)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689288))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe35bf37c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e234466851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11e88c)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12689c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e23a473869)) (.fork (leaf 0x110197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x129822)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da334658c5)) (.fork (leaf 0xe21b435865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11b806)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x101147) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc31853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f636c698cb)) (.fork (leaf 0x14622c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe25bd24e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc35867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x73066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3a472865)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcf597242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3546685d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe75c7250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10216d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea394718c5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbc5712e0)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12581a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1622a452889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcb58f240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba354668c5)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe45c1380)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10313d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc3d802fe)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1021f43685d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xdfdb824c)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x109145) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xea5cd252)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27a4513433d91360cf21a0c8e311ba28fa19fc2eb05da072a184c30910de0cf644f81d88663175451043298d860c945178387085e102a192c6c9159e1b0a102ca271466116401d8204863f03dc07c81d6863b27544e28460862320f442081d0861b0e045164309945621ac0cf886e860f0b9c17281ca85f33afc767423b8476346a171c23b1a310b7e11d8d1685bb08ec68a42db8476344a10bc217185d0aee10b8c2c8573085c61542b7842e30a215ac217184d087610e8c208557087460f42a3843a3072150c21d18350a7e10e8c1884430884601429d8442300214dc22117fd0a661108bfc852f08845fd429580162fca146c25317350a061298b9884ff094c5cb427d84a62e52139c0e516f109061208b6884e309045b3424984922d6a12cc24916b108be5a58259045e2cf2136c2591671099650e828c826b286409a4091943a0242130c42b086a28bc12fc6470d8d097636586390d2d09560768a2284a334b43f58d2e8477343c0008d10846b01e40384231944a1a5c556869484572dc45b980878aaa021c515422197ee07b45fc421d982a305c0a6c6530caa289c0a68a2e842f308c0f88c2481c72f8c5f08bb514d62eda06fcbcb01be2f32005c00b17ba2f2c5e68105001608cc1298bdd01c62e2c5cd8bad0016094c0728bdd01c62f7c5e18bc5176a2edc5d48b9904ba2e22082cb9f14d22e82071cbcd17962e045318b828017097c0718253173a08cc5c7825116fe09045b78105043a08841158231042e002c7668ecb15fd002e0058b0c842f085c58d4231846a2c92115c231166508861158b42843b08745a9410584762d82071c25304660394120824917622ecc5cf8ba117362e2c5c68b8117062dec5b48b5b01c608bc1108b3b167a2cdc59581051651038e5a58b45168e038c12a425f84a608cc0728bc717922ed45db825b175a2e6c5c6825d96f22dc452e8b7284b72edc5da8b9f14ce2e8212cc259164e079c594425984422caa12ac5df1445094e5c881ef172508ce072825116f903961298255046608bc1108b4d169e2d1c59d8b3d166e2cac0728b2884ab09245ae425384822daa128c251049208ec5af425184822db2124cb5500062d5a120cb6303d22d9211dc21d04662d4210ec22b043a2d02115c23104562cc2118c23504622c8a11ac23504763b2c7648afc8477002c5854235842e2c62119c21d045e2cfa10ec22b043a2cba115c23104562c82118c23104663b247638afa8467002c5844231842e2c5a117c21d04422cb210ec22b043a2c7a115c22b045e3b1c7628af8845f002c583422b842e2c52110c21d163a08841158ec31d822bd2115c00b1605088610b8b10843b08741108ec51d862bda110c00b160908765898217943a2c3a005ca19160100260048aab0015082e0048aa90015081e0048aa7001507fe0048aa5001507de0048a970015001e0048a8b001500160028a4f000d07c60028a4d000d07be0028a4b000d000e0028a49000d00060008a47000507b60008a45000507a60008a430005079e0008a410005076650f8a1b1475075e50e8a191471074650d8a1f146d072e50c8a1d146906fe0058a17001106f60058a15001106ee0058a13001106e60058a11001106de0058a0f001106d60058a0d001106ce0058a0b001106c6502800a835f269c00541ad8ffe001a0d5c7fd000d06a63fd8006834b1fe4003419f8fee001a0cec7f5000d06563f9800683271fc400341918fde001a0c7c7ed000d06363e5800283171f1c00141898f86000a0c3c7c1000506163df800283071eec00541818cd2001a0bfc667000d05f6332800682f7198c00341798cc2001a0bbc65f000d05d632e800682e7196c00341718cb2001a0b3c62b00050596312800282c7188c00141618c42000a0afc58b000d05762c4800682b3161c00341578b0a001a0aac583000d054e2c0800682a315fc003414f8afa001a0a0c57b000d04fe2bc8006827314d400141318a66000a097c531000504ae2978002825314b400341258a56001a091c529000d047629380068233149400341178a46001a08ac521000d044e28f80068217147400341078a36001a082c4e700050396272800281c3001c271800481bb001c270800481b3001c26f8004819b001c26e80048193001c26d80048183001c26c8004817f000c26b8000817b000c26a8000816b000c2688000814b000c26780008147000c26680008143131c004409f897e002204ec4a70011026e25280088133128c004409786e2002204ac36700110206151800480ff0a84002407b853e001203ac29d000901be14d800480db0a64002406b852e0012034c2950009019e130800080cb0974000406384b60002030c2590001017e12a800880bb0564002405782aa001202ac1530009014608a8000809f044c000404b814a0012024c0a30009011e0508004808b027c002404381360012020c099000900fe04a8004807b01bc000403b80d6000201bc063000900ce02f8004806300c4000402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2404513879107c615b40958449030e0d941b88a28825712540958155144a05fc2258a3082ab06ac3a9874902aa27a40ec847b112628b423a837710a6118a0b0c131144a28843c888e7144603cc51387b3144a28cc1ff83e302c2059451483610946200c517881f0fd2278c24041659452128c0954161944e1ecc51983ff144217342e58185145216540e884a302c2058c5138a2f02ca278c12643bf8cde1e0a1b8c4a3145d04ae24a8a27145e19444f18749027e04ac1b881d8849b0ff43a84185830e28a41b08803103e1f3c0c2848103b22af41df4131944a28cc1ff8a210f220f8c4738a290262240451984a3027104c65108a2301e609341b0835b0cde166c1d987830262058c0c581d0894f11ec0ec44a594660ee451644a394620e1c21584508273289451088e702fe1e445128a3307fe1124517813907c6288423e85f903b20dc43e78803103d11b64398a2a86e305940e841398ad204e41b24165945e19340b2846d06e112864d28400892b04c40b181d089270dec1d2418b830e200c46d4187830e062c40f4485912a2af444944818f9e061c0ec8565111511b64d2840114590556510815902aa172a234c3ed1479114e2298a2486c70d8c5174401880228c2202ca250d521acc349440188022a6c2024407946210ac2344261886609821b1c9db0fce0d8c4ae864d080d11462008a30889b39ec0ff8e7c86c728bc4ed87e706da22542b483b706c6259a1dbc151076d0f961bd846287c3392c726897f130207621c6c0f314450ba60158029144a0ba41ff89fd14650ba60488027004a00cc073843d005600dc1d18a2f14520b044d2838d006a288447383e1144a00e400181e70f2219bc23e83e307ca05dc0a9844903b204cc4fe844d14660714047847903be07cc22f82e90881113651585470fb2207c40181d102c205941b8444583b21f64439444191f60d9221eca2314c203b21f2c8e70a9a0f921c6c035144a00e41c643ff87fe28c2048c08f01ce00dc00e801900560094008800d0121023e047856f1445109e6d18db8831b38440fb8e1281273a740c6409181260242211ca9308c10fde3a98a2685270dec22d409387ee024c21e829287b728a421982c081cf00d451084451202039c1ed8a250f221ea42c7866f08350f6e51984b514610dc623d81a507b50c662138ea6831b109c752412f863228aa073c4450f5228940c6802b146200a44cf840506e228bc4d283ff145a100c1c0899d132200d451084450ade039c22684510072079c514843308461b2c32386c70cda28842b780e708da28bc51989db080e25941b3897b03a204bc2e785fd0bfe27dc51f442380062894222856f089a06340158a3100520ffc5198371145e213c220418d831a28c21dcc37708850636226844501ce15bc5128035144200e43d4846d031a19bc0bb418d807200d451084450ade039c22684510006289423e815303b2069423d846d0cde1a4c21183e30356079c0148a29089200ac1dc8a33112604e40c683db08560e1c200446f88c62a1422c43db92c628ba0c6c18d07b50ee651083b90f5215bc0738a2508da19bc0bb43b9944215bc0738451089212041dc441988de17c20d5c41908da12120d2c1a503562072242ca250d421abc34943e58a8a0f92240ca210ade1144512847b03b2054c23eca210f22163c2e7447b831e064440e44518b6616e4228846f956617ca135c26b145911b62d885b70be111a61ba840082ef289434981770d2105ee0bd8a2488ab28bc4af8af312c511260ab844888a705f40bc868e88a316cc2dc85f0889311240ec4411945210ac161417f882228820bdc17f02f61a3a227ca2908660b0a226c445144a00d451080390823239c2084445806a00e4014802b0006288c04789fd088a28c4225ca33096a28844738a2514660ffc51087910cde0f8c349817714520d842cd85cf02a60764224844d14661f9c1b2888d10a620ec1a789e31456112c513444d945e10ac1c38400889711e40e2845e8893067c0d4881c888f11e422f4445806a00e41d98a24888728cc24883a4883f278c20f444193b60d941b6815703b10c6618b8a8d0631067e0ab819e887f1b34363443b8d9a1b4451f44379c960f54726442f9d221214749442d915a28fa213cea1040e3a8a1c6c38d1441106620c8a228847288c35486a50831107e3288748880f215c203441b95ba1e0a20cc5eb157e17b220ac15f03b10fee1fd8a20882328843c8858f0b990e363c8838c880f21540e843ff933e28b41bd840287fb05640bc81d887f7173455f85ca87ef0b141d1826584ca0fce3f58a2e82bb05740ec43e5944a0f8c319863903a2076440187cf103d0f8e512869115a21a3a1f0c03500722894510808707650f6e0b281d087870eac54683ac86e3267c1b88a9f08050efe0ae8892874b28cc0e283a4833f067c0ec43b991262bbc44643b7835a07621d9ca210f220e321b8c99f06e228b2184c30914550e9623a8460874728a41628a8f05810b161628a2887431c045194133826628b2047c08f0ae2289a1cec45d14650e6e3e9881e871b2884473859b0b990dc61ba840686df289427f86cf0d310db6445819311210dae32781d086d31b94375833c86cf1fa4445436591262b9444843639232246c0e843598ba228821aac38706a7124422c435191ea23e451f434f892a)) (q (ReplayFast.packedGroup 6 0x148e3a58a26800f001c3de45218d322892189c3131455147e00087cc8a3b257c517451b92ce28ba28cc961145d081e10389f28a2f257451744c392ca28ba105c20b0985034e0698a208a1b1734510450b8b9e2882284c8711455141e4368a2a84c70004131450590de28aa0fbc1f712190e9e1d38a2c8a0707b408d4315862a28aa18bc31714550c6e18d8a2a86e707dc1b944f783d201c206bc0d71441033e0678a2081a3034451040d581aa28821d7c3af14590eae1d58a2c87530ea451643ad875a28b21e5c3cb145d0f261e48a2e878f0f1c517415b83e2056a204c4091461100e2018a3089eb07b431642098412289a12bc00704ad0afe15f8a288817102c51844f18d2a2892277c697144913b63488a24858f0b1c51442bd857a28a2075c0eb144503a60748a2288b7116c51944eb8be2288a26ec1e90a79132e2fa8a2287bb17ac51143d78bde288a004c00909950a6e1eb83dd147909fe51286d113221a52124c5071449041614d810517d62fb45f18be101c609fc0828beb01c62f845f18bed0c022f345e88bbb04922e7c2ce8ba084ff288407f8a2317962f445dd8249173e16a45d0410589ba09fc5e68bcb020a09fc5e584ed09ba13ac1248bbd174609f425e822b04e20964268826d166a294c59b44ed84fe2f2c26e8a21176e2eec2758248820b2ed45dd8105049113ae5cf80af174113a66e881391ba5139e15382ad039511f6510850108f9139663286d318cd138e1bf81ca81df03bc511425f8d96097a0b8c32502e21b3c0ec44e1916a22ec51f44d189a22d2213fc27f17a900ce0198e9689bf00cc74a44dd84fe2f5a115c22b16e912f625e8b8483cb078453a81e489b732e43af8cba89b337444508dd289af32e43b28cba89ab1ea428886c889a733d43d68cf288df331c6648cb9197632b45448ca4886b1d2451343c5886a28a21a9c89d113228fa191c83f10860b661a98a32858713e440f42958ada17aa140c46f146509ce32886be84b704cc0954253822e049440e42338646228451542218a2a08761618a28842f0f1451740e583ce13ba06fca270c921d643a640db909221140e840b99afe0b646c0400b89a6135410b821d0482304c110828104e6002c072823304a62fcc5f08bf5173e096c06d8ba1173e2f8c5f08b7116e602e42d78a2081b72de45c680df17422e7c5f18be117022e0c06d85d91445037e5cd8b8917322ebc5e180df17b109ce1398ba9052a038c5df4281852a038c1408bc317b6002c5fa44d5898230f2269cc4f187d0a762608c3a84830a74269827f17b609041408bc489a72fc413f8bd517962f345f78be314da2f8213fc24117822efc12d8249845e2e92120c22f04e62eaa117c27f09a61354120824909a208ba26ac22b16ed134e25e8b8689a313445118b470a2a2d12268cb4500b62d1a267cd01000e340a266cd3b000a34f2264cd49055e352a263ce0711fa381223bca2d1cce03cc7344033945a00cc74984771d2100ce0198a32898b3abc1058eb0851b3adc0048eb8850309cc5d7828d097a08cc5c54273850213141158272898b12f45c4422b96e208ac510808516e513065128c310cee30ca128ca291a5e34b4128828b145d12fe51386510f4a1d42112ccb9044a32ea25ecb81011e2e0a25bcbe117c6186c30a81d8896b07bc0eb44ab91ce1404401881e895313ec34c44a78c8e1b120c7c821104e13fc0c781d887cf392c1f38e4c82e31afc0b886c2890300fc02081de88ef11dc516445f88be28ca22aca230b4e112e3d485ea88931a4c512442f80a60af2186ca230bde0c3420bc5fb03b10ff60e081c303950fee2e98a2087a3070c03843b787a20f4c0eb4371872a0e4c0e54363905e20e40ec42af94620abc514430d944617bc0a085ea85d321ac51542c1912a0edc445424d8422075a0bdc8b9117a07620b0cac511b504ae0ef8a5903c503ce20b8a3081db28c42048a910805016e02d8a28806f1bb43758a3e804b00945198037096a28c2073c6ff0dfa00d640181d0804b00d45108025144a02463c8812a80673a44749842f138e28aa013c7670ec228fa012c027004a00cc07380f1144603b4530809081cf00d451280e714421e4409540e7804e00940198035144228940738a2301e61e4433787ad0b36106a09cc8b111560762095c66f0b1e1ea420d403992ea25e451f4037944a00d45108033006e00e400180290056009401381e705d204ac078816114660ffc3c883a3027219bc0bb413991f604e20b2c2c114510586012812b005600d451080290072289401b879114520b141d182c1145e26943f581610c8e11540bd899f1462100c18689db12b90586015812b006e009416283a3145e1fac51482c1134a00d401c802700660ba40788a2111ce00a4512879107f6000c0f38165133e28c4201830d145e213c4ed8967049a055c09f8160849b07641b181ad157605820b2c02b025600dc01283a3145e00d401c802700660ba40788a2111ce28943c883fb000605920d5cc6b1901061e65c8215197506163e9887082ff1f640ec41658892276c4278161157604fc253889482c3276c44787eb058905563f48131912a2aec44740f181e2288a095c2e9144a00d451080330072000c014802b004a009c0f389fd14660ffc3c8812b0cde05da095c13102c2289451983ff1442239c0bf84490f52) (q (ReplayFast.packedGroup 6 0x145a310c6cb0c8a1b222e6c5cd104d187e16781d684bb2894365863904ba2ac4290461d881e28f2307c6cb03b1182e2b6888a8c1339142be85b90c0b394c72a84371c76390212cce411c9d08be65c87691975038e11780e304b10be61248501019d08ae17c82490455180e6af8d728b6f16dc51345ff867a04c41b287e70ac6076210bca2f042e2a3c1e445fd913e158c44845f59c5e39022f9c76d03b109d651587e1143209d210cc07d043207922e7c2730ca2173a2f8cc8f192d05f651386450a5205f436345ef99721db465d417b9ba205ec6e941738a4a05cc21a42e988da055c17445ed8116029a2f5cda91b61177e5178e3d086e15dc7218e530b71176668e826b1a3d17566fc834d1bf5174e68e87e11a3d16de2b2889102be14921e7c3cf0b6d174644a8151111513d631784f48b9f044c36345c98eae17222e6cab1104904265f18be1021204340eb45cb8cee28922e4c75d147d171e6da84f79b92377a039c07309ed17166ef8df08b8710ac20542898512098a2e0c33d11210466276811909dd16fe56384488b7b38cc2ddce431ca508ce11981d68b7314dc263831909be09b4049828c8b6f0f3451e45b58eb607622a8cc971959138e2718a3089fb208456f882282bb288c2b6889106da057427544f38aa221d21fdca2109fa20842c98125156a0fea072c4f301c911160c081750a510f5e2658abb07ad047640f811d104d0c265158309067a154422245b3867a07643ec85088b6311e422d45af944223b42808a210aa61e642864599884a103c20545979456076419e85510a11165651386510ada278c21a4487890e28b22c9c125023a142a2c6c78b077d02c605880b30395043e088810f1479162e33d867903a1162633e84028b0f19d433981d08b0b13e407245838b4e2884472854f0bf21e441ac4581944a1e2c33b8782810f021c51044e3880629f4205437d86fa138a2bfca3308f2073422f453583a6073c0e5453387220e3c0e545318b3e13721a6c34d11de28aa158c2b10566072a297cdad1b8d134e6d68dc089a336146cd44cf9ab635ba266cd5b1ae9132626784c8898b32fc66944c1997e336225ec477195112ee6498ca8889b324c65742db889a3202150cc4518b90a5e14b8c5684e3311462b425184a2134c6c3425184a213346b8425184a209c415082db1a4909461288d5c84e312e4138853519d512e624f853319a9127e24e85311981127623b852f195511de23b84d1192911de22684c51905113615a84c118d90ad614b82b518b108d60f48013060e08d214bc29f052e311a13dc49f04f50a7625d849c852312ec1484229897608a213bc4b904ed04de25c8136845f08bc14e4259845e2f4412c84bd17d10a7e117829f08ee2f4a019c44d006514e622685388a6f14dc29c457d9c9239622bdce471cb115e67248e568aef391c72b45759c4e38e22b9ce271c6d15c66fa82de8adf373c6f245679b9a37922b0cdcf1bc5156e6e68de28ab3368c6dd45579b4a36e22aacd7b1b21152e6bd8d928a8f35f46c945458572359a11dccdf0475150e670823a8a7f32dc665453d996a332a15dccb719990aae6458c9e8017002c63c429d97a20a7a117c29d045e2e9a14ecba317790a36754828c84db3aa47564105820a3182005c1050016318a120c26d1891041629e829d05760aac0828241182114f61368c4c8a7709b4625428d9d560a3218cce9f063100ce74780328a733a3401944df9d12137a226ce65089914de731844c85c7398417144c79cbe0b8a16fce0305bd0b7670082dc831b37fc0c684c71c1506360c68e1689a735b4266c2511ab10ae669582b8856f34a415b42a39a4e0a8a264cd230541094616d84c9099a34841288d30899b133469f44c98992353211dccf104750a66677829884fb33b413e44cf99d209c216dc53505b6133c67384d319ed133e2678d048a6b3344299ccbd0a63329c297cc9109a331fc262cc690983315415ac29718850a7e5f38258852f12f426082b5053e30245f282968983130461a44bd979e11de5d18bb884572cdc11542f9966a08aa146c2f9051a131475a428d851a3af217cc2f908ee13147594477851a3aea226c44d1cf211dc737444d889a3a0a171c2e31cee11dc73642e3889a3a0216fc2df098e383a16fc18d1c350b7616e84c71c190b760c68e1885730ae416e82511a710b762668d46857313246aa42b7856e0ae41288d36857313346a242b78992354a151c2a3056e094469a42b7899a350a151c4c91aa10a8615082a304a234ca151c4cd1a810a862648d4e847708ec15084d319fd0a862678d0c85330b8c14c84d319f90a662678d0a84fb0b7c13e84d319f509f62678d0884e30b7413884d319f109c62678d0684db09b415c8105181a0a8a136c4c11871096612c82b705420a646054259898230da115c27d097a08ac138825904da13421c0c38114590f4673883c51ce50d864808a2306c228a20a2c1e9011a0f4208dc1ed02d2051408d452d83d2150c29e44a78d96129a038c1e900ee01c2254ca250d9e12a2230c1e90152023403843e5946611cc1f2425d84ba28921aac35514650cc651085cf156e0cc222eca3308c22a5422e443d887a03c21e1c3c31459029e0f780a68a571184519445988b228ca231c46314650f061e08a2e8a531d4451345278e9a289a292c74f144d) (ReplayFast.packedGroup 6 0x16840e8880511b51b8629086df956213ba36ec47b11291b6e3c38793147d1b6636686d106a11b5e19e865f0aca0d920f1c1e303be08e4042850c8dab015c1d746a780fa1a9a106c213041a28f2045c08b00811b4e51482c714ae087230bcd7f06c6360221cca290872016415e46118c22185c1f0457599ca08e467141058aea041433c8c5a820b0414639467998ca319c5408c5287ab392c1ea8e4c8c1b048c0ec46078c0e18340ec46718ce2114202fc1dd00be077a189c8e111d219e403a83128b8728cc18385b08b3f0e1c2e142358cce08d2249c493146501162cf85a303a1010e4458ae9111900fe0218045007e029a362cdb51ca637247218ddf0d831ac4340451f8fa6036c28f451589b2376a216c8a50859016e28a805b1445197e19e81d90fce225229fccb9043e32ea15dc53f057632e465d8cb1194a2a2465145d38a16054c286453b9afe20dc6c040f381e628b2214c53b08510b7e16f842885470b7c32f427d84fa0a8a2bac10518e910a62148574857310a471a418d831a375c6f742b7856e174c15c8d688d6b0adc6b24497856e358a0c6c18d092d12c66f984b08ce30f14518449993d212645134239944a08e43cd8a2085630ac435a4533802a14ca232c02108c9169651080f90cce03521c0c7a90701152633885a486f30de431145318dee15242984235801a08d2359c2a70d650f561f883d48a0b1414515426f84d6286413742a189920a8235ec60f14491676379859c8c6f18dc51346bb94660dc422d46b7870e28ba35ac2af11c2236a359c3890a2d1ac66f884b083130c440e88189112914ce29985168d5f014c07846ad8246042c36440f387520ebc09980f309d90e0e1c18385039516762a4868e86770d6c19d40af815e167451040ef944603bc52a80f08d5714ec32f46a585a60b5c51e46018d4a13645154041944603bc52b838c807f00fc02081e08203376c025c4971bda0632023c1010c02288a022c04500960782021c043008e0782307c6cf0c1d1aa637f86fd03a11a9e010801f0032093423246a59ba20c9c6e946a38042007c5f18be102120404510865514451a76021869c8b8b37242e284b08d4310dc1f08a2e85af35fc16b8d8085a736046bf82d314510b5e16b8a288d3f202c6c04035900a00d234ec04703bd185607f861514411a6e2928acd0a4d1a665138ca309b61a5e6568cc28bab28845db85d48b7b10a42de45ed9ca6131a232c31f0bd90936107824c87930b8423c846487830f0403683c88d2b1b2c32286c68d2728cc24881c508b9107e20f8a268d23213442881d08d1f21442b584dc8d1b32e465d84d70ede28fa14dc0fb01fa0a6c18f461d88261872237ccc908de328c65644198832288a345ca210f3211a2344c22f0bde0762234ca2111ce140428543f39c9639341f3846885170a2c1f94667815202ac0e543d587aa0fbc51781d712fe199a343cddf1ca637c472184b10d0310a471940c78196031c0ee467f8b5a16ac0e8431b945609a418d40eb81d22994075467991d2238418b431b94560c6c52d83148ce701bc16881d68a371e9c21a43db80b20f6a28cca2f0a362b3c28c4087809a10f2042c085010d19b608f820f025519ae02680f0830b28ac47081848cd3049c0ee466780060762332c0591445198e09383a68c5f0b5451e4609811e03c22d4c8e911c20c4a1d9ca210a020eca057c0af0b52288a0d4c827023a06a40ec44178bf2105a02ac1dd00aa07822efc0fb01fa28f2149ca3308e60a4a2bfca330bbe0e542bf83708bbf28cc23c852b08c60724183457f860e15fa145c28b14511756071829f0c562f2a2b9c479062515c647588f1147d0f4651683d10c110e062c7878285bb0f442ea83811af2151c213855b0ae215cc2ef8e331c4a0b746f88ddf1b9236d46d0862f1b1d17661e885de8b730f442dc453b8baa15c20c6c5d5031913262ec853a893f174c26442a38ba60a8a115c5d90456127c66c42b78ba60ada2a2c5d30a8909062ec8240820b176408244bd8bb208ac25e449d8bb208ac24e4251845617642e982511b350a5e11585d9052d12e62ec822b0971198611585d9093e334a16dc5d904560b6a15ac5d904560ad214fc5d904560a7a071c5d90456038a23bc5d9045611dc65742ab80160aaa29bc3d10a6d00ce1e880328a730f4429c42e387a20b8a263c3d1098d15d61c085748cbf0e042b944b18baa0b7216fc5d51bee0b7a24bc3811c4510a61c08e2484d71f841358a2a86bb125c214835d049612c40044507830e331a282c50715be141232eca23015a03ba32dca31086605ac22846599972088c65d46578aca223a32acbe30c022f82329c7a90d91193e44f81411121193611585d9056a13940d540d19442034452c80d48c8335ac6c7863f9ae618f66ab8d5e8c77362c6ab84ce8c6f148c56b84348c631e440418a208017176461f863100150e065188e1d0702387a2eccc050266301a1e8c3d11461174e2e985d9145517566fd8df90baa18d64798a208c63090408245b38b6628aa206c42b081916962d285130b0918be6b58d728c5b0d241a58a3c8c572f8c07f8be0832b065426145a18b4216940e8462993be27a423141918352064444a43a390720e8a313c8e90686236a1eec4eb02160f72312c0f31459188e1338516833b20840ce881e8a2f0a1c1314195832a)))) (q (q (ReplayFast.packedGroup 6 0x1d6618387de8a2f0bac28b45c986a612122a1c88711f2172211ac013002a08d228fc803017e147a15bc543056d1c7638e82b68a8b150c2a243198e3a1512136c31904d915663ac85588ebf1d646db475d8eb236d2082c1050ebd1c7e66e871e8e5331c43ae450f8a1e289a194c62506510e0e1c18a3286630cc451046fb8f1e28ca332c729146516f6514836111f619940b2459f8b3e28c2299c5bd14611316008853288cb007c232423d847208f209ac1330269105e20b874c893f1bec3a643eb898a127a1f4c3e907d60c7a3dbca230bbe1edc51e47e1944e1bfc2b587a5083d143e65285070df6336c66b871f0fc1021e51180f9010d01de0e6807703b9039628780e4905301dc23047438e86393228dca270ada146a411c83103ed206e23a845a9033377c6de8dc8902f1e9c1ee46618cc2127a3dcc7b91c951fb64bb8e4c8fbf36f43ef4785869e1e12265ccc30981105e3f686fa84fb36f46e2422b845609f21c1c473060e1d5a162c4750706116a036c06d05890c36511841709960c322e4c5c9144d16ee2bb85ba902b227c28447db83561132220c0d90881131625e818709891dc66d88dc91b8a377c6ed86b10fb510662b484188c6f289c4f1856d0f62194431b45c78ee2363434087590b8e1ac23b2cd8b0ec9202e34087708fdb202c661410397c6040c5f0410997c62f843f68108901b07c430f480b89b632923fdc7fb093d12d67258e4d07c20fc41f784b4900312dc3ca47ff9c56155a3fec2b91c851fee3eb84c487ab0f5472985b88ff3390c258868086b30d6428647f78e9a061c66142578436095a1e8cddf1b621ac46e282df02020f423faccdb0e3d1fce637875c8fe336243b247ef8eda148a3f6c1f10c0d15762ae852c8fd709c40d547e3839207340e547e1892e09f42ab47df9b4e155a3dcc7b91c991f760d58c988fb70b7c02585d88faf06ac25d47d59afe360429d8833147d146628c84d08fa335846b947cf8976064a3e6cdc50f9736243b28db08f9335fc1678d808c7718ec3b247c78446001434447c58aa6323a3a6cc9919461a64656874c8f8738bc3e0cdc502011efe66b827c8f7b06ac64c8cac897312e424f47bb8aee1a042ddc5bb0b711ee61f783f103ad1ede12282548f6b158c1b247b38bbe01023d7c78909a5198e51684750cc51e6e4e889cd147d1e660e885318ad214c23cacd5704a10d162d98ab90611082e1a2820a8f1f122c235c46b0a551e2626784d08883030419e8563088103ae0758a228bf728cc170872889f7049c281433189f617ec19843ab875628b23c2c08f008505c612f81d90a2205c23c0c33d06c91dfe3f381308caf227c32b477d944a1b3c27d844886170bfc18587568eef156c3554359822e0d62024c04903ad18ee6b58d611ae618ea3b9c5e70bfd1d1628981d0844732e41118cba89972aec26545b194660b842d8474392ee25f451f45c991ea22242e485268e7b25fc0ec44df8ada278c021409389be024a389c8e510761bca233ca3308ce122c29546f38b2223ec46d45578e861d142ab45d98e8a1c4a1e8c74505720f442ec86f284771d0c3a2823a8e5b1d141e842dd8e861d1416e464d8e7a1cb432647718e8a17622dcc7450b7113463a184d084571cb439e822a8ab31d0c2ac44278e86109a25ec72d0e7a12f224ec72d0e7a127214bc72d052d12e6396873d09711986396873d0cc10b6e396873d05b50ad639682b481c71cb407141ab8e7a06aa23bc73d0e5a11da155c73d0555002e39e800b1916328218cc7450631024e3a280928ecb1d0c6cf475f8e7a321a3aec73d19091d663a18da08eaf28cc2318a8708b51d4e2c784170bad16d63ac85b4827b04f428142518e7a1d0c3968d6b04a11d460c38ca28e9f1c8c2c6474d998a323c25d474b843628f2260c4c104f91d2609387008e8b1d145178e9913ca3a6a3a2ce9909323a6a3a1cd9510a6365a3a0ccb308dd0f6e1ed8a288447088c10f81d68e7b31ec0e38c7c8a0f289c6528cb10a0d1c0e519847305c2116a0e3c703038e289a39cca3309660b8414943ab875e29d41d547378d02390a398c8e510e914662678193898a127a01cc193145e1f9c28c889511ea00e20d6cc8f030e325c34b4193832606b428c472f8e5a288c5e6862b056917564478aed1119046e093811a853f1cb414f85d48e5b2e7c0578ba08df7326465686fa8e57125c6bb472988e60dec1498a8708c51c9e42982928e4b177c21e47238dea1bdc0e84655825a077a14fc29f01c619545e64721945623842364549900a1522362c16902d60cfa2caca270f6216522baca33070e1a4a14cc27d1986335a13ec57504f908ee2ba82bb196608ec663854519b6155414c8427092e156c6bb86ab1b1a15dc6d086c50b71127e2ba849e8e3f15d414c45438aea150a38ec575047509462ba82508e270ae41e88e2f1c55039e40280e68e1f18940ce870b8a022892384ca2111da140428645bd855210cc20045579abe35e438385471b42155c6da855b1b921aac6ef85770d6216f42dc47079af21902382ca2d025a0f4c1d645f1998e11bc26d85f08e03120c0ee46fb830e330a379ce291c5d1bbe37887a5158a1632376c89f027e22422d0c8fb0b411bae3d886510ea91ba60ce860e8dcb392c726898107a9187e6bf8d810172187a371c6c90d8e016c1e282bc8b43) (ReplayFast.packedGroup 6 0x28b41bd847513fa09ac219883b11c209bc3c8850100c2019418088150802224c2058677039a18940bb84490a562074094834f06c60cf40ec85bd0db90186280879111c220ec516837b08ea01a4511805913fa09ac219845b039a102c31284011126207433b806104ce05dc2c0821c84df20ec6ab8069179a038c516837b187e228c26c8475144601644fe843314422edc315864d051e019418082dd00ca0164219835b059209d420e826f05790b76450827504f209dc14882f305e2003400981cd007a00ec29582dd1bce288c6678bcd01c613240828c9d193232cc23787f5092e002c15d831906f63a1c219835f06ae396c2058413072e103c7258e2b0ad2119c210874d1c76218216ec2bd01d603c4132824f048a03f4244861d0b3d0a3e6ab8069144628846678bcd01c613240828a2d06f630fc4518c9d176e18ac3268c99196611bc3fa849700160aec18c847500b227f4743843305021d5c22d834f144e328c3a681cd0f7e357c383844f0b0620ec6b58d731bce13646de8d790a8e15642ad88e100b210cc1b0835f06ae058472d84011126102c33b806104ce1894209821d1b4e38ac3ae86ab05ba37246ef86b10d021cb4717804b1bb637146d887f1051e360434f84bb1072323c29386d68b070af403088928b0320541b145699446177c51e82450081149e3c58176889f0164219835b1126018415e4421870e11aa20ec38705da224a1cfc8a3187d0dce07e83728663396c263428f9aae1fc441682d710f500de01b844884f7148c2938adb144d01c60e68070832301f406b406993fe10cc4fe8069144228b413d884b00ca163c3c88331032201941bd82a905da224a0c8c58311ca11d41bd826b086623ec38982af0802224c2058677039a1894295834f0a0220740bb819103b109ee23a837b0b1e1e444ff875708b6289c03787a703fd09be1328277051d07fe0d4867708a106a60e38782807f01f401f414b9cb6155c0a587be80d301a41bd8a2c83470a2c15e406980d212cc15489fd04d610cc41d88fb03461e9c2b68a2d08ea2384228840b0d8a189446b86290eae116c2fe8891038e05cc0d441a380d212cc15489fd0866289c22886c50eae11d451640cf8ad2222a034c83b00d2033a0a5c1ad187e228a034c8e100d20abc47d816080d301a421989ff03421142034c83b00d2033e1bd8a2c80d3169c03482af11c223ec46d4069886601a433b89ff08a101be0e481cd09cd01a60d188fb00d227d44fd806e80ef08e43c880ce80df15b44ff843308a2102c31287a70b4e27f413588e111b6039c2c0878304721e1c03b806f145901de0a5856d0866102c312826b08ea0e7c03b889300c2019410e86290bfa22440b9826e829707fc1a78281029601940e6889283ff222c448817305160d4c19e821d106e07fa137c363067a07fe27f881c82970c3c135852b0502121c23880650e4209bc1a9827b03fe108420e406f838a124c0fa87a080d3068c4fe8433144e07144ff89f513f6102c034844f0032006c0378a2d0c4a27f40e2830f04d6124c23a848f08b601941028275110e09e433982910295113e3128a27038a0c3c126887482970994227406f8296289a034c43300d201bc10e4875838a09ac1028a2d0f4311d41cf812a840b23842d3878b10ea1e3c37a8633113a226c44c878309de04642cb87a10dce28fa0a5c14b04090c3e187830108b522ae13b82f2914b238401a88da8d2f325c34b87be840b12441aa820500ca224a0d1c9ff0866068c22848a3854213943f942958f4e0a520a3c1690392051c27d42c980d201bc164408b944603dc045488980d201bc15f4643841e222227ac64309e92286034806f0da5225e33b8450912710cc32d888d08a11fb63f68e4a911b05a40e54889825a04aa03dc07b0499221e209840f073e0834095488599861c7a441c193045e185a39dc73b1975220671d8a2f1946289c64b85f1195a1fd424b8d771b1a1d746e48ddf0d621764340804b1c86376c2be8dc50b7236c472987f11c9a35cc4bb8d5f0d1a0a621e2c3c514611cbe5108bb70e5d21fe6c685588d13064c26d87de897b1f7c25e84db032506565138a2f0ca2173c21a8529029e065228bc61f03de185a261c56d1121086630f82190d490a961528516832b130c0ca844503b111fe34480030445082e23f820a90fb023c07544f383a21f4c279487b8e96064a412c107104921e63ab847514590f260e283c890ef376c25844b7845e12da19dc0ad067521d6470853111f600d40b048738d6a35da406c1c5072a0dc419f882888c3203430b41d383a61182279c89f09e519ee3d2867b0a2609ca1fbcabd07ed1ebe6ab87af031920562a7881490e30d8c40e486f9ac2355c416428d83a60d52136c26d051921b6323851c90d71bc43d287828d331a643df460797c6181c5f048699aae1e22223c5b11542111a433caa108b521863df875890bf0a642ab485781c609c242acd8d0eb9213e6de84d285b30cfc16c444785c2111a1e8cd771b1a15642ad83d0909311e404181e0821f2f8c0878be088d7122423547f99bb61fe472943d19ae61d743f88dc907a1211e6ab882c906318fc3f847f7991e325c22687f6905b13343b28d6b099d1a4e1bb84750d2520ae0f8831e8fbf323c24e81930ea219823c7c8e10e42142655c85088e9732e465d82250e95)) (q (ReplayFast.packedGroup 6 0x37146d887f110de0b4c141886b191d019e5138757048e019c4498205807a09ba0d6c837104d052e0bb83631041047610180ea8233025c516806513fa28cc23a89ff187e0904082800b10762b14219840b1ad623846ab845102d2333c209865b089e225c26c8dbd1cb63a1c4fd89f51bce0b245138ca508860e0c1d28187038a1bec6d3834f091e14f418c84391c5604742808177089213b401b88950516052c39a8118829706b4219840b1aae333c0c38c3f048204146478c9b1962331c3fa84970826103c12d820d0296038c5e5805906ae0af20d6c4690ba6048c32f411d93fe01946f38ac513fa3a1c72d8a2d0866225c227840b199e20ec6b58a3308ea025c47081610592289c65284430cb611440b48383038a0e946de84d9082630fc6ab86fb1b4e123c12081050016061c29e8319087238ac71d840f13f627d45108bb7021e0a7c4518c9d0a0e1fd424b814b051a200c402883b023a081431981ac851b2f34326850f1c9639344c0803702321e3c39a81ad902213b20a5c433199e102c6ab8c3f0482041400581870a7a0c646b58d770a8e109c2ad88a31c76396c0a5828d1ad6190c17981ad04221efc30f8d5f0c820d7a21ccca5144e090408282390f221e2c5108bb7191e190c14f8c9b0432228c2aa8507035a109c3fa87bf0ab6125c6af870706bf35cc3ae87f10ee10b26032883b086627fc4708161158a225c073835f0866019451689ff081627f451980971c5620ec470816101ce278c61f8241020a002c6b58d5708a205a4667865b09b236f472d8e8713f627d46f380610f221e2c3c3877914422edc647829f1936228c15d8c97063232cc23787f5092e35dc2a382c91aae09040828c8f1936228c64b800b1ad628cc23a84d91b7a3a1c2b68365113a1f542ca844307060e940c38e3b1b4e07e4146823a8593288c5e6862b0c9a1fdc3df8d5f0c8235cc2ac855b0d560b241838da70eba37246ef86b10d021cb4717804b1bb637146d8882d0fe235fc6c080b9087220e425a8443093d10e665185b70976220a164c65b107613646de8e5b1d0e28cc2848071051238ec44a889d06a61f543f8875f1b92377c35886811c8615f416485b886bf1e943c1428d8732392a04bca2d13fa28cc23a843313fe102c32d8061145e0a341af836111f616f451180590872019c44987e3007a00ec295846b01e203a42468097048a18721afc9ff00ca10cc4fe8a2d145e110c513883b158a238444b816101ce0d7c4ff8a2d00ca27f45178443144e10cc32d845102d228cc030828d060e369c65184371c7a30fc1208105001635ac6ab8ccf09b236f472d8e871bce1e443c58bb7191e0a7c64d8e2b11460aec6588c97063217c465687f5092e35dc3ac85470f7e109c661855b045e17bc35586170b8d0d7e3d28782851b28cc26285088013123c1af8008813f183c224407194660a041a7843308a205a402c86b3051a0ef4449866700e2023c21a895b013e0d8415e44f1855e23840b04119806e0c2428287330231127e71d85568507289c65187cf144608bc3a58037049e21f444741a38d9e13c2032c06513fa28ca032c06506f628b20cec6db0a41019615489ff158a235c4638433089e019444b8a210f22065e51087090a0211a42a78177089206743064065855227fc4fe88cd0866102c228852700ca224c36280ad06b601640d1809f85021e14038406585521b1419d809f015a0d6c02c80610512098c1418a2d081e127c140834f0086023c07580f10336065c127831f0bbe04b40324037913a00da293c2a913fe10cc2288a2d14461b1432d89fd119a018424f85098fc6206a24fc2a9054a0a2451784df144e11d43ab449b93c6195a227c6250815107619e877f03b10ff651386a90a350fb614281d687a3163c5db428d898a0a34031408d94460164123811b01d60234273403f849a00fc0eb439f82ee21c208dc1c102350e5e0e583fd02350bce09581df010a1c220fcc1f903ea04aa178c28b008500de44c833d09fe00da16ec04b0f9a376a164c7ed1ca50b0e40282c2853b06b43df41e1947a083411681e08523015c0ed406180c227f4519428f906a0d4a13cc36106c909de2d5859c84b328bc71e843704b109d6510855307650996312840a843b0c2419e8508823b0c443cc40698de21e9c3c1406382d62232030ca2d08ea0dec0348a2300b227f4135843300c20abc154806f107623840b0836100c614044ff881f08b61894204816909ce00f401d81a101d1018e21980691446016403082a910760abc470816106c222240378063145a11d41bd89fd1442047405489ff08b60c3c10e411d93fe01a45118a21199e18ac5db843300b20184154883b055e23840b08361111201bc0318a2d08ea0dec5e689fd1d0e09ac22d830f0a5609d413c827705220a7417982f1007603a40788247049e091407e80f9063e355c11180e3099204141cf8c9d194632c466387f5092e002c15d8319055220ec6b58d770a8e0d3c6d382af11c205841b08de700de13646de847506f610cc72d8265025a07c4470883b055e10cc14786250c3a209c08e809d105e165c095428f8812066c0cb806509361c12132cd7f057e09941de83d11abe1efc61f864d093d09be01d80e880c327fc030421d85e222ac13a415b9c9639341f383ed0ad10266373835280cb026404e815a80c3) (q (ReplayFast.packedGroup 6 0x28bc1e58a79078d08ce6e986010465074e51185130b46112a03cc07903a512b64ff840a893f09f46f0447798a6289461f84e50fd511be45388af147d111605a80a3014a168221cc4bd096e064a1cbc3970f7d108604280830765105e01d8a2887f3377402543dd84920352165c8fb06cd083601d8a2881130b2c1064073811201ca1eac6ef144d0f4e3cf87ab06a50ede4ff89fd0ead0ec664b8507196617c21cbc29f0992316c3f98c9908ee105c0d5438987160e240584277898e09da1beca250cde09721afc34306750d3e37b84dc868f28cc23a837708b50bc633e8450859304fc0a88504857f329433042978e86392a146ca23179a18ac14b428386fa0e5a13bc539012627fc136426f8aee36c42dc8dc50ff10676512843b0cde067436d86de833b2894337843b0339096e157859f1451093e1a38634848f23ec261424589ca2892117c08f0bca03a2115cbb71442288c5e6862b0fbd06ae14f84c918b61fcc13881ab0fee323c24e822b0ea21302112c1730b81086e09384e6842704b41e983a8841736cc3e142098c8600fa102c413095a08dc10541ff8e960b2c03341e9824e04aa0d6c6d5074d01ae0b2806b0579066e14582bc8303177c1ab843c82bb023c17840bb91f602ea0adc4270ab504a609981de823b38ec1de8e3c82331dac0ec40df944e071424582130411025e4d086da8027004c00b8096818b1f8c2e140bb87ba057204bc3951125023612682d10419019e65c8cbb044a088c10d82d10c5d01960c083f7088900ee4fe8a3300760dec5164061907623ec452403b80ca20ec03384f111f6288c02c8361054e0ab451689fd146627fc284808d00ca27f44ff8a3300ce28b415682a70a1220ec27888fb144601641b0843300c218942048063007a00ec0d080e880c319bc030408d944e046c123820509cd018604b811900ca27f451989ff00ce01bc51684750a560d3c15682a70a1220ec27888fb1446016445f8361055e2b144fd89f50866065c04680610de209dc3c187ad01d6023c01d80df09ce018c01b81ed09f617540a6828b0fd2150c15f81d1106e066a030c06700ca27f4519883b09e223ec5118ac5055e27fc5168097117e065c1b082ad054e142402c8433035a323c0338d5700ca27f4519883b09e223ec5118ac5055e27fc5168097117e065c6678bcd01c630fc45184c9020a32741b0808d194632c42f887f5092e002c15d83191ad635dc2a3862b023201bc23a852b069e0ab4153850900b223d426c8dbd1cb63a1c4fd89f51bce01841fc811d1b4e0c1c1818749028e049c27d82f3029a04ec71583a902b619345db8501018a1c3c05d81770892208407882550252023c3d687ef03b106b6204816900c6199c01d81a101d1066e27c84fc82b738ec6518d6b0e9a12ec3df8d5f0c8235cc2ac80710ab61d7c3558dc91bbe1ac42ec86810096390c6ed857d1b8a16e46d98e531c9a26044bb85170d1a146208ec06700ca20ec27888fb06c228b40468ca3179a038c4ff8c3f1146323c64b8cad1aae27f45198ccf0992041464e8cb10be21fd424b800b05760c646b58d770a8e025c08c8475055a0a9c28488f509b236f472d8e8713f627d46f38061084e156c08e8147024e38ec71583a90d5622046bf8d810f9202e441c8223096a217a08ec413081e28cc5118ccf00de01646ab82a71d0e139c333803b01e203a407e824f0f6e1d2c0ad8421198638ec3df87fe823301944fe89ff1466019c0378a2d08ea14ac15682a70a1220ec27888fb1446016445f8361055e2b140308a2f028e11ac24684e703d200f401d80f101d2046451081970a020e6c2c34119848a28bc21980f701fa03e41db861d08120ec40cd812d078e0a1418f409793fe01944fe8a3300ce0ab41538a2d0a1201bc41d84f111f62f3407184c9020a002c61f88a3193a0aec6b58a2306c2355c26c8dbd1cb63a1c6f382390f221e2c5108bb7191e333c315808d0c9a325c18c8ca30e9a12ec659846f0e3e1efc24b8d5f1aee1c1c6b985470ab2156c038875f1b92377c35882df012e369c6d88dc51bb6012c2ec4097860e0c0c3a440718fe221bc3e480b90446064a033ca2d086627fc4fe8a3308ea04641b088fb1446016415e806702320d84032883b158a28b421989ff081623ec5118059057a0a2c2de88c9012e23846ab845102d2104c207865b089e225c72d89fd1d0e28cc4fd89f51bce278c24d811d00ca20ec08c8361145a10cc4ff88fb1446016415e828b012e126c4f18ccf1aae30fc120810500162f3407188a3193a0aec18c85bd00d627f451984751ad611440b4865b09b236f472d8e8713f627d46f3806104721e443c587870ef21dec5108bb7191e18ac3268c970fee32cc237871f0f7e125c6af8d770e0e35cc2a385590ab638ac355807101721f5430b876703e2192429481c5007d01c63f8875f1b92377c35886810e5a38bc0258ddb1b8a36c46d98da709a20c1c1c184cf00e2328c71d84bb1c86064c2be822f0cb20f5208ec1971c5606b451183a5048e04720d6c14b0a022edc12d8da7060e0a4c0ff87ad0f3a03ac04785d506a621740d6425b9b7a13646678c3f048204145e680e311463274511862b0c9a3264659846f0fea125c00582bb063235ac6bb8547084e156c355874d0f7e357c3208d730eba37246ef86b10d021cb4717804b1bb6) (ReplayFast.packedGroup 6 0x7f410180e88ef72884511862b176e2f346678a2509ca30fc11583eb0dde32923b8c0af077d12ae24884ab144d0df6512878b06f9140e3658a24899b358426642918a06160202ec05d052112b6154842b0959187e30f8a288ed71d642ac4769853e195c620465589ca215c3eb420f841e195222fcc5308bd1d9612287d68ebf377c6e4875d8e161d666b58d728eab183c364475194460d6c043473d8a0215241cd47298f5219bc0b8439b806a0e6c0e846af91ce1bca33cca23016e1aba2d1ca2f0a3a168c39e429f853e1fcc394867904e108ee0c3823a8e9b1f6c14c86eb0e97061c3904743987e038a225ca2f0856112a35fc0590d7d1cd63c883be85ab0ef415e408981120b54126408d8fea179a044c08901191386270860e885f28a4273842f0395081e10388ad11520762393c2710fad1c8665187d68e3f140447388208e3b333c5128c3f0dde1394120862f0da9038e07187f30e5219e442b445f8d3a316c39486571882215a155c2ab08bd1b5629086e10576141c36a470b9b1e1d72384cd8f0ebd15666c785588d6b36343af45478d6a151a383c6b51af1125e24b85468e0b125c6bc4701998a1c7a375ccc50f7d13c62788c9a8dcf13c464e400b89e2002a082c10519351b860828c9c8a430414005444d8a42113225dc52109750a862908c98853f0a7c15044c9853e1322071c0e305411b7e31283c5081506560ca8a2e813f027c512411f82d2047a324c6491465170611c85c08b47168c51745b7814a16da0d9c61903650e761ce8a32819f23ec067406580ca289a36ec89b0fca121218ec31d06111b6e2a9850887a30f445e6445f8576117a36ac7f50e39117e22f871c8d67289c65281870a791a7607184c88d37289c65281870be11a4e5138ca309b617c2344c56d13c61baa331c9ff0a4e0e0a321c4410839127601d8a24857f127415f45c59c56158435585c5098918d63708a2481e71c2c07945898cde2892297c1c50c8511be31a8a28825f1e4c3c3835308de28ac1a182e10c6204ba0dcc79f03710e161c28662857f1a2415f45158a7e161a1a0c34106a20582240c05d025503be34e848101dd140e297851489c71e5c003439589c6102c2c483c50b9d05565118045102d04ee41e8154823f047c09d83950a0519de47d816084bb2894307866f0f1609740ec84ff06de19d622481330c4a0e9a339c5a70bf117a62f48a32895715b447d888a87bb2b143c142c38586039c354881f09560f72334c625104d16066d4852f0b010f5e51185130f520f5a330ca210a02174a2b8c0830e01133e42c8a32837f1d946b584ce837306fc0de81b9036a1b3436d8006883328842a683b28377106451141b782be276c21141b3837606dc0d981bf0ae2208a10ac769042a289a1cbca31146628b41bd83968b9728cc4ff81c50b960e1c51845e9870e172a2f3c5471aae125a07ac5e70bd21afa026c0f9009a03d232dc2cd0111196637f8a268caf314c272862e88bf0ec43fa439d88be2a8c1ce447788ee12ea326c05b02c912de25b82328b8f171c6e8464988ea0ddc29545478a8e35ac6bb46418c960ff231ac05908660af2319ca3108661672138c29f04e105360af814c8b6b278c2da462f98b61fca306cccf0fe9182e24186428c0f057c2488a2f0cbe1b2c19245f98f520efa236ca2b107611b22f8ccb1198d17be08187c684030cf43da81d8829b0534100851a87bf0f7c51240bb94461e9c2b680ba8bcb28c415484a286db15b447d836c897b23ec25e45b583b216d42b287548baf289c3d3856d02e5033e42880ce8b9728cc248842285b30b6451943219ba20c846e943d787ae288a2e3c46f1ba50e6e476839a8b831e2c31887488b7b1c4c4738a2b0e4e1bca01cc0390c1d0f7e28084ec87b3037406680e113c610721b4c83f1086126204cc369013104f623a86688243048409e429b85360f641ef85de8a53172c22844359b6211843f8414f8a52053c21a45b982660f8a1e7ca2d06ee0f3c1d645b7814600d42b445ab8a221b3c19245a3930221b22d0c0531451167651884e708a1116e22d88530595165e0e2812a859715b44f182ca89d7288c2b688fb0f4e169c27543e987d2177a2c3c4e9000608ca0caca2713c606522c1c395067d16064278ddc8afb12cc154835e8ad319d42c245579466219c22f40a78c220a5a023c047014d150e3d283be8a63057c4f18493144d149e51882ad0cb50e2e01d8a24859328c41c5845082ff28ac23682c902fd0d7e170835e88ef0a7c23b45218c9a289224cc81b1465057e24c89e5145d05460af81510a45147e06e80d90c56181c5114519830e17bc513450f8b1e153c47685f90a1314043c885d689e304141208c3e82db289433b816c806f00dc5124197832e289204fc80f0fb2204404f439790f228ca10ec21d14550b6e16d839680e301c4514446b8a1228ca162c2c5146505d64498a3080cb05d40324013802628c2109c21314590e4615484f0852b0a5451141478722051a223c447146511662358a32884728cc211845887ef1a6c513407985ce01e2039c0a900e50dfe51383f70a5108be3d6822e82370dfc08d419b86c2066a0e1c1c310510e3e3498a32854b0e3c15244dd908214c2268c0b50a3d08ce1198dd0898b28b4715880a89871e3c51544c18c1e0c9225ec9e30c1512de0f884e88897))))) (q (q (q (ReplayFast.packedGroup 6 0x16ea043cd571abe35ac6b98a290696296c1a488e91b52379c23989fd1d0e396c56289ff06f628941cd808711d2379c2398ac513ea28942728ccf0a02032c06389fd1d0e396c4ff837b0cca0bd46e88ddf0d621a043968e2f0096376c6e28db10fe235fc6c080b9107212d42dd84431c75031e5138ca30f4a1bbc39a8c8f038e039c35487d7018e212442681930266058465d84d704fe1dbc1a8408784561ea447d825b0cca214c17a81611ba2200c6ef874f0d621a042e583a5038a38ec247848b0b760f9c0f040399b522894516837b13fe27f456282771bce3a1c4fd89f51c5630fc12086570dc2314c00584e5199e00e43d687a90f3e1e943bc8bcd144e141c36a88570cca1fd43ee85c510a6151c6de8427010e23144648a291ad6022c439839b0c4e08ac6e4856f0d5608ec3f682970dca184c2168509027e0d92043ca2d13fe27f43328dbd10a636a4512837b158a09dc6f38e8713f627d47158a291ad621cc1cd822b11ce05841b088f5010e0a5c3138dc90ade1aac2d886810d62377c2e384b713221df201cca25145a0dec4ff89fd158a09dc7158c3f0482195c62984ab0cca214c2628ca5053a36a461f8241199e289432b837b13fe27f456282770956199442984c50daa1b8428387f50bce109c6b585811b7a379c7438873073628941bd89ff13fa199442984c5194a2b1413b8ac513f627d44fe8a2509ca333c6298c3f0b9610840c3807703261e0c01c8ccf030e064c5628a2509ca30fc1b088fb117e10f45118bcd0ef603fc42b85090fae1c6464740398cb216ac01c8ac50f0627ec4fa8a2506fa1d3c38b871b0e22200c3f4863502c20b0436886cd11be155a01ccc8f0fae09c442b8bb71796239c28086f3100600e43f380cf0d96183c3a981570f69033e19286350bba125428440398ba2222c06785e3006a0c940b386cd0071196651284e5187e2f343bd885711ce1f5c0b08c8f10061d3a318c50707621bbc647425b93fa27fc5138595038e116c354423b9b7a38ac51285011ad627f47438e5b13f627d44ff86310c4a2644404825b1aae171c6c08e3b047518c674389ff0efa05dc2748ddf0d621a042dd85cb1c75189e31f870a8b633a1c72d837b0b76110c71d429d999e171413885b1176e200c39a8723053916c613885b110ad18260c386968b8b13943ee83d48b632edc3578bcc8b03057c1d24557840e28fa262cac513fa27fc4f183a5084201dc3c186a90e8e0b2c1b3836101d112ae6d48de713fa3a1c56289fb13ea27fc629800b187e090451286570dc20aec2728ccf144e328c34986ef0ca21fd464782b70842325c03b81a90f060a4c07386a910a636f41658bcd10ae1d343eb8547084e35ac439839b0456064c4738cb91976135c0b0876f11ea0d4421d84a593421b1a1cdcd6b145236a472d8d610c7635cc6d8870b1b96127c6e2856f05461ac4340872d1c5e012c6ed85811ba2374c30088b108c221a213bc5fb0e060d0c51381c70f4a1e0c318807682e71e5c516837b144a00bc014867d13fa0e6c5108173145609dc25985fb0e060d0c51387a5084201dc56281a884ef379c72d81731b52333c61f8241144a05ac32b86e109ca314c1cd8bb704e21f743a087f500160aec15b83d50a8e109c4fe8e871c7a28bc5148d6b10e636f451684371c5609dc6bf8d81017220e46ab84b71abe156c6b986ab0e16129213bca2d086e38ac42a8dc90ade1aac2bb82771ca6390c34086b1093e20c46d844a58aee3724343827687ab139466785c50dde1a646528cad0747061c14c417393fe13646678c3f02d6314c1cd8bb704e228941ea8a270dde323c27282410cae1f743a686e10e821fd44fe8d6b10e6002c15d82b70a8e328c3eb8e871b7a12946678c3f02d6314c1cd8bb704e228941ea8a270dde323c27282410cae1f743a686e10e821fd433e800d001e00c4014802f0f2e27f45148d6b10e6002c15d82b70a8e328c3eb802d0022235c6de84d91ad628bc516837b144a289c41d87a514423a1c7158ccf098a28b41bd842b04ca289c23a883b0f4a2384510835b085e01ac14585b1074607c418f80d10656155c2318629038e12ac304817287470cf451284ff074620822d8c8cd0909131651185a711f6396c6ab8d5f0ed635cc2ad80710e1237246ef82a3098a12c46ed8dc51b62369c2d884210c4e01dc0d444a59bce12922e2cc8f0e990a46148804a894b35ac72d8d571abe1dac6b985c500e21c221eac797145a27f41bd8443145d0c2641d8308873727f45178797145a0dec512816b187e090432b803103ce19f43c889ff1cb628a4215859f089e104c3be850107be05dc1ea81330a02355c51784e90f3a36a425281c702c617a432c839a894b166c39a87a5144e12923cecccf0016090437082bb0632166c3ce81c70e6a1e940e28a268f3b28bc5168dbd08e635ac743837b199e17a43818423144e1a4c6f3848d09121bbc3fa85e70e561084213805f0b8a1a9442a43d594560f542cd87a50f06058c37f839a87ab110c513422b944a13946678c3f0ef60f541154799891a122451e479793fa28ca0c8ca2101ee06423c7cd611ad618ec6b98db10e12372c2b782a309b2377a3c2c25f0eff16ac20e4573810615ca01fc021003e006411c878b0f2200fc51047058672379a349c693191e0ec235fcd5f0e0907f602d86be81d3) (ReplayFast.packedGroup 6 0x36f441d889f0ab611045e688570b8a21cc3138dc91bbe0a8c03e883b0882288c44f8dbd018203640bd8a2911c227f47438e5b158a27fc51287a5144e06ec11d822b0c7636c46e28ddb09621a043968e2f0302012a03ec07d0e6a153c11d81850376090a03eca231b7a030451489fd1d0e396c4ff8e2b145a08ac31d8db11b8a376c25886810e5a38bc0258de7119a0d6c1b2808f0aca19e451380f9096a18ec6d88dc51bb638ac72d8e8709621a0451685bb088638ea03dcda7199e289461f82410cae1b8431887f518a6002c15d82b70bce109c6b58a29145a38ac515811111c227f47438e5b13fe0dec272807b0f5a1ea43d28779179a289c6de8857011620ec26c85c508c21b942ad88730c4e37246ef82a3025e08ac280807d10761ea451189fd1d0e396c4fa89ff0c4a26442cf83d31c7616ec34081810d6101f63be81770b66154c067407b9456136441d8da7199e289461f82410cae1b8431887f518a6002c15d82b70bce109c6b58a2d1c56044472d8ac513f627f44ff837b09ca11d406381c5074a36f40af855b00fa1e44280873502ae1dfc5e688570b8a21cc31380e9144a000c3be84a90c4a04cc38b82f3075a01ec1d340e99b92377c1518a2b09b220ec4708da707c216cc3e280e8818f28b423a84d91076333c5128c3f0482195c37086310fea314c00582bb056e179c2138d6b145238ac08889fd1d0e2b144ff837b09ca289c651825b0dde278c5118bcd191e18ac42b85c510e6189c2b0816713c611d426c883b11c227f47438ac513fe0dec51287910a021cd40d486a90a5636f43e98dc91bbe0a8c0ab80c70b9e1b7c3be40c787c2197c06388cd02c5059e5db822b0c761e3c6d88dcb1bbe059c4fe8e871cb627fc3548dbd1b8a376c25886810e5a38bc025818d1bce134c46687950e760d9a0b3c783047206442308dbd02cd090e3548a268477153c28441bb944618540a082790879033e64780ce8303379c466835b045e0d92097c63b1b62059a03ec4d9199e289461f82410cae1b8431887f518a6002c15d82b70bce109c6de855b06f60e940af84431c76123c0e2818708ea1d5c41d8d6b1d0e13945db82710b8a21cc3138dc91bbe0a8c03e8ddb1b8a36c431d822b032616ac20e878507c20df44d085bb191e1a043eb80e90d6232943c18de7025e091a03ece3b09621a042ec85bb0096392c1f386e50d42379c03e85ab040a0cac06a83e91445059e6b58e5b1c5637146ed84b10d021cb43d78e2e82c71a046f386b082af289412f813f8dbe05da088c8e113fa3a1c72d8ac513f627d44ff837b144a30fc12086570dc218c4629800b0576333c3fa82b709ca28845da83b30b5e1e4428082710a9e323c23485c5010e11d42a384271ad621cc31380cf0e6a06a424c852b109636f426c855b1b92377c15180e9144e328c12d86a90fae2f343e980c70d021ac42588de71bb623346e286dd1b6210e431d40e99b7a14ac24c8e87030e110c71d85bb0d021ac42588de71bb60cbc6e28db10c76064c3eb8ca50d52116c07440cf9ad6189c74387a5144e32946de818708861f5c26c8dc91c76064c6ef863b0f1e09ba065cddf093e180421a40c79452396c2dd8e3b023a02e62cf84110c4a0e7a043c6110d42186414b406d807223845128a2d06f627fc4fe8ac504ee30fc12086570dc218c4629800b0576333c3fa82b7144e3294332830b10a60c0c03b8d6b0bce01b42e28087053901b643980c7145a27fc4fe866505f637446de8de71c56355c6af806d0ed61dda036c7a914462b144708a2d13fe27f4332830110a611cc1bd8e2b00da35ac6af8d730f5228a43d6808b0f3e0dec6f381c5017101b646d8361087a03ec07e81c50846119c247861d035a0ebc18f807f00d9031e2c08783038e108c233848f018e11042d5867711f610743c286070d960f1436f84050c6a102c28082f9045a058c30e80d5006a044407e81ba818f27f4516837b13fe108c2478467158a289413b86651ad628a4185830300ee0bec6e88dbd1bce11cc7158a230196090c0f584651aae357c6b9876b0ab61aac063840f0826060430e40cb944627f4516837b13fe108c2478467158a289413b86651ad628a4185830300ee0bec6e88dbd10a6379c2398e2b0116355c6af8d730ed6156c35580c70c4a103c20985df01aa0e3412a85010efa023c1b081770f01031e4ff89fd0bd238ec516866505f637446de830110a623846f38e871cb62b144fd89f51c5628940d683a70c3e04cc3f886b50c6a37243668ddf01721ac446d868111ea0a5c2dd40b99192288c4ff89fd0cca0bec6e88dbd0606214c18588e11d0e396c56289fb13ea28942f481b71c7602e437287b90dda193c28485a4817316ec34086b11bbe372438487f1037e360429d861f0faa1184115880706a6182c4e686ed0e61021e42b87a9179900e65128a2d06f627fc4fe8ac504ee11cc7158ccf187e090432b86e10c621fd4629800b057600e44748d57063235ac39580870b8a09c442b8bb7179a1e443d48381038e0a4c429867704b6039c652829c810f36a46b586271b7a37246b5834b14b60d244748da91bce11cc4fe8e871cb62b144ff837b187e28942a584270ade1aac043827110ae2edc5e687910f520e040e382930846214c17a86771ba2096c4018ddf0bd2119c247874f0d6238ec0f0868107ce)) (q (ReplayFast.packedGroup 6 0x12642958dbd032e212c0af84d91322058c0b5868d11ea1b5a0b1cc3f099204141d282ab07621fd46ab8497084e156c71d8a2f1c5628b464b8c53195a0a646af807709ee0a8c1d38193108e36c46e288770e6e058c2bd818d04ee134c136825104b61a8c1a7407b908e1fc403d82be88230e9c37543eb991e2ed4510878907d603740f8853f1001041e21d8107147d077e0ef81e5047216e2019ce3b145e374430084d90bd600ca16ac3bb05a90e063588da90701102e6b5872a87730ee451943eb991e1e2407080190c3e088c1f543f990aa189c070801904460a621d3cc53074d0fae351825087d318f43b540cd991e2ed413887d7019a28820becc8f176a0e9464b8cad099204141d8870108ed044e0be811281b7036c2ae43e790aa02621e9c8850e961c021d3ca25187e139439340cd887203341d343ad82d614521d3cc8f032617bc15f43a589921da21cdc6e70a0d08265118bcd0c56082210ec83b04390e5661f829e8597213416543039ba2180418142599ca63714137810104da38bc12c43858d62371408081628487134c0c641639c56058a08ec2431452047201bca25006e26441a942d9944602b43a842438486289212cc25905b1090e4fe8385146228a45198a2d06f628ac08d8242870b1bbc51343819c560aec26986ab07f2058a019ce2b145a371416186b100661cdc717857b020209dc6e9826d1162096c1a7c6e50bd90d2615386228617371406487ca860b038c61f430380ee357c15d8d730d5615dc13b826d04b6131c72987370d6213dc1508dd31b8a22c421a42d985c6096a0b1ce2f006502662ad84f70d56058a01bca25006e18e404c8634806738ac51682d90c0a131c12d826d00660be62bd82db086e38ea17ace2f05b106366ed818c85730ae42bc42db8d0215e216cc6811c890b0e6e58de0857737242b342a19b92378214ec5210a790a5629082ba8017002c15d42799d0a14da049ce85012509de743853684df3a1c29c425b9d0e024a12ac9fd1465090e4fe8662818b0314519415782ae28aa11dc5731455022632d8088837b12b451841b5837a06d44198763004e0d8a017c02f1465082e1c28a2c823f072408f420983761132103c5ad0b6d06ee14f82a08367091416d4173884e1582097c8e1025d059e06484b6814f288c2d38294810f029c3098086809738ac7438db31b96377c358868102e638bc02581671bb5064600586b283171d940c9418599461fea0c0c7590e11042606e80e102120afa0b9c9ff0e5905ae65d82151971038601180210c3d032606080c90c2d037606e80e10c2d006600c801b0c3d045608a882482cf36f46e241658abe15041a741638d623a1c3dd415791c211b2097c83b0ced0476518838a8227053c0ec4111837e36c2083c9910891040e3ba820681d328cc1c384b305b1033e6d4885481971fc438440c790e6189a03bcd5f00ed02e60898107089101f63ee87da80f71a8c30f40778e0e1d72036cd5f0d621c1c3af40398d9e1352018ca27194a061c3fd402f896617ea014c4750411003e0b9879702d600bc0168029006219f403d8ac502e61e5c0b58a25005a00c40f3867d00fa1e5c516847313fa2b144ff817306f638ac512816b187e090432b86e10c62314c00582bb199e1fd415b84e5005e00b401480310022003c0f3867d04ee379c01c806d0f4a1bbc3288c8f00ee1e944fe89ff061620ec2624077994601dc17f83051aae0a4c1f28dd1092e28a46b581c70352057c39587350472053c5db82710b8a1f5c6af8d730ed601c438485610d5627f47438e5b13fe36f412d8dc9144608ac6ef81910d621184340878904161cb203bca2502d619f40f3800f002200c4014802d005e1e5c0b9806d084219443d2803911c228b41bd89ff13fa2b1413b847300ee1e0c0d486a90dfa1bfc211830f108a1f4c22d88a502be288c1b087e91452126c05c80e7144a00bc01680310c4a0fd433482c300d6059441583628173167c2058395075e0f142d1407d94422ed43c888e708d2198403e8a2d13ea27ec5108a25158a1e4423488e70cc2021c6678c3f0482195c37086310fea314c00582bb056e2ed413885c50a8e14041d989fd1d0e396c4ff837b1c5613942d7886510c6323c6e98dbd1ad621cc05c8d6b1ba627f47438e5b13f627d44ff879f0f4a289c65285fb030e172c3eb8de7032638ec6b0863b1ae61dac384855b1b921aac6ef86b10d0216ec14b86a111ea06ca05cc1a90e06108c6f380c7145238ec08e80b8818f031c6b58a2d06f628946ab8d5f1ae61c243f88d7f0c2e0e7c36f825e818f37246ef86b10d0216ec35585670ed6355c6af407d999e289461f82410cae1b8431887f518a6002c15d82b704e217142a38da9084e28b44fa89fb010e140447389fd1d0e2b144ff837b1c5635ac439862700fa36a46b58627187e28944fe8e8713fe38ac51684e50f521e945118bcd144e32946de85fb1b92379c2b7839b0d560fac5f081030c3612dc6ef86c10b6101f639a81c70e06108c6f38dbd1b9215bc3558de71ad628a472d8d571abe35cc06586b10d0216ec71d811d0922167c21582bd144e18941b0818b0d5101ee0f38a2d1c5628ac6d3811106f6289461f82410cae314c03d80c1145603640bd8da7199e289461f82410dc218c43fa800b05760adc2f384271ad623845628e2b03ce) (q (ReplayFast.packedGroup 6 0x8fe2538ab304bd08f66d487ca845f17d411442279c9e089a0eccdbd03b106ce03e83d281bb132418286e1052a06d42a287f5092e06fc03b81b2804f032406e80268453395419842279caa0b8a10ace5304dd08467298330841f358438342039cb609da0f1ce5b04f1077e43f82ba83b3156415d41bf884e0aea0dec87f0ab506ee2ac855a836b06ec3a041a5837e1c220cfc1bf1b65065e3f88db2820f041c512407180e228ca0c0c9db0a6105a636686d109c104665178e3d086e15dc39b8dbd04b100ce01981c71442166c08c8a270f4a1cd45124119806607144fe8a328133014c1174033806627f451940279afe360429d81b5004e046451f403380660df45148a210066065c5628a2d02d227fc4fe8d6b1b7a2ed426483a50dc20a546298e5b13f627d46f38d571c5602645108033145a28c44ff8589158a27f4473878d030217a44358a26830328843c68a2b0aa60d640b38180813328bc71d8a25187e09d420c868b09ca09c46d48617010e1f743a085450aaa109c66783d50fea02620c0c181144d05a65148033146228b41bd8ac513fa2884473878d13fe2894280803b14560a4c17382e502ea018c15780ed0c4a05a20cbc9fd006628b451887391456065c2cd8a20832f16bc51241818b1221aa0b4c70f0ba60fec0ec416794560ddc24883230639058e06484e88297289c2b2875b07ed04a613e82c2824707d4651411f842a17ca04ccd5700ee0c0c04c411b894628a2038c4b306f61d5a019c071006628a4512803b146101c65168033145201c451589fd146628c44ff814706ee149c1bb80c5060e0d22066cc8f187e0a7c64b82b5191e1d34122409d8032059a038ca2900662894038803b146101c65168033145201c44fe8a3313fe28842c78a250f2203345158a2113fa27fc51680711452027401940cd838a289c3d38a31035210cc037837b0a5102765198a310e720dec14985bd05ce0b94157817480e328b40198a29144627f4519807113fe0d6c23a8a21146214cc1bd82a90d8a2894231859b11ce1e4428086610a1a03342854071945202746de836113fa28cc5e68033145a2ed42648c8f00e204145108d5711ce166c5188a25187e1e44280803b01c611a42e98a2b0762151408d82af00de05844ff88530525046e5148a31144a00ec6d485010866379c6b58ccf0fea179c3958427144a1e445198a2d14620dec72d8e3b145e38ac4ff89f513f6113c2948087089205dc091861709d20f9a04eca29144228c40198a2d13fa28cc1bd8a25007636a46ab8bb50992323c0388105179a30fc07183b10a8a28bc5158ccf0fea179c2138d6b0e56325c1d980850b361e4423488e70cc214042198e5b1bce11d45118e3b1c5627fc4fa89fb0a4e021c2bf80cd055e01bc2e18dbd023e05a408d81270e92102465181e300be1894209870f195a027438f823d07f2164c11f809903b208a43008453044d03360af8a29146210cc1ed846f04ca14a41cf828b029605dc22488c9119e048c0cf889480f7289c6528187074e132a038c105052900ce4ff80328097392c72687ed130225f44a283510581011e33a86348067058c7158a2d191e2ed41d28c97099204141d88c531442333c2cd82ab0fea00cc2c489fd0772289c6518dbd0f4a32b402383b9144e1e942cd8447038e1cd451240479bce289461f83a709ca1e4439a86eb0352151c1a38e5b10a6355c47380e71abe35ac37987070ed635cc5118bcd00e203340c083eb057636cc3558dc500960b0c26c838080672ed42648c8f020a0e941d88ccf0fea0aac5108a3102c6166c5168c9718a628bc4fe81971bce289461f84e50f2209c43a68547034a2ed42648c8f020a0e941d88ccf0fea0aac64b8c53144228a4518816313fa065c61f8271144a13943a685470f22379c5168a330b1228bc2cd8483038a124c3328dbd02be214c473842108d219841078d6b1cb621cc1f48d571abe35cc0948033108e1fc403d803108c22f340fa8203048e0c9c02341a599460e9c4fa89fb1cb636f46ab84691abe021c6b587070ed635cc03880339c7638ac0c082bb01321aac019412987c21b9425482110251065e516859b0bf61ce451381c70f4a1cd45124163945a27f40cb83b902c6289c3d88a31145210ac519837b145628842c78a250f220efc37e86ff00c20aa4132873c832f28bc0b18a31145a27f4519837b08ea28ac5148a210b12163c3d488ed144a1e442d585010a1e11f40d484990a56212c0af841d0c8e1b2c32982610bb605dc1c8826482fb071c0e2851a82c7369c5da84c9191e04141d283b1052a28b44fe81630772289c5e68a23194605f415b8d57092e109c5108a2b11da325c6568a2509ca28c4519837b1c5628a46298ccf0cde1e443d2859b07ba396c0738dbd187e0e9c0cb84d9019a1bac3128d61108e01dc0de87071b6213dc6f3878f0709063623d81a50a39058e5178a2509ca2f345188a2d13fa28cc1bd84751b4e28ac5148c8f176a2884667866f0f2223942cd8501076611a433080851cb6063472d84c9191e04141d282ab07621fd46ab8497084e19bc71d8a2f09ca28b4519837b08ea38ac64b8c53030e071424987571b7a136461f827102c61d3465280770f4a19440fa86ad05e6077c1f081270c4a02640768de7001e0cfa0c6ca2719461e94328854303521ab44fa89fb01ce) (ReplayFast.packedGroup 6 0x288c2d387a911f60c740178dbd013e28941be85ab05c50106516837b006e1be40e38007144628ac6d489ff005e169c3d48665084617a4429815f145e38ec4fa8086806f001c51187a90b4e16345124007823a289433780410f160f7437a86f7006a1be40e386ef18a61c741be8ccf1b7a28a404c8a2b11c220ec516837b013e27ec01b811d144a19bc020878b07ba28a404c89fb14560df415484b306b602b456289f5119a001c3e9874f0a9228ac47086f50dee00d4512878b0cde0df4072858509f20874150833d00b6273438a843d07c609fc0ce80ff102607da01bc161158a27d401b81d10fa6130c10e889b02d2045419240379456238451280e509f20874150826b090e273436c8046800f28ac41d88e1144a130c10e803706de1b3c194870d0216001a04fca250cde0df45158e2b145a13644708da718a630fc12084e50c5e0e6c3fa8a2f013e379c0978d6b0bce2f340ad81e30d56031c27b86b10701027e215837b055212cc0b38265034502660208a250cde1e2c1ee86f9145a026442989ff0cc9026608e8c53144a19bc020878b07ba071c37c86f50dee28a42be8a2d08e60dec6f38dbd006a333c3778c3f04821394317839b0fea1c741be809913f6027c4ff8ac513ea17a40db8e3b1c56021c6d488e1025e22941878d6b0bce2f3447a81e310e603cc37b86f5144a1e2c3378e4b1c9a1fb414b897f12fa1b3412e819d008e1c5427c84f281e70e8c083822b0a021b6c023818301e6355c30141078fa2085a043c11d144a19bc3c583dd0dea1bdc715837d13f6027c6f38dbd006a333c3778c53187e0904272862f07361fd437c871d010e1abc2a488fb0b5635ac2f38bb703a20d9c13885630b8a1a840834087823a27ec6678a250dde314c61f824109ca18bc1cd87f50cde1c745e681e30a8e021a083c873018e0e8a04fca2509d2041c1b786cf0e1a0c9408584e28133289433780410f160f740e386f9145e27fc2f440419b7a010451584d91b4e04743d287a9179a1a74667845f0daa0e6c3fa81e30a8e056c15f8a250f1627f47158a2d10761eac3cf8ad513fe27d401b84c3013e0104515883b023a1eac3cf8a250f162b544fa8037098609ac56284d91b4e1e943d48bcd0d3a333c22f86d518a60e6c3fa81e30a8e056c15f89fd06fa38ac51688e114521eb41ad80ad05b2233404583650f72023c04c865d02ca03fc71d86db02c5027e6f386ab1ad6031c27b86b1039e20ec4708e4b1c9a1fb414b897d06820d44403809f06ca05040fb41cf85b6080c136825b04221cdc1dc8e3a82cb10ac1bd82a909660a9413285350346059a0b1c22b0692371403c84f7020735ac063407985460d82020cdbd199e04743d287a9179a117c1cd87f50d3a1b54514857d039e179c6b584d9145a11cc1bd8e2b1bce01e415f87ab0f3e2b543d68a2503c61e2c43989fd13fe2b144fa83b7006e0b941808103107628b47258e4d0fda25fc1f7897d07e20d4412e8341063e0d940b2808f006a01040f686668207040c1808ccf023a1e9462987a9179a117c1cd87f5145235ac0f18873057e28b4239837b0f561e7c56a8d570c06032c07989d70fa9040e0b183a281e728943c5837d145a085c065822b1afe3604064853b0a2e185c3ea80f310661e6c1f88102842f355c0d241cf9b5228b4239837b1c5628a42be8079057e333c08e87a50f522f3422f839b0fea1a7436a87ab0f3e2b54512837d03c61e2c2a3810713fe27f456289f5076e0b9404381639c76073c2f44087823a314c512878b06fa379c0b1822b11ce35ac43980c70746392c726808712fe14242a68733042d058e107815b1ad6058a083ca251ba2374c27488a7115e068c27f899d020d06ee31f81ba874713dc35887370422096c13682150aee1aac31f81d8801312bc21880088617314c18542bf945a28bc24889ff13fa124a0e7c1cf0a6a003c18441638fa2189c1a481631b8a1ac408082be844f08542fa822686b31ea4378865107b216d2113c22706b10e7e1658a2e857301dc30184f70f961ac46e282b8870328bc71e843707010dce43b8dbd1b890ae608082b886c315dc43b837285730b7c3fe82b906c10e1635586b1070315dc1b9c73706c3080c1b042bf85be1ff42bd8203057e09b21b0c21106b3096c136c9ff04d90d3e6b586028693355c0884329944a1b3c19481a286631ea42d5823f0c850c9e33787a90efd085e307863482c713dc0b18186812b025451e4143945e085c225814307d90c2e5128c3f0ca90c0e41d844083c7329451381e307450a861818a2a843b0874515417b9b4e01dc3018da7145613dc150830b02f5068e51284ff0d9e16fc0d1432390ae09da0d1c1a31449046e157811a863b13740304309861228c215fc2bf04b50c26215859c834713fc0d1430391c20c22179c12707510b8e2ff815f036e0c72160c3a50582117a168c2d106e50b0e3d1843e809b07cc02642c1976e1abc5e641e388be314c5128c3f09ca215c3de418b847a062a049c7fd0af6078c1368093057f08a471585f48577091413b40db8d52036c0e842b58e6e0842005c4f100150a4e373800a84fb1d0c3734279824e0c1a13bc07d07461c84375423d81c20064111418789ee04a426c823c816f32945138187053902661ad80b7013109d60c9826f8f12065a088c4cd0221096621b8e3b0be9)))) (q (q (ReplayFast.packedGroup 6 0x6f616a836e821b03e408684ea8357314c11541018c061f2c6e2810108521ff42bd8e2b045e03ba055c4b505f202aa0c3c0cb030d033e0de81df09b2033a084ce2b145a28bc71e8437021106166d48dbd037d060e5138ca50c1105c613883d110ad059661f829f04e20aea0b1c0910e5505666478223049a061203ac5170b0e0b72024ca2b08f2020c18b807500910556515808308f20b841a1807482a70c0c0b840e9945e03a40a4ca2f092205241e04029838a00a203dca25187e090432b84e518a609c403e807a829b288c5e6862b035504c66d48036821315dc084411d8506328a084c2b501dd02ae10880ee804b2884055802481df080c1d940dd82aa289a06dc7b1042d036633f80da8183047407740bf901a00ca05bc5991461029605280be816b0d7c01940b3838600ca004c24b001102c62be8032814327fc2274097838a27f437d4093814202da048cc8f030502361d882ab011901a6518849c807b05341e5401380260bac1cd401380260b841cb4013945201a401980ad17961a740098a2f06660cdc5188389054a1b8414a8a230f4e333c0588e3d1b4e28ac0578705007a05940ba8d570cfa314c18c823f144a30fc3c5809109ca323c07f8bb70282125c03b8dbd09b2056c27b8d6b0d62180c214809302ba044408487ca80d3004c177809700d228c204bc0b1006501a6515803303da02bc0568a2307421e9c2b683d903c628a41c58a25071e1a243b881630ece036404b401394620bbc19b8033015a288c10a8a290ada28ac05881ed01660e8c0578333007a0cb41b88069066e00cc6ab82ef015a288c5148a2b07b21e9c1d180af0e0a0ccc05180b5026228a40198ccf002628ac44f849b0a3e07bc06080d9144635ac1ec89e30ada1e9c5e584d91b7a369c629867b0ca2144c1eb835912ae2524186815902a6323c5128c3f01fe38ec7268bb70a46141406e81410572121c336861e8263004c328858b0a261af43644069802601a424d87e90d5209b2034c651144628a41ec89e30ada1e9c512866f00d20c9c30787290366098437189a30ce20a2c02784df02621e4c2fc8a2d04b611d429181f9045109b629681d084b7288c3d38a250b561bfc2b681e307b2278c39f825b039e1fa4113813b093623fc44e833d0c1e025c0bc863484b7288c28983d7064a0564307421594520cdc01980ad179602c45118ccf015e0ccc5128c3f0cde01a464782150026050210ac33700660ccc0588013006602b45118a2f0e0a289433780af1ad636f46d38a2b09b2355c6678bcb0d3a30fc07186e1052a0c640348c8f07621fd424b815b018e13dc35884290c0638f46298857145a10dc1948577194607640ae87fd042a09b4108825a876f30fc0a040698f1601a21d9c25b04d90e8e1d182eb0066072405843a393fa28ca1cec1c9067d0bbe17784ce844f278c1b34163944615b433787a513c60f64344832702c614b40ac813b044d096e4fe825a813f27f404f439b93fa28ca1cbc9fd146507a64fe81e884bb27f412e409993fa02621c7c9f9146501c64fe807080f327f403c438593fa0e8a15cc9fd057100de4fe8036808327f4020420393fa080a10ac9fd042904664fe8118870727f41dc40e993fa03a2062c9fd018900be4fe802e870327f41cb437d93fa0e721b7c9fd0c910dae4fe8498868f27f41a3436193fa11aa187c9fd061d0b164fe82c486ab27f4223435193fa11621a0c9fd07050ca64fe838e864727f439c431d93fa15d2182c9fd09250c064fe85c285c727f435d42cd93fa15fa140c9fd05010b264fe83e4857f27f422e4091812228ca11fc41b146508a64fe852a837327f41aa409f813e28ca0cec789045104c6337823f1342191c02d87a911ee176c0cd813102d222740dc8179033905766de84d90f8103c65118a2906b60af40ae80f080eb01d418b4025863e075c01280d48177288c2d380ba83870bb40e14007800e00ca152c0e3187d037e06f87b28487090c51142a3944a1e441ef40bb944e288c2eb80ba83d3288c37d8724838307040f442a188f20b840af83c90c52289a14ec789047a1e5213fc60303b109765168e2b07721ee471d807882d3226c0b484a506a507de32882590d8e1b8c4d081f684b31b3c36586d6848703e433542299456369c26c8242844f0f5c0e840d19056034204bc0970e5108765e6830480eb01d411d41d9991e0762079c1c7038a03ca10bc8fb0a2215b42fb41138b9e044a0ffc47f05310556511856d02aa1aa411241f785161722042c0850b6502fe51380bf0c81078e44c88f706c907663e5818b0691073e51389e306d60ff20dbca23144e15b40e983fc83670c94281418380fa042a0b3c15f13c6277c3248a2e82cb10ac16441638b561054344414d829a0f1a033c1ff059a019a0a0c0e318a613941914115820a0ec4122862e8217323c12283d281ff323c34e810508be0ec46298a25187e139442b81b281370a7c2a887bd191e026c13840a1853a0a5426d8c8f0209026e08e8c5280af015c24040958136028404a40f38a86289a04fc37b093101c623a807081331cdc113403790aa1f2c01b4087842209641144007800e289c3778a248083083c42a84cd022200de0ec81290709001e51889ff145a0dec01b81c7008220ec514811d0b12238437a86f7006a001c5e5845f0d3a333c37886d50df2) (q (ReplayFast.packedGroup 6 0x289c2b680a311f6029c25981c7013e28b2053c0a70bae028c513856d14520aa401984b311f6010c215838705e21e9419d883b07ba093c51285fd112208943c381b10142235c4fd828f031d029e0e98311017501e60518a29144e1e9425980b1144615b447d81d308aa144403c80a5062203741128227038e0d5451740a3944e28ac03c8a29145602c451180a50966289c2b682e1006623ec22a851103a60d0c23c8083062e028c51480b1144623ec5138651059606da051ca2f06aa071c2eb81390d22224203fca29144e12cc03f8a290076289203fca2b0162288c2b688fb08aa1ae403c817d036e0d541cf40798966278c35b82a080a3323c61f8a270f4a333c15d816502e21cd45db403d944e1e940e380f3029e1a0c34288d70dd100b61db8a24803b16ac1004005806628940aa820d016a12cc00e8a2f070e014447d8005007a00745178387016a12cc0e280e903720acc1978451005a01aa01eca27014e28a402d82a9050a01ac110832f00fe00f40e383471459001602888fb003a28bc1c380b50066055441d88d9096600140e2814901d202cc0dc82b1065e1144016806a80a300745178387016a288c00281c5023603a2002c0b5000a016c51482a906b601aa002c01d145e0e1c05a803302aa23642598005003a28bc1c380b502be0f042598281066a0cbc03c838700a2114203cc33f08a200b40354005944e1e94512866f000a01e437e864b029e1d5203cca250cde1e9441d8005018e028c05e86ff0d1e15ac06c83dd11ae27d44fd88c7119a183c3c388910d86216c03c8352818f289410381d114520aa4142835b058e238413280350fa60b3c4134079835e173200eca250cde02d401981551076001400e8a2713c61e9451482a900f2288c1ad806b00b60c94466825880f3289c4f187e1014a00841658744804319bc3d483030981007600e82a9145100766ab8033003a001c0e28ccf191e30fc1208105144a195c1d887f518a636f405a80230466038401084b3145a0c8c3dc84750802027c18283291b4e0bb471d8e2b001e06fc09381f9030601dc27b8d6b00f102d651483c5085610942188007144a00cc0aa803b145e12cc0a18a27016a1eb43d48a2302c202b40298381145a0cfc1028475060a07040f980de816b03840038c8f187e09040828ccf144a00cc0aa803b0cae0aac1d887f50bce35ac1548a2f0286060c43980cf0cde36f400e80230466001425981531446058405a805b1b4e1b0c06384f7145e00cc0038155144a00ec6478ccf187e090432b8183144e139462982a91b7a00740118233000a0084259860f0606288c5e680b510ae369c01883491b8a09720b0ca27038a12cc0198a23015a0d6c516820506f607a20a1c66f1076278c32887a50d8e233412c4079999e064418c855502b601e46e287cb0c06060c0bb411b89220e1c18e8471006628a4010801d06ba02b41ad805302860a6c21e40ff9b8a01e206ac2490a020352043ce2b145a0bd417c808701dd01862d380a500c102667158de71aae333c2728a310076314c120862f0dce18c43fa82930632125c26c8d6b0e56323c651855107f205cc3558a27107623846de84f70d62042416d87e101de084417a815d00ce215c5e684450596073a033cc8f04ee09fa000ca270dde323c2728ca30fae36f47158de709b230fc120862f04ee06ec3558a2704aa00045e6805f944e1e943778ca309b2011c0008a2313fe00cc3158d570c06020c51684830cde28c42158375086e36f47158c8f09ca379c02f8a2d09060dd403782a7055a08a418780c5076a0bca02fc4a30b3e09940078413059a122424683bd0da6019c0c9810709ee1ac416d80ef04220bd40ae819f0f1209443528bb70a021e442cd81a90b72017a023ca2d145e28c41bb8a270dde11d421b8e2b1c7a323c2728ca31aae379c26c866f0f4a28a46b5803b1b7a314c278800b00022f34013845f176e0ec44ff87910b3614042a281a9187e03fc1878857092e1cac10980470d96145c06786ab02121ac40c385c50c05009e64784f10066355c1ca83b1051a058c647800b1aae13c41ca83b10a8a152c7158c3f004d00065168a3106ee169c09789ff01ce046c007854300021f8c2e080c480d3180c5e68dbd1bce333c0d5810709ee1ac404c815d053a067a013cc8f0066355c5118bcd029a18ac30183850196041c11e84b8802f36f46b58d57000e323c61f8241020a2894518803b0cae0ec46518551176e0e9c380872b052a151424b8c530f4a1394019883b1bce13644f186510b2a1f8425f814f02d2053430181bb002e23d414b8027030e1ac416f8e2b05b603bc10882f502ba065c0d58788802f19446de87a5146200ec4708de702c20964242880503121b1c4a584f512ae252471586171c7639340658384800336f441d8d6b1aae333c0038c8f002e00541c988fb145201a462984f10b4e0ac45128c3f0482195c1d887f50e5602343d488e1088a004400084d90b3e0a1c3128203070628b2101ca270ada1aa420f8735176e05940dd820308f20c1c3148263044a09ac12980da8407379c6d380c709ee1ac416f810883df08e42a18a2483370d940cd85d483c7136440c41e180ee05ca067cdbd019d05de61f82410c5e091201fca250d3e187c28b803f02ed077e16982d7043229640f041c3890e0afa0dfc33f0589) (ReplayFast.packedGroup 6 0x19bc5188a2d06f610ac132823906d6004c1a8802f015e29642d38a2301fa0354276813306ae38ac6f38c3f0b362edc6478241020a18ac5e681b50e5e08240858ccf052a355c18c80cd0a8e08b411b86a50d7e033c3558383194612ec6de8475145636a41728321020613dc3588119022206ac0c9814700b2030429f80c500d6009201ec2e50c3a0f3c2068127001e0312018cbb70006001c6678bcd019a355c5188c3f144a323c01d84d918a635ac2728068805f00cc0018007144a28b41c18ca3144e10dc4298dbd199e30fc1208c8f020a0a546ab8319146208b46f3859f080e187400e8a2b1b520b94173832100c6195c0f783b101ce1fd424b802f02b600845db402f999e000c0038c8f187e0904082829f07621fd42a88a311bce28ac6d482e50642018c0ad84110071008601c86af179a00b200ec003000e30fc51280471b4e0262009c4af091a0dba001c0031461001661f829f144a09c400284db053213943de4005991e0592001ca2900060014517849109660c145164005800600140178a2c800b001c6478c3f144a004c6678a2b1b4e1274629801d090e00f40028bcb0282215c0078a25002619f43d485ab11f620ec00181c50062057c01085ff009e07c419f816d00e205bc09b813480630afc2c1837c8043001c019800309b236f46678c8f187e09040828a250cae0ec43fa82ab0a8e056c18180130cfa1ea42d583e1063a38ec27281f9006235ac10781071c56010a002c01d090e000c00381c50026001401980ad01660d6c0108013001d008605f8021057e013c2cb824d03d6013201ec007000600742438013038a00cc0028a2305b202cc1268597009e003c010c4b3067e0b8a00ec013145612740018007038a28941548005096600cc5168475060a0814038848f05da0ce4197801d04d61f6400781bf0382082c04481f3049a0fd4121864d004100760038003002619f4515849d145a01c4197833905da12cc182848f0066081423a818111c220ec0e28a25055200140ab82e91136183c00781bf038202240f9824d04861ea4010832704c21932009c013145e12cc2f28a288027004c1bd8a2c802728a400e82a9096611440098a2306b600cc056800305b210c42128403000a28b42098071060a07a4029833f024213ec0eb81fb011500760e2800280270aa425984510026007451583c5086628b43d484b30b1206041b48a250b56097c220841c803b07140014013800600bc5164003944e007400184b3038e059c5164003999e01fc6298ca3000e323c5148a27003a278c5178c3f048204543fa84f1144a195c15582a90966167c312838708560bc471e89d913c201e46d380a309b236f43d280510a8e056c001816b0c8a1b2c032803d1ad60dfc72684f702f21d8411884ef176e1e4c1d38193069237141b982df0aee03bc6ab82110faa06743fe4003814601e40028a27003a278c5178a2509660e1c0af8281008a146411180330006004c17787a511b20cac08688e10e6a07bc04280d2808b028c26c80791b4e36f4667807f18a6328c0038c8f144e00744f18c3f048204543fa84f1144a195c15580510a8e056c3d2803d09ee236439a8bb7074e064c6ab811106e60b7c084403d9b4e040a01cce2b0d56355c0368108803b2894513801d145e1944051807f096600cc337803d0ada18dc01c817d04f628b41bd847506d2027c1ec811f0256049c19f81e707fa23ec1b3403d807a0dec516404389ee0d2407f403d944e28a403f80a3003a28bc511803d055212cc01980ad107619bc32887a5000a0cac02280a300fe28bc5148a23144e1e4c3c38042808b23344fa804304b20b0c19286df0172101436b82490a020342021c2a906b620ec33787a5119a27ec0fb403d855212cc1ad883b0cde1e9446c89fb145a027c0d488cd13ea1e1c0fb401d814601fc51482a9144e1e94259838708560bc40218651144a019c259838714520aa42158a25144e010c32882f1014601fc3d282ef007a15b40528595007209ec02283d902fa00e41ad801d036628b402d81bc803b007420e80f512ae126a022c25b008a04ec113833d0bc206ca01eca27002612cc1c38a29055210ac02182f1014601fc3d280050066288c01e81f103660c7c02d88cd01e100f646c80a3096628a41548a2714460d6c4708a2500861f84328842b070e0bc403c807f0f4a024c3f484d1129a28b436381fd007a06f2049c8d909660aa447082ef08560e1c17880930966003c2f24093867e0e740f6803503a215a4072805b067a0af40cd817f077a070a033c281014e0ef451188d911c20d6c371803d013e28b2021c04300fe28a415484b3014600cc51180ad08560e1c1788a270f4a0014512806703e2188418f805b119a03c2033ca2908560e1c15484b3144a099461f80a3008623845e68ccf00fe314c22f883b05e201e40508c8f028213646d38dbd199e09f434987f519461a7404982b70a8e056c61f8857144a13946b58d5700ce05ec6e2887705be0422050ca270de2068c0a58344808728a405384b3144e028405886ff00fe0bbc052856d055210ac1c382f101461e9412388fb113e226c021828b144a183c19788e1058e1b8c322803506c6063a058c42b070e0aa425982648143029c5138a290146175c17782a908560e1c12388d9067a036c05088d7022e049427e40a7814a))) (q (ReplayFast.packedGroup 6 0xde400787e2801328b4518800513fe027a002c9ff1b7a00743c88bb70992000c0038c8f020a0a545168a3106f636a40198083000211d47158de70026071c0e28ccf144e328c6ab8319000a091429f812d00ba17c40ed83a90fea087c61f82f7092e026c6e8829902b601dc35584f70d6204244f184be800b004c00e8a29199e1e445db84c90006001c6478105052a28b40e482e714620dec17287e3001e355c18c81c51946289c0e3885315a61e4c3c380331c56379c004859d0612314c32b8005078a28bc71d84e50f4a1654115828d0762173c12f819513c6024410784cd0a2e012c24b8130802728c4516837b0066001c04180010e920c0400781e71aae11d4114805503ba0794173801d15a61de451486330b3a0c2400983c5145e097c2c3401d945a28c41bd8033000e020c000847501e607940ee874900aa04cc6ab801d01e628b45188025145a00040198007010603cc3a48307145228c4516837b13fe149a012c9ff013d007633786350d960074173830703ce003c2c389ff0452004c514401d945a28c44ff809e8027057c6de8c3f0482000c0038c8f020a0a5432b83b10a8a19bc2728c53026628b4518837b1b5200cc7158de709ce03b418483ff073228bc71d82a31c962edc1388091092e056c355857701de084439b86b109ee01dc03d814d03ea194416583fc8013072422b8527060d0006512800104722b140794001945227fc0018007145a00cc518837b06d6002451582e705ca36a40008e3b145e214c6de8ccf187e09046478105052a355c18c8a2508ea379c01083b10fea125c01280131c96393402b898112fe0fbc28b8587048a033c42a84f70d6235ac0808183003a07fa012cd570815008612080e30cae0a7c5e68175176e0abc35740139ad600246d480011c76000c6de8d57199e38ac6f380130042056c355857701de084439b86b109ee0fe4122801c8043333c122801d075a0a6200ec007145a28c41bd836b001228ac17382e5187e333c6478025000628b4518837b06d6002451582e705ca00045178c3f0482289411c801d0a4e05d414182af194600844fe85bc803b333c0038c8f0cae19cc2a4801d030500965e680e3005a1544293811c80432edc04d401d85961aa2009c0031bce180c3138037013a0e12004c0011c7628bc516800314620dec00384750452057c1b588531b7a355c6478c3f048204145128ccf047238ac6f3803b09b2195c6b5808d0cde0ec43fa872b0012110447d812f0f5216ac339832707220f8407381f104be289c0c186df0c0600fc06583848013000c5168a31000e35ac6ab8ccf191e30fc1208105144a00ec32b83b10fea1cac0008a2f09ca023462984d91c7636f47158de7179a00b442b81bb00fa1aac00e8003145a00cc518837b000e35ac6ab8ccf144a00ec6478bcd005a180c5118c3f0482041432b83b10fea1cac000836b011a136471d8dbd045a08dc23a8e2b1bce0bfc17d80130a5e002404b81df0d4e032c1c283f30f720d5c16840139c56000c6f38a2d006628c40038d6b1aae333c6478c3f04820414512803b0cae0ec43fa872b1b7a023426c802d03761aac3018c5310ae00045178e3b08ea289c651830b0026078c1c286b11c9639340438057130225fc1f7815d0a2e11fc13a401d9b4e0fe40f186b102021cdc00c80c90155004e64780cb03160692000ca2d000628c41bd800708ea08a40af8d57191e30fc1208105144a333c21b8383003a004c01d8c530cae35ac04687e10762026403087f51b4e2f3439588570001004e516803314620dec0038475045200741de83b507060d44215801302be0dac4298c8f187e09040828a25199e08b451582e505ce0094312861d005e288c5e6835701c60ec401082e705ca28b4518837b144a11d44738501085e07b409383a90fc209ac01a881e80431fd471580031bce36a40198ccf000e30fc1208c8f020a0a546ab8319092e28b4518837b1b7a28ac116835100260dac23a8229003a0ed4012861d0642056c3558a2510a6057c17282e7005e2f3411b840f021e2edc06680771446000c516803314620dec1b58a2b05ce0b946d48475045200741de83510856004c6de822d1bce18741ab832109ee1ac42178d57145a000c5188de7028e06ac010402f8706289c518837b097a091c1b687a712ae256c0a88729028e018c319402585ce28b41bd83c3043628b41bd840d0786003c13c402182221f04043401d8006001c5168383194600cc116823714620dec1a880130d4a10dc1b58ccf187e09046478105052a355c18c8e2b1bce38f40128003000e28b41c1843710a636f46678c3f0482323c08282951aae0c645188a251bce0abc156802f003a28ac6d48321060e051c629865707621fd424b815b0042000c6f38ccf000e30fc1208c8f020a0a546ab8319092e056c5db8165007100be0198a31054e0ab45168383086e0dec116823708ea18741e78127018a00745154025805e00942cd85a701862edc5e6872f17c208240da80cd0216151c35f80cf0d5615dc0188a2b0c5a0bf420783cd0755009671e8003000e28b41c18ca3006608b411b8a3106f60d4400986a5086e0dac6678c3f0482323c08282951aae0c6423a8e2b1bce00bc2cd85a7176e288c5e6872f041218ac0da80cd0216151c35f80cf0d5615dc0188a2b007a00cc0018007144a) (q (ReplayFast.packedGroup 5 0x5641d866f0661004e6ab8003000a35ac30181a509b236f401980070106000451684751c56379c5178e3b070a392c02e8012801300145188a2d06f60c1c004801b002a27fc1b04009860e00140018a310cde28b40048ccf1aae000c0038c8f000a28c401d8c5300160c642788bcd0e860ec43fa8497144628b40198083000211d47158de7039a01cc0548145046a079402a837d187e00b430f8dbd144e328c023808f02be1afc06784d90ca20c2c13d834f0d5635ac02f876d019638ec37283848013072c273801d06f236f45178e3b09b227ec6b58009038e071451387a507ba1e443c38793002d00260018a310c4a001401d866f09ca314c5168033000e020c00084751bce07940ee837d02660e6400482a31c962edc013401d999e355c0038c8f000a28c401d8c5300160c642788bcd0e860ec43fa8497060e28b41bd84750396139c1338379005a06b41d58a2f1c761afc6b5801304561e442cd89ff01e60b1200dc30706f6072c273826706f20a24517883b13fe12f41a08a26802738ac0018de71b7a13640dd86ab0c06041c27b83850d623934043898102ba145c137400982463292002cac513fe004c0028009038a071c2ca8024802700743bc8a2d14620dec0028475001207145138629039200cc6ab8ccf0f22020c0008a2300262edc2648003000e323c0828295063200cc10e83b10c1a125c0e28ca30aa2289c0e38a2d1b52020c00084751c56379c0f8801b003e008c122853f025a1ee414c81db043e30fc292872f0aca056430b8041097e38f2009c013069a16a418980308027000c0038a2d08ea28c41bd8005199e00743c88bb70992323c08282950066355c18c8009043a0ec43068497144618ac5e682c9038a328c6d48e2b1bce009400980fd01f603e407b831f0092187c3dc8269063602041a58c3f019a0ea41d784bb03aa103c65c8799005d004e5168a31000a0024164802b0776004c514402b8012071400e8779038e107c0478a2d14620dec0028475144e18a43288a23039200cc5698791010600040158009038e28b4518837b000a000c0038475038a289c31484bf09ca333c00e8791176e13246478105052a00cc6ab8319043a0ec43068497144618ac5e682c91b7a328c6d480831c56379c1338c3f019a08ec18a8077069606143558a29006a288c0e481cd145a0dec000803300de016431980b7034206640758257012900d662981ab099a044409486b1010e0a4403a816b04a100ae3f18667001e168406b838d049200ac1ff84010942069c0c681128063099c18f866701a500be0c98e3b008100965188a2f145210ac009c1c9039a28b41bd806f0b3a) (ReplayFast.packedGroup 4 0x255144a002c5db84c90006001c6478105052a28c40048d57000a369c5158001006638ac5168de709b228a46b5803b0c06314c1d284e507621514006807d07a6125c03b81e103c61aac358808702ba1f2c00c80e10052328c66781d8801b09c461f400b800628c40028a2b145200ec0038c8f0016166c3c880091aae35ac301883b09b236f46d38001145a00cc7158de7199e0c640068003000e323c27883b10d360b040738542801b1fd424b807703c2078c35580390d62021c0ae87cb01c200640648029096a026461f4009801200345db8c3f145a000c518837b000a28ac28787910b2214046d3800708ea1c4c4ff8417055e28a4079822902be003c517843707060262007c66f10760c9c09f8014801b00145158c3f053e28c4514803b18a609c42e24009979a28c45148005145600ec0038c8f199e00b2002c033010600240028a28801300045168007039204f2002c003000e323c0028a310076314c2788d57199e28b41bd8009001a004400782ad107635ac4ff83ff002627fc5188009001e0034516837b0611004e51781810ce230fc01083b1011a1fd439580130cde323c0c1802d0f4a173c5e68bcb0d2a1dcc1394013802600541158501000200cc51680070f22166c2dc80f30ae1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800041008806000080080000000000000000000004010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800041008806000080080000000000000000000004010000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800041008806000080080000000000000000000004010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 86, 175, 187, 205, 206, 215, 219, 228, 234, 251] 0x800041008806000080080000000000000000000004010000420100000000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
