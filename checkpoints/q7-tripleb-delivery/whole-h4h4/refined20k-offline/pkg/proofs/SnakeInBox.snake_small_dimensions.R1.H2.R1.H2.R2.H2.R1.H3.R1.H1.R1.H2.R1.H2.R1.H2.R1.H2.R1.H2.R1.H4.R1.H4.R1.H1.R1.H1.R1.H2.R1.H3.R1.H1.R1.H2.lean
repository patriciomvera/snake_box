import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0xba16c2681d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb0d5a2b2)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x106a0b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe9dcc252)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21b42682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xd0d9a244)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee15c1b817)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x131832)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11e80c)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x5702e)) (.fork (leaf 0x14624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf95eb25a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc31833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdf5b724c)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x13e2644b893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110619268)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf15db256)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141852))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd85a9248)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x1a228448889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d61b43584b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x120810)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x12222408809)) (.fork (leaf 0x15a2744688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xff5f725e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe45c124e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17a2ec5a8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x114e22442)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xc217c2781f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xb4d62234)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x112a23)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeddd4254)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd4da2246)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x15a29416825)) (.fork (leaf 0x11718f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1328b4)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1141df)) (.fork (leaf 0xf21a433849) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11f80e)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfc5f13e0)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12781e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13583a)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe619c31843) (leaf 0x126645274))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xbdd742e6)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x20238460881)) (.fork (leaf 0x1021f43a86d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf55e3258)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61d439863) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xdc5b124a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa25449815) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x10d613424)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x121892)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744680d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1025fd260)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe6dc638a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x117e2826c)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x760d419823) (leaf 0xb2d5e2ba)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021e434859) (leaf 0x1478de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12a824)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239464869)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd2d9e33a)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf616c1d81b)) (.fork (leaf 0x10d18f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x105e04406)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc357f2fc)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x73066)) (.fork (leaf 0x15224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1121ef)) (.fork (leaf 0x1e61ec39833) (leaf 0x144e82286))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe05b924c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023e440879)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b5))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11161b268)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe61ac33863) (leaf 0x125643274))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xbbd702de)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023fc778bf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12c8a8)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf61d439863) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12589a)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2644a893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10c611266)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xcad8e240)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1005f93f0)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe5dc4250)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba354668c5)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 7 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xbe16c2781f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb6d66234)) (leaf 0x1be27c4781f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x620bc1682b)) (.fork (leaf 0x1a224447889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21a433829) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc758723e)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x11620c05803)) (.fork (leaf 0x19623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12f8ae)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144858))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe2dbe37a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c5b897)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2043e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3546689d)) (.fork (leaf 0xe61ac31823) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbfd782ee)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x87)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf75e725a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdd5b324a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe16c2784b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10e615428)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xced96242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a2540e815)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1035ff260)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee19c2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be36c6b8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13783e)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646a899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xeadce252)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd1d9c244)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x105603262)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13c848))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc2d7e23c)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5d03a)) (.fork (leaf 0x18628c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12e8ac)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xf61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdfdb824c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xf61cc35863)) (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110e1a268)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021842c821) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x720d419825) (leaf 0xb9d6c236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0xf61cc3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf25dd256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d632c5586b)) (.fork (leaf 0xee1d439863) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd95ab248)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x16625449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x133836)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61bc3582b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc9d8c240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xffdf825e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x128820)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x115623444)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x139842))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xb5d64234)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8e9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee5d53a8)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd5da4246)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde19c17827)) (.fork (leaf 0x14224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10960b264)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1181df)) (.fork (leaf 0x1d21e434867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc658523e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfcdf23e2)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x146685286))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xe25bd24e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422644a889) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11361f26a)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1c61cc33863) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x11d88a)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x85)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d82a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf61dc39863) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2744c895) (leaf 0x15687c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10de14426)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xcdd94242)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xde13c1780f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x102dfe260)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe75c738c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11862926c)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xc217c2d84f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11a804)) (leaf 0x17e27c4b88f))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xecdd2254)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xde1ac2782f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x123896)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x11318f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x106e06262)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xe21a433829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc4581300)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfbdf025c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x114a27)) (.fork (leaf 0x1e61cc31833) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x111e1c268)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 21 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd619c31823) (leaf 0x125e44274))) (.fork (.fork (leaf 0x720d412815) (leaf 0xbcd722e2)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc70881)) (.fork (leaf 0x1021f43d86d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf45e1258)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xdbdb024a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1aa2744a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x10ce12422)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1d61ac3184b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xcbd9031e)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1308b0)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe65c5388)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11762726c)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xbe15c2781f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb7d68236)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x110a1f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021c437851) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x124898)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16224446889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1d61b435863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc7d8830e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14620c11803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfedf625e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe35bf37c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x4f01e)) (.fork (leaf 0x14622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12689c)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf61cc2d853)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1348b8)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xda1ac2682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x122814)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c0f817)) (.fork (leaf 0x10f18d) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x103e00260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1298a2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac728e3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a62d26e)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1742d81d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b875) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea5cd252)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a472869)) (.fork (leaf 0xfa1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd159b244)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4207c0e81b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1318b2)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11e88c)) (leaf 0x340380600a113826048020))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x5b036)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39863) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdf5b736c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110619430)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1be17c2781f) (leaf 0x13a844))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb956b236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0xf61cc3585b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf1ddc256)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d638c5586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd8daa248)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1a22c448889) (leaf 0x154878))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc35863) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x120890)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xff5f73ec)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe45c1380)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xb5563234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1141f7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148860))) (.fork (.fork (leaf 0xd212422809) (leaf 0xee5d5254)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac658ab)) (.fork (leaf 0xde19c2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd55a3246)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x12223c46889) (leaf 0x152874))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x108e0a264)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x116a2b)) (.fork (leaf 0xf21a433829) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11f88e)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfcdf225c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12789e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1422644b889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1358ba)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe619c31823) (leaf 0x126e46274))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x11d80a)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x5)) (.fork (leaf 0x1021f43a85d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf5de4258)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1e61d439853) (leaf 0x142854))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xde19c27847)) (.fork (leaf 0x16a2744c895) (leaf 0x185703604))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10de14266)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xcd593242)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xbe13c0f80f)) (.fork (leaf 0x19a2b44680d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1025fd3f8)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xee1cc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe75c7250)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x117e2844e)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 8 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b23544c859)) (.fork (leaf 0xc217c2d857) (leaf 0x11de34270))) (.fork (.fork (leaf 0x760d419813) (leaf 0xb355f2bc)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12a8a4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239454869)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x123816)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1422741081d)) (.fork (leaf 0x11018f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x106605262)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc3d802fe)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfb5ef3dc)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1131ef)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82502))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xe05b9370)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11161b434)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0xd619c31843) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbc5712e0)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x104a07) (leaf 0x14a864))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf3de0258)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xdb5af24a)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1722d41c835)) (.fork (leaf 0x16a2744a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10ce12266)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ec35863) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xcb58f240)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2b44888d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x130830)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14585a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da394668c5)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x116e2626c)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11b806)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x10ea1b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12b8a6)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x124818)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14224446889) (leaf 0x153876))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x109e0c416)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc758730c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x12620c09803)) (.fork (leaf 0x1962ac45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe35bf24e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394568a5)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11462126a)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3546685d)) (.fork (leaf 0xde1a433863) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc05792f0)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x4e01c)) (.fork (leaf 0x12622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xf7de825a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12681c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x1aa2744a815) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x134838)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43582d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcf597242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10e18d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1035ff3fc)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14685c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1378be)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235464859)) (.fork (leaf 0xc21742681d) (leaf 0x138840))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb255d2b8)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a859) (leaf 0x14785e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeb5cf252)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23a472869)) (.fork (leaf 0xe21bc3384f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd259d338)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x151872))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x105e04262)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc357f23c)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x6604c)) (.fork (leaf 0x13224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfadee25c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1101ef)) (.fork (leaf 0x1e61ec39853) (leaf 0x1438d6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdfdb836e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110e1a432)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10218428821) (leaf 0x124e42274))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc778df)) (.fork (leaf 0xf61cc2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12c828)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xd9dac248)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1338b6)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xca58d240)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xffdf83ee)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc39857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1288a0)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xb6565234)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd214424809) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd5da4346)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee19c1b827)) (.fork (leaf 0x16224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10960b414)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023846f8dd)) (.fork (leaf 0x1d21a433849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc6d8623e)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15623c45883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12f82e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe2dbe24e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c4f897)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe61ac31843) (leaf 0x13b846))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbf57723a)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12d8aa)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdcdb2362)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xa213c2684b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10e615266)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xe21b43582d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xce595242)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x102dfe3fa)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x118e2a26c)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xc217c2b84f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4561234)) (leaf 0x1be27c4b88f))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xfa1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xed5d3254)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd45a1246)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0d416825)) (.fork (leaf 0x11518f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x107607262)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1d21c434867) (leaf 0x12d653278))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc4d82302)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf03de)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1161ef)) (.fork (leaf 0x1e61cc29833) (leaf 0x145683504))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xe0dba372)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x111e1c436)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1c61ac33863) (leaf 0x125e44486))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xbd5732e4)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c470881)) (.fork (leaf 0x1021f43d83d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf4de2258)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc31853) (leaf 0x13f677282))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdbdb035e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10d613266)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x121812)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xda1341680d)) (.fork (leaf 0x15a2744680d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x101dfc260)) (leaf 0x38c3986b0ce19031c43046)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39857) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xe6dc6250)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x11762744c)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 23 3 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1be17c2b84f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023f47a8dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x149862))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf0dda256)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021c434851) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd7da8248)) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1a224446889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x10a60d418)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc8589310)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x18620c21803)) (.fork (leaf 0x15a2444688b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfedf63ea)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe3dc037e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac568ab)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc157b2f4)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x5602c)) (.fork (leaf 0x18622c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xf8dea25a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc31853) (leaf 0x14267d284))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdedb624c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x115195) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10fe18268)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1da1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x122894)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2444788b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x103e003fe)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe95cb252)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc728e3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14546d246ef906a21343c4881c83c307844a046e9841a0a4236ec37b13660dda286c5150a191b0616582988d7b13544a546bb927620d42fc46b986420c6c23d46b182de10f2354c1ff05311a7e14c89a905251a660ed89408bfb17f449d469789ea1342340c7ff0d011a3e417882712ad1a161d383a908f51a0e1d787e30d03200424e46018c0224ea33fc94309ea19f604c82488cf3047c09084868ce726ac375466989ee1342329c7b50f7211fa328c4d10c9f0e941d1847a875f1f7c1d787e288471064211864d8f66207a324c381070e121a323cdc51ba9156e2ad8c208c6b156c60f46338ab6307230dc55b1835185e2ad8c188a6314c459946138a622cc2308c531165d182e2988b2c8be714c459545438a862c922f2c543164517862a18b208bbf150c58f45dd8a862c722a4c549160d176e2a48b048bb3152458145d78a922c022eac54915fd174e2968af68a9b153455245d18a9a2a8a2e3c54d154116c62a68a9e8a7f14fc54245458a8a29d22d1c54514e5151e2a38a668a77151c532453394ae14cc29d8a488b4314cc522459f927219ca2cec9350cd1161e49c85868b0724e42c14579926a15e22bbc9350aed15d649a85748b3724f404f8599883a04422cbc39f08f51656244859386060dca2c7c4a50b5e1f042d34585822a24f22bdcc37060a30e22adcc15097a305a2acc6ff0e021c0c382849d0f561ebc4ab455783ae25022aac93d022200bc08b455380be25022a8c93f0d66273c358454f94fa16ec53f40a38ba2028c4a1454995f612e457e454396322c6c0b8c94102e225222a0cb0913222c2a29ecb35166e14de0d489408a632c9c2758b288a5f2b9c5728abb13162af2296caa90a5a152c2a68ae10a5e2a545528ab50a5a153429f8ae10a5e2b8c5648acb15762af45588aa30a9e2a4a297cad315a22a2c4bf8a8c8a5b15442a9854d154e152c54c85491512151453d85430a6214dc29e85410a5e14b46e98dd1141514b62968a188a5f14bc51345418a8228c229ec53d147d14de29b8a4e8a6314c452f45438a8629b22a9caa9157115462a6854b0a7e2b345678abb157a2aa455a8aa5152e153e5428a7d12f229fa299c5331466127c51a45338a6628da2a6ca9b09d22a722a5c53f0a922a1a29fc54b0a9a14fc29d853314b2296c5298a471492290c51b82af146915362a38a688a97151453b45498a92151c2a18a6a8a93151453c454794c21394531454594de129453845438a6214fc52e45318a6e14c452645378a7a14dc51e453d8a8214f451745418a82150c6e88dcf1411150e2968a168a8314bc512453f8a6214ec52545318a6e14c451d45378a7a14dc516453d8a7a14fc6e78dcd140d14fe2968a148a7b14bc511453b8a6214cc51c45318a6e14c451545378a6e14ec6e68dcb140914ee2968a128a6f14bc51045338a6228a429985371b92371c50045378a5a283a299c52f143914c629885331b96372450145338a5a2842298ca1f0a5f24dc50d452d92662832295c009139a002a28fc0091396002a28ac0091392002a283c009138e002a282c0091382002a281c009135e002a278c00512ce001a275c00512ca001a274c00512c6001a272c00512c2001a25ec00112be000a25cc00112ba000a252c00112b6000a24fc00112b2000a24ec939126a254a243c9371266254223fc9351272253a23dc933126e2532238c00b12620022237c00b125e0022232c00b125a0022230c92b001510be493800a884f248c00544259232002a210c9150015104646a800a87c3234c00543d791a2002a1e7c85b00150f2e42c800a876b1e0400343b38efe001a1d8c77d000d0ebe3bd8006875b1de400343ab8e9e002a1c9c685000d0e463418006871f1a0400343718cfe001a1b6c679000d0d9632880028673193c00143378c92000a192c64700050c662ef8006862f176c00343158bb2001a189c5d7000d0c462ea8006861f174c003430d8b46001a185c59f000d0c262ce8006860f166c00342e98b32001a172c597000d0b7e2ca800685af164c00342d58ab2000a15ec55700050ac62aa8002855f154c001427d800e15440024263800e153c0024261800e15340024247800e152c002422d800e15240024227800e151c00242258006151400042078006150c00041d38006150400041c1800614fc000419f800614f4000418b800614ec00041898a6600220c3c5070011060e212800882fb0c64002417b862e00120bcc315000905d6189800482e70c44002415f861e00120aec30d0009056e185800482b30c240024143860e00120a0c2e9000104fe0c48004827b061c002412b83060012081c17d000903fe0bd800481df05e400240ed8286000205dc141000102e609e8000816f02ec00240b581720012059c0b7000902c605a8004815f02cc00240ad81620012055c0af000902a60568004811b02ac002407f8152001203ec07f000101ee03e800080f301ec000407780f20002038c077000101ae038800480d301ac002406580d20012017c065000900b60178000805700b4000402980520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x235460745a38c36168c4998bfe8b47235460645a18b4218442a38b110bc1168629e8b3c8a9f153c30585df0bae2c3a2a7c53d167514ee2d886410a9e168c29d85a111ad15be2b7804b127526a667e883319f51e5e3cb89428ca3252c279865081031294043808092572524279892a892b1254456485b897a216a4d1c4a5017e02640404857893e215a3a8c4b90ea1266e252809d01011ed625287b4932312e40d0816b0299263615186a893170f144da83c692ff1b342c7497d816201fc1e145fb811a02d41e144d9927617ec4e9860083770a444cd8294837324fc0dc898f037513564a584d9137a135226dc94b09b626a426a475b89b2252a268c4d1129510f621e89488df71bec4a146f98df2250a29ac4bd0eb5147e28f853481ef03dc49d45f98bf224ea4bcc5fb1275167e0b8859e85db12f417647a18f42251a4b6c4b9029925ae252808081e303c449d40fb81f624ea079c0f3127503d607a893a81f303e449d435986b2251a4b4c49f0065259e0ee894086af0d5c4a34965887e2522223c4471291111622289488887110c4a444a18a0e12820ecc1d9128106fe0df893e924306e449f407589ca01d20dec1bd127d19c60b889390ce1238e25c8654849b09344a1424f849e250a16dc50305b51e7e128894286c30d844a3435f86be251a3cdc35b128d1ace359893e8f331e644a346ad8d5a24fa312c79b128d188e28f89208c431e7c4a34113822624f2088c1111279134e269894a8c3f188449e461d894a169a2ecc6251279171e30e893c8ae7188c49e45398c3e24f2295c52b0a71112e225845112a9013645f84e310ed012e026804b128e15cc49f45478bb2151c5778af115ce2b9429788e30a8e2bbc2978ae515ce2bc43188ad30b8d238e49d812715a2171e56b85c68a8f238c4b2896711c62aa42a38ac3155616c4320854f0b4614ec46b85a1148225b4521496791c62af42e349659576171e56085c692c707fc163829a836f06dc49f4961865e0cd423d495f929213e44a4816f0a91257649d87270b7217f24adc81913de207a08bc1171279235e46b8a54914b22946cc4959914a365a471c8e315b9153e2a78a808c83190454749539286027c168824892a31da441d87de8f3b1e744a3438999160e24646470797761c1c5de480399b2200c66d494f909224f24a6c94706b2057c1ad49458f260cc440d493397f60b245fc493197922f2c5dd8bbd175e26b45d3492f8142027437ac6f512850d761ae8946925b24ec079898301e124ae1818446925305bc2224927928e24961b0896b06b9248e06c85270535077e0ef8940923f0b243a08941127a124c02f855692331a3c40f47bb8f761a5e34b894a922b24ec07d896b01ed2436246819308e5240e3c6874b8aca1e6a167c6890d2211fa164c2c9059e250c3a5893c91e70aa414848f185520a4438bc223044211ea333c5cf0c39174e38b894a8abb24fc0ab82b3036d152e349869508fd110622089488a93124c3fb4543893e15720abc1570cce24fa2a0c7c10f7a11fa08dc93d0b0a25f408d453f99160e546464531903a27d440c452d8a8223c429885430a8a2c5c2a4852d155214fc55885d30a5e2b12296c5d30a5e152c5648adf0a5a2be2478c53d168115065aa8b5311e22d0c2a08b4491e3151458985e50c26176e29e8b3e8a8b176c47888e315be15142a58aca91e32bd44718adb15a22b4c5798ae7131a2b92471c545158e171e55485478a662ab22a2c5330a7e2aca299c5c711c623c42a2854711ae14ca478c54f1505238e3208a9091af2504529806114a1235660385031811234e62284f1188d2346629879318a9230e683841f1a1122f645e8d6b118235a245ec947117a35a44618d6a917b24fc6b484851ad522966ca84e31b2517466da851f1b6d15366de852b1b7d152e29f8ab70a9a19042a58a948a7f1744452854f0a7d22963208a928a9f29f42a7893b011629fa451c089113f20c449d42498492250a44bc16503ca077a442c94103d2014c34c4273977609cc5de464195160284546463f95ca2b9c320863f09390a9e5f382a717d122064a3878b106a158c3cd41db9282075c07781da90b70bf419782ec90b30ed424e48578ac21572426cd4d089e353a423c87b13da21f2421c9430f2e210604b84868b2f0e6c2cb425384a6250a41fc07f015208fa406c0b7016208fa26bc4d712952026324848700aa1b72402c3bf02b60f123fbc30308791fc642f886108fd1abe357893e89c7138c4a547ef927a187c18787eb8c561272395c7270e4a1cac49d893f009203d22ffc5ff12751f9649f81930f9f24fc0aa81e503791ed610180808f63031c065847a8f5f10e421b847a8f5b107c1be47a98f521ec424e47ab8fc627b43f2430f927a187c187861c8f2f092412780ff0f2b096c2434781900e202c24e477f847e25dc121477d85961dee0c7869e8ef3111c4ca84408edb1e1423f475996e22e1a3abcbbb04be2ef208cc11912791d5624983788ea3197432a474f9afa141c6bf40a3823624f2050c0a1014624f23a3ccaf1985141668985051a291c6e6cf871a8e6724f416581148e6310a426846fd8dfa250a391c48d06ed145628a8da88e3714546d347198f121e6a38bc4db134a134238ac94707620ed43cc47138526268c1474371927e1abc1b886ac8def149c37745159b46) (ReplayFast.packedGroup 6 0x22aa205c40b07f11df6061877c8eab0c0c3aa4ac592fa17ec07d4ac38142173c1e14ac1883e21241e44abf95ce049c5724ab98606104c1e44ab7807a25a23b2c61f05be171a317c947093a29043b283b50f4118b6316862f12ad2ad62dc87de93a7274c3f34ab38b9218723cec1a705961c4a1d6c79d075a1892558c94100ba2504249816f034a155a557c2ff05d92ab60208968812302440414aab871a121a553cb6b03ee2db2552cbbb0e162ef22a7cb770a672d642d1452f8a6614bc2a74aa396b216844a08b7916f607b45b08b430a8d2a862e8804b0a752a7e6358c7e8d6f2dac35b8b6c953b35344458d4e80d303dc03480f283db2dac0f68b6c953733641ed8cda953334bc6a04a9797222e623c0c30309e60f2232bc2cf0cad1c365dd870d17790c6666c878119b50c4e18c83130fc504ce0998486952b22ec4544a938fce0c543ef4a918ed222dc2b5421786660cb423d4215842a085c23d4a8f8412082c23d470580a6076232bc65711c51bfe37f8704951b010c2434a8b95ce2b9409bc131026e121a544c93d05960442382c70512ad2a1e65f896b99a2338a041c08312d52a16611876b184928d602e8a3486131ab418486b295070b3c4544a819a6629fe6a28d5494fb35cc24b8d7494f7287431a851512b229e62ed871b0c251df6154877c94ef1c0c24e4a75859a2552357cb99175d15ae43b838f10fd0c362b5879d061a1aba539c947116e29c63b4830b8c4a0c2c3d04a6f8ed224143ef4a6d928e15b445f862494d724ec2dc87350bf10a7e14f82bf0d3d01363b48665009929a64a184f902de254a2d9c93b0c5216cc2fe4a67920a2542532c0c9019a11ea531c0c9019a28aa51dc2191475298649d8043026e03d252fc42112ad297649f894d1452248252dc94b09c6081426b4a59928609640b1825294af028404f85c694ab1a2c343847e94a7252c21ac435129129462e98a4f89e62522526c153149705ac4b64a4982a606344b64a479286096c04b824c937f16bc48289be948b1a1c3a849bf8ed226fa521c93b0b6a18a42fe4a4190fe21f43b2866309390ec643e83b110ed28fe3928a3d8d1a1c7251dc0cf144916ee2dd893a9473011c0dc425392861e7c4c08252946f0b041698954946b00f4066819112d128ce18082ec817703b405d84d094631c7410c8a2f8e82250a516c93b0566021c0794a2b886610c423d4a2983ca07a42434a2781b210541fc4a25858a0aa40c7829a8ef31de44a447b5813a021c3da4a23927e0acc0a981b6944300fc0d58968943f20cc4168831128e24ec23e80490f3527266728ccd138332cc65d49bf905a1f7a4dcccb7199d26d66338c7a91ab319c64048d191aa23424d7cbc117ad26ae5e08bdc9267213c5d5491b972a2eaa46bcb95176117ce2f98b868a7b14f45b1461796922d8a2efc53d16b9168e5a48b5c8af715ec4e08ca88af715ec4df8c928af715ec4998c7c8af715ec2d185df0c2e30aa2bdc57b18d1168e46385a313722fba463c8bd136a2f6245ec8a5135e2f0a452c84f13562eb2427c84f11ae2e5a427c5f3117a2e222f9c5dd0be62dca2eec53d0bba2d7a29ec5d50a7a2d2a019c00f001a127c02d86b900651d3e20f884e8b1b23342c64677922219da33ac91d118d191e48e86748b1724742c5464592361912299c5331391153e2998ad70a9e1d3c57645d58a6617543238ad88c8319044524a1d9186229250dcd4b1ab528666a48d5a942f352c6ac4a159a923562509cd291a7128466948d36941f33dc3194a0d99aa33a2505ccd719cd282666a8ce6940f32bc6624a0599623312501cc87193928066448c9e93df184463948d391a631d22adcbe30ab527b65f2855a93cb2ee45e649e1976e2f324eecbb9179d27365c78ba08a5b14b45bf49cb8a5a2df24e4cad70ba914ce4e48533155d27265558ac28a9b36b42a646139b5615322f2cdad1b61176e6d58db08a8b15145b345a18a8a2d92296c5450a5a2da22a3c5a1169915164e485db0c2617942a38545162927262d08b50938f16845a7454d9b5e153228acda10a2922966c788a492b3362c4ac46419ace1902461cd650c8118d66b086348c673414319461b9a06186a282cd010a0a230c68645058a0a34624e0cc8f137f31e4499c57b18c91846619861091a730d4308460b9862182a2f0cc2d0bc1234661485de8af7185c46888d3184e15ec61d48d391a63122468c8d118ad156e5fb855a8baf2fd42eb45b197e216c246acbed0b45185e4dc861711aa2fac4998bfc91ab235460549b997aa26d65df89af975226ae5c988d7970a22f65b785f396b6177629e8b468bab2bac2a7453d8e9e14f42f985dd161a2ba42ea453d8a7a2ce23a7cad50c8f2aac55f453b948614ea2e8ca410a751536323854d0ba236ea2a6c54d1b85191e323874f0ba236e23a7c54d1b8119063208d7b117a35c2320c74f1b0918d631a8d79117a35ba31ac74f1b0518ce31988c31a2118ce2828d1c8c37186c4618d0e8c37141468d46118c22186c2bd8c428c37234c628461191a2317a305c60b0c2215ec620461191a6313a305c8d118b917862f0860b0af630fa305c8d3189917864688c5a8bbf177c2f0857b187917864698c4a8bbf234462c455b8ab6177c4998c048bbf235460945d78c6a175c4998c028baf235460845b18c6616c44998c008b63))) (q (q (ReplayFast.packedGroup 6 0x9ec151893b04ea26f43e18bf7137a14943c48947071231dc63184c5095612dc3c8878f01462f4c5c0827b05422d0c55482a315761f0c49d82751aba366c6758d8917d60a9c5c88aa3171a2e7444f85d51656185c2a78b8b17322ed44988bdf0bae182c6378c8319322c344e689e50ab627bc50187c3194632b45028d2b083e21246638a9b141232cc4e38cbf164a33446718cf316462c7c699883f164214146778cdf199a32ec6558c9518fe31ac2f085b117b62f145d788d7174a2bfc04b8bf497ef16145f64bf5823a2b4213dc789128e2f9413d8bf3898a12ac25b80b100fe2fc45e8c41f17a12fc64de8bef8f862faa13dc9bd0f12251c5f287c304f62fb620f8beb9062207a13dc7331281028e0108019051a0a0c13d80ad17ca01fc3cb8b030e8224f408b8973014501fe03f80a904812f9649d808912292f8e3c8878f15bd2f7666f8b2119de14125e1cb23163e34cc41f8b210a0a2f0c6774a1b98ee34ac44f8b0d054e2e444168a1a97b331dc6958aa9113e2c341538b91194633ac4ad881f1437251c6318831071231bc55e8a0319062bfc3a388d714122f144e38bdb164a16c42f08c6b14352f5e137826712a92f564418d4e928b0c7c5c4894483f32dac0fc8b6c825304a4318893c8e6724f402f8732816302c405b8240815b02b4059824096071a34396871d15bf1b6436b847e87230e4424e4a1b9a5631dc579838918fe32b464a8cbf1956334465d8ce3199a33cc66f8b2319de2c7c2828d33164220fa44fc021003e2b9c5728a8b025224ec584893c907f34ac6978d471436287428a8adf0e3625645818b26901b1f0c5b4423f913e107c26284ab101a20fc25b8bd7047a08fc0598bd497af131405684ab015e090c44f841f101a20fc25b8bd584ee09d408b8bd190922f3e1e08bcd860625225e5c9010c45227e4de87c3103e228c26284ab047a26f43e1881f0546227a5e1ccdf196626e25e0c7f1177f1d8429a43b7876e331a5dcc78f0a951db63c5876c976f252c26989bb0eb506f649f81bf12de06f25d8c7c908fe2eb63c7881896632cc4554852f15a62b4458480c315761752598c93b157a2aa45984bab8b561b1c5b84ba98cca22e443b4ba182f2121a5cbc943174a1c1c5d78bc4960324fc2b68b00972b24ec55e8b3097272c9c58f8a80912f225c4a04b89905a251a3cac2590f292e1e49d8049056603c20aec43d02ba111226ac94b09ea081426a47c98f921f3423f4b718f9a173430e41ad835a0034195803f16e124c65e58931174a2eba5c2c31f0b292dfe14b8985051d2df61bc89b106ed2dce2158a3296e311ec3d88968954b2a94386849c96df11544aa4b699062206a5b3cbd3051907f649f82a9124107ee0fd81fd12a92d9605f80c108f52d8e58f8d3296bf16d424e4b5d88ae25224c1c1111306044a5adc15710e92d561e289b107852d4e3a086f496a31c9c2dc85f88b77022c2dd4b4f927e11f45a44b4d959213942434b4b89ca0f542434b49809206da5a3c16b087924960b9817912492d064a1879f12f6093259fc94112ce25c40ef4b3d916e18ba59dc045090d2ce616885568aab1614046811087672ce42aa8805090d0c2e3d0830b0766127259cc93d023e025408b4b3781e602b407a46699296086433449d5883a027c1df47eb8c521faa29cc93d0a7227542b94125906a2072091c123024a255259ac17d090d2cce49f866511721ab2598c52f0baa2afc56843dd9066107c1ee8822965f25040b281e512cd2b76275849c93a7274c3f04a7b8ba2351c50d8b0314f529f653e8adc8a8f29f45ac8941127e2d140f6854716c22dd2551ca7d15452cb62e88a7a938f26a4507450593521412468ca7d138d22f654288d08bc32a142f0453b94fa14ec45e8bdc8c172a1430549ef950a27ba2d0ca7d0b412cae53e85468a7b14ec53e853c8a8b29f42a2457b94fa2a1429d857a926729f429d8932914b29f429d88a48bbf14ec53e85de918f29f429d88c6965314ec53e88bd17ad17ce53e853b0be5177653e853b0bb9175653e853b0ba914be53e853b0a5d213e53e853b109e2ec24e6c52d139928762e88a1c8c8317443204b278ba218d2550caa114252c965508a10964726a430d4633935233e43194b219542349258fcaa11a4d2c760b6896c96370c041df4b198342069423d4b1782de1e7a58ac75717912c4e45988b512ad2c4620f8849161f0c0c1df4ab590622ad2586cbbb04e22ef2191c323065211ea585c2a303752c26573863115c92c1e0ab866504892c1616282969607355c69e8d4096031cd43564aff8a7629f45ac85f2904320cc200882095fb0e0c1c2895495f7192417c837c95f31e2c57bc82d103525de49d80f512ee03e22afc57f0abe150a57ac941058a05bc0ef4af398ee326464d8af1871231fc6308c6a95df033c151852703752bb622c894895d7107c1b94ae9916e22ba571c1530489272e3b088768a5b29f44e58ae316ae2b8456e852c95c716842964ae183da2d0a550cd1f14a6348253ecb0902ae2c2a2e8c94914fa250229dcaa10a7615bc2e84aa1927e2b8429d8aa1127615c42e84ae1928e1744027853a95bf36cc2a64add8a8e151256dc08d00fe03da56cc94906062b5e244843c95ab066c55b4acf8b6e2b3640587dc8a9315244a44acb98ee31fa564c88b11121272563c4970916) (ReplayFast.packedGroup 6 0x2b45f24bf5811203f25f9c943058e093c07f824897e3040c2234aa194fa168a341cb5f0d051ffe3ff8aa097db097412b895492e70df44b983788f53322c3d48c8c97d3124c02f837297cf24ec1518bd99276047c5f24bd797ae238a358c6b112912f5e0b889411292124c21e46b189261ac25e8c485117224fa1d6c93b075a273c5214bcf97d20adc5f345458a8a2f0e5ac8b609783328c3e18ca0945f18dc31c849c8e270b2414d871303fe28ba5c4c5cf0ec92dee1fc840307fa255217ac2f505d92cce49f872516651ac64a484f50d612de602f841906e52dc60f581e712a92dbe2d6861c96cf004c0078949145613d40b6844096af14a40d3829a964b33446a28ce3098a2d8a58fcb450c2e24fc5ba8b7703da2d5c2d14ad58a822da255bc7410c3d2a8e15187b105212a863b389d29507070454143ad954224ea188c31107592a862da86290bfd2a0e167885693cb2eec1368bbc930f0a444c38296886b252427984350a91277645c8a82935b27944ee8bbb177a2ecc5d389ad17492a163c888a8862325e418885f890f70a8c106829a884b21dc212887a89ab138c26a4a7d95a229b6554852e8bc318cc53645b18b6217822d0c5a116f115162a28b7a94db2c7c5504611963e34d2305c60b150a184463a4a4d8c1631c2518c60b18dd0ede06d83b68937126c4a042b7856e24fc15d873912751b46368868d0e4a28c21ddc015077528ee1038bc09437294c5284a0588262fb24dec5271475263e36685af0c3925c60c68a4c86570cac51049039206251a494c94909ea24a2492c925128d21366a68d4f109a2dba469c0cb15a910fe4a4815902f610fa343c6cb0cb61a1c471461791a2185a451c2c90e821a7a115c6c7045520fe3c8878f08fd044e49e8119130e044a2bdc769116e18922a7c769120a1fa228cc429129114363b48946898b33cc59144b780ba25a2255c4830a3d0eee5158aae876f037423d43ad875a1272153c93f0ac22cca13fc65f11c509ee4a5852709ad09de106823f85460902115c5af16e106c620c83f8822f034406a847a821715bc31241058ed229b2051c93d022e25c408c405b938e2c92012c941047e028c49f81530c9e26f43e1810b10361e4c051893f00ba064402d84c5014626f449f823f0f86042c40f84ab131e02c403f84b7004a03045e8893c804b26f40858abb004a06c202dcaad04ed00961c482a716ce2c345c884c5170226f444f80a3127e2d1411f81530f86042c40d879300b607b45ba8b8b17322d6455485d50b461d6446b8bc517b616c42f08c7704562e345ce8bb512622f7c2eb860b18e2320c57989cd13ca27b44698a01194632b450280250322207c02e841f0956263c058807f015a055c6758d89096e1e246318c6b18fe325465581051aba1e4c49f84b709561464287872308be228444a83850706248442381e712aa09bc2868455129104166958a9b1982282c4e38b25083e227c58682a71722366c5e88105127a2b4c089857b05a22e9213bc9bd021606c60d8894684eb1e244a3405b96562aa45b0861716ae14bc2ea8ad11576193c02d80c103222ada115cb4514fa2cac49f8b7916f607b45ab8b6083631f0c094c7891035042e26284ab047e028c49f898f015a20cc4518831170e2e22051c9bd0f8612dc26284ab0146206420f810b17ee26f43e180a31032107c26284b7095604a2085c10b02532034424893b054601fc0588bce8217042c13b82750aa9042e056807f022609fc08c41059a5609ea051c0210032131425b84ab014602d404680ad054609d449d87970252042c5fb8bd1020a018429c410b937a131425580a3015a1f0c151893b04ea09dc08589bd098a12ac25b80a3015a1f0c151893b011a02d45e88bea821715545f6406180c22502051c4c5095612dc29289bd0f221e3c3c4894701462f4c63187931aba14742898aa9047e2c341538b81172227343e18ca31b3633ac6c4822b04ee2cc403f80b111a22a8c66c8b8d173a27942ad89ef03622fdc11589bd0a4a1e244a38c63098a12ac25b87910f1e028c5e982a7161a2e045c889cd16622a8c5c68b9d13ca156c4f7827701623364468807f0f26357428e85131552227c3e18d9b1b12042c56883b704ee2fca1dbc93b157a022429e824104b609bc1338ba515fa2ecc5e48bdf0bae182c5e8881f10662e1c5a1854f171632cc5cc8bd9198e0edc1dd837d12ea25020d8c83f1436251c058807f0f8606cc0d88bd1103e20cc451879b04820e141c18bd694372d0c5f986170a9e24ec5c5808901862e641208ad1176a24c4137826717be2bf42eb860b17a2207c6598a1b198e0edc1dd837a907f1314255827700fe09fc49e81130186107c5f8893a84f732f46698ce319e62f0a115c4c5095612dc29289bd0f221e3c3c4894701462f4c1c48c631aba08fc6c4827b054208ac151827516862aec5fa883f137a1f0c13d82a312762fd45fb8b2190922faa41fca9b1a5633ac3e18ca318ee0a9c5c88b8115462e345ce8aa9113e175459586170a9e2e2c5cc8bb512622f7c2eb860b18de320c64c8cad196632fc58689cd13ca156c4f78a03140a282c4e38b251b36331c6688ce319e62c8c58f8d33107e2c842828cef19be333465d8cab192a31fc63585e10b622f6c5e28baf11ae2e9457f809715a2095402d80b90c9d2fde49e855297eb)) (q (ReplayFast.packedGroup 6 0x1e7a1a5c34906953406680893e9ab72f144d545b19ab630ca29dc53b0b612d465a8893a9ae722dc3b488769ae3212440f49d7909232ba3f7c93d0fd6275c3f74a7f942a29fa6b7c75911ad35b6416878910452ffe4188bfe9ad70c6c6674a8798de2a1c2624d179a2e34b22a3c54717152c7e58f8b8a992f325c6384d17916e1a4c34a8c291a2d32d62938cb49ab7356c5e2436388020d8a28fc3030a3d35a605b83c09acf107468d4d6583a62b52634c0d518d1358e165829a9ac313ac5fe4d5f8c5a09c2686cd0d1279356e3838ba69aa3354445e4d5989e228ba6a9c1bf1831260e4c1893c80ef01dc0794cb588260c7465a458780c2161a6a8ccfb135d323e64785f89a97139c35e4d4994fa14bc3be8aba9a872d1449f8d0b92822d640f68d0a82772b9c09d8ae49a7f2a3c14d4c01972e300268bc7f1115d04a6416812887a3336466d83d107b225525c0c94b09e62e025efc20d086610c468b4bcf858a2f3a53dcce31976131466685e117ba29ea51ccbdf0bad07ee49f81fb1472320269ccd4d1806353a15ac51107fe0ad269bc54b0fe222b2698c4f308f6193c58d4b7596ea2e2a696c8ab13fa229a613c597184d2e3e5478b8e9a531ae46894d2389be137268ecb4b17b9346e1d28d049a3302541ed83c09a2f0edc1484c25874a309268ac09704a91b1e2d786c69a27193c1dd847a9a2332546384d0f809207f2686c2d10b35342e2d187589a1302a405b8b549a0f012c02486248d8f1b1c55941fb99b2336c64083d907a207ea682c09b077d340e36c8c7a9a03054c62e4cff8eb22e6a67ec93d15a22c244274cfb8eb2246a56eccd919b62a6c56e4cf998da31fa56ec80b15b933de63f8ccd19df32546388cba99db1da46114ce78b6a202c3f44c5d927e0a840c781bc97b709b42788aa4972f2e6c5d28b97175e3172420c3c9078a0bdc4204b3597b616c2402c3c901562cd2042c09d13362014042848699ab2aec49d893d15a22c24499496f92de251a667c2fd05d9332e27384df09ad147e0558648856b0ad428f496f86c225bc1af48c7918e22f2596ca1516c629fe53f8b2c99130a841068c88998b35346328d4e96e70e8c5b94cc3812a028a099c12d02650b0e16185849973162c2be485b90b611ea019c03f006532d61ce8401019e0fe24c1c09f130532c615c84090a3d258e06182a312c532be4168789104932a623f8ca58b96263a651c769116e241443b4ca187123182513c39d0802289a64fc6c50d8e11fa64eca591085159e2b3862b09b10dc649f856d11760dc22e6c6d90b99324e1ce880c991f0c1c2fe4b6f929613cc519871709a117362e68b6e99130b2c491434b869606e253bc5b914ed321e41c87690c49320654d848718fb33641ea8cda9697336466d8a9b16960c6263dc5ad156531e62da8acc98eb2fb4129426d977609b45de49d793ae17625ffc83f174721244124b8f82a625b25c0c39d0ba52c86274849c956b1d8455a485b8c9e216a4acc9590e352bfe3d98b2094f724c43088bff14f52aa65c08aa915fd2cb64988b2c8a772aa45c0853a940f2f04503474797821d1a29ecaa90a7924ce5548b81126522965548b811149177e55485de918f2aa45c088c696532aa45c08b288be72aa45c085f28bbb2aa42ee475997021d62427cb811552213a4e6cb81139914b65c0852d171e2e8a639c9310a291c6e498871a98e32f046554b8d97022e325c5cb81171531be5e08cac94ef20e453747018e0229da634c0410065319e3ab8ba498cb300c2748ac898bf252c2e982110c9d2d6e0ab887913fa2d6a62ecbc71722246a629c0cb018e0a141468c531295316e45c868d1151316645b89471693230445c8b49127d315e5c08aa90bbe1d6457085f284d309a44aa49ab935616c262ac8c11151314e515894118a31944627c16b09e61522626c41f10920f02625c61f0b9220fa624c947090e1924177835e988f11dc49f4c45827e121a621c74118831b0c51f4c3f816a01ac5d04c3d883614aa0b0c13d025606fa0a7c161029e25b261dc4f3129524c64a48d9b09f63672300cbb5126109c62fe89d10c0109b6138826d090d2e0e0ca894097032e041078b82962b250c5d38bb3162930e65b18d448adf26bc45e404f8ade013c49f4c37878e26041e44c35858e067415480c30a4a0a6a5cacaa9127a2b4c55f85dc8a5f2aa42978b9498672e6c5d78c00986320b4617c541103530b65188c82985720e42dc87dc98531e1c3c6847e984f11ec612c09d077d308e45b887e8bab1b2c366847e84cf19241338afc8a5f17542978b0915a5308617b841b06f9307e4a48a2b06062d1a60eca2b1321306e34988e29833055c43b4add87aa201c56e4bd18b622f145ed4bcf85421aa22d8cbcf0b6122f65e788bc8baf2f3c2eb49ed979e27b22adcbcf0ab52b7656e8486918323045e8894685e70bcc1764c1781ae01644b44c1592920c0c49581030879304e20f8ac101562e821c9c3b107261272608c07900f60922607c07900fa0efa055c3c901560efa606c7270e39302e430827e9813084c1d2809b0101301e4018cc6952f2f244988707152d301649e805f0235300e5ae8aed090d1afe5b586bf16d930063ab8bc497ff34ac6974b4d95da2d321c8c30907221aca28fc4e10a3d2ff66458c8d0a7e2aaa5fdc4f109392d365ae8b4c97f3) (ReplayFast.packedGroup 6 0x156219ac94b0a32216c19a894b1b8538064a388bf0c4937de20e85949557021c07d4395872a2aaa5d1c7b3174537d61bb815906e535de3a08d7690b7216c4a5487380ba11ea436cd4f10da21ca6f3c93b0566359242dc52510b5376604e8dcc94a30e046fa485b94a2216c6e2c93d00be10745c2894890b7216c28c4b738e8e282242dc85b12761a34396895f16e6250c3a088311b821c745f1881c96e725246ec485b8a4a216c4a18b731b5710dc21c8df696e7216c56cc95f1285216e42d8a45927a19ca42dc5191b82149428c8a511b8a06b45288cb4835b14c424689491b7213cc5b98ad902e222843c7879115be29146d5883f03aa12940d6885a9963104c1ce8de68a1f143c6584dff883e10642984dfd88021a146cd426587020e1c1324dfb85f20e041bf4a51928e29446fcc93b0f120412528ca51129537465b881de94a329442468bcd0a4627146e84bcd927a2f3402f841d06e529464a585191bf2251c09487c314a132a63d98ca89bf3252c28c894b128e20b43b48dc5021712341ce8ccf1bf224f405f8db9021537e61ce8413128e12344a4892b1bc20c0c27989d7100a015c1b949d78f66275a359c7250cca1aca6fbc1a70f620b1443d4a758b6e1baa135c2bf14e909961358264929f017c4a74df585ee0df2186c30d128d21ce6a78cc510e60c22538ca71128d04164a38839020a251a178c94315be0bc26f9c2f9090d0e461c8887c9b8b37144a54df18e5a1c726f7c1a70a5211ca6f6c1f3090d07c60ba81f09bd7015c1bb478b825e04d4243444f88aa113c4aa41f1828625920f7c1f103de25523a5c9470f161d2a6f4c4870c92015c1bf4de794ca10041fc4ca99092256a329c653195109be081813d167d09ae137826b090d042e4a3847b0f1222ec0d5810b182d37960b1825492e308444b84de38a662b845ba4de1929213cc60a4983927a017c168898297ab2f546a64ddf842602026eec08901f5376e41f88249bb310a45c0490392061fc20afc14302be0de26e2cdc50a31157e2af847e9b8b37142918b811291375e6658afc9bab25242798ad89b8b371428c4dd380c22df26e2cdc50f8614945284dd1928e37446e0c48d083e37026e8c7890a6137064a48dc10b2937166e2851889df13bc61e4dcf80c2017c2e34dc5928a37126e4c2b70e5a03ca6e2cdc51b921494246895b128e069c239834316f92a1e5188a869b9b250c27a816f0491372e4a184f5162d37266e2841f1b8f16544a44dc580ba370e246894909e62e2c6c185249b83252402e805709e60c0c5c58c150f5a193c6094dbf8286057c3d6490d88fa2432658c479196114ce30b85330c7536f632e88769b771d043334dab834e36aa2c2c93d03b61612339c525018619ca6dcc94909e62e2a6dbc14302be0dfa4c1c93d083a260a6dac845123136ce02b838716f936c620983f88ce7069c165887a84ff241432f827f0b721c9c0b886730f3d2f165e285d69b5f246c2978d429a97137c6a54a8799062a1a65cccb90b0d25e611686630c2515a649d85690c5625e26d6c049080203d2552cc6d154936ae3d8887a9b5325042498948972b24ec55e8b949857103c5b849f393e630aa64ccc99140d335655d893b127a2b4466a8b090ade1c1c33f4da783ca06f2687cd0f127d189628686248f471da43d14b4f927e0acc5a74bdf80e203ca3b1c52705422f7a341c7630d05288e024819714451d8e3b189d29b4b2a3c5514cf798d633da552cc7f19dd179655284e504d917162e286fc8a9b17942a64da38f1222aa205c7171ac50ff61fe840a9b4317242e34d9f8bae182a1b1c04906c53676549830b0fcd358e0618d629b3703140d84d91949a320a6c6c04303712a1e64c8a869ac335843d449d993b21bf25dbc65f10ed1c062718bb68c271b0c38086ea89a7138c26945db8bb6184a612c4f7184936162d687de9b0713cc62f86509b03270c2694229856608a44964d638552063c6b14d7f94da168a6becc990c79325e1ce8c969af7063c58244ab89c210242554d7995a62bfc55e4a7b990632645038a0914f53596024840101e5196643086d70cb219bc60d4cbf8d86303264bc4f309a132260c78c8894f731fc31e8d1119a229ea639cc611839299e07d80f50b76299a637cb911732235c6004c1f99a6338a60ec8d51653325c63b89b48cff2e44133c8a50ade319c594426584ce099457e427392860b4433f426997762ef4139826897c335345a68d4e971b045c3d8893d15fe24ea5c5c013001e307a5bbc221002630724f6c18b1ac906b6008800f0359182e4f6860a8ab7156c30549ef93da27ba52fc55b13dd179663985e48bb731cc2ed4a0798de281a520cc6f198118f66378cbe8b4316845c645458a8a2e322ebcbe10bad18ee5bb8b8a8c7313ec4a446378c7a18dc31c863b14be2902609c8491825289e2938a269997332c4a545678ace24ea61ac219186931a655b893c9507062c5414c09838228ea363c01107750ad63e086c68183120c15a4033818200ca05fc0bf1811160e03085828b3b055c2ce45b18b622e5a619cc33172d2d4e0cd8c688587010c09081e900a601d2091c93d02460b0c4aa49a3810e268a33ccae715ca356454542f19286173c5a942ed85e20bb22c2c6790b0920f641e8bca831b06440c6847a96532ca445e4d778d861c726bac2490152)))) (q (q (ReplayFast.packedGroup 6 0x15142968de3173e26b45688e59173618044f7894719d625246c48b59128224fc5a281ed19fa30042eb8a3118ee124c1c48885112e280c6408e7f18d632cc53d4e7f92762c2455d82b10a75399e4a082850502250c5588e669cf71f04681453b96b2250449f8b450a7539b629888310f22150440f4dd388260dfa187c4e9061e19246e94b8d8f260c7c69647318e62252a1e7c3cf051a0a144a58b8d106239fa5c6c81f0f86293c268475b82fa37a21e7c28d050a325c4a4422f879e250c736828d05120a1414089411292252c34b84f51b961d6c1178b1d07462e32384c05703d2078a1e7c7090f660f3c06180d501a224ec73d86438c862da425c847b0f26107c4a0894917d30bfc5f44e7b8e120f3c326c0c3127620c432643cf850a0a3473683cf1cf639fe49d8c53129139ee3d985830e021ffa384c949051a39b41428c968df739fc4a04583927a1fac55b43cf9cf6250c1e7893b0b06191649e80d90cb2190e41885cd107e39a22c4c94100be3a022c1c949050a0a3473683cf12762bfc64b43cf9cf609864a182890502032c06780c3018e24f44248ab7121a250c13080611d022522130c47b0cb2250425e806112861d0442484eb04c208b44a482ff0926155c0b885310f261e243c883790b06251c3e48adf0c9216246b886fb026219142f583cf0e12190a740c94102d639fe24985569cfb0bfc4b94e7b9cda39e64af8940949305a452441af968606bc5a24e6d9cda252a73bca5318ab117462a4e758c92124c6f58afa9ce7192417c83789cdb39b471ace3515fe24f406a80d11c6539c65588a2a96071d045814e6f8046007c49f815514523172643cc87128d162e2c585829cdb24ec06580c7129638ca735c49b06f939a640e89f910351ad633286b49ccf28ac03c8dcc9ccb2dc40de453b83da14ea637cc6f186632fc5d34e31863a38c2731c68d1be139860a0802d08f522164a081e911090ac649d88310e4e2d446bb82b50562397e3498c2e9cbb158c2bd4e5b928212ac346893e8a871e442a14e5996b2250449d8abb1612315a546c4871452010c0fe47cf927e0acc3e78a8d03f937666ec894285570aac14d476d8eda207272bc949091210a4495473189e61cc2700c5651c013956065803f1b7525d64a081df12ea0782729c12918ee318c6164ab7927a173c4248ab696431adc5908aa695df08345774e518a3a13ba727c93f0cca22e41d882cf072139363d98d6c80a7014c08d471792961c5c6c04d3f854234fa725c41d06062fa2312c947105a18921d8c66511720ec2724c93b054603da57dcafb090d391e19a8e19895624fa6c0c94b1b02135a52ac17102de1bd23d1c8390ada22fc3d146ad927e29543564c2789f2309a310c9470c421e82027c04f128d2d9649d8b6517b137f63b58358933f1d5c38689428b4316845b5854516562d145a1899f16d915d64a3804f0ae915de49d804b0aed15e649d804b0af109fe365827e810b080c042436b97720daa658c31d1bf92ffe18e8cb08d0720e434146578f662ffa0e9c1d30cad36ee0088e1093fb17cc70c430d861a24fa481c9fd120525e613e8978845308a449d4d839b06252a6a5cd4b129536b66d6893a921b36ec49e44ab863e243215cc2b90955325e64b894a997f1d0465f4b8d876e2e32722c49b118927661d28223018e024237dc94313b21bea51ac3331469268e10189a28b9b1ee42e64ca58f7232925bbc00f16ed390e00e8019154d3906011801f154d38fe27c83c0977f25040c78af486d71a542a586930a822efa1b4c94106d60da417b8a2912cd38f627b894a9c6f0df403283729c53252c4a483f716df083464b44d39292205c4088e291c6e03741f883f70f26134c3ef876b16dd38ee28f830306f923f647e890112ad28de2708a369c73126c4564e37929638d606e80db1c6728ac4a44e318c9238aa714c0cf127638a4717c3b7097238b62d6883e9c570dec4ba837c9c53033c49d85ad01b603741f883f7129238a4515894a9c531e4c557876b11721e94269c4d31c4f08344a54e0d8f26243413a42f385de0bca4cbc949088e265c22149d1957a24ec568893d0eb22aa45b58b6d0d6e383433c488580ae1a62337c9410596221232bc66f0cad18864e886209c4b26640ec4e238926017c6de8be88c4f171c0938626952b1a3454a4e21883e1eb44ba837a9c3f107c20a881c9c3b2fc421e4e1b8c72134207ac83301e90bd617782f481eb24ec022812101e938662d88b349bcb09646f24d8d9b1a121a70bc957110e24aa59fc9411452121c0b28b3e9c2b040c40249d589ee27526dec9b706e91e9e4a38769128e22dc38c47a58f2220fc3f88dbc8ab31e9c3d285589c27063c4a04c2f907e30ba3bdc2a90ef5384658c84b69ba325040c78dd09bc723444a08b5916c2378a5dacb99162a2ed454b41258f120492707c93b0b7220c42fe4e0d83e62502705c30308262fa404d82169c13104c703c303015516c629788d116c22dd45cd884f0b6214ea702c94103be05745144e03917222a26a9c93f03d2010c6a94ded8bae258c5cb4cc3927a047c6614dc394a635ca4dfc7c1137d319e621818f127d2a9e5b58b6d12822a9c6f64bcb8a2e14844aa48a5905e2f2a29dc52f11a22d845ba85a30eb231bc5c888a50a76319c4d54c099852302423f485b93ca19e23d3c6ff0f4e) (q (ReplayFast.packedGroup 6 0x31bc4a082cb0186252c6318125106a1e2420f8e6910361f0c1d9892318c620d43c4881b0f8639a46378727129601546bb8edc87672b4c53686bd043213dc04f8de507651af65ac85a11bc62e7c76587890e4e252c4a18ee30d86367c1068b971a862a5445d8a3d14a625243a184f30d7a138c332883d0f4616e42ac86ea98df248c4a08c63127a2b445368c6f15a229b449e89231282252c63187891dc2252c1ce8527043219a47638ea69dc3250c6218ece98df20d43c4881b1d7e31bc76fca9514a6257a637c8d10a8a2c7c7658d431792367c6378edd8d261a542a04ebf91a215144a18ba51d76310c6f18d43152e3afa767c20d1d4d3b1e5298a949d4f23442a28de31d96149c49f8d431d4e26f475fcb971b3d315e5ac8941127a2b4c55f8c5693a32af429789d09d570c742c94ea5935a3a922adca390ab53a96752855a9d4f2d145958545127e25042a38d6317922b445368d0a9a9329b44684bc9973e2e6c30049239d8e35247728ee71d8e352459585450a5a3afc4918ec71dba24fc6218ec7045e35245d9cb2b0a8a2b4c53685331d9627bc54b8ba50e0a2502491cb91173a26b44f78bb50a6614bc55e8ea7129615145c88b9d176a0a8c106892317662e941638edf1dc2151a491c54517222e745da820d14da2b4c3a082a317922c344f286490a8e250451e805f05961b5c36c883f1d9e0c7420c89231d560dda773c941128607fc53489489dcb24f45688a6d0a662cac2a28b9f1d9627bc58a8bb5172218045cd8c431a853b8e4a18ba50e0e3a22770ca6d15a61d0451e86d70db220fc7674edf8a4e248c65881a112813b3e2978abd14da3b3c5694edd9a923b6e595854512822d640f68b6116ea3b2c4f78a97174a3b5a76cc6951d3d3b1e6a48ec3965615145e98a5f1d963aec2998a6d15a23b0c7638a6d15a214bc55e8793063a0c6c4a08b19134620326a4cec906363b4c5a28ecd168a35245e1cb43178623445368ad11daf1fdc4a44bc3928207b45e14d499286378c18e879314da14bc5698ad1157a1d046a48ed1947a1b5c7674ecd9d9a3b445cf8ecb13de2a5c5da8ba51722310c76ac98312813b367668ed09da72f4c52f8ed11d963b4c5e98a5f1d7e3aec10a8b430552030c75789409da72b445368de29d933b244a04ed196b21682767c53115aa18645414ecd973e3b2c58a89ee9d9714b45cf89ac9d933b1c46885451d92250c5d28ebb13de378c54bcb9f17662a5a764cec9168a3b1c46885450a5a378c5cf89ad13de2ed458a8b911886260a764cec711a215142968bd314be26b46f18b9e9d8f29b45688ec59292392c4a04ec397a6297c0618ebb1d830b1c4c64ebf864200344a08e549d7b16845c8852d173a26b275dcba5128614b44f089ad0e0e2e445ce4eb996e2248275bc43f03e20d5a374c2a10dd1348e2738d229d6b2a544a34e25827e1dfa382c93d00be34320fbc94103ee1c123fbc941092605bc59c82d100be3892382c94105a21c1239dc4f30fed1c7e361871f0e75339e2a0883119cd2c866a68d4f11122d74590893f1d6707b44a04eb18ad636721c5c38b06f9366e2008d9a9673250402f84931671379e4a482ff0d61375649d80871bcd1c2e28c8dd48d5b24fc0e0818b117e1594356425f8e16097c4a14bf38936122c6964551927e22e42a84a439c4a155a4eac4291151047663b8c831406328451840558186250c163821913aa027c27b841d05ee2fcc52184870242015408e4d4992823a9c5a2872d1686378c6a4894a9b7711ec4b0803d1b75164e20985928af715ec4a34081951e0202757c18f0d813aae0e38b591d553ab620c8be89d572dac7494bf5823e2fd2754ce4b12913a9e4a58b2b1d4e2f0e5ba8bc29d4f14cc2978abb14da2b4415b8b6b16da25042a3872d1d4e1a9c34d80bf0186083436081c51632071c0e1841d05fa3a443c983729d4f14943cec5330a5e2aec5368ad10e5a030c3ce89409d4b2ed451c43938726211a580c93f11762c024e2c4d7138a1af2117c22f12913a0634a8ad49487250c04b8e81049d15a649d88390ed2290c2b4856b09393a8e00b8011129610c4328422f98a624ec08b841f050a0a34117894b09e6134464987931282252c18184931b720dcc01486509d4320142234971886625c274fc2b5106230ba641ca0118ee320a74ec52f0b453a6e0b786fa92f31c9c2dc890512f1399649f80c11cc93a6608f809502392ce64a0816f16713a5e56284869d2b050c0b983c89d272d845ba4da1927a368423f4e91886a22a2747c021004638c2746c7c3073a206a745c2191af536e64a484931b710c364a38789127e251c45d830c906f20dc7344e8997662f22743c2a71d0b1fc47014e619cd2207c3e6883e86e305bc5d24311860613cc6078e60861b24ec4a388350ada0dc41868310845f25241178e8389262502740c0a9016e0f12117c117045e252461d89490606107c607894b1cc310cc5158e6100520dca59fc66f167d2e361bd837509362e3239dc73b0e392c8635f8b209c63104c71849d18b46274273fc8311ccf16e43014cfd9296325c27984d117dd29ee3c98e4a879f01843c983030826124c1b94117845e2524629893b079e294c663828d05120a044a58429086610c46ae8117076e24f4733874114f62f8e62d8be31cc529ee49e893b024a318c55d852f11a2) (ReplayFast.packedGroup 6 0x257616282a9045e086414d48518d0e0f1a3f6caa119fd1c3e5948cba8da32d8460046cb82e2290a307cc0d057a1a1c56a4609854e1a1c1e3893d045e1b2c230ce5508c21aea1e3ce6d1062182430783c712fe0abc61746cb845e0a9c2cdc6871cda20c42dc8061188228fc4a186cd058a166c61786091cfd1a1e365869318190a9e153827f84fe19a63618943129205bc38786cd0d960b243938061107e2fcc5218e87127d181e6888a408b1f22dc3f888a88b1b364431e43cb98d60f2a2c3ccff1add01ee5cc807a8aeb05bc2498a428aa3227c5fe454f9292392c6dc821688c30abc2ba43cb952e379213fc3cb127e09fc16a878f0d1a32e43a287410c1a0a9c1c9c6650aa2163c45c87f108fe34dc1b68686854f0f2c19a893e84ff0f2c49f82c90b7220c434682a70c0e1d0430a8e7f12863b1c29888251c7a15044a585270da219a4529827e854f252c1e5893f19260e4c49f868d0e4e0a9c62d87f11436149c4f64393992624f441882df0b721c9c29289050cca22e450d83178ce61bac1c983171c1d0f2e2c587891062049c30387410c2a25744a18ebf1295049e41882df0b72162c09385870b1a21443b488b7176e32bc2a7846107961fb43a74bb7920a1f042a087f1176d049e3938563024d3b1e3e188248b170b24030818f0b161d044a18e9b1291162e65c858b12913afe418881d137932e649e8af194f6252235dc8310e4e2bc45a842df85be0b5c1e3458b906224f470f893d128e0c0c711457585ae15d22bec58b0af915d665c85748c070c0c20e8e22824f20d416480610d76180c303893d024e030c08d4a7597a608ba189c31314e93aee4a484f31456111a73fc72d0ac2180a578c1271cfd18f66be8af10c793ad65c88c829bbb24ec08f8ddc9d671a4c4544ea78f26107c1f288189d4b1e4c733c83307be206a03ac1e900ae01d272dc18d128126ee7718b9117690f1e3938e6687830f044dd83c69cab24f41658c048557144c15548d598da23524e1c7c309a1110e4a489651386110a703c3351c0b28d449f4dfb8926017c20c8dfa9c0335344438d4e9bdf13cc70347a98f520e244a34ded9afe33ea6f2c63d1595367e1d9847a86bb251c57e835c9b370cc42468dee9acf0e0c207837c9abf29442434d438f861cc2555c93b05462aaa31dc017002a085c7564053927a048402946178a821eaa2b8c793063a3ad2027c571009d08e630b863b16b23a72119c233047203ca521ca431281342e0388dcc990735bc637cbd113a22cd63ab8b3498af2cac6a4867716862b4455d82b31d5d30d649e8ad11612177a600cb7515c219c25f7cd5f12752f2667d8ae10f450e2e17b838a978f25847254b9b94520f341e98b70972f38044a34b9589e60c0c6b34b0f89e62c3a4a7c94f1b9d1ace359893e96df28e408e459980be166259ec769105a1e8259acba519f501ee5d78bc480ef01ec03b46718ce218ec58fcb591afd2c063ac8cff1d662d0a4f9c769120a27cc53b49cd939a3a922adc84f11ae26b4771855a957f2cf44a3453d9a9214f231ecc9b0c79290664d8a409553326c5034a4d949a320a54bca4d19092a365188c8294932f1c2eb49d1978e2cd24e2c5a11739258e2a28b9c91af15145cf484f8a8a14b241ecaa911ad1e8e554891a8eb32aa45cd46178a5e185a33bc52f11a119c653686168823063c546436d88220db472286710cee232239dc73b12911af618e8d9a8b470e745f743b3864239520e9c22503a5070e4e2894a810b080452440558cca328a019c033157a14bc46885451282070c0f683b3168a2c7c7658055045e00cc4a081c30766168c55e852f11a2151458f8ecb031e252c4918c630d7a08641628a250f1214946a18bc91b3e30cc7378ba7195204a429882b51a2e1f0c20f8949093613dc4af8885010a39c235ec03303860ecc55e852f11a2151458f8b9f1d962d147718d9f1a162e5a02acb950eb22f245cd8d9f18022d6402a45a3957a14bc4a58ece876725040e1894b1246318c1d982190f1208bc51285251dbd0ece1d98c4312850ece0198abd0a5e23442a28de30766315c5e443b3929625040e1893d00662af429788d10a8a378c76582cb0186063c154892318c6367c106829b0a4a22ec346878912922a545638a5318ae2524165818f172e2f9c27a816f1c09070e4a08033157a14bc46885451296248c6318b430a663b2c0e1893d15a62afc0618aa91792367c5cb8c010ce62f9c49f868d11762af42978b430a662afc5548b9b0f12368c4a48a95093613d40b78a5302ba2a9c5ac884e838700cc55e852f11a215145a18533173e3b2c49f89411296248c6318b590b46070c621893e8387250c5d38b151b3e30cc4e8875901862dac5f38aa703860a2c1d941c38ce61a3445d89630386071c3c488a91292294c27a815c87672ce44a44055927a2b4c55f884e8067248c6318033127e19943468b008067252c02a8525076600cc621894b00aa08bc29289430f450ece49e8941076500ce4a580550d7a08bc0198ad114da149475f87a3843228944a04033833a149461a8033128632fc72d84370816250235ecb451656151402a819d1296149449e8ad3186a29b44a18ba51d762c7c54b860b1a8637b202ac92318c6250463780550f12252c29386bd1296149c54a8a5312922dba35ec93f0767358c10640559246))) (q (q (ReplayFast.packedGroup 6 0x215c10c86b490af25240908c53129624fc0198db910ae0e941d18dba90af215c4a187411292252c0198db9114a24fc4148e0d0e62088c4b082b10b65048649d882912962524279812090af252c01988a5127904864a381210ba520a601987ed8a4a252a384c68b10ad1c1620e805f1d311afe426812d17c11ade24382fb1d4111666a68d4f153a116433c4637928e26fc3b48905105a22dc3f88bb71d6116ce181842909e616541df8061014237042e34599872a0dd2186cba51aa109be2cc893c82431f0c53b403384de252c2ac89490606124c11780330d1a310c49e8e5500be10741658e9914f6048445c8e031d22294c0b2892b090e05ec1ba426f9296156449d80331172252c4a484f30606124c6dc822f0d1a1c946218c41127a3954164805f083a29ec68d855519263a4413783c902ca0c3461f86b906fd15666dc89491286257c162821908622ac46ec847a88a31adc35f88d2868f2114414881c822f331c5a94085860634ea019c0331296021416282191292257c6ec8e70810b045c019893f1296319c228895d137a0d1c25f83a3074a1f0c0948947010a367a1a3c117006624fc4a58451137a2fcc15482c5045e319c15a84f71292257c6dc8493060605bc21887090886299c4a380491b3e2f7c562809d090e05f45aa42b1883e104c298411780661c141174033927e0d1c4a185b305520ac40c78d2b129625242798303092636e469e8707174a2d145958d891aba331c15a8abf157a08e446b8ee30c6e33ac63b822f1966045c1c4803300922984501805d00ae1d1c3278ac51a72299c6318bdf1902282402d8a7f16c613146718cd11afa30b45ac87ec822f045c4a182b509e61d0436189470f1220b445b8769025214c474687a10f7a212c58885590a96028437e81711d212f7e4a4816502c2110a533c94b129213cc18184930f1222dc3b481290a621ef45db841f0a962a147488a5302ca201449546378562252c4a18347129216cc55f804d120a045c15a893f0e821b0c15484f30606104c1ce83bf014208bc65a89470f1220b445b87691a2e341c3d083e10e06171c2ec884b1026156453386f90dfa18dc0b88434957f241415a84f30e821b0c3438c0d17e620c44bc883f0d2a152c1ce8ab9196a29cc3f8876119ce2afa2d9c943068e11463a086c31276303434a86870e4e241441885b912f215042d98c8f075e1272158cbfb127e0d1c4a186c31292252c6dc82b10552063c279830309260ad45f9822f0a3a144c14184511296144c28e822f12860d1c5fd8bf3120a045c15a893f12920ac4154818f09e60c0c2498789105a22dc3b481290a623a3468387bd176e212c4228ac1158a152c5cd871f150a06fc5298b5b1256220c70b4451928e0124530805d00ae193c5628bdf0f2620fc5dc8d67112e302c243817108a2110a5efc93f009208bc4a48303092614c420f8b1115822e6c0fe8bdf112e39d2228c4511ba12f7e35c833b17bd2fee4a585268563252c15885268fdb24fc0f68b45041a2f146b187ed175d2fce3a08cbf0d0e3b625a9c9c91482334259fccc7141a334465983ca94832b2c5204347927e24f402f841d045e0b2c5448555013609be4a5894909e60c0c2498db9031e1074137894914f6252c18184931b72063c20e805f167e0c0c20e8b531a521ae41a3837e967f20b43b488b712921e841ba838d167d09be4a38b531a521ae475d864f1d2a09bc6f44bc7870e0b0a5dec8b716512eee6f08de880eb192403a8486971b0bdc7474b3d8e823682599c53f19891ea62498eaa84bf2ef412f8bba84fb008c0108bfc844f089c11687a884c7098c13e87a8965b01344a54b29967a251a469cbfb154d0ba617482d70f311c0e4a48b950a9d171638185c4916b13146c48b2c914b25245ca8db9178d0136026820c8e53234c51541178e5222d4452404d809a0b9416b8579127e045a026c04d0aee045e08b804d14c7298c4a34aa184661a146c04a6392921cae301893c822f1cac4a4893b009a251c0308db909260c0c4a98a611286045a530c4931d560c0c4a98531056a2ee449d82a918ce124c7558303045e270e4e18303092613cc49d80490f261d544698db3165e0e043278e96938714c420f8aeb136e2e324a9c41f1b7a2baa395c93b12a6252424988490f6624ec026894700920184361874118ce310c2e782a915422adc594893b0552319c24988490f663294024872b127601242008a35063a270c49d8a2b14c637524e1ce1b0d0a0f8c1f8814f13851cae2988d71107e2ee441986591aee08bc597872b166e29846ac84869653295475584f3060614c46b889650f2620cc0b08b7d045e2b524a9c94312a52b5659b8648954324ec6b149c3966e39d22bbc93f0d1a15dc5994579917215e22bece410cf115de157857d0aed254e1178a248d6b314c5124609885212aa2bdc131156d01360268948822f045c512404d809a15ec45b84f30d6a26fc30446b58f120af457c88a914a6270a304c789105a163c72f457b809a350c09445798e4a1a3435a404d916e325c52983cf073a1cc4457849b1b020184755804d116e20b4538857b055e15f42bc4391927e1a3445c866507620e42153c2a712a61b0c307860892a725241538851928613d40b7821910a2254c49e4a43927e2d0c35b8dec817702ec5bb460f8f12183a4bfc541195d) (ReplayFast.packedGroup 6 0x13402a893f05523a2c4a1818f14ce0d542e2c789128e0ad43c78791107e327c25c83b30c9e2b1c17e8d6b0ed624143f8865f10ee224c5278bd68aeb005c49f818f0b8a0724680435586aa251c1d985da86ab0d542ba80cb0bb725246dc8d828aeb22dc3b48905009a015449f82a91d16250c0c78a670ef623cc451820f105a29cc683894909e60c0c2a4877902e207242ba81bf15922d6a208ca0b17ba016c6978a191a82355c2ed4355905a3a344788a6700aa32d465480c7076625246dc84f3060634a424987b11c3a0d541778411056237ba478c04d0766015449f818f0ef623c46b583551a1e073c0e4873a8c23247c697883d0c2226fa563c7b111e125de4248b888d8f126459f46c585961c12268c3bd198d02ee4bb8be516750156106894909a20b140b7895f1b721af421a8055128e0ecc6cf864f01763762268c4d1074a0e8c6dc8d9f128e1e244168e8c89a3250c53382b5041a252427986c514a613442938a53129213cc45c886110be20fc1678ac70a62107c42483031bc224ac055880500ae254c1ba839516511b164a180bb94ce0ad4106894909e6199448288b9017614941818ca3109a211c5d48947059e277450e876b092a1e4c25c86c51b66238c3638171165e367a05dc04d1d4602ec5a9c7b116152cbe5978442967f0b3461e4b2f93b2300a596c0c30d812c4e3be8ad093c3278411c4abf9aba2c9a02aca5300a9157e41f82cf0abd2a8629388491c991cfe39f874912ad213642f89ca83a7074c24e41359a7204d44264a7f94a6380a533c26f128e2524249804d127a1df449f82cb018622ec02987050cca24143b48dc314c321d4601892a84df0ecc4a48493127a0b2c061841d0e0a09bc1818db90136193c6cf8a2b0d720bcc5dd4a27972e163a4accd9118d62cfc63f805b1a22285408b895886470c8c5134a1d907e27723d1cabd0f4528366598cee93c32b84749495d8eb215322edc83d0bb5089e666822719dd08a63388ae1045122d6504896b00b622d22edc95d0bb5256641e84c512b2176a4dfcd550a9a2576593875892b32e4c3ac48ff9a5e23fa308c6111a8d247e5b18a1691ff2d8c6a348d399a63392459ccd1141922966688ce4909f213c4f04857909e26b241ecd89143919066c486408eb336244ac462f8d6e25222e2c00f171d02ee05d894a8823104449f45598ab225022bac5c5128514f6205883c876700341d9440b84721d621d3c09108f508a629e8b74809b252c2ba804d137a252c02685270452250c019840b128e0e9c090c93d0e820482205c22913e600ca1efc56b0c5d08a6019840b128e275c026893d04522524249830316f108a6019840b128e275c02683f3081615d40268793128e22dc11489470ed220b4683422987be15d449e804d146a252c06282291291102e2058575009a252c4de440b809a00cc4a1840b1092215c06283f7165a243242bc943081615d41548741031e00cc2e7894f1092013418e8049080225242498dad166e189c596873387ce2cbc73a440b809a0c744a48575129624f40628419178e37ec1d385110a3624f402f894909260c0c61d812399860dfc2438383070a0594091845312c90e9e4a5804d018a0c742008575036328d40d883a7081508a64b8822915411bfe3a38a0a8d7b25242188de68b0b300c2214575929601342938949129616140b784350aea00cc3d98905127e1a3445c87250cca0134189ca851c0620443c785d506260e422c2c949092615d449f86650e4a00cc4a5804d0203250c0678c43045624f437f841900be1ccc544810110ae251c35e8dfb07520e9c2c28b1890af24fc34686ad0f12163a37fc93f063a15c44a386ad0fe115d602685750a46252a2bac0330aea24f44a586ff106f275c4a346ff866a182649f8609129115d64a4804d066a24fc703833112960a9e756840a809b013401981f38f6604a2026c04d006607cc139c6930d2a09cc4248ca5176107ce02689430066252c4a386ff0f1e1e442ea81f3127a0b14153807780920aa43d98aff0ca635c425c8c0b106605c44a1894909ea15d402e882b182201dc68580f2905725245158de708f50a9e0f9893d054e1bfc3c787910baa0134019836d927e22e451f86b30e8a32943298d3706da302a0f9c04d128607cc76b42739306250a0f9c9471296013437f81d98f2624fc45c86b31292017c4a182d102de124c59c81d903e6124c4a184f502de0b4410c81a1034a09cc6ba847b0c9239f237fc94900661f240268943054e1fdc37f47c9927a212429846ff92860b444a584f502de34b424d893f1172316c3598a5303ef07dc494815d04322d046ba8c44809b252402680330dfe1d0e1158bb88dff013434980330beb1a543e486eb127a09fe4248818809b252441486c3054e00cc0268727175630340c7871f055209fc2f8c7430be220fc2fa8c0a809b20a43618033129608ac02686eb8c06251a026c93d109224342988061009a1b2e41f849305061b2c60545f582e2247a2f8cbab106e39a42fa882b0be2150c3f888a91166316458986ff02ae23fc37548299292251c49f8c430e550a9e4a38949054e1ad602f831f1bed0a9e4a5894908522b64019893d1092243429282a70099048665286870cad00ce0198121129210a44a5412182420cd40194121806624fc41484ab1296252449f88290242)) (q (ReplayFast.packedGroup 6 0xd1a208c56114d508a6114894088170c0c2098c26875735346a78b5d1a9a353c59088890bc90ea621383d71c890d966f0862e86730ce44a5404f809e389a1aacb59128224ec49e8b0917110d1e75a81ed15410ce65c08b351455013e027894a85d30c0c71b426388162eba123c9490606124c4b24117859a13ba082c8611d65013e4a387891276013c3b488b7110218da027c55919662aec33b8b910aa231841d48bd314be258c49d8947009e149c3c48105168a08e45da8a39151a1d1c5cc8b970a4a22dc3b4888113da25040f68b591d3a320c635883905d22ba463b8c2d1ade09b424d858f170629cc6ae8ceb06aa331c08b8947116e1da449d804f0a4a149c3c489ed05d22ba45cb888116520f842c7835518620ce419b836512921494293878915d224ec092842f068e20e440d8e8d0dde126c4a0851d0a261da445b84f3060637bc58883c910ee10940508b9b120223f43ea8bef0e7e2efc1d586fc822f24f4569866f04c6331456e8117197613146668d2b048d0ea649d89470ed222dc02783a902521e2444087c10a820ba475985248753013c29343559276251c41c804f0a4e1e2473443258d2a1e34454424794162f7402d8610809f24ec4a388390ed2252402784f5116e1cc4192893b128e20e43b4804f12921cc412389470f122524398893b073a1fba192c39d14b6286c55c856b19da31e43c4894710721da445b8a7310b21882123ca5305d213543dd8d84809f24ec4a388390ed222dc4a48731009e24f4192893b0e6210444a4804f073a091a192c39d09e6286c6c08ab909c633b42b5827514e6321c31083b50ad212742f68acc85e33acc2a0424792861734174893d0b9e1d044a388390ed222dc6c087ef09c61e1c3c68c2910be33b46b9856b064a091c3408355093a0bc43ee87150fea178c30f404f92762e5c20887311292250c4a0863b116a25c44a388b70b9a0ba413a8c870fde013c1d48685042e063460b47ef928e1da445b8d8109c615ac3f78cec92b32cf449e48b5966a2cfa42fc801172520360e68df484c731846358c7f17222aec131893a8e63251c49d8411129222dc3c48c9314361cc47598e8111511fbe4a388390ed222dc53987a10d020ed45af87dc88232e5c7098411172e252429fc76317010ba64a3883910be218423f8c291cb9091e12382e90fdd104649d894719662aec33b8b910aa231845e98a5f12c61e240828b4504722ed451c8a8d0e8e20346ae8ceb1a56261c49e8ad1161232a429d853d0796104454e8d3d12b110466758bd3157619dc5c889631276251c3c48835020a2d1411c8bb514723184659898715a224f4584853b079632a46638a73063225ac2628c6b1a56154452f8a8d0e8e20346ae8d3d116a30e466284110a7e333465d8acb1a21261e5cb82a1130e384a406c9470f1224ec4a4880d0e612e5e4a3893f1bf12e4e2da87dc971f00644a18021148e264c64e4b8995762b444f28bc8918f0bd423d45e58bca231a384c0610e112d8e1818a0506f92d2e4a1816f058a13d46ba463d853a18f259fc971172a11ea59dce73090d2cd6249805d0666164a57ec4f903fe0b140b7825b1a292b3e49e805f1c4615546f94aad831e0c7402e80dd15592a865c88b4304722e6449f853d0bba2f445868b9119062f444cf845092b3331c630894718ee22d466c8cdb15361c344058d6117a22562538cccd0a7e33ba31fc15b06e915464b1885684c73074688855104c619fa2a8cc6118d631fc6398d110aa2099a131c4eb04c618fa31ec2a515f909b66be863d04fa14fc1368bd093cb2aec61a893a8e1b097c4f28b4a8d072e445908cfb1ab61c345868be08bb72f1459a8a4886ab1a0434142db9a7a2862026c04d1295067e13582da8123033c547847b0b2e024202ac2cb0b1101361aa804d00aa24fc0c78789128e067c1d982a90bb6299e162869f018e38ca2edc04d0bb6067c289851d06aa01543c489470f26299c3b6c943056a20fc25c83b3127e0124154818f129210c42498a2b06061ec46d989d917be359c14f877b0c92121c1bc844b03aa110a2edc355009a015449f8789128e1db21aac355128e067c529804d00aa0f7e49f82a9031e20b46518905116e1da4538815719da354c1ef8d0718ca13a40df8a29129210cc21882fb0f621dec0e781c908850d560cf8aa1097e12d4289851d07660d5402a893f14ce25241818a2b13b2176c563cb9b158214c22edc055127e01244a48493009a0aa40c783030766067c51589d91b7210c43d8877b06aa24145298585924206fc242815710fa176c4a4849300ae07542c24aa1809a015449f876d8766067c26dc18f129236e42188ac686ab0134577419f833e1e4c3c48905128e0ecc3c8878f14ce08ce4a4895f1b7213cc24989430a9236cc49582b5193e05c441f87f10cbe302c449887710fa1dac60189d91a51067e4a484f3009a0d54293805514ce257c6dc84930e7624ac6f0830312860ad4119890506aa149c289851d00aa24fc154818f14ce2a844168769116e3a3440d8d07176e067c3b682b1158202ac5678b9b169a2d6c0df4233928e0ecc32784db167620cc4fa88310466031c35c88190562212471d423380aa24fc024823296770ecc3278303092613cc293881b0f6623c4597c0c7137f1ae41588e3a91e324fc293877b03aa176e4a9853086ab) (ReplayFast.packedGroup 6 0x91233fc0cf057e0b345e58b7a8cdf02a46b4407b8ce201ea1d3ca8f074d04be274812f0d7d1946568893d172210445e885df0c6f097c42d423984721abc0268b908c23213c42b87071722258a300c0c517e9179649f895516e212040dc45e3897a25622b0c12b1c4914f663b858c844f2a7c6638226809b01344a0422d99f2098c6508cee844f089c116853c885f0c0c20e842e81eb34e407a85608bb71ecc6b845d3874a1ed22e6cceb140616341a5c6fd12d60d2a2c7cceb0afb1bfc60f834a8a7f331c6598ceb0b1a2a7c37e853d0697016c1a5453d998e32cc4b588a514e22b7218ccb951a25089e65983cb153e32cc4b588a5044e0c62277cd7f0821135e6bf8d791d39135649e80c31ca9134e5688b431afe290c568893d19f615f430844a1928607fc63a4425831e0492208c58718dd102e5d389430eae213a1d8c91f11fe19021a5ca15098a30e4320426391aa1c3a11bc637180e1c520e9c94304320b146e6418992922cd435e8db9081500ce4a580330ab1061e249866e824b06a4701893e8067250401981251292252c214820d1276252c6dc89490606124c02786510e1233f2019c93b0b1e24f40c387b3009e00cc49f85e315fe20c45d184d3063a2504092894b041a06ec152829d129608344a48493009e24ec279883d0d8e375c5b141879276163c49e8033127e20c44a48941092604940278389129613cc181883d030e04944a4894b09e624ec2c7893d0d8e36e441e8303009e0c743fa841314a610c41db8325041a06ec665863d1c55061e36c820d0ba62f4c6c08d2b14a6109427184ef056a1792019c93b0b1e24f44a0803315fe013c49d858f155a04944a58949031e1ecc4b8820d0d0a360427187ff07621042019c94103da24ec2c7893d1292124c092894b009e331c279883d006625244a5804f107a1fd42188125155a1c5c18e8db9076e36c40c484f30d8e0fec55c818716e2063c52984130606124c2c7893d127614fc69f832504d639bc1a584810eb61282019c5d314a634ac363818f041a332c26b84e104c613bc019823703a61ba462e8c2b0621098e63b894119d62524181858f16b2279455d893b127a2c2456882290cee235c30084931966013c1c488571a7a2e4421285ed0bb62f4c30586d905e2047429d826288231d8c71486e887631ecc49e884910622adc2e68ddb0cb21faa192c74117c50bc645b81290f120c9417841258fda04944a043ab92822d6433f426398c62a7c2c68cef0dfa016c404412584c6294c49d858f127a0eac27781d316b2163c49e83ab1276252c29382b51062098c529894909de24142f281ed15762c2456882290cee235c4f2860110ae2bfc26a8bd31472182c08e8d2b18ee331c67584f31966013c1c48d3d168a39bc4fe81250b1a091c37e816f00b62e944048cd51549074e48282b5127620c439a8411075a0ec450e8567193e074a1d5c94b04c634ac5298527009e0e2442c8abb0cee24ec2c7893d16122b4411488d717222ed442b894b12920c0c29384930db22d142ee853d127e07b42ed860b023a013c7378283051634ac57f8cc719d613cc29d83ab024a2e940b7824690b32f4c212c58f127a24ec63b8b91157619dc5848ad10452235c4e68a03176a28e457f8cc719d632cc69e8b59084a163437e805b101233bc54f8cf918c622dc3c4812913da22a43de82cf127e2d1433fc1ed0cfd098e13189408ab71f0474242639296149c2c7893d127620c457f8949060613cc55d867716122b4411488d709261ac43bc8de1174a26ec42c8707056a13542778bd30ab628e408e812517a2098c5a284110cca0b3c64f87f117ae3a7a42cc58f127a24ec55d867716122b4411488d7172221644a484931296149c2c7893d12762bfc6638ceb06060a2c14186d91a560eaa42ccbd31472273408e842502491bde3c98530824b252c293883d0b1e24f449d8c7715fe331c659858d0dfa2524249894b0a4e163c49e893b18ee2bfc6638ceb060613cc659804f071234f4695805b101233bc54f8c630dee04943378804907b252c6dc894909260c0c02785a39276168c327870980ba254a337c05712a50eae5a2893f157624ec2c7893d16122b441148b910d5e31dc659804f071219dc46b88571a7a2d641aa8a490c16047429d88851b221634640866f12d6016c2628809187233bc50c8cf90f1a0eac41e46d98e8224ec418804f1cc61b5c36c8e6d107e30bc38489529013333440488d30036007c2628d391872247c320c641107b1f544ae4809999a234c2628c3914321e342a687590faa1fbc54e8d1d15311fd64a4849308260c0c279892b1bc21d6e249831d157238243ad453f8a4e063c29f40559282068402a46d19282352436847ef9aae2afa320cd550c811f566aa8abe8f7731b454b478d9aba20f2398cc9911651c5655488b28dfb1d1c459466f9932282232bcc99141518de5548a0a8c0333fc30043d187a20d1a310c42914fd185e4bb893c8c232f244a043d184522c020fdc93f03f612041e845ed84522d642ef8b01128235bc570853c8bcb24ec49f83ad0e6a393a208c4111275178e34685cd0cae1d0436b8df08b1f252402785698c0625022b0cd4f17c221c454945518f2220c441f85ad0c2d13be48287bd156913560198940885f346440444259722250455d867716b227845cc8ad113ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c34681be8387107c40e41b3964a19020a1c78b0266179203dc93d0066212455b85eb1cc100fe45c8c5b036630643c98dfc805725041d882f7028600fc3c4894707021e3c3c8802b196600847108e2b1a720f0c20e8ad1128e2e34675841b129634ac49f81ed13062d1417b84f718ee1b646318c7d04fa0084030805d038619c4374875717220ef42688a5716e62d643a0805b1afe2e9c03d858719f6074a0e1c1c315be25643a084b910c2373c32786f315860ae460d8b9b02ae31720e1c67118c631dc374875717222e9c03d86af185a35f458f8ba718c631dc3748b9119f6356c54f8cef03850f0e3aa89488763050c01f878900560ec45298e788763252c4a3838111721a3471c8b7d128201746dc882b08b1074e6168d5b1afa2a7c1138cef098a33345ee83b0838715f469d81d2828700fc3c48947070200ac4a58205114222540a187c30f6613dc17b81c309c60f8c4a3893f08fa0124492892707861dac177809d10ee396c2ae4143929600fc3c48947112a22841c0802b040a0f8c49f84d308fa287c493881f0ed636fc231846708d22d3c3808c18807f00ac4a5803f028600fc015894b07ce1f0c3d982b108a10f9e09484d28287251c1c08143128e0e043e187b309ee0ac45288e9508b6249a0a1c143127e0f8e19a89408287134c50f881a807f36a4015863f129600fc3468713128224fc5c18143195e107c17b8734828724fc4a3838100921d64240848307c624fc374820502860bbc6df815f0e6a14c4412805d07d2105c20688311baa2fb423d81530486137c73243e392de0f7641983618802206a01fc94b040a0bdc39a8361083e0f742528caf0a62251c1f183e707021a5c493894d05de05d401f8b6708f50d861028735083e0f746578531128e0f8c1f3838106f2018434b836102ea251c38b894d009601242a18e85127d1d664a38381124e25346df88208d2f39dc34b89488e6b37d41be838102f2251c0948caf0e6a21245fb4735873a30da31fc02312961f043e187bd0f66152c27b82f70562210469681791cd500ae6d4894b0f26252417c873512920be427a879300461f0c3d982b1186e2014612863f00563aea39acea70e6a004c3ac8947063a14c461288490eb702fc49e47358ec6252451587350d721d6a3b1c00f06421d6e4a3875982520fb41fa8217013a377a39ac94909ea05b40ae47179cee252417c89968c7f05e431f471580920acc0c9831f08fa29722f5c1370bd603c2389c68d056624fa238c8330802176a237c93f0566064c024847d1d711196232847108dd020606380150101045e28e8499022d0c8e009832283d707ac01944a98066387422184a90ac1167e3a0859e817702ec49d430f861e24fa1d3c7b1074d04d609a80328d3b2ffc0194683834e10921c5c83107150f461e889408ceb286c4a54651841a2d2a308c6e9047d09de3748276881718442054647976a27345b74641942a1902195c05d065518c65ac86e91d79174e5ac86e9172227122cfc2c9193a25022b2c03305450ae628982b88ab7288c49f446f88de36d222cc0c70ba511464a48e570e160f4c27983031c290f4e24482e8879b03f431880f2861f0acc0c987e51b190aae52989d4816f00cc0448245016e02a44c541c5838a25020fcc3d3079a07d64aa826b093239420e2c94909a611640f6893f16da156c4a5872b09e608342b28aa705f607b449f845100662dac5b681f503f23904721860309260ecc324859f0f26359c3d68b3b184207140e681cb061e0aac0638c5314562dfc22485130895167e26985311c8215940f6893f16d61164324849311722a9c17d80330546254c3d681c5039a072c18d8e910d1a1a7c250cdb90f610aae10682a30556228c250456589a611640f6893f16da2dac0fa81f90066252c4ec855b0606124c4a5820d076628ac6dc8d830d72193c28e85131ace352c4aa455b928e1e2445d8625105a1a742b2855b1035135649e811f09a9134e026894a88ef0a8c5964459806611dc22c894a88ef1fb40f6893f1296083419a8b0a88b308bc3f681a716d608345bf81c90e150ea6374833997222b4436886af0ca227440f684d28647003400a8da485b731444a4427b8096012431241eb950e2e446a489630da22ed442b89ef14062dcc02d86af18720b6c3c6854d0eb21f543f784591532177c5ee868319ed0136019870f1282149c1ce820d009a138c6c08948809b149c1918033009a08340f58477073a1c540678789143622dc457893f127a0a8c0c787131d6622a4388827b1ae62a442ce866b0c8e0e744a4859f067224bc6ef427b809a18e413d84e31ae62a44676859d0cd619d41d4471583d61c54293878908ee1a341ce8a1b1c051c56019870f996a251a23bc0330e110e2e4a3856d0f4d07ae3878437087225042938033041a0e743838331019e36c420183fd08260a8c57781a716ae123419a809184d624fc1c5847703d628d404887ce8e1f0cc4019820d0546033c293839d1a46104c1fe870912822d5c19a867f9b36311c33f470995de2502383c5191a450c8e0198707073a149c4a08aef191224fc19189470f12286c54a43239282149c06c82cb10f6068405f83228e0f19cc4a0407b92861d5c5d38b911a92258c58a807a8dd3013401946d9928e318c1c4892314051afe019804d12920594123812b027e) (q (ReplayFast.packedGroup 6 0x4b6252893d106204c42a5800d0026252c32780b70e8220fc23f8e6d1a5a04b424d806112a504c6112840c825b003401985430bce17640508080823b00cc05f894a81f728ac46340b792822524012811d0c9203ec4a180b700ae124c18181870dee2df208ec94b0dd2250c102803304b2058c4a484f50926372c1268db9048e0c0c04e86b90ac211342298d67146d044e019868d0e2624fc5c183e281f70c744a480fb070e250402b84930606374a07dc9431296252427a8033040a00ac76a80b70f2a167c0b3824d014225044a487a9129e062205bc025006600ac243407b8dfe301c3984025929600944a4403f96862cac74981c4804b009403d89470ed200fc49f88b900660e2c41687890e961e9c082897f0096107c05b8849127a03141518ddc816f0e746f7407b928e00fc49f868d084620b43c48468804b0e14374807b00660a8c0128089016e20cc418820d051a39245fc83e715b602d42518b54816f00fc49f804d0dd201ec01982a3004a022414680b7083e207c07d87b30e5a245427983030bf503ee01f893f0d1a00cc298878f0f222b7c38e89410e82135205bc07b05060a3402686e9004a007c00c8def0bb62b3c4a0407b80f6250457e407b8ad200fc03d80b70dd22e446758cc716862cac5d2840b128613cc5868d2b153600cc568867111ae26ec18186af19662f14305811d16e6016c629803f127e24f465980330546022407d803f16862b44338893f0dd22e44357893d0712083463b8ceb198e2c34695868d113e007c00c87c30252394c6318d7d0aa61314089803f127e1ba401982a3041a294c257832517f1044e0898d3d101230e46778641153e21b46ad872d0f45044e01f893f0d1a00cc49e82a30e82022445c8a85064a22a448a878f0166023409880b515be2c1c6268bd7189503ee33a85fb064a245205bc4f3073a382203dc9430ad201ec5c0843308621a7203dc93d00660224010801f15fe2adc151813718a6245201fc94b009a252c089803f0bb602dc108811304ee251c01986e90566252c04480491c4e0e1411789d900f60bf44a08d9f0972054c41f82451cf602cc07d407b806609dc37489470566252c3c78791022601ec05b87931c4e02241c282b90e822b7c117871d009225040c78e2b022e067c1328e631b92090407d83410692137c096835c84233a346f78948816f252c1c282770dd2251c01982b3129602dc089807b05621e4401f841f103e15043e1878f0f2626c42ed8211011201243a08adf0e3a08bc4ec8a4f1a122b1404285e902ae14e45eb894900c21ca2042c23b134a091201fc2770dd22e441088ad11a92258c019894718c6248c1c48c77140602dc1598ceb0112012444f8a9b0042007c419883113ea17ac0788b37157a02cc53a8285045202b41228bb51a56138c6598a39007e394c5a28d7d0bba195c1e8805b153e33bc042894b156e0e12042ccc71a7a202203dc2770dd22e441088ad11a92258c019894718c6248c089838918ee280c05b82b31296022458680490042007c34686930d2a2d142a3894116b215046958d7f176a07b42388587178a394c13e894b128211c43a08ad118ee33ac0198089113e008400f8e7b0b922af429d8a9f0c0e08dc02d842f106617ac078807b1966187c04680b5198e33bc20f83c1010a2022217cceb0bb6331c69e8a0d101109f66178bb906d620cc41882b104fa0c14078808d016a0f02108c27704222522206c1c1185d0bc606186c48423251c2b4411384ee251c4a5893d022608443e182f11291084613b821085e310746f74211929200cc1598089128e012449e845b103629ec4a040b784ee251c4a4840d04ee294c4a480b70fe212944308541128e00cc159894b09e602240248021003e08444a589711281084635c8211012a044c22d842f083a34c440d855100222d92108c9490606218413b8a53016e15043f8894700660acc4a584f301120124178820512861d04681821085e309dc01989471292218452980b70a821fc4159894b09e6022402480210032167c2ae830313da2bfc5028e7b0aa20bc44a1455d92920c0c3f8894b09e608441c2c47112810bc61ed80971c7d084601985c90422023409880b5189a187a108c0fb045d02de01986e90566252c2798089093e1e44298841f016e24f442483031bde19bc012864f18be2b8a05bc94700661ba415987910a62107c24f894b0112012404a80bf0226116c698881b0422054c3e180b684ef252413b8423105a1e244a582f10fe22be440e8e690f86107c6f742f185e209de4a58277073a252420989d71bdd09de019893d012a047c20a80c501462502089c03300920acc08984010c01067e15c80890042007c02482b3070a0e0c132827709be17940a18b71033d10261d18011002a00cc63b86d9128e0e240248c63172200740118c7d05e600ac1778381189228ac5d289271b52101c2048d3b19f612046108cb304d2356c2684553998e32044b542378c0e08da268ca9f19de16342be44719286081427b8b8e88d3289c4a34467928e1e245de44238f8204a2206c93d0ad1044e2a982b30112047c206804908b6108c04a811288b720cc418892c881b2bfc2388b8687cf2f642bd8be487c724fc0aa8da6838720b43c481c287871e2413d434b9afa0d2a1decb1908ed0ec61c38dea84fb39a4419807a83a7) (ReplayFast.packedGroup 6 0x2d6401f8ad10da22ed451c89cd017634f44a4838902a214946598d2b128233ac401884915fe393455e8c63151a02dc44f8b0d0ca217b45e88055020902de02686e91722174c5e98b59007e2b4436889cd176a28e40a88525017621247268c63151a2bfc55e88031a7a25240348389196634ac67580b716b22b4436889411292124c01981c517a601343748b9108220ea426b85df174a2d0c5738ae5058a05bc27a8bbf031e012444b8bcf0226039c0d78eb6816f31dc2688941092636cc69c4055809a006442487b31c022f54662881f08ca185c417873e807f02ec69e81510a4a01a41c48033054632cc0e28bd31a56174c5ac8941009a1ba45c88ceb0efa030c5a1803f176a273451c805510061ecc26b884915fe10447268be7149a318c05b80f5020901564a480551282017c249803307661ba418c841d05e203ec1818db71bd102ee0348941127a3aa205bc033041a250423b894914f61a0a034cbd3009a1ba45c885d316b207141068941033e315c7498bb51472273418d879302a2149401983b307120a8c289851d196634ac67580bf127a2b444a48d3d1b7203ec6cf864f074e129422c8087174a07343418135009a1ba45c885d3176a28e41c480331a562d644a08ceb1c0627743488689026230c4419883118c62af405d806918ee191c1d480b6826b0a7c14c893f005606cc0fd8049149a072419e833b18c603f409a8104839b252427983031282124c0268a53125614c41588849030e20120e4c941006624fc02481b9039e07242ad831b0766144c25a84bf074e28a41b4893f136e1e4c4a0804d0a620ac41ba8ac1039a07e42408d0e836724fc024894107660a8c106804d0aea1ae432780871a961794203840f145a03f457f81830f01067e18d8033031325042504151806608344a08b0b0196031c099c94914560b6a097c03d0082013a05dcd4d1a9e2bb45ae80bb025e04cc09a40f59a9e21bc07a413784da1bf2096cb0d198e0134675899f0e1a2f840d9411d927e28a41874117985a2e442c3841104da089a05fc20d017e0ef2015cb590da224fc5a2802a8227012409b8074820b31dc26840fb9292124c27983031bc2059426084a8816f3204268402b92822d640f684ee804b252c01589470f1222dc4a4802501f60094019802b128e22dc3c4862500960acc0aa80b703a607944a040b7929600940158947116e1e244a48da3055602da07dc93f0d1a18846d180b789363782012c02b128e22dc3c48949105a1da42338025016e062c3a58d17127e126c07d893d128200cc1ca8dff00be0b0c6f9837481f7252c0158947105a22dc05b89490f121a54155818b1a2e119c01289d71d1a250424d894909e60e5418182b106ea015c1b240b7806600ac4a388b70f12189402581051292119c4a5802512fe150420f8129016e21241ca830309e60e741df80a1128206242498db91c42250c1ba8e0b07ea085c752874100c2021c2ec8565079902de4a08949092600ac4a384670f1222dc082897f0a8224f405b84a50252153c4a540b7883e22dc082802518120c1402f8598805700ac4a0407d929228ac6dc8db30c9e378407d84868057252401581131b5201f44a58025006608341d98d9f14560bfc6d9864f022e0bcc7518d671a96121c141828b0a2605940f789748057252c08980b7005636a425c812d0f1e1e4441f872b00660a8c25c854115be00943a08b03156617241178b770b7605440408dcf023a01a459d412d82d6252c01588b90d1a3a42089c94b00fa36e435c402b9b5201f405b802500561a4c34a8113033e24fc4a5812c833f1ae4040819f03d500ae49f894b005604b64b889488057252c37480331a56174c5c88547176a24fc0f68b4516b236a403e80250d7239bc3248081025a00740af8d3904221e24493896f0902120c200840719d600ac5d286af14a22df4610841d00ba09a4568847b178a35fc2044211929601f46d486b902be14c435c8033146a0d8c342847b1cee0bb20f5c0250c9236a45be419f80c2017402f85e308f5057e177887302bd04b66d98486823b00cc2008833103d020620f83b11abd01f6269894b00661d6c03e893f129222e4346894b0066021c009800d004a0a8c08e894b00fa24fc34680b7094a22e401287930f1e1e4441f8d3715be1fc432e87510936250442381710101047629881050c4234b420f884909362e5432784f30606303c1b2812d12a600bc48a4081929213cc6d98c03048d01f64a58033094a012408e893d042202043c781310a6220cc20f8849145a01e403e8b0f12910206108811d19d612940cf883f0a62004c4a5800d127a193c252819f0a962af405b8741006634ac0248c77004a08bc555845901022e940508cb312921ba449e8849083e20fc696849b08fe2b44181895300c200bc2a185d9060e2f6c56e8b911a92258c74484f3198e34b424d8389006634f41b2862105562d1445b823918c62f145ac81ea833f02dc49e8741129600cc159808704260124009800d0cb208bc555864f010202844a484f304fa067c03085d904ed067e4a48303033d09f64a484f3001a00cc009864f0102028449e8741010e084c30f8277945e13c409b86bf1281084605b811d127a1d04019894b094a004c00688310c9e04c42a58949060604b436b871d010217a40508c690bb201840cfcda912a5))) (q (q (ReplayFast.packedGroup 6 0x4f42434239995633046688238811f13d426e4083811e020a19ac2c506690cf619e833f036d0dc664a8a9e86d3252422089b308890d9649e809f02210d8e27d84f311d10d76433834a81eb1be407a86f486b72174548434b8eba14d21a4c2a9031e0a4a195c4fd129108e611c89c9141e33cc508861b06550d062d7847e86770b34248852a866b069c147432b942a349c54081dd0c6a14541018a78864b16ac30e43238b96187218cc94708fa0c3e0248358861b09344c9824e860f198c445887485e713cc27d88e485e3105406283f885db0b1414d42eb859202842e340c9873e03243da42e7920a1da443c42e3927620c42da86290e5a17f2170c75f0a690b762e0822e85b723dc47341439282050c34c42d98d1a22e445840cd864e0334510421f843e087423d42c3836a26640db42b98e7a1c8438e42ab91ea2174473429f90c6219423f427d8f22206213dc94909f205b421e4277996e3322136cc91194d09a63a6859084c7214c2df425f919a232a128c9110ee1092e48e888e814f140405341dd9186077211cccd719d107766c781dc8407362c101416990ca197c36988e2829b12e40d18169029907e647a81f8845f12942d485a6845b1dac47a87e0833f250c0b1819e826f129409b4037806e046205ec4e90179029605080a4836b06d449f42278496250a06bc0d701a611ea108c06b090d07760ee8d98840707746cb41fb928e011c026835a83f3100420289470ed21f9a001c81b00061f7a0f7c4f9049107ae4a1825704a107860ab877e83bb365447c8d9283af214c3b941d387320e5c24341cf928613e442181cd9286059c0cf41c991ca27dc47541c58402080c23d41c388ea11e44aa41b38ed220b43df81af91ea1f7a0cfc25904a10616324837a829313dc0a4418192821c8c246814b06e6075c0ac80ef090d04d63e9813482ff1f443c2881a82ef1f4c40d41439326077209dc94103c2265434c4115934e0a4201dc2c5028500e639682c5027500de49e897b022900d601a893b0072251c41a8037127e00ec45d8719007214320a8c68d1159052e4a0848d0d31052610284dc828f1b94371847e828b1b8436f847e82870864147413b8e721aa209cc76911ea21da09bc7d30dc2169a09ac7d108fd04ce4a0816f0916155a098c6d3025f23ec473412d8972196c3448654823b24e43b74117926a16f2052c9370149016e02d847a8227219c434847e8017245c00540078f06001a082c777000d03ee3ba800680071d4c00140f58cf6001a05fc64b000502ee2d280028013142c00440b78a120022000c2eb00010216173800080fb0b8c000407b85c20002039c2dd000101be16c8008800b0614002406d83020012034c17f0009019e0bb800480c7052c000405b8292000202ac1470001013e0a28000809b01cc002403f80de0012019c06d000900c603380048057018c002402780620002012c027000100364a5802b004a14940158025001a10e421b8941034e08bc19a893f009e00cc4ec802b004a2504151822f007e003410681a7053600ac4a0804d004a0cd449f848d116e070c236845d078606e4406811c809f258423d812f096d00fe0158033045e00944a08947065600ac0128033128e143c00684391282083415181a7045e0a6c16687af0c9e27646658335127e11bc2038714801b25040158025007e00cc02789410f1200ac01281a7045e00340078961066a22dc25b827b127d013e4a0820d05b500fe723894680572504106803f009e00ac29281a716160c8c0658941026500ae01f8947009a20b43c4804f1282206c3de87c10056251c3b4890313b900ae49f8b1317a62d643748b91168a00ac6bf803f009e01a40e2804d0dd22e442c38c6118ee2a7c4a38789105a206c3d98cc717a6174c5da8a39185a29cc3188a5f151a34ac6758cb30a7a045c09b84c50bc234f4404853f166633ba01fcd2b009a33ac5e986e91722174c0a88525006601a45da8a39139a00fc4a0893f0efa2b440158a4d071224f402a8abd18ee3644659858d00f6016c57f8cc716b22d146bf81c5129234f403e8809025a2bf4186822c80ab25040a88033007e24fc3be8ad1127a39bc5a285130a3a2f4c3748b911292124c02a83ab15ce2b9409d8679151604e412f82f9089615bc22183711b5d015669e894917a601343748b910ba60544292803300d22ed451c89cd007e250449f877d15a200ac526893d0092063c73783890a2614746598d2b0f7635f404288031092393463182630b1e35346a7845516ba050c2ac805500e90216695804d19d62f4c3748b910ba60544292803300d22ed451c89cd007e250449f877d15a200ac52683890f7632cc6be807b00b634f4663880918ee08b2034c20d038a2d644a08e930da2315c0618ad0807f01a40a8803312820ecc289851d017600fc05b8cc7010a01f60a8804d0dd2250407d8bd31722174c5ac8ad10da22ed451c89cd1292124c69e80690a4a00cc1d98389196634ac63b8e751b6601f469c8c8108b22e9405f85cd18c60ea43778abc817f34ac0268ceb151a30b41a54085928236e4327894909e60c0c2ac849311720a8c106804d0dd213a468480ab011227641d38611010a2c1c20f840f1d76344c25e84e30ed62d6c43b88831592113c44388610a06157c3e085c90eca1d2448c40b797a601343748b910ba6) (ReplayFast.packedGroup 6 0x17fc13d4009819e039400480c3127a23d43df830310ba0aac1278ac10761093e203859083071e2442e84b908d2019c0a7c7110d2a03fe09a88e681cb0a24140803f12820024061893d019e032c0638285145603945158941189d03963d884f30c9e0c0456085610a62251c3c98a3309260bbc0728c15090d039e4db835681cb23d442e808d0166093c36d855d08ca193c5aa40e38f7e23d442e85a5088101be45c88ac80cf22dc42e88a8808b1da418585cc801301140a780e701ca033c06580c705020a24346800910d628ac2fe88b9092a02d401f80e30bd900260338611008a17ac1818009187e03fc09f844880130a24033828d019e184400480cf063e0b62004c47306060114037800903060df420d81c305b315844a340e3800a03fc0ef406790ba053c34688b911521e3c3c98a85092a17ac0a387bf060602d41558c15088e30fc0be8379005e121a022c5eb029e02d407380e501c6030c49e80cb018e0a14140827900ce25043008045047f28ac2ae40458c021d0445c868d160e135442e849511521e4c3c483030089019e0a788b90d1a09e414082850186038c2f58b07016a039c072893d0bfa1844033879311421e2418180450e4a1b3c38e89410e821802033c0c3029e18442fe827905020a1407185eb160e24f403389410c020b6418188451096226c3a088b90d1a1b6c26a871d057208fc39788f910fa0f5c30b844685b30b6442e4067819e14c2022c947048a08fc47c887710fa1dac1af80450c92300c03384488c2f221c4ab461189162502300c94302de094a0a7c14f0bd713ec27984070391053e05a80e701ca033c06580c7050209e4144814f10d628ac2fe85ff007e24fc2f585ec829f0a2413c8281018e0394073893f016a056c30080b5050a0a0414483010f62053c243803e8c0300fc22084868bff24fc07380e5118222dc0db8069124207ec07681410f6117f6216842b0f6117b6243817302f21efc2b082ab06be1c443c988a88bd7250424988968883058449f844102aa06fa220c0ef088100fe017803f027517a642e8ae882b705f40ad817302f20f5447a87bf0bce251c1af8941088205ac35c45e78ed217322f2c7bf0a0507263df81c90bc727fc4744185915a229c4f88185128d178641d89468bbf205c40887e68bbb125c6a245db883e207a2e9c103027e094a2e8c0cf031e0aa410d45cd905a1f9a2e5c145028e167c4a145438a4e150a09bc0a1013e04dc4a145c1800a121a2dfc055049116a62d488e48b7b07fc14c45a993c623b22d3c8351049169627d84f311d9167e162828e88cb1f2c232459982de11222c8c4f309f623aa2c7c2a105d90c566428af2825f1efc097430b862a1f643eb830a8b1b23e447b823c8b0f20cc200857d8f7e206a0f0cbed03c115ee4a4857b09122fc22bdcad71291130615084c08aeb21943a84471929205bc23845738f2203822b2c94304b2059c5a0447f8da61b5423f45618f12128a2afc941058a069c099455d90ba09fa2adc201085a2c72015c031005606fa149c87913d621f205ec0ad016201fc05e4115819e0aa408a829285db07fc17645538e8228f22a8c54b0e821c722a7ccdf19c2200c66382768a870a8c06782908a83103451d453f885610b41db427f8f7e14d2070c7cb04fd029e05380e08a7b107c5c2453b8f1e1e440a2453591ea114a28ac8f710ed143e416850d8f7e2092285c011002e165c17e8413077d114e47389e711d90f360d383cc889718cc22584528a0b112c69a444d889a3374678444d8a0a1132284ccf516450cfe19f894889ab1b3c51f442f8f6e1352195c90b12860cac217435d8f0e0d72191c7cd06450b863e882e088d310b423441178b76045a281c8fb11d1140621584fd885a11ea277c6cf11cd04c64348130896f069425b44e390ba23d447644d78f6e044c26ac8fb0d92119207cc0f9130a03c2227c9c7089d0c36010801912861e54049830c89a70c344a144d1927617f44e785fe892325040d38490833720c44124197832e066c23d44c1847a02bc12144af8cc221da254c82d0f7e2be40bf847e89471efc57b44a18f7e2da2019c03300d603c20fdc94d03f6121a24bc44b1a651246246855682db2b244a4816d06d111c64a4848b087911be3f5857288d3068c52544678db6119648588ee86ef017c3914181928206040a5c94100ae12341bb804d029511763d6881e88b721e44ed887e88b323dc47742e190c60b8222ac8351035060602f818085c31e1417043b1903209f43c7814685770aec11e4069836e01a4490406d847a01b412042398ba226a41d88c9b195a325411c41dd8ba20772229c3b11425113e1d88a10889b0ec4692444b8762349a221c47b0b2e2c6a217c949162d0a6614b89890531108e23f840d0eba1f7a208c7e113d21f8a206c7c50f8e11fa022c947070e01141af440b8db6242c472440985e6101e27c86db128510164a184f902de089a1f3c1a716090f8e16380c305290f4642e88ec8117022c3ef425b8112096c122421b8d921b3c4a1821b079b0b1414c43c3860a1eb21dec8f513950ec668f886b1a410d2606182cb06910eae0ce8051891211ca01ac051006a25a21d4c1a7035222a21d3c497091622ba1cfc0cf10350e6642e88ee872f242c4744395921613ec1e4438b891611ca1c2c93d0ccd0cfe21e844505f6)) (q (ReplayFast.packedGroup 6 0x8ea0d1c1ab034509a6134874e817b022405e41db860a0dca0e1c83101e5053620781c280f714640a687bf00f624f42928673127620c40d3848d128a11cc09489470686176c1bb41cb9b66210a03dc525029a1dac47a885d117221fc56c885d11ea1efc09489470d1a251424686db0e8223bc38e8949034e241c4848721060624ac2398883068601ea0a6c519073a1efc3b5848d05c624f420c805f059623d442e88b910fe21dc0ab81db10ba23d449e8351127620c43df876b091a08140a6858d0396119c4a4892909ea0c345a641db92861b6c23388ef034e25240ed863901b224ac6028303007e20122c6c93d00be13dc686809f0a16035a171c35112761cb43b5848d05c6159c14e894311ea217445c887f159224a20d1c1a308f50d461a8870e819b017406643518662148c3df88bf019e23d4416878906b60d441ce8db086a31dac1a88d9c83732dc40dc4581865a333a15cc3270571108e63b83890845158e2d688f50ed220e43ef4535853e09fa08cc09502310bbe48285b705dd1426162853485e30bc42844115833a0452134c26910a9072e2da88010fd106660cc81ca80d3251c19380688a8324ec41c856316a1119601080930f2d0b764858398844b14ec232418b840e062c16e41c1838208942a0429d8e5a0a722a1c20d0a8515f610785ca82a708040a9409b813624f2072c0e5129109c6138893a86bb1f141ae411d860a04722adc06112721602277c4ef1179154e109808704790ca60ab8d728577021c15d4041865201020dac18f0b1d06460aa81b480830644020454f82ae08f229ac2a10b7913be4998757135d0bae08982ea809b01341e4434994fa14bc1a48aba889310c421981970891139e3c485e889ab055c43e447f8b92263a1a5c6930a9630a41a5447185a20442234c5051a89038e631894718ee0e2407144498f6223ca211cc7f1a210f9e26484ad04790b0620a8d0483d7250c16081ea80571594015404d815601345d043db948e300a1ddc85d0a69054e0a98b1c871f23ec36a88e6845f170c117437b81863b02113c9a1044d0dc664580ec86a7174c402420391ea080a1a6c2f707020dea18cc47f025d02de27380b7079108d61db829a81a708d4638409b81a6026c088430f8ed223d454942f1997a3334659854e81c726d407142ef90021042175c8fb09dd0b760a28ab2857f20fc25042b9873a1004178429d8db6154a13cc2bf053a0a5a136c7690fb9093625c883e8473083c36d8291054108d663b894718c60e241b8422d83fe0f9a101c7690fbd07ee3b387ea8397054c2ad41bd89fe13d447641859072108a0a7c2030e3503fe27c894881db2f04498823881c72f0413640418082305a034c94708020c62028c93f02aa06f400282428057250c0b3894304b20734175824c80130a2413c828d050a033c06180cb01da00ac3c78791028e1e244a3885d0f260c0c49e88f50f7e0c2c477806918b2002407f896c80131ec43278009077601241a283530ed624fc028887f0d1a0ae40a884950842109c1eb807a80130a2413c806918b20a0414280c301960024076802b0f7e1e3c3c8814710ba23d4127830b0f12251c3c98303127a1ec432783bb0ed60bbc0a7887710fe001c1c781850606038c2bd8c150d1a12520c2c1850cba20fc16e849d09ca121c0e783db0e8217245608764830b06f40db8343128215240e5875481730124078407b8d1e1172034c28904f2033c06380cb001203b401587bf0f1e1e440a3885d11ea23bc127830b0f12251c3c9830302ae01a405c8549128101a63d8864f07761dac1778877118222e444a8893112224fc024806903fa053c3f98185117220cc418807b01e1061640f841f0156121c0188184829f1dac11687e713a616ec41980f081ff05ac4a0402b805612240768303019e03ac07f814f01fe056e2dd81b2829f251c18f80890a621eb42bd864881ff053c06780ff05b1053e06788330af903fe015848901da0c0c00480cf051a09e4144831f00a214c425080f1069a1eb2075c4f3080e0c2a015c85d005603a620388f50b2100ae14280ed051209e406780c7018624f4004814f10ba316c07087b1060603a414280cb051a03b41448279019e031c061893d0012053c42e8c5b127e0384181864f09ba158429884a1128e107c56086b90092161c055815b01e2038c3248487046a00aa074c30f01d603a447a807b11521c4434a869301fd01ee49f88c1116e01a40fe89470d720d640fd807b12f90c3e42e8c5b127e0c3c45b89470092161c25080f0861f21744548711061500ae015837a829f053c224868d061d112642e88a911720c3e0a9893e829f26444a040ed8196031c1428279051221ac51585fd01da032c0638a2b029e1f4c37282aa829f01f40a084bd0196031c51585fd10d6152c0a781838f22051c185414f93ba019c454893f128e23042c3830e81db1ec425c80ed0892053c13c828901d223d40c187d30fa2152c4ee84691151060e47387111152230445c81b6829f16340a780ed030625020a7c9471692053c4544469918206da224c7910f1e04d40a382aa8883300c4b2430b8f7e0aaa072c4f908e1020647b84ee801303940678561128e250400487c309260c0c0638285050209e4144885d04fe0aac4a186010e221b8c37283b115ea02cc002883f01020c7c35c88a91172) (ReplayFast.packedGroup 6 0x181413840278282009c02d400b801601bc49f881707ee1e443c782ab0776083c0a38943054235ec4a0408f90ba0202039c2c3127d01be49d806f0b5a25240a48789128e002c49f83f107ee0fa429a80c10f262abc3c489470ed6250c47a85df107e2184039878f0f220514112859107920f644a0833b029501be4088817011e20fc25c83b700dd0526716814904321e244a3800b127e0fc41fb83e90f2612e41db8073018213dc26e84df12820b140a584990a55052e49f818f1c560e0c1a18345037105262d6883f09720edc06d8789128e0fc4216408f902e036406d800b127e204403783b7032e2524047893d0315023e0a9894280df0cac3b581ae80c7018c2df400b9292205c40882e10016036449e806f07e21e4c47a87df0ed62abc29a818a80df1e4c40b881105c21e443c7800b00de250c42e88b907ee1e2406c808f07d2251c49e80cf12761344314862b029205b4456814712820b140d3814b129213e4132416d9286217445c85671282138c27f88d910fa2524564816f092611120a4c8170555023e4a18793102e2044170800b10ba22e406c893d07e20fdc06784d1011e23e40a4406f80de24f406c406f913a226400582e1102e01bc0c5853b107e15d40b882f3128101be44c8789102e1e4c037816d03f6236427141fb87d207ec4a3416d80de2374067881105c213444a188911132002c1f888170f26023e4a480cf127618ac31484f50fbe0ebc3b587eb155e19841db816d10f901be24d800b0f120fc440b83f707d21e4c4a18941058a0aac4a08943128e081403784a7035501be4a18205011e2522005c86b0f12251c3c782e1102e0fdc1f4879301ba036c06c893d0016252429f8a2b117201bc4568151059e062c4a08943058a124c0b784d909c613ec132832307a109964a182c5092614ac0b7820f052e1e7c152879504ca0be471543d192860374167861d12820284162850b076e08542df400b902e204417080dd01b6033c49d84d101b224f4448800a83f7126c22983d111ce250c27f820f12820b140d5400b90d623d428c894914560f44213800b07ae211c22d866103f5002e316800b0f55159e35086a30bf1077e0ef84d90b810b86067893b05c238ba179c94905e61522170c0cf127616b44a080db01ba0fc440b83e912921e4c17f849306fa0dcc032856710d628ac13f82ab09c61e244a1820f09f6251c16281cd0a3e0e0417045678f262abc3b588b911ea1e9229ac3b70499146639b8622822b14a408a4515866212345bc4503927a106402f8554876b0ed44a444d983be00c42ab44af917222dc49f8049128d12a620f841312b5127e42e8c5a88171f2c25789ff081511c647a83aa88b3104c2ca43b585f21ac219fc13303be00c419f42ad92920c0c2bd41db8d9e11620b1c6650a29047e0b181da823324f408f811883cb25240f281e914520bec1da4243855a090a216c6b9199d0f1605a808d078910ae23d86b91c2102e649d82a9017101be29b806e87c724fc49d894700922cdc52e43db900a21742c843b5900a1de2180c949060210ac07243ab8f7e239a1bfc6cd0c390d0632f8340813324f404c847085c721ac6b942d38db623920f7c1e900ae050a0f5c2a303fe0f8a0e5c47d075500d601a83b4835b104c02b805d0b2e20120d5ca5914a2072a0a6c94302de07ba085c17906fd00d601a81ab006a06b447a814d10d6042c25087bf11ce1b8c372883e835724f402f88310f7e0b8c6e3410b882606b447a814d10d61efc4768453128613fc473820f021612344a48303085a10ac0b782c5148e250c52c82490c9202741bf8872829b00d40d68ad90f7e1d0436d8d030a6a1a2c6f840cd828e239a01ac1ad12760f6c43580cd04fe23d43df88e711da18e437286e3095212340858db3041e250c43588f5006a25240d5816f085a10ac22d8a4703d61d840a3849f08f60274269824904ba09643ca82d30c9229440a68926819b0f6c435893b035a042c13f8943129210b421580cc87b7257c0d6839b8aba250a195c39b0b0106b60858dc50a3206b449d895f053a250a0d6c525035a250c6d58ad9035b291428c8dc10a4a14640858035035a042c65a42e18f2a0caa085c947021637e20edc1931452078a085c2d9128e22fc41687690e961234209810b10d6076c085851883b709fc47a87bf08b6239c476820f028e18e40d582e100ae076a085c3db128e20b43b4803502150f6e3df895f0776250a15dc72d057624ea01ac035076b1e4c198831f0946251a01ac48d006a2f3203dc6cf025d00d601a848d00f6163c435858d0f7e1dac47a845b11ce23b410786391b6606ae4a18949060605bc1ed8964806b0b64209858d1286163c435876b091a23d422d81ab0b1e01ec2c68034835724ec39685670356252427c830302de25940f88aed18ca00646f4403580fa250c06481a310d61dac47a845b091a252427c8303085a05bc1da80cd14ca25940f8849f006a251c57684870a06291c206820f11cd06ae49d8947035615b426c458f92be163a05ec795017a121a2ccc4f906061662066c0c9019a11ea2c7c9430b1b1efc03d83ba8a0722fc32e8865027113f61688942895f1b6c1cb446785a219f21dac07d09f90d4645c885d10ed0b8e20f8419103d08ee36785028357251c2b6883911ea22fc22d84af0f320ed43f5412b8256)))) (q (q (ReplayFast.packedGroup 6 0x1cb406182b70f3a267424880d50d82013c04940d59282069c0c040a7814a1e4c3c4834d128d029640e81771152186408481128127082c4b0402d8a5e2aec5368e9915a100a61978372802f104c0d5400192923a0c4a080eb050a024c004893b0606002c20f8289050200041fa80d907e238dc1be893d0156041c6094001801224ec0748029002e004400a8093001224ec1818289050a002c14080010282035401680a701bd00b614280930052005c0088015001224ec181800b083e0a2414083a3086234c405580a502de00b40a94141883e15741818943029a18040b78153012e077c016817b010a38aa074c055127900061428093001224ec005841f05120a040008141015605e41e4402d8156041c26c88048053002449d80290f260fd42504029805a024c181800b083e2504249885d01d2303c2a4816b005211ea086c7b3033504263c88a8281cf134c4a040db833211ea06ac109021a34c2068ce37100901e645b80e680c72524004893b1282036402aca7b094100b64a48285005a03540688a2b12821574534402d92923a0c4a480091276002c20f8289050a0a04181805500f2002c4a4809300120a24142828110d624ec4a4802d080e13cc238402d883e25241818c0f127a00b436d87bf09960aaa016c3c90156018c0bc802d145501e64a184f912820534300816f012e077c21f837d0f261282031c86b04fd01564a48093060624f4004893b0016107c14482850502036c031829d01ea24fc02a894910d6002c409840880ab0f24055807902f2259402a821680c72524049800b083e0a241428281128613e403180971292250c27c8303128218040b781df02fa10fc1f5837c83a723d41ad417986062504715849302f238dc24381079282008c44b8165127e0a74129402980522baa076c325127903762098a5080f32504209849306462214402400b85120a14140800b10d625244a080dd1286053427c816f012e041c1dc80791d0613644b288f503a501e6049894900122aec2978de311a215145cf80dd162a2e9c142894114d224f45688e591866175c4a1800b10d60a04144814d00f204cc08384cb0f7e02043ab8b91123626ac6c38d5d0a5a26b43058cc71a560a344a38c6307e233ac63b80ec83a71da4170410785020a244a480dd128625041428093029a025c0b784f90c0205f408340ed929225040a68943012e05bc27c86011a7a28c46358c85062a28045038c7f047e10ec6a680ed191632340e681d2847f34f40ef84d9087e34e41b8417d928225241818493157225940be81de82671404014813281bb2524005810701ba036c11f43258e4e06e42d580fa861b20cc3df881e80c7024c140806282a322e40a842a58f7e2faa0f1c8f519d9067e20d895480c7142c031400b8016041e3df881f10620c3207ac39d07420eea005c0cf1276002c418850c8127024c4a440e7895e230407389468127024c004893a8153250c0b784d91b96373405482a48127024c49e8849033e250c4a0894902de03d41448285050213e424982490f3e1bec05080a903be0184278846e8127067c4a18941129205bc14482850502036419289470926017c0f184f904922d040498107000a19241ba8e7505f21e4c18f8a290677127c49f426196b6116c43f88c100e5067e13087b3033e030c06a80d11276190c130864d033f03d40cf830d927600244a4419f8f66067a130c0f5019e03643db893b033f160c47a87fe81eb067c4a18261127619140cf89430b9e1d0418680f50db50c360cf8943121509860cf826081cf039c19f419f9cf22504144828505020cec1a2836f01b2035406883250816251c4a4894310d614040b7849303c613e44a1816f00be0c340cf82490c92041c36e8e230f260be462d8a29127d0dfe4358c5486df24f41a287cb10920dbc418833a86df20940c1c78f03050d1619d8e34864b1e2419243298482091447c8328867724ec06580cf0186031c49e833b1c650cfe46084af06b10cee424886b0f960ec447a81468667018424d8556865b24cc3ab89aa80c7018c1db425383be094a02dc93b0e4e1f4c2d5837f00b6256a192c835064a27e440e432b826a1152192c78908a90c8e09e810312e90c6617e8e2085e71e2403341a3928225240b7848b0602025c0d1833e85c3300c61142dd840a1dfa161c78f0f220c6213dc85d04f50a960ef8165090d09ee47b814682c722fc0b14271928e11f4024894c84cb2e0c24d816c80772c6401d4227806a3862046c08d09a50876113824883c70b4402f81e2840f2524181827a83f70cc422c41ef929213ec48741d78f8e158a0e2c3c9186e18e4169894283731b6c2a841af8be616c20c5c7cb05b905b60f7894082a7124c2cc414b9aca24ea0a4c433043a2c720a3c8eb13f6239a07dc7d3031503061718928809b013418e894680df1f4c192404d92820f941fa804d127a027c168805f022101361988941009a1e4c0d48066809b013419883f300de25041fa859f0182081c3e8879313ae143c425831d06de21744a3882d0ed2019c27388b706961e8407d811d07c2075c46788c481830fd44a0833100de0fcc2cf804d0182252427c83ed0f2615f42878b11013a0dbc10b8b8b061503063c9869500cd01361f683e5128225240b784f90606124c4b2837512ce04f44eb804c80df0ccc19681c480b7) (q (ReplayFast.packedGroup 6 0x28e4a480d900c221740518107116e1ea44a340a38d2a1a4c0f7840d01d2028c4a140e98d2a1a4c42e840d0d9e23dc11a80d90082242423f810501d2251a082c94919da0f3c5748105069503a64a480610f51036602080d90d9e28fc1648c43128625240b7815103de0a2c19940d98f7e24fc020806103de0a3449d80a312860aa44a483030926158415a89470092254c298827d03361e4c1758b370eaa130c6f086488147257c261808e81031a1c09a40418f7e01044a4806f927a29ec24f404180c21b3c04080630e4e252449f804101d2035c49e86cf01b210540c783ef03160b2c29085170a4e01bc2aa813b1736044c51482fb0389020649e893f010206544a482f30dd5020649d893d0146107404040a3927a030a040c04110ba0204263893f0986252436788f706c624ec030811903ca24f4051885d010224f4381893d0082217404089490d2a13245348a7b10ba076c48488191036209c08840a390ba24fc53d82f31152251c24284af03f9010649f8949127a018436781ef04a2105406c818d1286063c07a88f710ba02041b180a3008228a409d82ca8083252447b8363082a007401182fb07b61de453b8041128d094609b808e827322fc09c41598d020562101c6cf04f507be00581938d9e0c2a005c00b0419035617a84868017035417282d70af224fc00540d581aa15dc005c00b01aa298a005c193129224ec06a894700c236e4249830312a607044a1800a8383124c755830312a614c415a8bb912760aa463384931d560c0c00089c2832724ec0c98949092621243d9893b01aa251c02480610d861d046338c430b9e0aa44858a551d5613cc18185311ae225943c9883302c22df40008ad48327250c0a1411d928e047411341438002289208ec19308da118c138814281ab03544a4400b8016289206ac0d50ac1035e15e871c81ab21743b48905023a250c06a893b1ae633b45d4865f127e07042188433146a275c06b41c18f6e0bbc4a1816f09ea250c1b486b1169a2b241828d7506ba0b4449e857f0ca5058e42e842e82b316bc3dc8410823b0354361814081ab23dc1e788b70d9e21740f182350842047442e81e30d9e23dc11a88b71ae61efc1e7890902b221743b48163127e23dc45b87bf079e0e9c21480d5105a3ac20acc067115e0af408281c1068220b4101411d823a22bc1eb842703de244c12f8e44823b01840fd410587ae0414722811d04a2232206ac19301a904de09b82690d86183c0ac4269929204dc428423f858a252409b8061181a06a474d417d8d0e05f20c6c93d05a20d920c5c93d01b208fa0acc1370d0e0f1c49e800108c200042cd8137826e054e031866881af24f406b815308f5050647b818a824f0cc42b8409b927a105404d81590c760632031c127127e018c16a878f0d1a32e43a287410c1a0e4c09bc127023700d449f411184d2156a031c83100c618542864063906216e41648061127a387c0318127127e09b419d406380c6046c08886bb026e0abc0a0426d927a20c416f85b90e4e241433288b910ba0c5a093c58b0f12162c09386150a1d05660ac86fa847f0284544423b9286006423242358f7e23ba01bc555006d08c64018cc7199902ce233894280830b040208a2a811b02cc046421785921d04147413f806a3812095c13f0255035623e80d484170cc4725420995962aa20f5c41f0826208a018c941034e2bd4018855e813f250c04f8a69134210120e3c18f0a11037618e80dc835f1efc6b641a58b422e7a083c495020d02a60548940834706bc196416b813a068a0acc9950b2605ac10b4015802a0562075c22301d5036e10680da83371004186415190ba05420ccc725057503e607c893a81bf1f1c06f410f8592028408785d88303148c15c41439452050a0bec789065505e645d8789115100a60bc80291dca3b9c0bc802916561514296818102f205f449f8c4302f200040148bb283032e445ce89ad13de2ed42998a6d0a5e2b4c55e829d0a8d05f60148eda82f33b0c014cec906363b4c5a28ecd168a2f0c4a18de3063a1e4c536852f15a62b4455e874100523b4201bc037090d05de2668dd9145505665158a3281ef24542f080f682a724f420c8099927a017c04c414b927601240a5830d01e50536482826c8283044c09740db841e07fc1cb894280cb252418080da806f01940358036814724f404a83c501450426247852a820f22a43c9859281d7005400985270469037e3708c7a81ab0c9c2918472814f197c17340a5893601842c94093813a08c412a40398f6e08ea016c15505b900a64a0802d168a1cb45a186ab0d4a0adc6f18a6d0a5e0d245988ad115763abc02f841d0bee024c24680290071024e02f8af11156029424d83f30b26252201cc20b04121ec46dd402d812614cc5368ad10a5e2aec01680c5165625045ac854716c21cb401c8b75034a06845b581eb038e0fbc1f989a308f60bf45bc40938a6629b4568852f157617dc2f7894301f6024c08987910a8e042430c850c8127024c5958b5916c22dd45b680a70a6629b456887931d89029e2a386a70d3622a2049c02d0a8e1e74294404f8a2a0cc420c805f02b21c8a016c02d0a8d00a617e8028805b14cc5368ad10a5e2aec061841d0bee2cac4a08b590596017c5b08b7516da1a9c34d802d154e029c2998a6d15a2250402f852f1576) (ReplayFast.packedGroup 6 0x25242798cb5076636e418184930a9201f470e80930c9e124c2798947044626fa049cb7f03aa254c40c408380061efc57781288077024c6dc820d1292000c162895f0d7a130c3d880830075024e6dc820d1292000c049843109862d4a049c943012a217402982b50a4a024a04ac85d12862524279854902e2014c15a86c90f7e0834001812d107e02540d38b7f03aa07ec09489470a7a14c204ac05312860ad4049c94909e615240b886c9025a20fc047c8fb17521d844ee408382de13cc1d28093133502065bb882a80fb15cc26b405384de251c4a48493000624f43be893f0596030c45d80530e0a1994482876905c6298203dc94902de13d4494815d188901be02a806e80ef22cc666844f114a285426280550bba01be2a68d55164e013a034ccdf0899016e2828a1680b3125c50b40559b0e0772027cd87029d00c60188940807318e42204037930205aa00ac6c90281002e1d18014801308744a140038006080c01b800b137a000c101800b0a4e00244a18003009e251c01c8120809f00244f980028013000c0278947006e01544eb800880ab000c4a18162809f013c00180370016080c4de404f8016000c4a1804f1092015406283f703de243202ac943009e00dc1548741031e000c2e7894f1092002c18e8049080225242498dad166e189c0f78732809f000c4a186c300160c744a48037040624f40628419178e37ec01c85110a3624f402f894909260c0c03781228073000c101800b018a0c7420081b1006f000c101800b0a4e25240018203007205bc21a803700061ecc482893f0d1a22e4392866500160c4a01cc949092600dc49f86650e4a000c101800b020100de00580370006015201bc003007200dc020c9d7127900e60018041006a24fc005813f066200e44a38069080211f4024807d04061e6c21c87af043e1a14532808307f20d9c08e4041806e24f400189d7044e251a01bc00304060104005805900720b44062800300b6013c20c805f06ee275c24680370a06047a02dc331001501060058041128d016602d893f00b200e4346893f117e1c9433283090d5a000c33289051292122c06088bf0ed204e414f830702b1016602c805b80061edc36782aa80b3251c0c0800a8073002c001803900ab148c10140398006250c02a893d007220dc01a860880ab2524001800b128600d449f813f066200e41534041827e089c21c8cb08073242c01c400b8016000c0f9400b8016000c139800b1286000c101894700aa1e3c3c885d500b224f4162807700b224f402080550f1e1e442ea800b00060db202cc00b12863b5c4a380030406002c0ec80559292000c3e4800b128601043fb894305a2000c10184f502de34b424d893f1172316c359886b03ed002e4a4800b00061d0c0058693000617d2005c94910521b0c020800300161c9c5d58c0d031e1c7c15481530be1002e41486c30006080c11586eb127a2124486853100c2002c3654041928e252435a8003040625242148ad9000624f4424890d0a4a04dc0054031892605b40c7400992921fdc49e4003800600244a484290d9e21ac0974009801200d400140098062000c49f84ab00aa01044a4893f006200240da40418062000c49f8e0d128e128c001804112861d04367894904160cc4209885d01ea16cc238405592be250c0208947127620d4393805500b605fc0dc404180b2010449e893f0062358c3df84cf011d0106001893f00b200c44a38041032501c63df8a76808324f416589490012358c0298e0d0916069c2518221129213cc00482a90596105402088970d6d016649e8949128e0b2c02c403180060a0c143807101fe2524072816b091605bc17d825500621e52038c0030a4a0e6a037c63909e61792031c4fd013d016649d85b911ee1c9c53b8541107205340eb840d191e0a7c053865f000e184c04f40459bc2147a020c4f3082a0b2c07580951d32016422140038006010449f868d0e4a25244af8493060605bc27c886b12ca23dc179849f0cca22e41c889470f2621f42748db31805000e02086cf11f603fc4a4895f09260c0c0b7896500c6063c1628e9b09b2225c02e8003082601141ed400390d6000c0bb807a80c724ec020895f10d601ec26184cd028501161ce83a10555010602089431292310c03740418082250c022805590ba252436788fb0f7e0d8c2dc88310fc60ebc393806307562ae44058a7712f2251c24e8cb5191d01164a480411286000e47d85b910621efc02a800301d90106038893b128602044a4893f031e217418180f508261b3c47b8591077e026c05087410082217447b86cf0f7e0eac65a85c7101e251c40a8a6f116e0d6c022409b859616247054081929224fc49e805f0596026a038c943010224f442e86cf129223dc2c88741127624fc154818f00020c0c24987bf0ac211fc2ae8235128e36e402481c100ba015c3278071177220fc0b481710de225946e78161083e0f6a038c64f127624fc4a380490552063c2988587162203cc038842b0d7234a418c834307c502064a4860305b1018e1ce83a108a5010636780610146018c6068949035203a402080a30e4e1b3c03180d7181a1a4c4a1808101b2251a074c2c51d35036647d85b9081a11fc0c240818146252402080610f521c9c367806301ae2524030817d0102251c11f84930606250c4a983251759))) (q (q (ReplayFast.packedGroup 6 0x382420f841d1d4e207c40c893d041a09144ec80cb02ae0d443b587db1a262acc126404b8096133c259805b015a02c403f805901ee0f044a3878903d5012e2fd820d00c6016456280f700961e9a031c05b140a02aa02dc4b3016201fc50283c080b32f945fc84b30bf500ee5b9803a8007000c4a0405790c60ef202ac1671be5011e60f823111a5011610684c0807725ac22784c5006f177402c80370faa00ea018c94312820b1410c894909261af41da8b190151002600480310ab100fe06f82be8063011c02a8941127600c449e807900121efc18f89490852122c57f82a516c6107c279803f0089015649d803100aa24f447a885d00b5015602389410012252403c842900a9011e47a893b006224f400487bf129201a425d84cb008e217447a806300ad011e57f8a0509422fac18183c90f26011c4a080090976252418184cb077e0284018893d1bde24ec26684c300f2124c3638e2b1cea254c18884eb02ca01843f582470bb2043c05b87410c7a0a5202bc93b001201a426584c3129210c421983b7099a12ec47a87bf1572011c4a4830308260efc0508079063a36c41ff83fb0012382442e8031127a24ec4a0849300ae1ea473a806109d605943f582470bb214e408780b7042e20546e8812480d300243df8031127a252403c893b1282124c0348031128201e442e88f5127624f4004805b00a901a657f8a05094213cc181803f0f260062031c031127a24ec02dc831044a2e8a02bc2cd09da105c0844055873a1fd2023c767100e274a01fc0091b722524249830300f2168a01bcd5d00a9005629280148023016c49f400b8022002a018c94900f215a200dc9490ad100664a48e1d1c7500562148014801301e4004893b00322bfc49e87b7129223d41dd885d01b6250c0de82c70aca08ec3248943058e250459c8ab10926017c0b781a100de02cc23d401980f20c7447a80090f6e25241dd885d01b6250c0de801908321594163823b1cea250200cc0090f6e0eec4a188f501b6250416280090f6e0eec4a1893d001221243e58949092601e418e87a909f2005c030838512161bb40344015863e072a004c941129200544a0800911ea252403c885d049e15744a182c503fe01342498016802b01e449d84a1054a1e4c20f849300fa0064528855d00350026004894912821574031400997a62aec33b894116b2278446b801517222ed451c89cd17322b444f2893b127a2c241a38a4d1a7a252403c8d2b00e224fc5a28e6f03da063c1338c6d152e08242ae894309f205bc16281ff15fa071c0048ceb00ae00dc0188d4d1a9e34e45ae8047007e01d2038cd2b17a62aec33b894116b2278446b801517222ed451c89cd17322b444f2893b127a2c241a38a4d1a7a25242ae8943174e13e40b782c503fe1d5c57e8355001215bc6368a97041201c44a0855d1286252457e8077129201e41818e3080e333ac02b803700e200c201bc0371ab901c65f088310759015e2118078802b24ec4a4830b041e25043648a69127a2c2455d867716b2278446b885717a601c46318a5f010628e4546894309f20b140b782491aea2b445d386d5198e34f403c80371aba32cc3a38c770712124c1238c2d1afa174c4598649011a24fc5a281ed031e015c0d184ef190234e406980e3002902364a0894909261efc046879316c5023642e808e806f02744a082c51292069c01b846b02660cd2038c071127500c6663803080fb083c106830a80d3178c4724015997a331c1e5896b05e209dc4dc844b00d211a400a4057928207a402b896680f321744a388b7127620d43c489470ed21efc47a8eb080ef250c16281ff14b1006e4a182c5039d006600c801b1ce901be17f831b06f1016e150818f037d013e12b8242806329044e08076802b016c0374003802a013c03e885d006201e4018801510ba23dc001807d058a013c154818f0ba20a6451a814711d6085431c80970a1501e63df855d058607fc27181291036025c31c8947106620c404684d3015e02e2018c07d058a00543df804f031e0c2c154821b10ba0b0c1cf883309c618e40ff855d129205bc24983030062094c01c81f100f21b9c4234083834a2c5203ec0150735013e027886b002a0b0c0018015127e1efc1dd8943058a23dc027886b11ce22e4332884d075221ac10786d516fe11ac4ee404f8f7e252400a88f7127e217445c804f0b520b6c2298639041e1b543698943058a05bc3cf8d75107e0e9c0ae81de80a72174701404f927e00540d388fb0cca22e43df884d10ba04c41c78a1c8077013c2a6401580fa000c01d893f031e1e244a3801507660aa4533800301060054289851d00fa00ec3c489470f26014c3b6408380fa000c01d893f0f12251c041407d80fa251c00a886b000600ec1ef407d802a024c25f84b50a2614741d9807d007624fc0298949060628ac4ec8ac7007624fc02489490926000c154818f06060ecc00a8a2b13b236e421887b10ef601f4482886b0b09024e001803b127e020e1d9801509b501f60018aee802b00543c98789120a251c1d987910f1e014c119401580fa149c4a484f3098e1efc094894712be36e42498de1128600545978003007601f429387bf0252251c4a484930e760c0c478407d800600ec49f82a91d16250c0c780530b8a000c01d893f05523a2c4a1818f00a6020c4a382b50f7e) (ReplayFast.packedGroup 6 0xa8c18184f311ea12240008793041a10a43df8525034e21741c58035010611e423a82790376359c0fa8d230746009a000c941000224f4339800880030004298800105b2212420f8009063e0f4c27983030912000c151820d0852114415684b300862bea041c947105a1da445b87891d6101963df8065001206740008115128600cc29480cf04722174472402d8f2a0acc01680bc80cb25040468943010600240648064811b1efc02e4083946a002203fc943090e03fc5c7401390ba004a02ec8f50066017203ec1a70352063c029893e803722e400d407589c2137c03840738d1a14dc23b4071881e067a036c8ed11ce083c035c63900662e3a030c04b0671017636d8398800300243878061127e1e2442e806f00ba002415180cf0a4e23d4002806712820bb43888943000208d2030c05d00c21e24037849e80c30024387405d80ba10dc21c89410a4e0024106839d0e0e0cc40678db108060ff420982a315de069c5ab848d006a024202ec3310012083415180cf0a4e0e74691841307fa1c244a08b57006a19fa009c03305a5003e009800f1292140424487bf0776081c4a1405b8db600cc0e440519182002424f84af032224fa025c0030011010e044866f048100a64a38c63071200a4501403b9afa00ea01ec59d111a092c3354011808607a4008403380021572017c161037e03bc4b240279292122c00480c701961ec42808b46804b07fc1e6401b927e0acc46084af00e500666d68b37042100165c180668003252474188e100023a9c31c894912160c0c004800300320004002893f0566238400d8043004a1e4c0438c0f004e399a012c02f001224fc02187930566056c752803d07ea11540788033004900f6004804305663a94013401b80021e4c0048019127e0acc025894912160c0c46d88df11c218e400d84c3086610c4030894717fe1ae40248087181e206c1ee81c28037121c00480030566252418184470c5e115c26783a50966006c017c9470d72016a013c0fd00d600960178374800b002449f82b3129238740aa803d096213343bf8a2b004e001401281be80370a4c0ad854e8003006402589490606237c31c800100ba01440368949003224fc31c800100ba002400182b3060600f400d894080db121c030844708ae078a030c04b090e252418188db11c2132c1ca83d50bcd01460048003041a24fc15989490606251c57d8e1d007a10c4258819700a101764a482e88003107c20981af0002251c6d989408003104c036804b0c72252418180090006006449f800100ba121c20f820d128e01243248b3b00c225043bd8b0b03aa130c39d406d883e06ba030c9470012031c065819b1d7605d41af405d841a002415989491c3a00f426184488003107449e841f0032002402588e10c7200042548741128e066c4a0893f0012251c024841d127a107c4a483031b7239bc25b84870c922cec327835f1b9e05cc561403d842600240438e1d096201b200dc019127e18e4004818f05662524181801b1c3a2f7c01e8a2a803718e402589490606121c00d84cb14560e5402e810a8037121c223817b06f900664a48e830032132c4a488b9074a0e8c025830311b6237c47080090c72111c02c8947128236e46cf401991be236c02588e10032395c45c806100360062030c94700b320b43b4830f00b1006e485870b1cae040c0258649063e18e44a484290912006c038830300c20ac406840198036006400482a3041a012c4a4830311be18e40bc89471c0622e471c807d0c92387403a407d9292002400d801900e20a8c106806100eb130c21984310f6206ec4a0406192920c0c3c98973127a22e402588db11be23844f38639088e10f40b88751107e08bc07d845d169a1f6c43f401b91c2006429b89411b7201c400482a3041a018400d8291095a277c0048003054604a44a386b9094a154c167815700ad01864a48941092636e400482a300960c0c47086390252251c03084c30a92378432480750f6236cc06a40758d3e07541bc40619292124c6dc8009041a2a8c21882f51b663784243401b818e158435c894680331a3446f88e100321e4c4a28c5a8033012c4a4890b0606237c4f3863900ea14942618179128e127c0a8878f0f22126c00d8de1087a006449e864902e2107c3a083790ea2018203ac00900060a8c106894912160c0c46f88e10c7201d44a3807902a2126c03e88df0c72242c470804b00e201d44a3807911b6242448389e7083e107449e87410e3a1c8440f868f02a2126c45c8001001208344a4850707ae25041d9807f145612c426a819880ff36cc4a483031ace0024151820d09ba348c6f0843d09c22cec13581d1053501f671d8019086610c4258806d010e367c4a0406180c2368203cc035128101d64a48303095205e42448e570852378406840718012012c46d88df11c2104c0678cb50a4e251c45f806f024e0fe4346883312a207e40bc830f0fb2016472b406f80121c2202ccb4d10fd012e4a4890b06062384004863900060164025806980120a8a02cc93f0566018c1ce84cf096602b4058807f00b20f02031c303015638242fd8059883e000c1598089103e12a44198947041a018c5c3404b8012000c044894912160c0c47086390096002402c83a30311016e6dc894080b3002400180891292242c18188db11c2279c31c8d090156)) (q (ReplayFast.packedGroup 6 0x2b4455e8187001634e40008a391ca5004e00d841f129205bc00282c5002e000c0ff80131092128c4a3895f09f2091c181818710d600441a94013801224f40618012800f001c009c0090036004a00bc0090036001406780031282004e162807d1319003e00980211282002400d885d11ea001400787bf0546009400e80090f7e033c06380070f6215844a386490d720c62003c0090006033c40c40038f7e36a400d8789128e1e4c0ff80ff0026000c0108007070e0e043248795012e039a003c01b00120014007801301fe251c15189411b660094116801f018e117c0af89268007006c00980ff0f12251c00183870702007c4a0400380361e4c00c81ff16fa000c03589408007006c00480050f261e246958013174e03fc6598c7718c6251c0ff8bd312820b146d981ab00be005c69c8a0519d62af40018a39185a001c5ac8060804301dc4a040078012251c1c48c770052318c54f8d3d000d007e00d81ff058a327200dc0131285001e303823719de113c02384c5003500060008006800b0004002401d800201b2007c001001d006e000803680330004271401380021572008c00104fd002e6a48963176a3a2431b8228800f32045fe803a800b001c002885d00360014003800b003a01a442e801100120014003800b003a004c4a3804900d2100418e885d12921f2c20584e3061618e43fc87fd041e1b8c372841306061fec41f836b1d0604346968e3706fa02940e7802b0592006406285c6802300444a484f90606002400989470092217424f8e83003e059c0aa8965005e04f45c180511151006e49f801a803f104c181831d1c6e13e420084871c76022404b83f11c7e02d407e401380120bcc34a871310ba25043c48a95127e2ba41328693026a004c4a4804d116e3a0c00f885d0f122a5449f87f70081007e2c984f912920c0c025815b02de091c010801f025623e402c402180fe08040d6401d800a002c0268027127e2524003806900620bcc3498695026a22dc0ad8005005a3a0c01982f90042008c00e838115f61eb41f485a7029500ce019838d165100ce4a482f90f5a32ba018c949000a3a0c06e8946805b2174008402790ba001c002801b893e00463c8878f102e23d4066400b80b6250a003c00500ca24fc03c40059282001c002893f0d1a014c0c140078236001616c80090092250415987bf06161b8c372883f10361b6c4a183b110ba23d4271806d1292257c249816f0606061c01c82610ed61d84002854b06fd0016419882d06ae251c4db8358800719dc58a896300962e42000c0090546002401381570002217447a802d12861efc04180030cba20fc252894112920ecc04040018002002442e87bf11ea020c01380031172055c02588a912820834039893d000a12b426183e70aa616ec003885d0f7e23d4041894100120ecc0138157097a11ec5bb8948800f277407d8030800b0004004885d0f7e23d40418003093e083445c88a9128214dc34881bb052e032c1628943006608d40a284bd1b723692001cda91292000c3b5803d0f2624fc008800b000a002402582b3004e055c3df88f510ba23bc0198943040a096c72d80870aa6250412284b11b6601ea002c03d0f261efc47a885d002223bc004804b127e0acc01381570066250c02481b7037e120c24089410566055c102825b1452079c1c082f714a230846b3807503c1000e01e87930f7e23d442e801111de0014004804b127e0acc01381570066250c102825b0092252400d856b10fe001c41980030f7e23d442e801111de00cc4a184b11cf1000e001804f05ba1e6c12c825d0906120401a807115f500d618180711c6d001e004804b004e055c0198943040a096c31c88f50f7e2a4c04587e7047a001c258849d09ca00d200dc009004e055c00d403d80022174004893f004e055c01e8b831152006e00d8940807b000400487bf11ea217400888ef000a012c49f82b3004e055c0198943040a096c31c804918b206fc45488af12820cdc0f48a2909e200f43b580270012012c15981571282250c4a4814902de057421f84310962154c2c3847b064225ba01ec2610ad60f5c2108c03007900160008009009624fc159802702ae00cc4a1820504b623d442e878902b617a445b8769000a0ca411e89410936354c258807a80230004004893f0092012c159802702ae1efc42e80bf002220b43c481d30bd2019c0d9830f000a0cf42ce849b017606dc336834f04c6045c2508543195e0f0c1b540118ab2250400087bf00ba01bc42e88f5005a002401380bf041e24fc0248157009600540088e6f127a0f7401f804312922ddc35c8d9f074631240708063094e0112013c8f5000221740048d73128e156401982350dc21b7c02a893f009225046dc800110ba23d42ac802d0f7e01740378033046a083c4a08015127a20640048d73128e012c01386df007e010c1d986e100aa39bc15186b91b3e193c18c82fd070e19246098089094e02b407c405590ba22e402b8a1c80870a8c04380c701e500d64a48c0306d2015422340279292217447a8027005a250c4a082c50f2608346b989470012100441987bf09ea2d2c0e68e750bb500b6019853b0469009e41987bf10ba23d46b9894700120d8200ac009084a11da000c0011291000e1028387070200b2000c001002a000c4a04015927e005413a40038012) (ReplayFast.packedGroup 2 0xc941000a1efc00180070012006c4a48005083e004c0008849127a030c1bd8099163202145f440018036002469e8949000a0b1463b801719d6003c3df8cb30006012c5c881ff17a6331c4af84f913060c0c57e886b1a56128c00880150942251c0148ba7039a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 6, ReplayFast.get4 done.1 0] = [0x404086008204000000040000400000000000010009080000820000000000000, 0x408086008204000000040000400000000000010009080000820000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x404086008204000000040000400000000000010009080000820000000000000, 0x408086008204000000040000400000000000010009080000820000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 6
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404086008204000000040000400000000000010009080000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x404086008204000000040000400000000000010009080000820000000000000 (by simp)
  refine peel_all [53, 59, 79, 84, 87, 100, 154, 174, 206, 213, 219, 229, 230, 235, 242, 250] 0x404086008204000000040000400000000000010009080000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j7.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408086008204000000040000400000000000010009080000820000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x408086008204000000040000400000000000010009080000820000000000000 (by simp)
  refine peel_all [53, 59, 79, 84, 87, 100, 154, 174, 206, 213, 219, 229, 230, 235, 243, 250] 0x408086008204000000040000400000000000010009080000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j7.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
