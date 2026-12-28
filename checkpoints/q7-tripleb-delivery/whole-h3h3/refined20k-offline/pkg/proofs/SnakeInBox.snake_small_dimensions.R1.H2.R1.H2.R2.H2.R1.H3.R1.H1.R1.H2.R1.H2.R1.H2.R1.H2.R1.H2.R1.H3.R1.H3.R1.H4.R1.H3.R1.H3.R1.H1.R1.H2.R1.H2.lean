import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d234464889)) (.fork (leaf 0xc21642b819) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x15a29416825)) (.fork (leaf 0x110197) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd159b244)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb155b2b4)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1962ac45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a233c48851)) (.fork (leaf 0xe619c32863) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf61cc35863)) (.fork (leaf 0x1422744a81d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc718b3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12689c)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x11e88c)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1a22c448889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf7de825a)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de37c6788f)) (.fork (leaf 0xba1542681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xba15426845)) (.fork (leaf 0x1762744d88b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d432855) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd85a9248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb956b236)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0xea19431845) (leaf 0x114621440))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x17e2dc578a7)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x120890)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2744a815) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfe5f525e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be3446788f)) (.fork (leaf 0xc21642a819) (leaf 0x106605262))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22844c889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d439835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd4da2246)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646b899)) (.fork (leaf 0xd219c32829) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x10f18d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469853)) (.fork (leaf 0xe619431823) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de33c5788f)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba24c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11f88e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2644a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c4748b1)) (.fork (leaf 0xee1cc33857) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11d80a)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7506a)) (.fork (leaf 0x14224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf3de0258)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee39c6b8c7)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe65c5250)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c434851) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x130830)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21642b819) (leaf 0x1318b2))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b22644b889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb355f2bc)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2744888d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619431843) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023fc4087f)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1f61ec3983b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdfdb824c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x12222408809)) (.fork (leaf 0x13625c49883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e82c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xc217c2b84f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xde19c27847)) (.fork (leaf 0x17627c4d893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12581a)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbc5712e0)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf1ddc256)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1722dc5a8b3)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcb58f240)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe15c0f817)) (.fork (leaf 0x13e2644b893) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xff5f73ec)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc21742a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd65a5348)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21c434865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11b806)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac31823) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x1be2844f897))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c871) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe25bd24e)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234467891)) (.fork (leaf 0x1021842f851) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x20238440861)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63d479873)) (.fork (leaf 0x106a0b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x16224446889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1bc34867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c7250)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1025fd3f8)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21642b849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xde19c17827)) (.fork (leaf 0x1422644b889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd1d9c336)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c63857)) (.fork (leaf 0x1ce19c31827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb255d2b8)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1101d1)) (.fork (leaf 0xce19431823) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e440879)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b724c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc357f23c)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x14620c11803)) (.fork (leaf 0x12e25449883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf8dea25a)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c678af)) (.fork (leaf 0xea1942a835) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd95ab248)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646a859)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a844))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xba56d236)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf0dda256)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b434865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c5b8a7)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xca58d240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x10f195) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xfedf63ea)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1b21642a849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x760d419813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13e2744d893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd5da4246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a432849) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb6565234)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xed5d3254)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17e2dc4f897)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043f871) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12781e)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc6d8623e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb215c2a853)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13b846))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbf57723a)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2102202402803004)) (.fork (leaf 0x1a224447889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf4de2258)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1bc34867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba36c6a8d3)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe6dc6250)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61d439863) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x101dfc260)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c6588f)) (.fork (leaf 0x1b21642b819) (leaf 0x105e04262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x123896)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21a433865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4561234)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2bc4f88f)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685508))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe05b924c)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1da1b435865) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4d82302)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x15222414809)) (.fork (leaf 0x16626c49883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xc217c2781f) (leaf 0x133836))) (.fork (.fork (leaf 0x720d419825) (leaf 0xa213c2684b)) (.fork (leaf 0x17627c4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x114a27)) (.fork (leaf 0xf21dc2b837) (leaf 0x142854))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xde1ac3184b) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbd5732e4)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x11018f) (leaf 0x14b866))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12c828)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea3746a895)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc5b8b3)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1288a0)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021c437869) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10613f) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2644b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xffdf83ee)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be33c6384f)) (.fork (leaf 0xc21742681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762744d893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0xf21d432835) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124898)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb8569236)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xd219431845) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ba36c4e89b)) (leaf 0x1be2844f88f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12f82e)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e234467891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744d895) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021e434839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16228448889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1bc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738e3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x122894)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0d416825)) (.fork (leaf 0x16e27c4b817) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x102dfe3fa)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d236464889)) (.fork (leaf 0x1b21842c857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xea1941a825)) (.fork (leaf 0x13225c4a889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3646b857)) (.fork (leaf 0xce18c23827) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xce19431843) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c440871)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc2d7e23c)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf85e925a)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xda19426845)) (.fork (leaf 0x1b62744d88b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfa1d432835) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd8daa248)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb9d6c236)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba35469855)) (.fork (leaf 0xca18c22825) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c578a7)) (leaf 0x13e25c4781f))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc9d8c240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13a2540e815)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xfedf625e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3446784f)) (.fork (leaf 0xf21642a849) (leaf 0x106605408))) (.fork (.fork (leaf 0x760d419823) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22e44c889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd55a3246)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d21a433865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb5d64234)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x110a1f)) (.fork (leaf 0x11318d) (leaf 0x149862))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba3544e895)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043f879) (leaf 0x148689288))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe0dba372)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21b43284d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc658523e)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1be17c2b84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4688b1)) (.fork (leaf 0xee1cc2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11d88a)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x16224447889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xf45e1258)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1be36c678cb)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1922a444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe65c5388)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434831) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1308b0)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21e42c857) (leaf 0x105603262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422644a889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xca12422843) (leaf 0x123816)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a433865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11a804)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431823) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2b44e88d)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0x1f61ec3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdfdb836e)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc4581300)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x16625c49883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xc217c2b81f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c2b847)) (.fork (leaf 0x1b627c4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf21dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12589a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63746d89b)) (.fork (leaf 0xf61bc35863) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbcd722e2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6604c)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf25dd256)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141f5)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xcbd9031e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2644b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xffdf825e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be33c6388f)) (.fork (leaf 0xc21742a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61cc1d833)) (.fork (leaf 0x13e2744d81b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1131ed)) (.fork (leaf 0xf21d432855) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x124818)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21a432849) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb7d68236)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xea1a432863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x14227c4e89b)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x14968b514))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe2dbe24e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xfcdf23e2)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 21 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234467851)) (.fork (leaf 0x10218428821) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd219c32863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224446889) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12d82a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1a433827) (leaf 0x13783e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc6d8d3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe75c738c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x122814)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x102dfe260)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b849) (leaf 0x131832))) (.fork (.fork (leaf 0x106131) (leaf 0x620bc1682b)) (.fork (leaf 0x1722644b889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd259d338)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb2d5e2ba)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a2344580d) (leaf 0x148860))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f44087d)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f63cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdf5b736c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1b435865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc357f2fc)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x16625449883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf95eb25a)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1742681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c27847)) (.fork (leaf 0x1b62744d81b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd9dac248)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0x105169) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbbd702de)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf15db256)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda1a432825) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622bc568ab)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023846f8a1)) (.fork (leaf 0xde1ac2782f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x114195) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xff5f725e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21642a819) (leaf 0x107607262))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17627c4e89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd5da4346)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a432829) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb6d66234)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31843) (leaf 0x1358ba))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be35c4f897)) (leaf 0x14227c4b88f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043e879) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12789e)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc758723e)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfc5f13e0)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 21 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c64851)) (.fork (leaf 0x1be17c2b81f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63d4798b3)) (.fork (leaf 0xee19c2b837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbfd782ee)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x14224446889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf55e3258)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1a433827) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe6dc638a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1025fd260)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xc21642a849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1722844c889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd45a1246)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32849) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xb4d62234)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0xe619431843) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be33c4f88f)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3783f) (leaf 0x144858))) (.fork (.fork (leaf 0xba13425845) (leaf 0xe05b9370)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11f80e)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x19222424809)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61bc3584b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbdd742e6)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x12223c46889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10c151) (leaf 0x12c8a8)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c678c7)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c437831) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e27c4c897) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1005f93f0)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1742a84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x20230440841)) (.fork (leaf 0x1b62744d893) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738af)) (.fork (leaf 0xf21d42a835) (leaf 0x141852))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd7da8248)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb8d6a236)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219431825) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c4f89b)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12f8ae)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e234467851)) (.fork (leaf 0xd619c32863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2744d81d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12681c)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x11e80c)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf75e725a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xda19416825)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1035ff260)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aa4352456d92c6253a2b5c2bd042e0ab22b4c2090561159e1588a1b055515961fe83f905d5158e36885488ac307544d4455f80122624490896f133115764148a6f1059156e4d9895514f625422acc8f111e60b82220c4410a0d155e32789a28aab230c45f89be8aa7194c4d1454f86860b4a2a4c6bb11e61a922a0c9a90e02298c37d453d823a047c175453b877e0ef4169453987760ee4169453587160e44175451785e6021404582eb00c201ac08c45119c6239021aac355194514361aa8ca08a130d5464f44f586aa3272279c35519350c161828bb889e30c145db44ef860a2ed2276c3051765134e1828bb0865b0cb45d544cf865a2ea2258c32d174d129e1968ba4894b0cb45d1432f865e2e3224bc32f171512261978b88890f0cbc5c34467865e2e12232c00b16f9118e1b58b2488c30dac591443b86d62c8221cc36b163d10ce19a8b0286770cec579442f86762bc21a8c35115c90e561a88ae286632b541ca8331158d10b61ca8ac2882326743ed440b934216aa204c99d0b19011e4cd8046880f22cc53988b6880b258c2ef87508807232c46b88b687cf25c43f688fa87cb02bc218810e87bb0cfc25f43c790ae235c45843c393521c0452886fe878318c44c68798874f1ad437f439f935a137c194837c817f02fc169439d996a32dc195c7ef065626b21aacc970002326219cc1d113510cde047808480cf26ac1af806706cd0cce57d8afd01390cbe5c082f517050cb65cf86c117410c965c78a01172106865dd8bbd032b06540d089a70dae26a2182cbad05f22eba085cb6d16d62cfc4fc8b408207040c5ab400b80162d9c5ab818500160da41b58b6702162c545928b3700160dac19a8b6702162da45a68b4f167e2d045998b23073a2c4a0c2cb2913ee2caa085cb57161627ac586400b873e042c1b58b2706d22c641aa8b0906762be40c28325065a0cbc1998305001638fc71e8a888017002c54b4305860a2a92199c337155d0cbe1998abc865b0cbc5664325864a2b720c2c33915d5042e1b58369066a0cec1a88b3b167a2ca45958b25162a2c5c5858b0515e62b940858331065a2b145638ac1156a0614559410b95aa2b3c085439f86d60da419a8b5116a62cfc5a08397166e2c9458b839d96062bec4f18afc872f2d0459f8b2913e62caa1cac39515620bc45594395865a2ad21b5cb1b05ee2c721b4c33506aa2c1a19ac36906d60cd4198832d15ae2b645688ac5158e2b0455a818315650dae1a88ae686d30cec57a435586aa0d4419c8ae886ab0cec57b435195be000c570433b95da0bcc5774339864a0cd456d4325865e0c94565432f86660cbc55d4333866e0ccc5564337866e0ce471e8e3b150d0ce60058a94866f0c145514335864a0cc45644325865e0c9455c432f86660cbc555433386660cd471d8e3915090cd60058a9286670c145504331864a0cb455b4325865e0c94554432f865e0cc471c8e3715050cc60058a90865f0c1454f432d864a2a9c196832f1c6a38cc53f432f80162a32196c30515350c96192832d1c6e38d4540432d80162a3a192ca9d060b267c54c400b93362a2a004c0091492002a181c009148e002a180c009148a002a17fc0091486002a17dc0091472002a003c009143e002a002c005139e001a17cc005139a001a17bc0051396001a001c0051392001a000c001138e000a17ac001138a000a179c0011386000a178c0011382000a176c9a1133a26ea175c99f133626e2170c99d134226da169c99b133e26d2166c99700150b064ca800a85732604005429d92fe002a149c93300150a3e474800a85171ffc00342878fee001a141c7f5000d096e3668006846b1b2c003422d8d92001a108c6c7000d081e3628006840b1b0c00342018d3e000a0ffc60d000d07ee305800683f3181c00341cb8c0a001a0e4c5c90005071e2da8006838b16cc00341c18b62001a0dfc5af000d06f62bf8002837715f4001418d8af6000a0c3c579000506162bb8002830715d40014181800e15cc002417f800e15c4002417d800e15b4002417b8006159c00041798006159400041778006158c00041758006158400041738006157c000417180061574000416f8a7a00220a7c4f3001105362768008829710e40044149867200120a3c3370009051619a800482870ccc0024141865e001209fc32d000904f6181800082730be4004413785ee0022099c2f500110436178800881e7061c00240ed830a0012074c183000903960c0800481c305fc00240df82fa001206ac17b000903160bc8004818705dc00240c182ea001205fc14f000102f60a580008177052400040b9828a000205bc143000102d606280048167030c00240a18182001204dc0bf0009022605e8004810702ec00240818172001203fc0b7000901f605a800480f702cc00240798102000203ac07f000101ce03e800080e301ec000406f80f20002036c075000901ae039800480d301c4002406780de0012032c06d0009018e035800480c301a4002402f80ce0012016c065000900ae0318004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10ee27e89b286a30bcc2e7418580121542021c0431355033e24480cf16ea2db45b58185019e2dd40858b6b16da2ddc3408b5716b62d141a88b2901b62caa0c2c9a30249033e3ae843b16ae06143c7875d019e0d445a38b2d08721b5c199842f072a1c542168abf13aa2b023c7c75d13462d045a280cf06a1061659f8b45030a0d42067cb29019e2caa3c2c2090efb0b6c15946559a9e19546a841af835e269a3bdc8c50c4a101a3bbc34906960b4a3b8c9b312e61cdc356476d97e21c345f9454188960b4a1d3c9a90e0a0e9a102c9a90a82081438482ec8ecf227445189be870326b41be8381063e1d8603582ea8e2b1c54569443b88762d7a2e2c5c51c091d7e2e28e028ebb10ec5b0433386662bfa36bc6d7161d1d6e4d5803f00da0d8237cc6f913511d661268a0304a11d5e0af80f3049d1d5668583931a191d4e620877918851d464d5835f02820d823a6c71904060bb400282ea8e8b31f41728c7a8e83313c6208a1d18850d8e1b189aa89d313a449389ac8e4726ac1b389d306c502e605c80b706711c7e18c83ca8e37138425a471791a622c20ecc1d9135118f64b0895d137d160e4b3831908d512d625e8a2f096915562aa88b6891f0c64292846a88cb0c54247846e88c3268c07e89d301f110ce2fd8570872f0b0c1544383845608a4169436b93521afc339436983260aa219ac1630ce90cbe1c189ac865b111c264846a864b0bc42c14305909e212c1704103822627a408c410187f60fdc4de40dd916a29d4458400b864a1c5c182832d06762e7419784610866002c19a836906d62df45b58b7f16520e5c0808b2b16522db45b58afb15fa037431e89a282032c0c58b810316522dac585810082072c945898b2316722d340818b62886710cc599846502162d22230c465021611845a68b6500162dfa38bc1a1178d0c965ed8bd90e2e2f241928bca8e2f0cec5cc84cf09e2125e0d08bc48677125c38b843b16ca0cec2308b4e8e2f2dec21d8b5f16ae2de45b689fb16d510ee19d8b4b16920e5c1a8c331165d0cee198843316690cc621d87170e360cec1a8871506611c6e1998b008e2f1b5c5884715959e017456847039912001c64547019986001466246f799a20d3466946f19afa10dc6bd44cd9baa13346eb46eb9c420c0c71144639c520024715446188662ce423186d706d22c52219c4610dd60ccc21946eb8dae2c4a374c57f05c2201c45846e7887e15ca372c6bf0f6a1daa13ecc4104fa310a371c9b30b6615fc4a646d7961602c458646cf96d62db434c869305d9160635f87b50b011b36048808483ab161432541d1936625544ab885f0b65030e4d481d101860752365c2ed0d930bdc17546c786460d2418346c58d6a1bf235bc8330d6d176e2ed87508d87245448244999b7612646de46b790720bb21d4c3a9135508164d48673040a1bea358c3ab07420baa357c9a90f7e1ae433946ad9366253453b89548d5701ec03f824a87bb26c426f83dc8a0314044d946a780ae0df2351c67b05d91a86105820d05a51a7e4d5836700ce11cc235814701ca0baa328c65113451a7629e82eb007a03fa28fc51f04ce093234dc20d0109017602f805d13511a36265844908d51246247849105d5034e06880d305a51a2e22c845705a50d364d8880b069a26b2344c53506c11a1e28984470a0d1a1613282ea8d07026407a467f924a19ca33ec691137d19d612589df049d133626689b08ce71bdc4d44671936212f451884b68acf0b7c0c485668b53234c46e89be80bf017c2d489ac8b8314cc2e0466f889a12da336c98d10c218dc458466b889a1842334c71f0e4626fa330c9a9135a17dc27385cb06fa074409f80c305d515fe430857e8cbb18d435f89730ab223ea32cc61f10c222ca32bc6ff149a1bf232ac899112a0bb2329c5250795193e3f285e51212243c4df4033806626aa324c3811359190e5fb8c0c84d331041348c428c371af430d46419252184a2c9c4470b2518d63df85f50e7616d2319c5d10b1918be24f89bc8c4f26a40ed8a050ac1186e4b985590c2b23fc53789028c2726c425a8a3d0971184625a89b085ff37a417f8dea8c1f285c154460d85b60462305c4470a090ffe6a783ff1aa118266dd8dbd122a245c17646078f7e1f0c089460593ce044a301cd291a7518066c382fb1b1117c670585f08bff111c27e45fd8fca0bb22d5ca7b0b5517de4d684e707010c061808e148be30c0470945e98da21aec2b745e78556285415345e591fa29f448045e38c2a173a2f0c519041e14022ecc625131a22da2e9c3cf144a0f422e6c6d30f5a1c1c37f45cb9352139c2b045c98e0e1c2c4df45c79b76124c6de45c59bfe149c70045c1841e141a2dfc897137d0c0670783011c2116f635f88fa8b771efc2da45b98e7e1cf417045b78ab225322dac9730d7e1d8a2d9c73b0e720b822d8c9a30f42185c32541db83b626a22d7c76d14da1d922d5c61911be22d22d3c6f714ce1be22d2c7e911f516562378a2508e1164e4d9820f0a2a140a2c7c55907cd1636430873b0c3e173a2c3c85711ae22ea2c0c73712e61d8a2bfc85f05c115f64d6838514520e021c2c385135915ee39b89b28a7f0c0429f457985be0ac22bbc447089a0f9c4d9457589fe26ca1a0c341067a0b4a2b9c46b08e6039424782ea8a9f0d142a7457192ea1d8a2b7c2f50e62)) (q (ReplayFast.packedGroup 6 0x132444041ef8a4e144c27e41e983d207bc2b24885934e078c01f81b09107149c2444881896e282c3d8454188921502341c9a305921a0a43fc16109ae0c642478a3b08d121f6186830690f705740da48798a3202441e545e18bc226ca42ec9ab0072217243bc311060d21d60ef81e30ac921a60b487c890cf269c26b8161035b06b450381ae90cb077c0f182ea90c702641e5485d93560c6426b835e90b7144c283469b815a023434d4851934e0b240aa81ae909f1324337484b806e068c3e248498c520d42422c9ab08450c6e18d89aa8ff335641ff47f184f6091a1eec4c9136210fc1ee47ef934603f44f080f68fcf132419f84ba8fbf34c46a247dd9a6235023edcd0f1a450e761ce8cfa8e9b339467d470399ca340237bc7030ded1d166238c5a8e2b311c63044d389a630c2380cc1d18611bae60e8c36894b129460646cb979e2fa20d0c1a117c513ce5e78be2894f10bc3a28d10885f0e743808cfc873b0e7421784a709e632b21cec39d19cd10be365842f0fe231ca365c6330fde3172319c61b0fce312230dc4d30fba30ca269c4d30fb6307a269c4a50e2a303a252c3ab09a62fe21d5c1a1094a2f9219bc2f3002614e419b41a188ce06845e84031801e00341788057068200c2042c2f301a2023c110808487430eac41b884107421b2a2f5c71303fa1d322e2c17702e6186a2d6c2f30bd618ca288c92d0fbd0bbe4c985ac80930bbc024433186621fe21cac33116b60e543758b7288cf0cc4233851116b90bfe17f85c48feb0bfc3fa46f18de21fd2421cdb71b9120f66dc8dc6907336dc6e348359b3a36aa419cd9d1b5120be6b58508905b352c6af482b9a9a3572414cd4b1ab9209e6948d3c904b341c68d481d9a12346a407cd091a39202e2778cf086ab319c1aa480598d20d52401cc3f18a5200661e8c528fff30fc62a47fd982e30a2005c00b18091fee0058c028ff32d6c23343318ff20cc459847f9965a2d1a231ce1908c513c670b8462899f386470e44979c2e3872067c0cf17d910b60678bea8017033c0058bee867710b45e940cf8ff2125c27884cf019e0cec5cd47f9885a2f5a3fbc42d17a9118e70d84628603383418045c59bfa17123facdfb0b891d7e6fc875e8fe737dc3af42ff9ba60bfa378cdd105fd1b5e6e786d68a1b373428645099af2142227acd7709e918066ba86010de23602300c6011b191d1667c8701873a338a277ccb309dd13b665884ec896332bc25846f79956129a1cec4f30dee1c04654839d19711c063808cc68def1bdc66a435598f20d52243cc77090d10e663a84388e0731c421744f38fe213cc3818c6f0e8a31fa381c70319191fc662c87ef988a1f9e61787dd98361f6e605871597ea134e5f084a583422f32233cb710729068637581a109a612945c98b6f08cd06860d08bbe8dd72d64288cb2d16850cce5608332899b2afc1994463899a118c3758e2688c7118c71744cd8a2213343758e24899b118c71642ff85fe379c2668ddc85ff0bfc6f846d78dae37942668dda8daf0bfc6f7450d8a1a378c2668dd88a1b0bfc6f645098a121bc46c245098c02364227ac4f50de2360a27ac6011b1d13be27784f5073a330227ac701199d13be37b8cdc89db13b4277839d197d13be3808ccc89db1bdc66d44b1896213b41ce8cbc89db1c0466544b18dee3362253c4a709620e7465d44b18e023322253c6f719ad0d561aa84a70e8a321a253c7031929121e28684870e8a3212243c703192510e628484390e8a320a21cc703192110be27a842f0e8a3202217c703191d10b621684ef019e2e5c258442d83422f0a1cac39509da129c2438b94872b06845e0433388721b5c199842f072a10b438a458b8b16010c4d144bf9bbe13a46f044b99ade108c6b840bf9362263c25c84bf034e02fa0a8c2f5033605a40a847d78576058412746c38fca1b0a3eac001100e1fa43eb439783260e5a362c9a90e0a1b12363c2f3011a021233fc0010d8d017e02a89a900ae017c33f89ac8c1726cc289860a8d370bcc34d47d385e6023c1da80848d9b0bd40cc816b02a1178e17985e28aef10fc2bb458d85e616321a3c33f068e0f1c4d64569857a15a22a4c2f50a91158e17a8562896b12d44d8464d87e228ac1f9450581ae0bcc05583b5042a1b3208cc069005e04621f7c3f513d20fba0d9c9a30c9a294c2a941b1934e06c44fe81b289ff26cc2828a1b09fd181630281168bd323cc2f445cd8b9a26a2063c2f7018d1bee37d89a88a07140c4d944fb89f626ca37ec6fd13511bfe37f89a88fa300043eb454d904a26b2181c3030a9903e607c89a28c97192c4d147cf8c9a268a2afc8dd0abd0c1e00083068b87000c2e142fb85f623ba2aec55d13591f3641789ac8f97209c4d647c985ea054221ec2fb08791f1e179808481fb03f44d140f581ea268a07bc0f7134503ee07d89a286bf0d7c4d547c585e200c20ebc1d713510d761ae89aa83a7074c4d441b7836e269a3e1c1b1134d01de0018076835b06b44d347b38366269a0dac1b5134d12f625e89b0896f12dc4d844bb897626c2352c4b913610bf617a86a4800f001c17e437f86fe26b21b3c36713550d961b289aa86c30d844d547b1897e26c21c3c38713591e4e1be89ac8f1f25444d9475d92aa26ca004c0091331173e4a689b28aa3255c4d944fd92a626ca244c94f1365) (q (ReplayFast.packedGroup 6 0x286a3adc7510eb60baa527c845116d29363108da49493139c19c4a4786260baa522ca21079d290e27387e6947f18e431b82e093df043c4f78110947b0cfc4d649e187a627841e64a3b862e0baa51cc05b0bed28b61958329120a298c47f4a0593522814036c9ad1352014c273864900da172a302c0510c0928ae324838509d20cac47d49598e5e258c4ac4a298e6e25cc4ac468993560cfc3444a25816202bc2c04a1f82b2092250dc00305d928664d583190d3d28561e388d70c77202437440fb8c4a18ec4f980fa83af26a40eb89d903b1282e0aa8a0985920922502c05b0cc128060ac846a81f7268c01e842101f527fe21089de87370e6c4de49fd8056040a4fdc0b1022d27e649283e693ef00f417549f38c4a047c4d1407d822601f408749eb8c7215fa4f4ccf51a2a33843a649e792e6173a4f1c0f5010603da0fecbf117e607f410182ea8d4719e435149df93560c64264835e93ab06bc06f87c283a326cc4b981d081c30924070824c939f26ac18983668243048409189bc864f0ec4193887c8293052417549cd8f7622924e5c0ad0fa517fe4d985130bfd2726264848e938f269c0b08039138b06440d745b7936625cc2db49c388ce255a4e0c9ab06ba28bc1b248e991d20f22499c099132e1494474ca35079520be1d9851907951fde46f86311161133642284371175129617c82ec834313345ee89a312662d040d089a90c862584252433b899a2f7c4d489a71796079c19d8be717f512fe25f88e8897312e4417450d897e1432300c4b90c011bde26687f68c671da437b44b18ed212c2199c4cd066618cc63044ed8ed213b2405c769101510b6266842c9377133419d40cf899a033a217c4cd0ed20ccc217439d866613343b4839c89a7133419984d28c371334199861a894f0ccc2668769094e348a4dcc333099a06824dbc333099a18cc62d4967899a0ccc25243ab899a0ccc1d54467899a0ccc233410b899a0ccc08547fd80161ff2378c4bf0de10bfe25f82fe8feb12fc3fa46d7897e1b5a41ac967106920ce4b3883289eb12e427a4509897235b428449b592ce3662310c9671b35187630e862105c105b60b687c8935f0b6c2b44065835e01940da419d8332067416949a5834a069c16949a1897628343d8499f934e0b0c0c981ae82d713840b58338933b074c50581da90cf269c02082c910cd0e8668583a11a19266e01b80f49333310413d8c42932f026429283c8932b25cc35f876a8d032db43408b6a872b34bc1ff83949327152c45b498b833e0b64157498785b603341564983866613341d58643094a1db45ef498189a2064c4bfc4b7147e1a924bdc38d071e26f24bbc9a301ee277c07d496f936213440c584ba92cb024c13282508d07268c02084210d05246e292891a8ecb1d9453487628ff710dc46f8792801713343fd896f17ba25b44b2800a92df10b4005496d83ce2f224b3c9b11b2611346ca44cd971e058c5c844bf897e26c2199c9670666162c2664967934e26ac2668045066512e625c89aa92cb0cec067462b8c5617d41a84909819a0b7c48449618eda2f2a4a4c9a7006a132c0b081ae927f252449f88fa809b013401987c48837106c21289bc90f7077c43d4567819a159a190c32107f20fba4abcb6d024a2daa143c2871205255602b80350f89254e27084c08bc717d42f14951833e0b7c2f34423884626aa2d3c0390f89028e2d389a8810f028c0434287850e23ea4a7c2c303260aaa4a6c9b10326132c25b470581da0baa359c9a90e0a1acc1e144c3898626f2476c2d911d9252e38282ec928f370c6e285c71b5a36c23ecc7d90fa1246e04c891a83eb2fc40fa8bf2928b31043bf8c4292731db45ef84f289ab135449c49418a3614fa49cc52106050e5669983319a863552085c33102160e5249bc09510c924ce2668043066524c6689892f99d233fa38ecbf10e3a2fca496c9a7031224b2202c7a5080903e607c806301e9079e5f881e717e510366a7840d1aa124b64d382eb10ca00ec44f423593521ad448182350dfd24ae6d18db0924f02bc0874923892e13c20e2c9a906d61afc0e2492197e21c645f9491f986a247660c8c20845b26a4359876b045a1bfa48dc1610491246628a85068f0331043c08c4292230584238490f843e0884169490b8426085416940a5814a031a484c2c303120aaa473cbf10e262fca3b4cca50636329a219c48d11cd081e4ba85fb0866081c3b441c5838a1bfa47cc2fd05c11f8e3f1888891ef0b7c08748f59a8e3562043c0870f8d23be16f88ed833e0a9a475cdb31b85105620a82ea91d31bc436b83010fe6125c2f884f091cf122c4de45678586159a472c77505d9238e36886d505c123766108c34910322044d8425b8baa0d42108c25b04221daa468c9b10326233e4d884cb0ce123364d982170a3210ea465c9a30bbe1e9432548bd9362067c30848af8f42228a41dc83f107626fa456c79d111e1e62454c4e909ce1532452c79d11471b4c3cc48a189d21a92441c5131105227e4d387c313fe06da44ec31707f20f4a33bc5ef0cf219da44dc9a9124a0daa44cc9a709a2058444c8197035d22664d384d102c20c3c0c781ae912f1b7c36e82e0912b22044d486e1096d063e0c782d291270b64159488f8db61b641704443888a110c169488d86c2288c1b2488b9346177433c85568a4f) (ReplayFast.packedGroup 6 0x21543e84b0d935a139c19f8792938703642a0415182b20542233cb0b08ce270a585cb291656036a488c4f51a05178626589108aeb14cc1d985190aea29042f04681888e140a138c53504e225ea233c46702161a045ab48d19362111c2a388d096131494265816115ea15042384b0783262c1626886a48f070b2c3c1880286d30aec10b836880c3018c035836280570184015836296070c644994465862a11945018472938b269c01a89c496030bac18b85728fdf268c08f87ee8d63342c3588d0c87d702bc1f54ac98872312c62f44a59a1612946864a3581b6211420345e587620b4a1f6c6c10bc90fae1f58a3507d9295652a85ce872b0e5430043218aca0c841f880a705d51da60ab846a81370f2c04d83d288731da421c46338ed218ca243c769090d20163b4880486ab1da41aa442f8ed210ba1cec7690739129e3b484a694ab29ac2a8493794aa26c218ec31d060d143e1e983cf062624da285c50b0a1e2b2257fc217057a200a3f7c9a300761fba57ec4cb09752bee15d889295f3139c3094af7876e101a2b6c9b3109a15b257ac1610576242c048824895e726cc4c688570b9d2bc610e83bf01561b1a48ecc4f0e821d4c48e4ad38a4a0922226c44d13612a864d4859b154127c64d884d1032612da476c98b13e223b2390cbf10e422fca420cd0b1082343244ac9b10da62b4c44a4aef901216842a64aed8b3621043e54aeb88f236b2125cdbb1b7a245c12546fb8b361c2437d4ae9800a0bb2573c98d0e5e2732572c0a1152d2b8e04980fe95c30cb42648ada95bf098c1274add813a192a56dc0e508e52b660ca8670814b024c0524ad78b3a19e256ac9b109a2064c3384ad389a2269a514c98d1451276e133826113790cbe4d6838713b60cba398c7310e660b82275c9ad09d6016c3c94ad185ca1ed42b54acf9346047454b4acd8d7a0bf2445c3b70b9d1a5629485130eb917764d185dd1496222a347c68f0d2a18223b4cc6d059631aa067c769019e28445f340cf819e2ffa508cbf117e62f7c5088bdc9597348468f83b6849736ec50d8dbc82670924099824a9427284c1234955832e2552316ca51066d164e2c989b28c5318a431682e0959307940f089bc95270bac342809700ff0284549807f018d2b1e5e586cb134e2fec5fe81e717ba13ca307c60f05552b1615d890b055128ae4d485a30cf1224e1048892943b185c3cc4891857a034c15445bf912216fa4f2c025006124a61278a8701d214d247fc15f08d117762ee89a28cf326a43df836a8bbb177433c865083e7093c4f2825083d707ac0f98564906b215c46d88b09067310413b8c4287a30f444f283d290070aa44fa82ae8a0726cc28a85028fff200c3ff8c41188630e450e8c2c89f7151c34584fa83f71f3c0fd864a8f530af4366c217056518860ac86cc8a13142431044b18a1220ca21cc439096110b62168bfe8ed3033c60046218c4220d2277c6211b4d13b6276876909de33ca330c4ed19dd13d62768cec859f35a427a42cb8596269c16787a9134515f62be8a2a86fb18544d6890311fe24a4195837c80db01b43304ac3936608644f34a758eee0b4c2a08a7492b321344ac4a43948626c2431c52510c521ee43d89a692ab032c4aa4981930226c20b5c19b02d5225644a89b08fcf1f9c4d8484b868a212a19bc00d066d25a6294896888ab0d0c22a8326894b20dc35888410949286e2518a1a8cff11241d883110cfd26764ce89a8934326844d844d5883e1352396c72d0d521b6417e488d911a26aa1eec3dd1361104618d84108d971bdc3654ac18bae16362fc858c957f231430c88b6957b13f455dc54b13612ae64b885508223045c4fa8110956f258c27e4959931a256255ac68b060d2ace3128ab18f6a1cdc4574aaf9362153c556c4c9096d2aae6b384f4955301643e24aa7857e0ad44de4aa58b160d7a551c28705d92a8638486fc953f035c06c82d293b304544ec8116897312e44194a9d883226f254dcce119d10ea61d283a91379259e1d589670c86079c5ee4a99918a22da03fc07b00fe093254bc9a3012611824dacd550c0326d46b28600952b0cfc4d5466997e219a45f941f797e207dc5f94a93813602d412640a1810602841264a919346155c525865092971c244a54a8f8f6e1e62546c845118a0f2418c89aa814b008400f80190d0a0292545cb6d16d604a251bc083146d0ea668583a91a190e966868d0b074a26aa519cd0b1466343251bc0a10495140e4d9843b146e140a524c9a9033e29220dbc9a7036e275c0da4693824a1a4c4d14a838c3e17543948a82951305141754a87849202241274a5d985a1d4c61a8c4a9387268c5a089c2878f0f1c52e8586950b22ec52e88b0814b14f4052468584c61a1242cc5190a0d15c62fc873b0ae1215642a885905c12a0e42c85f906a12a060d3800d068a00dc5374a7f806e0d7a53dc525062e1b9a261c4c709851d066288741185a30d253bc3b30a661a1a513c9ad065e289c3244a7586460ec443b4a7181b21f12537c2d301a61f12536c5a10daa29a62c2832494cf25143c082ec94c7213446288b294bf21144e04a5b81ae294a52cc2a518ad18be6dd8dbd093218ba31dc63b1161295e4d5836314420d82344c9ab09921a2252ac4c913551c7e42288c513561c7a529c0ab0f8d294606480cb05a5286e25082eb122a)))) (q (q (ReplayFast.packedGroup 6 0x2d1e68b8b48966302ac08b4a5d80a201da4bdcc1918421bac52e46339a923562138cc190c361d1459b863284df09c4137897a95eb3104621827d16612a065e589a70e8a18cc3c0825f84be2fc2287c4210a1d005600a800d15e918b600980150c59188622282130c412016008800f150113b640284ec86ab0d54276480b900a202a267c35510150c0618084ce892f0c0424b4827968e209a5a5cb471a712d265a38d36885b10b45a540cf819e2d2a243cc65090d2cf65fe8b48962f2c5c4d643f587ea26c227dc4fb136506ce0d989a296472c8c4d54a7f94fe26aa587c223161d15d62ba89b2960f2c1c4d84aed95da26b2577caef13592b9e3188ae694f7008400e8a7a88ff11fc6d64b118baa2c42065c0cb16c91e0e10c878295e30324578416b82d626a20c8c1911679181608f860495f72d3c6de49b783122bea319c9b70c652e4624e849b05d52dfe5bf8dba921b24346de4b8f8f6a274639287988cfb312c38a44399b7636f44898dbd0c121a3c486867c86670ccc21c44bf9a8e12fa2f8c61f0c460b822cec2bb042e0aba286c6430dd50cc62ce8672859f1b5c28685f0839f0cc416741cd839e073408147b3836a27443d9433b86762d22563cac716912d3668a8b4c9213119c4848b3e971b2db40968b6a967b036459e48d3917e234c45d4b8b85be0aca098cb6b025f04bc09846c99b7636f430484a309421b221cec6cf07392e262508472947313bc6d9440b80ba102a473cb3f1796239c32180051471248e67089ab135a33dc3aa87289083342c68688411245286e48b8a1a8acf119c2b38b3e946726a45ef81e7043927a65a68a3313d12e1e01a89a2970b33fc5c04b8392160aca52eca5d04d2312a597c9a700822cba281c50313652bae631848688ff2bac23f846e939f2fec5a448e7967e268c5e589a70c86259c47386ce8bd70e2c4e7447588fa11d4237425f8bd62fca054c0a904bd2e066898b4c935f0b9c1f2437786e60ddc391421d89e6190a10dc21b043a0b4a453c0cd135d092e453824a96ff2d9c6de44bf9ab212e455584be96fb190c6114b7b8c861c025bccceb19fd2dde6898b4d1a652dd60e28234836f269c15d8189036d2dce4d6831f07160e125b8cb5316df00145334a5d984629724e3c9a70576271a59ac039035d29766168a5d186a2cd25b4cda31a8626d2551cc5f0871275e3218c23186904c609889bc86cb0d944d5493186460c1a475c93116990d961b389d706c908d611a8aa2897f20e452688eb097d2d9e25084a305d51bee37d89a8909734d46a183ff1aa918a602a80cb1095164631482e10b3e0c92177c2ef0b212d9601b803096c702bc4f74b6180ba040a500c0cd057a1e123edc51514010e761ce842f0fb62d7e3aa8cde8e531d343ed47278e4e1ca41704b5d934626ac3918461028e14f2086c2a7021a0aa25adc5b30b692b0e10b8ac2880305643e44127814e049c20080c69077342c41d8d0c8367162433d81b28fb31f843ec4b598e722d5635c82fc840b0e9c4d482ed0b2e081241bc7e5106e1f2a2f1cbdd0bc626a24c5c8df117124c667b89ad135633843aa89308bc726e42f149618b420c923afc209131517c617f875f0be1178e321896112cd175e2eb85e282ab055416947138e261c641764b53988209ec6214b5185ee0bb259dc1611595012e59d8556806700cc0254b4f921a244c4df4b2782c606d2357c9a90b461aba588c7290bc52c2e48a82ec924720dc17645f1860217c449147f38fe617c2423c84711b62afa565c52908d528e65938b1092cf2c9c585896683432c2c59381a093072c9c5858982897f28e425f47db95961f6a199cb0b164e0cca413cacb104d180e5658602873b2c2c593839c89a72c2c59384d28c372c2c593861a93732c2c4dc49b796162c9c4db43ab96160eaa085cb0b0215190e59386428ffb2c9c3fe400b964e002c60b8c2a860328e418045f1947217c25a6cacb1a492d2e5938c1496932c9c6084b479596349a5a2c6bd11f523962cf854c8097012c3e247738ee623925a1c62511652cf601c80309677108c1af4b3982ae1f22253c1610a2a11aa217cb2715962c2c21787db1656129a59bc2691859093e4d3815b036e03a41274b35989a30643804b338766222a598c27313791c5638a8438965f135c0d74ad382b22b4a544c02d00d2189a035c0b300d62a221aec9ab09ae0d7255bc9b3109a2ada596c16115a52cae67a8a3319ed28e6703897d1c111d0661d874083d728e44d641e983d207ac0804b29912e1eec3cc48838a2626cc294888314fa13f213dc27b04ee0baa281c2170a052c9e603821918112b664d884d11101280e2268ad888df11cc501846e89c7138c26c89da964b024c3ac4b23807e0e4452b4b21949a36ca58fc80710120b8258ac91509922c5258ec04506bd29fe2108a7e96370c64196418f832e063a3a2c7450c651a264d582eb007a1a2258cc319163101162c58045134d021605683b501092c662898472962f0cfc4bd89bd09b20e1a536c31906cd27b6311880914d90fd62a089a5096d094634282eb012e09421f9c3f313da0fd258ac5130632111c2394b138aca0ecc1ea4b1196161db44d381fd1516259a587c2db03260b0c0668547056525960b08964961b111c28a85e092cb0b244b24b0388422c0a42ac9ad0862016c58647d185c2) (q (ReplayFast.packedGroup 6 0x1c140da46e3936625cc37145d182c2305a1bfc5d106fd305e26b848e835b06b44d34c11982226ca60ac4c900cd304e26489a0982316cc2db4b37966e26ca2f1c5e30439303e18a869e981b26943084489891226ca329c3190ca5302e2248aae926f0d3449b888095b30d3456c89aa86130c2418e4c098a4a0c443464249812208341244b2d82c214945098b2c882b354420684148e0b01943824361808a0d82431c31910c5301e18683ca980b0b6c48782a698070c44236402f83b200bc19c40dd8c62237c06e4c018dde074e50381d297ff0ff41e74bfd811e296a5fdc0db0c4a1a0a059c0b3158d2fe61c18a9f11dd066e4d8819b08b212d25ecc9b10992111c4404bcf876e21341e84ab5956a0b4a536c44d09691f2e4c68bce8b23185c2c885850dd116465ec8b1f10be1642145c9ab099229b2141c28305161f2a5fbc34d067e262c4d648698a5214643ae4199841206640ac886897eb10dc45a4bef832a12da10ecbdd1352269c5e4876d04392fb65e9824701d203144ce4beb842e146407041198186158408c82ea928b134c4a287448c571cec3154be98bd20b822adc9b30e5625cc2ad4be5883e148418c83d293a31b644e845498e7a15222b9c2eb062a15ca5f1c9a3007a047c07b4be182c60c3c1964bdb9aae18025eccb1f0fed2f5e422840697ab0c645704bd38182037c4ce4987909a0c5c4c34abf94a20b4c02a8102948f213455f4a0b908a15942ef83d3012e291a13ac099141609d25e8c6390c6e1f562ac82e10afe1f525e7c84d0ef52f3618a853c84eb1ddc13a416782ce09f25e3c4e7067e25ba5e2c4cb0ed12e5e08e8b969777055c196462d815618b25d0c09b0d3d2bf62738afc96271ee42af4aa98d76239a346c1610d1929161898b1293e326c42a389f086830b4c1a0819d833a2aa22efca45079902ce37b89a917be2f9c5dd4081984230ec48e407b80f604440598083079901ee03d80810799155e4d185df118a155a044c0b501120f32063c3fd014e047406343d586320f5257dc547157928c626d86a48f672bec6dd478f8f66269a2f6c44d088e1e3a0a8c54102a10e164d8843f09c212f21bfc5ed06a107f64d6837f14620e120fac0910f8d04ee5f88bf303fa269c3b689a903ea04ea332c0b10cca043a4f3c9b30e6e279a0ebc0c101be075a59bc7370b9d27fe4d9897115e5261e1db83f913c125264d382c9129125ee4ff89aa927b2e844d84935847608c44014615926a24f430a48bb857a08244c34715880e22ec321c807147d0cce23386f717ce273c279864312f6306430d8333166e1c525e1c9a5140103f604680fc95b72eb403f48af8f7622ba504c15f01da11a20f5c1611411044e089813f0a79048624a849b0241077656d846a827f04fc0f540ed81da03540ee4acd8ab22b325e0c15f04ee091a4e8c8f305f91926324813f827e1e4a377c2e50ddd1fc604987f092ab1edc4e8439b8f6e1cdc0f6438787160e1a1ccc603105109be1c5839104dd09f60c5886503b909d64aa82d284e73104621827d16a609cc1cc839a84df09d41374387863e0e1a2d8c09d0b612ede35e872c943b2edc4d98a1d089a26343b8456d93661cbc4c6856c81d703ac08d46a192c6122203fc68500fe0baa0a8c2d30d42054250ec19f148626aa0f6c7a1143904ee0f682ea826b04d409d82ea977f03941234baf91be2c7c06e4afd83162bf20d1c1a3175d2ef606a80ed03ad1bbe36086ef067109d613c827505d52eee49c896d139d2ee66e586d680ff024c03f452f8a5e26f2582c18b160924e636589cf12722cf25dbc4470a8e139c54a88bc9723151c0668b90976b057c33a80f308e12eb61318bac97670654308490d921a36ea029c05317630e445134baf83360b4a5d6c15f0ce92e460cf82df0f51122627e8a7d09112d3e625848682632db45b5812d026129961d28af48bb71dd42ed413195162e4409849058e8a2eb45d34901920a2994480440b89ea2d3a177c2ef08152eb613e8130975726cc4c68ab689d313a44d84ba99a2e209a5d3c7450ea609c2269c27109a61d4c3a24ba5934e132c5cdc9a705762e6a56bcad713512e8e2a3884d13652e862238aae973f26a435f81c5173b1d8c5ce876a929f03344a74b9d83f208425cdc16103692e663c0899904bd2e164d384cb02c2267a3bec91d0efa24844e7443b8a2a085c21d4b6f9362153c4f8477d989e2dbc3be4979935a33dc3aa8b8491b30b942f3400991b225e43e08008850f263c4d9421192060a1c10882ec94cf0aec48588028b3b2d5c2ce477d989e24744cc877c88c7299c0018b5286030c042314b97814e045a113c559145108961138225155d2e56462898a8e331c6437c494d929a23e611588f8826304c45b64b93842e2e2e0668b8a928b2514367433193521eec1984b318cc2340a540c4590d1614ec52949f5966226a247cc2290a9d239e44b88f88e1f26a435f81c50dfe1c3c176459d985a30645ee8bcb167e119c27989a30b3a26a22e0c519076617022cec8e70e022a021b4c19306d227d42ce498b8c32262a598c89705c216843da836a81930324598471185761c42278c6bf050d125e24b84f08d6b1ad447e477d83fa273a388ca9f0ef91c3e3878711137d2a063a2894513322a045b68b6b0d9e04b40028b5297170b0c0c48b8a96cb042c2794b4f9a06) (ReplayFast.packedGroup 6 0x1d463da88a2860726ac1a28a7e81ef03dc3a8830285a30b4416e89bc93c71c344d349dd857a0ab24e5cc15135511962328684938b1e2c3c688b0936f30e46274981971a2dc2240c98d14c511f623e8481067108464c08b07096e13a422689730d7e08424c1c88f07351576390855c92d71a2c2e048c3876614642ef48bf918622fc2e4487d9362139c19f8b0490b3213454c45318a6221623e6c32310f916e640385b88d8b1b144d941c7838e1f320dbc023003e269c0ad8865036d25a604c8519180d254e45a8a79116524c622689fe925b0e2c1c88a9280cb058403248e382be2b7a45cc9a702c22cba455c6c10e5921ee4d384d710f50a8e15189b10892112c54f487b90f6269a454c5650bbd227e35a8472805f26a42b2802f009e13940f4899c8547035c4d582a3136228bc2a78159091d21ee43d88750aca00fc44f44c189d212f2220c5130881105e26484e709810f2628d84170791226e1b384230089012e4c1804a808b26ac1b180450e461f3a18ec5590d890a8e15182a5110226aa185c30b0639223654381b491032ab44d84851867e22544d484e7176505b60ac816c90630c5c5c44095812a2ffa409c8e316a91fbe294831911d11f1e19f8af88f2f211438a4795861e1a323b2c9a709a215040b08b348ec30c3c49844418a6211022d3c851134d0da62a38368832f065c1a285a68ebb1dac0fc87628d6b245c35a4747940a26b22b3c0cf085a26ec37b8bdd0ace2f220ecc9a903b227740ed4655841e19d2327c4c91361157638e8b510275144639b8a8e89d70e0c2834485813a23a220ac8570d890c0e4f1876111190b1e163830280071954001841485570b943da82aa87cf25f435f876486e702645f5409f8116027c3e34365809e040a1b0c4d10a9e254a17ec2bb17050a4e26d84e51379022604485470c4a2e4c4d1427b85a6150459c4089852626cc3c880db0f161e5c31b86390c4a15644d182c3171609ec26587910c6e26cc31c8559052618944d18b8b0f161e543cb856d1586268c16189b303260edc2bf89730eba1a544c386bd011109ee4db8ac30afe25cc35e88690ed605843f78099048e261c13d408985fa15bc0b1874710f62714496876b121e031c18880888527132c3c886370c721894318829f052e0a2406d87950f2e268c4d985590b6e2e8c3f7878f136615fc0c9836103be1af414943618aca26cc2bf82f5076e2ff44d98361130e278429e8311157d0d86294855a85270bf42b78b26835326b4218832909d5061e42b88d71012061c45c8187135620243f688d7108a0d844c789b1035213241498361131a26ac0d4844d1362263c264888106860d940cf84c905e20dcc05b848e86e7242c2004365953e2542149c9a90b4224942a6833f14060a4a0d4c361131a26c44c789ab10121fb446b82f106e606340d48511101226ac1b0898d131e0dcc0c689b103520f9c42288d705e20cfc4098393090a1b544d38ad506ca04f4533448593621fb44d488a905be016c24283388a2315342748925096a26a416f851087cf26c43f688d710621574274833f0c250dce4d88845030e26ac40487ed11ae226c1b0898d1362263c4d582f1033e0dcc5178343070a0b7c28884b509d20f9c36088ab0c9e2a7a455c98d131e179a44dc9a90b422494192854d1062011419f83931119193e48584008a23150406b85e686e70d844c6898f135626c417884c91102150406b895086c3061c0b9817114290a4e4d5854d10620c941c98360837b0864288418790120bc43118639030e06f4149889b1362151c50688ab108a268c06d89ab11ae25c442b85bf12d2173c1b983430d6d0dce4d889ab099211343f6864f136226ac226828b06e61f9a327c64f1341226e1788809030e0a4c42289b113561fb446b889b12160d0c4e589a9124a2bbc41883930515226e06d86230c72061c0de89b1134623bc44d82e5057a0ab2362c971157229ac2e746b7857a242c158464f89d215322dfc2e505be226a149c9b11012161c4c48985131e18e431189a3037a061c06d89ab10121fb446b897110ae25ac418854d139626a444d86bf0f5e0b9437e894f0526269c2df86c512961adc1ee864e939718e406d895092d724944a889a892d3086415e8c1e8be71b0435f8a488b7f17cc2df88888cd7272c53a44858d82067c45e866b090a0f9a288c4f90b9d104620889690a2225aa614c44d0ab224dc3364c1f81b61e4415848bb84122eb2453c8bb141a229a60ec54f17b12ef64d984470a8e140a5a1c68f0f651b3615d86cc963b28744d849838aa6246e02289aa84cf099c48d485d93560d1442e491b893614fa3c7c2c9123514be295852e82bb269c0ae81df0f1d254e0c589528bc7119c2f149679306259c4d34afd93560cfc58e4a0f80ba168c16d810e8d0f0f4c4f088451686268a0ebcbbd03ae11a22c5c5470d0d10b62168bf1019e26ec5e58bc9141e2fca023c9a70b16011a204c9ab008a1022554c17315511c461048710833b00440ce4acd82e62b324e8c73d13a122be57e89b0870f0e1c4d646178c2e22ba582cb051361014e02989ac906f20dc4d64bc789a226c22a4c6dd0a91031e04a80c68c5721843154ac7978e26c2332c2e50cc9105620a8d4e927324e45634c1b812e177a55ccab91365305e00e80190275214602088508e0b218412d41b588e2))) (q (ReplayFast.packedGroup 6 0x50612382770ed5017e02f89aa81f7124c239405f80be0504314842107662bc404c89690436068c16980fb1186054c2b2414183f226b419f83b301b626a451281fd0f9a05042748af10f2505060fc89ad0a8e036c4d48a2503fa214419f84310d7e1ed431b86390ab21cdc4b98141030a1d720fec4f908b2115c3e982d3134a032a0fcc44713521afc3da86370c7215642a3873712e607e449286bf0c6e18e42ac86dd112e1b8444a89eb17a21fa425a8a2f14520c6c47d84790a5211ca0fcc1850eba26a449287b50e6e07e411681c5162a0bb20c2c5470b81017e2a3873712e6017c4d5862513462bc442681fd13562bc442686290c6e18e4113868b0a5228742648867135a061417a86bd13a22f8416941fd8c6e18e44d485590f6a1afc22384c90eba095c4b9873713521afc3da875d0992111c31c8637044e256c4af85290ab226342a38b13124a07f451f8643030a1f644698345112a1c3a12bc9a90f6a26b4218833f10a2050427487b0828326a435f8b7502820daa0fec9a9124a1cdc35f87b50eba05ec55486dd02c607e45ba849308e1061651f8bd100020c6c3ed82d2828b139421a8184828301741cf40a5935224944fa405f80be23c44798a3e80bf213402f85291451017e223820f015e14cc2a3897301b6141c1de83bf0c6218944ac89a3175a09ec4d486bf0282151c10785330a0e0ef41df8625134609ec4b98959135626a449286bf0f6a151c10785330a0e18944d18bad0c7218dc31883bf015e1cdc4b980db099205144d18547041e14cc28383bf077a0f5c05284c91346083c5d68a2913521afc02f801d062a1b9c23984a10c29017e4d486bf0f6a10dc4d1898d0e6e14f4175803d12ee21142668715100e0bd455486dd05a60cd402f8257020505164b2814500ba2d8c08b825713e60cd42b985a511cd05164d4867301461b842d3893c828326b42188605028213a41c081590caa26ac4ab8684828326b4218860513521ed45d6896505d6050402e80570ce6028c37085bb134d05064d6831f086202bc5b1811703fa0b5c1748257024605040a38145098611ba1c0c9ad08620b4c3bb8057172e0e0408b44c38a7e130a4b2cb9712ca017405189a684f725e40a8418f831e09ea4cdc05b135d262e0a1846a92f318a44d540938042006415e8685012608243ac48cd936614e4466494f937e26a22dfc5a113da16fc4d180cd13b90596066860482a7054c0b284590f9124860668950838f071c2a64909832a1a92467c97913d22e02431c54714ed018e03189fc8ebf033429e860c8bfb26344c7875f136107e64928581132a25cc35f81c503f208b42fe8906902726c44d58b0709a2065c01c837114ad1f0e17086a910251e4e4d8854718191e0e28c854708a6141a3a6cb81169a2cac3a64743982e1c845b846938842218a33bc421180d191e16980390681175e39d85d68c7f033c21689bb0dee2f744848bc88b87268c04c8421057a266a186c4530a8e0c322ddc541119d15b64d9856d14fa2eaa2cbc5290a26156c2ac89b283db1cf43dd81ec861b085c186451f8132147a298c975094b16cc2e743f38df6298455043c5892e152c180435f96da2dac545869309490c361d9853083a7074c19c425f99ee26b4407882516be13d20cec31505d500d61698777006a0672108c57f0b6d070e22685d0835b165c2e1413d8316132c337411d823a2b8a075c7bf15a9025604a89b0817b0edc1fc83f2812b025449c8467167e26ac4d382cb032622e204ac939012a26b42188abf1366119c59f89bb05961e8406680bd0eda273c5f38bdd05be016c4d88aad114e283427385790432084c10a87770f260c8c2dd8a6f016203aa05ec93908ce2cfc0668095135a10c44d482df00b602ec4d88939135a26a402d8467167e1e8406682cb155a283452481ad0af202f409e41ad9352067c3a3413d842a1dda05dc467167e1d0a04acabf136624e42338b3f0c7e191c46f89ab13620254556898f080e108442c83b710c5025649c8467167e191c55f89b30b5626c41a689ab11be18fc4dd82cb134e0cec02080bb1242119c59f89ab0082191c2d58809069a237c31f82cb1362134404a85a311be19da04ac25f023a0844203842110b20edc2bf835f012a0bd41e2830c817713444e78be717ba062c0d687c313aa070c4b786a50176263c203842110b20edc1af875b012a0f1409e811d14a203fa108c9b109a2119c59f82cb131e26340668193129e1e0c30782e5042116ae2d5898a957f24e44d88abf1356269c56f89b1134e119c59f82cb15e2063c45c46778f7e19da56fc9b115be0d0c4d54adf93622b7c2a389b108ae064c25b4adf89a226aa56ac5a311be19da186c0ff061a294255fc547155b24e42338b3f13761e840668951153326a45ee876d08b92a3e3d287a11832315c53fc08115d5280648e8c39140230b253ccba30ef529ae3ce879f170e269a520c9b110fa29045634a67803200845494a2b8aca306c17545e38bc61c024abc33f070d06865ab89a312ae068250ac9ad0fda24945774879877621e240ec3b305a60e0c5fe480f901e20745958d02940b016c2738792937f249451544f388ce13ca3a1c11d014e046a22ecbe7139d0d4622e8dba853b1d0c3a78350851f0b04147829d137d280e085846716ae18645a0430786860c1a451c5251759) (q (ReplayFast.packedGroup 6 0x10fc2374605889a22ba2fec8fd0d6a2c2a220c441139e2cf450884f283a7074c4d444a592e612922f5c50d1592147413484708bb326a402d82df0185175e4d6832910a916ee02e80a2866326a436f833082e305c44d68b1f11c9075630e87a103a916963b3894a8b2726b43bb86a705a516462798b7a88e330b45bd446d88e2288c2364149963207740a4421b8436079a085c10b139e2cf45088b6481131ff404445739a322d222b4cd191695159e68c88268a7f345c5a545338cc2203a298c6611a0913d627a880e890f3134243451d989a2a8a216c42d1849141e2168c26801710b400540cf819e309227dc0cf001511e64b386ea88cf259c380445192ce308a220c4670d9510d623386f68217042c3654095812a26c220bc53113650c7618e89b2882b1c9c3e143f38b7626c21f3c33f082d0f0660e89b0873726443cb4355931a2aca19ec6d30f5a1e6c3cc433591e60cd2075c61901d50cee4c88a78853b0fcc4d440bd90ae02f200fc01f14cd082e4b187ee82db082c0b642878bd626aa13ec33d0ec1099e1d98440843b1f1c4d841ed8a3a099a0f3c681136506f629983e6834310544d9413f876a2ff2089c7391599042652a89b2806703641a281a70065030642985d6817717d439a8848816711340de4095833e213a044c7ff14fe0d52036c06d1362269c0208b8480db022403680b3012a18fc2b382868167033c37b84671682042c5ab842d17ba2f7c05d80b313662e444d840bb819e1bdc0858b5711be119c5a085671366291c58140b38c2e1b4c46f81ed0e7e164204ac0cf0dee119c5a0810b16ae10b45ee81a113662e444d8408980da002c0598c1900da0424267880b18ae022460c8109099e315c4d8806d1016025406089b302260af406089b30bfa1c9424489b312c62c0a044cc2d027e02244d840b3984a1ffc267880b0102315c0598c57136202ec5ab8b9113521b4c4df40b39366263405989b316ae03340d08b4108ce24e413e40b3821624e40598bc915660a8c34141a191be18c44c6839b0db21b6c374857f0c5619142ec40bb9362042c37b829c811306845c889b3131a02ec04441a195321bdc08589a90da626fc5ab40898f3a24e40598bc90da602245c74113909a0edc34940c1833e0af42a382a3112502564d486d3018226a404a8ae7131a309c55981a0818326cc06089bf135103065ab80c1161e042c613821d022506860d0811398461d02084cc1900da11e421a8109022602544d84113936626c406041099362229a060cb91161e2a645e489ba812b1c943ce898d012a02ec49c80b3179202243a840bb8e4a1e74085846714062d5c5a087b70782237c36c86db0afe2c4437440958f3a26a454c86d3171e280c37b406d935a030415180bb1376033c005806d018202ec4dd80cf135a114408489a7022602544d88547172226a454c8ae708f2309c405813f140230b40d281e6812b030408489ad054602ec4dd80cf16ae042c49c8479184e202c3a0813f184630b44cd821c80db306461287ff1016020449c810b08ce280c5ab8b41012a01b40678c19184a020414e89b080db26cc4c687370a220cec54c8617032a0b7c4d8833f00d90cee4d9898d0a220af419d86e1117113e66168753136d0a765c889a917ba2a645f389a70efa2c3c6168c3883cf085c2998af10a7613ea089c9b1018226cc4c68109134e1e7439289ad098626a40cf805b05be139c06181e7099a044c3db89550db613e42bf85f5053a122227cc9b303ce263439288ad10be16da089c9ad1362139c16f805b067e030415184310225133639281770db21aa456641e78c7218dc0f38559176d130e4c682c38f3a1c943a885e903cf27ac4c6873712e628fc02f88f10b9d04260608725057a0b0c4d9898d02121ed44d8819317f6229445c41098182010415e89ad054602ec4dd80cf13522f7c0f3818905be2f9c4e78479184e202c3a08c231466042c5ab84210132047407f810909860cfc4d844c38e8e26c2161c9ad08a20b0c19f89b0858726c44f88af10d15097618a8722818302ec4dd80cf18ae133c21a88a7136102ee4d680bb067e26c205dcbcb01761bdc067800b018209744d68bc909862f2c4d680c113622f2404482a301761bdc067845110fa2b1c4c882c301662ac413e44c3948226ca12ec9a91532309c3ff880b027e02043a08c2d1832308c12e898d15ce2acc0d0425d854626c44d98bc90326151c3d4825d0b2511e60058c270ffd0b0e0058c270ffe202c09f8541010a30b213ec683179104fe6138c391239030605d86f7019e002c5e48bcb135a114462b84cf086a1ffc6138a991362062410482c305b20ac40688541158d02ee5e482c3008226b406684791362134405d89ad08f213344d989b1140603342338b41179603044c68ab0818326a416f806c8177130c2168bdd05be016c27384310176289c09f853510ca09f406081b880db26b44d4805b086202ec03644cd91a22f22261cc57099e033421a82db0ad111e65e481931361114602b8805136110d6616800b10021ffc3a98c1918490f5e30d8ba6873f124c23743819352249455043358d7627e2174c9a905ca1b0460042d78992303a13dca051359095e0e482e083fb26a449286fb074e0bb20fcc4510fb5017e02f89b0830b020c4ec415d81e619d20a9c15d0a79017e02f86251345) (ReplayFast.packedGroup 6 0x25cc06a834d102a04f447d40d580ba22d45fa881b11f611344278bc5155e0d0c0558a9f11ed01c64d5803f1442108c3128071136101e65918b7300f60baa038c51313561bcc172805d03160f9c4ce8bbb088e158431389ad0d822b6427487b701aa17fc305851317b20f0403880ab00f2177c1ec810e81ab263445a88b3103624fa01fc78d007d01ce0df8552807f26ac01f887506320f4201fc9b10de60b9402e818b0ac200fc0c58ba50632134455284ad0ba101c6257854f00e617fa037c2ef081100fe4d5806f007e0914038403f8f3e01bc31286f303122f1c172805d03b6158412282a3063226c4172805d050e035418c89b1013a0b9402e8565007e019c4e084ad095e01ac5e2812b16dd03565e980d508d104ae081808f0cb6154a037c06f10ea174a037c9b100de26cc37982e500ba06242b08bc7041612241f384e509b626b40958319079504ae4d9886100ba076c2e982a30a4204042ad844d0ab2167c081812b0aca2f4c06a859480df26c403789aa80e321d431282e50f3e01741e783d30a1e0274189855310ca196c09482a3020501be268862505ca1e7c18c85130672111c143889d1776026c5ea809d174205242a7803f00e2023c039806f06ba154c32d851687cf062c2e543e583120b9415186cc86730c6428983ca843726c42a38447126e22c2078c21b136503be07780f10eb10cc6248861483ab05cc0ba81d4865b30b4395891e862f1a3c30486970f6509a61348ac885bb26ac264861a8583233c4d542ad889a27fa0e3c9ad0fd2071a143c3d313c20f344d1809d08461e7c3254261869a10dc4584259869a2114459422989f230640404227888e0f9a0d1c3b30b1503ee11589a480bf26b40ba817902f61f5418d857f01f60004114805f131a089c203884510d6068c4d6817502f205ec3ea831b0afe08a4113805f131a101c4358529108a23a412c897311e21fa42a389ab088e21ac16085290636132419684c108e624043618913048210420d1c879034508a64d589ad01f605ec0ba81790faa0c6c00085470992067c13084470a8e08ac1148aae84c323bc0fc8a9e84b326ac07d84e108a6151c0cf84b481f7098412c89a911e225cc4d586bf135a24943f489070636114c28a864f01f509864d6817502f205ec3ea4259935226b43f488f1124a088212ac4cb094d08864b985bc841f0ed42f240f381e62efa102c2b1141a0ab20fdc9a70316134444241f59a7e212a0f9c84113561d544d641998d6226aa0b2cba90026159a0abc44115322f2a07ec3290a6e10c41f5406585a6110c01ac159091d00b65a3857300272cac67f4011934e0aec032400d80220a7c14b82a3001a01fc00980ad14e9004e2258159139226aa006c9ab0026139c00884ab095213a4006854713660a7c1448a0d0a960a8c39b802d135218c44d982f5006a27344d381571672160c3608489066215fa01ac40102b209640f9402d815a29d2009c00d00220a7c50682a313561f9c0568540801f0b4c2a08bc4801b00442a389b3001e268c2a5834b053e0034151804d051214944718a93063e004c01687fb148e28343e2891b0c6226ac264892d138e0a1c51381f5108a2bda016c00f1346004450682a306960034292829f009a0a244718a9300261f1448d80050c6213a425484e713560a1c4e388450f4207ec1024013869600944d584c90c39003e1a5800f004a25ea007c8051355003617880110a8e26cc14b8a0d0a961cbc00684890026003c0088547136628345738948802726a4273805906721b044b987b70b6e02ec2fa87490edd003e4d180110a96151c4d9872f001a0bc4318800f0bea096a007c9b30e5e16da006c0110a8e26cc397800f05e20034318867f052e28342a582a310c2217c2bf855900260bc443085590afe003c00682a3005a0bc42bf885f10c21cbc3188ae7165215244d38a6b02c6132c4cf402d9352139c02c8035067222ac4d3401393461e7c59489a909ce016419c86c10e5a269c32389aa80230a8c0168011043e285c11082230eee26cc33f8a7500fe03f45738013134d03f60088221043e1ddc14c89a909ce184a03fc05707c9004e16982a310250046008833f13550046016820f0546004403f8013089606940cc89a909860fcc4d3407f815a29d2008c07f005a083c397898d0022268c312849d0f6a229203fc9a70996271c4d54011802200345e1402d854608242d889a3057a00b433f8525015a0264451851f134a1d6456982b304c21ddc33582dd0c26013426c807f0aca106c18b8996805b16c44d189ab067e132407e89ab09920cfc107884d0b62268c04982bd131a082415186310a4a22ec29a8723062a0c3c56d8689009a00f4422841d084e101c016854105a6269420080b70566095433a40fd8862059407e852484bb26ac1c5825c81fb26ac04982bd041222ec03f853504b900b64d182bd0412023407e8759005a138c513463989d2268231bc19305760aca2d8c5b1067e26aa2d8c49d0cfe0a8c10480ad134a083c3c282bb06aa269a24ec67f0546082405689a51352139c30941f59152282c2d840ad815a0ed40fa426d84da12744a0461d93560e2c30dc31506c508164d487bb0da60812026c1a70099185e111886288cb10fc26f833f182503f64d182bd01f9083e4d9820f03cd0996132849108c90d9608f83648c2b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a421183d307ee0fec43d887505020b1415b806a8157089405887050b6d01ae149856080d30ba445a40638ba609141e94049809226c458e89ad0f962ef2024c9b10a8e26c408c89ab02ce01242cc8063102e01a40554063935626c402481190b32059c06a813700ba1e7c0cf84c90766189415182df0206052407182f30baa018c035851901ce1a2c09e84fe82931b344d340e38db2223c58f81c709ce0cfc48440ab837e0ecc312879f0a260c6430580ab050e10841ec83df0672038c07389d8826f166426483b30f3e067c02e82a305be040c4c681bf0c4a111c2898937043604dc055866d111e261c0a940d5809226ac4d884c90f3e067c31284e9114213040cd8343068a0a8c1c1881d02922a02024c3b3135601240b58167031a035408c89b10c4a26ac05c818311be205c034418392e626343928c29173a08042bf821a80d30b7c37683b3033e111c28982a300d105ae4d889ab033e13a422384b482cf0ecc05c879f0e4a18944d58799131a01220a4c09d00c504de22382270982071a06ac0d50a8e26c206ac9ab136204dc0ca80d4826f26c409b872f043215d209bc62501721e7c3cc8223131a15d208cc9ab136226b419f84e700ba067c2a382a3117a066c3528457144e0d5c1ad835310f20d02078c16705d502e6392803e816f2e042b440ab8382018c3e7809d0e3d01e638e86ce805b33a4016407396fa1432037c7030e9901ae3148063838201ca024c9b117b223e42ff402d8a6200b2023c5590ee100fe4d5803f1366011c1a689b10a8e2f6201fc7b7135600fc02381bb134e0124266857e8093018c4c689b1008e06ec1a6862505ca01742448529063213241518103009210dc527820b01061a7c22689e680c726ac02389b10a8e0d345ec404793561edc4d880470546132418c80f11366263431286f305ca017403183b7076a05144598883009201f421182f10a82083c34f846b095e02e2031c05d05ca1bcc03780f1136626c40cf82a3008e040c2a185450f120c6401f89a700d6113425585610dde030c0f4856f00c614a42ad4063931a1a1c03185df13c204dc2bf406b80ba0b9403780f11366263431289b10546040c2648319007e269c035852500ba0b9408186250f3e077403184cd0afe060c14383f90aca14f409687ce80d722cc44181dd00c50126332825b0b6d011e4d884c901e226cc4c68625033e0e146d6821d19ea26b43798bdf001600fc5e48b570216141c3ff8b651b9637cc03783ff1a5e269c172805d1b3e0a8c02383b715ee271424481450e2e23246b083c7059a20444ae892719c219a469f8d0d185a13e44058b7d104a1d4c3d58c350c062d3c3d9882900f212fa023c2a31362067c10e831900d61494226805d05ca040c4d680f113662634312819f00de00fc4d386f30f561ee44f384cd0ab615fc17881830a820a1c05583fd07f20fdc47b811917ea136c256842311821c7c14589df139618f4073883f075a011c02483ae80d703c44d989b1033e08744d6806f05ca0a8c26483850de61494034c9b10992130402e81030632263431281dd08d6018c5fa8659116a22cc087881b0156062c5578183016e0a1c0ed80690ac9018e21183d30aca01ac0314145886e2a12031c06314bd03c63db80f0827b01c42ef4137813a0752095c9b108a61c6a078c9b10a8e26ac03789b1088e067c172805d096a220427284db068a0d0c18c851307660a8c2758383020614ac159813700e22f9454e83d280e30f641ef810e80df189403889b1135601bc4c88bd906861894240834501e101c64d9898d14c501be4d88447143a26b43bd8ba30c4a1204281403f936200fc2b6854707c900fe31282e500ba00fc1d983b71366263403789ab00e2293c2118259086e199c57b8b7310ca0a8c03e4071807e0ecc4d9898d00e226c203cc823107604f2038c3b707620ed41d984890a52003a037c03f076626cc4c683b70c4a1bcc172805d091214a4037842315ee26b41f389b080df0ec41da89b1001f26ac18c885d001d00fe4d8803f1356107c20c807103c207940378991131a26cc297807880df01bc4d98547135600fc0388419083e01bc4d981e103ca14bc30540799366077c0f182e500f205142854079915208cc280406f9356134401f8a2100e221d450381df0846189437982e500ba1edc037834d037601e41a684e10bae074c203896f10ae11f40b5407985d201e444188610b2d01be3db803f1356108420f8a2100e221d40f284230c4a1bcc17288b30cb204ac0a4857f0b2e1334037828685d306ec40c8407102a0896430818a82d7120c1f7406f837e01ba0a4c6250f3e01740c182a50f9e0a1c2a281030a3604ba095c225007e108c32c8625116622d420f8a21083201c443a8a0703c2077c0f18821103604ac27082930316060c28d828682571bcc02e82e90c4a108c45a881b10422fd44a982e5025625f4177816b087e052432642ef94da23ea095c6f300ba0ba43128423116a206c4108bf512a60c841f880ab025612d41a28540844b21f44d6418b92e615fc2ac8b44829302ac1b0413d99ea102a095c13d12e623ea06ac447044a29da038c9b10de60b9402e8071031215844d584ab0ba101e64d68431135601e2038c9b10a4a017417286f307ce26b403889b3131a06240ed86c10c4e1584274803f1356288421186250f6e) (q (ReplayFast.packedGroup 6 0xd0201ac9a71352268c1aa8d2f167e10d460c80cf02ae02040ef8bdd179213cc61089a9134e1db42868c2d16f6121c27682230c0626ac2648d9f19ea315c2f580d519c233a467f8d61006a26b44d489a3134e26ac4f684c9063214944ba8857027a26ac6b084c9087e123c0ac818f0a0a153a09ec9250fda1afc47e85770b1e123c239889f05e6187c1bf8159122a0bb42a78206806b34fc0a983ff11ea12e455582831b5a2c844218505006a26a435f8973135a24944d38505027a113422489a50bce0b94190413d8a0a26a44d689251b5a0ffc4d189a713da358462b876d179213246cf8d2f17ba2cfc2478bef02c60a744a7856316ae04f46998d43136a368c4a38db11b9612dc16789a51b7e00041a98608806b0d142a7854100690d5e4d486bf124a168c3df80a286432e742cd80a2850714141a0420797de0a720c7c43f10ae26b446b89a9134625d44d384c9167e24945f7818f053a069c1908b570b461efc10385fb01d60bb414187e286a716b417043518ab22e721a0c4c9087e115403289a5068a12da19cc975124a1fb435f8559120d0c86264843f091e05642e38dcb1a5e10d460c80cf02ae02045ee8bc909e630844d489a70eda14346168b7b090e315c2f580d503be13b411186030632367c67a89ad124a268414e847f08ea0bfc0738d33041a085c29c8782862f34cc10d43139352166c38c42ff98321d144c083d6841b0ffc10642fd985a30d45648b990bd5055e21a8156855b34bc11182ac85eb26cc42b897515790ab606a860303ef34fc1ff81f6850f023c105420183a60f120fbc829050d07c60ed820082772fc45f981f7027607c415642ef93621314518426b92ee2a5c4fb40a98752066413580a885d3151c45e42e7819a15e214bc297088104ae0cf812a859b2a6c00942c59536059215bc9b117210ab6207841313790a1e25c8286854b144c1ea421b87fe20ac31984b1043508061008300841b20ac319820c852f25b422e428791ea086a12dc2ff048b210c0f985c71b59089e36b8d3316d2251a111cce109e907860f18d430972078410dc8391556076c59083011b860802106c4b9155620e459081db1b86125c100c6d703a507d62778db483e7293441e41e59a92356a0f1cd47105907866a38d5a83bf13ec3ff400b80161ffa0edcdf30de107566f987f483a737cc3f941c7931a26ca0e0c6d50b7d011e02389b2837f12944d941bb888e0ab20cdc61f0e0905c60b9817080c7150c031404d86960132056c20d0159063e4bf89b0831b11944d8418b831611e20b6c44502d9044e0bb8112831711042284087810e0b4a08cc1191a6505162268610826f2d0c3488316825326ac18c8302807f04a409b84cd007e26c4223844d131a279c2bf82f10a82141209bc03f136211244d382a3135602ac0cf813705be0bf209bc9b1007e04dc094898d08960a8c397897308921134599855b0a5215b44d3819f051226ac43d80ab0bbe02441694137807e111c4d8407180e2230a094c9b1007e111c4d940ab80aa065a031c4c70a421094163403f807e063c58189aa807f018c4d1819b031a13340c7872f136226343128937007e220c0c588b31356211418c846b048223a2031c9a303360634266818f0e5e26c42a58625031606ec4d689ab0632018c1a68a73101215fc4418a4f0d3e025c4744063831e06340cd84cd134626c4312818b037626b44d5831906aa0a5c2a5872f0546067c05584e1134200fc3fb81371106051412c81dd00c62c02055c18f031a066c26689a3136218942a3818b13560c6414b854b0f3a1cbc1518049037e15fc0558129063218942a5872f0afe220c12c846b048223a2094c8830b6e21142ea869f00962c44094403f8c4a1cbc430885f0afe22b401f81be80c7018c4744129828a04a20dfc6db14d106ee4d8819f09ce1f9c4d5419b934e17444d5418f831a1cbc2b689b1172226c40c68547126e268c3128480831b2ef44d8418b899226aa094c0a7025204520c2c0c705d5060e1ed8ab481871c7439080c282cf34fc0b3418199d2004a0b5c7790ed505a65c0839482cf1fe40098d4682a734fc41483fe802714fc009856882932db434c8b6a827b30b467a89ad01ce2e041af84d280e315940278070826f013c544810282331d14073cceb19fe233a071cc430efe3102011c0230042066200dc17f030207ca00cc0190036066206acce10059030e574813a817307d430040ab931a15fc459409b80721502045c90f02d2063a041c75d05d901ae6dd835116fe116c04d406985ce249a031c0a7030901264d580b90f3e017431289b1009226cc397819f131a1e640c686ed00d60a5c152808b00c610dc41088df103602ac087406380921e7c05c89b30e5e18944c68799031a15b44d583191362132402e819f0dda01ac14b82a501160a24034842301060edc2bf80630db221ea041c9b3131a25cc39786251356122459b85b7110622c4105844d0baa18ac1a68a190106040a045c9b30e5e15b44c689ad09ce0cfc0618a2700a614d44b9867f01aa0edc2bf886105ea1b642cb89a71152022c32340d58b9e1134521406b8f3e02e402489b30e5e18944c68799031a15b44d8819f1356017410e89ad054601ac21b882111be206c05588f680d70c644d989730dda06344c6819f0c4a017461489e711161a542bf86d9134e) (ReplayFast.packedGroup 6 0xd4608414f934626b400480a9135602b40b785250a0a0b6c0a7816d0bcd05be4d4884d118a27b40be813d0a9605ba0bec5050a4a26a44f6813d029e05b44b989a90d7e24942f382e50146166c5ce844d024d05be2a384070c3e16da056c9a7015a17420b6c0d90a82049a0a7c9a913da1afc4b98319099224940ca81a7034a269414e820f0a820c1c239832b004e16b42fe41279392056455740a9935602a416d820908aa14144d28525099210fc18c816d00ca11cc54f8033091a122c24885e7040a099404b8545024e2a9a073c94502fa0bfa054cc2d0012268c4d588c5109a115428289a51ac20c3459f84351832033c0ab8c5701120204575822319ea26b46108bdd13521494264843f063221fc53d806508e6269c5e482f1068a00cc249876d09e622045a985eb16f6152c59882c50e8a101c073861f059a0ce4054413987720eec4d2400993622ef40048737136226ac0048525135a26a44d181390ba221fc05689ed027904e66978b3f086a306406781570102315c5758c211352269c3b68bdd179213cc2f580d5135a268c09c89ed1ac228342a5854713560224111860300121cec39c813d163e0f1c05441398012086409c82bb0326200a09ec73b006a16ca09cc9a9134e26ac00489ad13461cec4f685b3050600d63f480278ab2007e4928220802333a46cf8d3f02a6059c1ff8d4309722aac4da8196801300245de89b0801300d415189b1031e00d414d8285054226ac18c85250a86151426480091792058400a85d10fae3024234854102de009c0dc8139029e26f420c800e801326b44d489a3006a063c00889ed0eda151c6b0829b050a26ac6978b3f086a3064067815714b202240408aeb0446180c2928d9f19ea30845ee84f3027a17ac00f88e301aa00240cc8d3f07fe078c47a8dcb09722aac0cb89b51a8634cc5c08cff19c233a20c7c18f054600d20c7c035035e26c44d689a9134627b44d58319006a1494264818f042e111c58d81f91632058c18683b3034625f435f892500be158c17080d701b216b449e854f156a06541958206835f00444d8418f806a26ac62b89ad031e34fc0d783571b5a367c4d48d611a5e2cfc21a8c19019e055c044808115d6088c30183ff105212e4264876d063214946108bdd16ae035c06c85410ba227240ee8bc902b213cc54f854f041e17ac1848a2b01aa2e3447a83d715562c844218352835f0d04282418f935a268c01a89a913563384264876d063234bc59f84351832033c0ab8c5701022bac2928cf518422f7406b80d90a8217444e4847303ba2f240ac84f30a9e17ac4d080d519d233fc167814d1356132418c847f1b9635846978b3f086a3064067815718ae02240408aeb0446180c2928d9f0b8e063c53d848d09ba08341138b76802314944d384cb02c230240c982bb002a00440d780270a822c24485846b0eae2a1c51d41979b3e368c0fa89470dae074c12d83c4806b00d45de89b0806b26c44d581971352268c1aa8034832f269c2e880ad934e132429289c7002a150201ac0350a8e26ac2648525135a26a44d1854b141a27b40568bc90ba2058415d8015089a150401c8197124a06e402e870d135225cc35f85cf0dfa1b442bf40ad9a5e2cfc21a8c19019e055c62b808901022bac1118603135a26a44d1803513da3584506854b0eda151c4d58d9f19ea30845ee84f30bd603540048d3f07fe078c47a84b9155604f40568dcb051e36b4590884303ee076c6dd8dbd078a245c48a81d30d9e1b5c4a38da3136a350c69980e707ae0d5c5ab428f9b96132418c8d9f087e171c0b682ad0a9e11fc25d422784120e9400c8aa7152504f66b08d2f167e10d460c80cf02ae020462b8aeb184226a43b68bdd09e617ac06a89a3135a27b404482230c0600241ff8d3f11ea2aac6cf81e3097228342a285430a96151c67a8c2d16f6372c0548dad06ae2c8442182ad16ae076c24c8905078a039c11381d28153372c26483191b3e10fc2e3848f03ee056423f84bb013714142a740099a5e03546b08a0d0a8a150c2a5854709920c642928d9f19ea26b446b8857078e372c1a6880719c233a467f8009015236b419a892512e21fb417085cf0c3e113420181dd113e0d9c4e583a115da2e043648316801333d44d6854b078e33846748cff100e0d346e5885711ae34bc06a8d61141a15142a185470a4a367c60c8c2d05ea25d420b8b7b089a11cc25d84e908fe0534004809b1a66086c3f686bf0b6e243430f85f90ae2264c44487af051d02a61048cf519d233fc6e58d2f01aa14946cf843f0b8e1854245848d03ba12ec23f847508ee086c6998b81074a0b44054409b97020b045328744806b26c44d589ad135200d42e88c09124a04f44d685d10a4a21fc04d844b1812064c388413d8a4a26a40c982bb002a2b143b282ab0d7e16ec0cb4035934e0d6c4d380351356132418c89ad134604f40568321068a0d0c4d28c04813726a4492844d099225cc3da86bf04422e7c5ce87e9032a1b4c44b831305e6026c0d8435b93520d544d143539ac2367c67a80e71a66350c4da8da3128e075424b81d31b961b5a190c0ad135227b4492852512e61afc16d85e7032a069c0d289a5053a083c2a0887708e60cac11085fd0b5a1562167c8570fda25c44d489ed124a1afc2bb858f08e62fbc30f837f040f0a742fe413d815a))) (q (ReplayFast.packedGroup 6 0x2cfc21a8c19019e055c04081df19c2202c62b8aeb09ea35842a18a0d0a9615144d58009067e151c5ab89a9185a05f40188ce901c623ac298816500d634d449182cf13ca004a00cc00913560064012406b9b5a367c6a181e103ca07d40b74019935200440d580031746268c4628c570a96151c0188dcb1b3e35846708b3f086a3064067815701022bac5ab817d03be202c27a8ce90a6205940a984b9185a26ac0048bdd135233dc47581671556065c05c89230b3a1db400c8bc90ba100c620386230c3e05b2008c9ab0012063400840259392056403f401192e20024218800303562e8c4d188c50a9626ac2a389a915821afc0d78011089a12ac224844b01662ae41478529153e0cfc2188387141a132418c8505059e164c018802507d228b4087811703fe09fc0af806a802326a40d5854b1346000c5608ba313561324004833f0a8e18e400882f1009901ae05082ea809b27240ac82ce802315641508c1080072cfc21a8c19019e055c04081df19c2202c62b8aeb09ea06ac6b08a0d0a9626ac004833f0a8e2d5c6cf89a91a5e02b4301876d000611342558449089610fc6e58a9f1b5a0134001843f089611240d584ab089a26a44d58a0d0a96151c004885712e200442e7404d9a7e01fc21883ff059e30b40be882905e200cc0c88031004a25cc01684b91792063c0fb814f06b201ac09e8b32802325c454f831909920cfc21882cf05e200c401286bf027a01ec1be4003935226ac056876d167e10d460c80cf02ae02040ef8ce11016315c57584f51a5e180c0d58d610012151c5ab875518422f742e889c91792056427985eb19d214c400889ab13920564004807f0005004603f8c2d01ce1c0c5c08d331b960042001c9ab13920564004867f059e2a7c026818d1a5e00244d5875519c2306459f8157184226a4056876d18ae2f742e88bc909e617ac6748b57185a039c3818b811a6610d4067808115d600b418c84c908de077c40584f50c0606ac6b08543141a152c2a2833f0a8e36b45ab8d9f1b9612ec10d800309b22dfc0988999085d000e6978d9f043636f448b84a3000620ac25c8d9f0c661f7c55589b51642368c421894703e1038e5ab8c2d01c633dc488817d0301053e67b81ab1ac2151c0048bdd11d6006469987df0fba07940a7401996ae006203fc2db0cfe01fc167418f944e063c1c44013801210c46cf8c19167e23ac5138649002609cc14181f683ff11a45b386ab146e2a1c13f811480f72a7c2928505059e164c02b804d063e0f8403d8b6711fe0baa0c0c8eb030105de0bb87390b6d06ae00481ab07ba26aa0d5c9b103562ef20becc19167e055c6108c2d186a05f20d5c9b1135602b44d481ff03561134004833f046a268c224844b06aa088211ac9b1035600244d58b3f1832268c0ff89a9015a0d5462b82c51ac219fc2258447089a0d5c4d48435019e055c04081df19c2202c57584f513560cfc3aa8c21185a30d435f8973086214141678a9f051e26940c88031004a096c5b9851d16a61d144918dcb059906ae4d481ff058a1efc4d186190c6a26c44d580ad09920c64004833f0d7e25cc29289c917de18e40ee816315ae07141d381130cba156411a82e10fc20bdc2f782c1143216bc525884503550b164d181ff136226ac05682c505f211344d48009067e0d54224844b04410be64d889ab099200244e481590ce2069c1674221953e141416789a505e219042f3822105ca1fac4438b5a85eb188c30f801b05a30a8417042cf8a0a29d2162cb57167e10d460c80cf02ae02040ef8ce11016268c0ff89a9136226ac056835518ae2bac27a876d0992002419f8755184230b461a86bf12e635845ee867f086214144d2866f0c82088416284470896150454f8191009a00c401285e71792096c17280e70146207c4918b7316a6372c33e82cd99d214c40b28703170234d400842c593521afc19f89a50c82240c26483190a4a27245f781dd1062056454f82d30bce013417282eb05ee2dd2160c9ab05da1a8c17b8535113509560a3846e84931b4c0ca85e68037188c00d41ff85b600244d8867f001a14144d285e701b22a7c2a08159139226aa0d5c9a30d460bb40ff8650826736ec317845f0265003e0b08525001e277c0d582488287111c4d38255161a050c26581610a2a085c0c982bb1119006607380188037187c2ac401998322cfc4d187290032006c17c8833073905f628e817d04b50a863f58220851f0cfc02883910af9006660c8729004600640cc8b53051d01fe54f807e84b72f7412d89a8851f2a2c2174285894228aa132c52510fd039e60c8b3f09e62dec07389a2801300244d982650a8e26c2141cdbb09321d1409885e284cb00244d9821703ce26c20becc19167e055c6108c2d186a2f744d4817d1345038e60c8b3f02ae308461a8435019e02044d18b4f090e05242f14083845a020a054ccf5135a2bac48880d5168e2b2407183a0801300244d689a30f9602a212dc9a717921db42c8424b85e6269209bc13716d908364d4859b0d7e0e04103819511b1081e4d489250d7e028a0bec17d05f907d66a78d51081a092a0d7c335163e161a0c7c32b003d05f64dc8ac9029305244c0416f9556367c41589b50962065a0a7caab17b6065a054c9b1135602a400489ad1352268c056816f0c2e053c2a58ba3118a27b4203861f02db) (q (ReplayFast.packedGroup 6 0x64016884d118a016420380db00f6187c311801b109a05dc0e888710fa9016600189ab15760272016c9ab0006141406189b1000626ac04e85471576338400c89a31b5a00b428289b1000626ac04e854715762cfc670801905e2061c2a0806b139100b602c8179100e1fa41e3802d004e2f7a016cd9f000626c46b083ff167e10d460c801318ae133c0678bc90882020457584f51a5e180c69f8829097226ac04e85430a8a372c4d38b5709e601e4674802d03ee23d46dd8dbd09322aac25089150262065c2ae827100dd01660018019135626c404e80eb02be058c6d685050a8e2aec18c85251ac2372c62b8b3f086a30640678bc90882020457589a7002633842678b571b3e268c4b985b300b2235c42b8c110c3e1634527848480b301ac226854108be1b8c44580331b76158c45482ad17be025c2798058818726c4264845500ca138421f8345134101be037839480d734fc28289b102b2153c0af8dad07fe02742a18545086a30640098c57099e033c5e4844101022bac27a8d2f0c060c642928d61033e13246e58b571b3e290c25d846f19ea136c098806b19d200b467f882b09720ab406188f51b7a30b45558831093e089c0b4819681d714142a38abb063214940cf84c905be123c234844d0a8212ac01980551412038e29289730b661b8c44582850b8902764d8895101ae0272055c505033e150402a8a7080f32cfc03c40158a4a174400a8c090896150454f80aa8187141404e85430a8a372c1ff8d3f033e13246978c57086a3064067844101022bac04485330c060c642928dad16ae367c521847319ea0ab406a8dbd093223d448a84a1026205bc23184670232350a04ec19f12a203642a0812680f301ac545805998322cfc5e484411842269c2f5805902fe030a02ccc19167e2f242208c21134e268c03580790bd5003e59f84f3183211046108c35001d00664d689ab031a006201cc4c9066100660018019135614942e8801503120aec26b8161135a26c443e833f09ce1e5422585410c8e016401c829b144e24a40dc406b98322f242208c21134e062c1d5809c804b0afc26a4019935a26ac3aa8cf7167e10d460c80cf179211040408013134e01ac4d989a3004a186400180b90032338440588251ac225cc6d689b11b960cfc26484e7033e1a9402989a10a8a150c226852501c6244405e884d148e23142a889a710e62a4432f40bd889a367c6978603168e07dc6dd8dbd017a1284251821901cf222c51540e38c3226cc4b98aeb151e315c2888b370db61b6442f86e2817b0c645bf809711d210640994019800626b44d5806b136602e44d180250c3225cc6d68b3f10ae236c42c8835116e0d3421189b10032132427387370376268200cc9ad0eaa34bc67b8ce1086a306406784410102315c5758911168e004c40588250c06149418c89b3017226c46e584c909ce067c008828b13961a944d08b53071e0e342a28543089a112c22480b30b9e006469988eb15920cb416c805b153e08145048aa70a6a025c1e440198a4a35844d98d9f0436006404b813281732aec10e819f136101ae4d689ab00d6000a04ecac9133230642f58ac90f02030a007cb7b001d01fe60c8b57021630846168c35167e10d4067808113462d3c243814908cd01ae4d8833f00d501f606c85e680f7151c4a8406b9362139c22382e880cf0c7c05e4025935a26ac00189b1067e132427389a1089611242928431153e067c4d684e709920cfc16f805b00fa17dc29a815f01da11a418c40038356000c4d985471361003e5ab8b3f134619f40a483328007000c4d5818d0011000e001800f134626ac1ab89a709ae26a43df85a3124a1afc37c8679032a2e6c4b9892501d61c4c0e184f0801f26c400789ab0159003e4d18009135626a41aa8c57031a26c46d680031346186400781ab131e291c47088d5118a177401289a90eda06ac2a389ab00121d546708b3f086a306400980cf02ae02044058cf7104a2bac4888ba9131e268c001800f108e35846108bdd1b3e019c59f84f3179214140c8803080cf17ac475853f1b9607da018c5410ba100964d1860903661e8c3d387b2801f26ac0128009001e06344d5400f801e26c2012c0ad1361003e4d489a3001e0d5462b400f83563584012898f1346000c30c83ff1a7e00244d587551a5e33dc6708b3f086a3064067815701022bac4888b4711ea06ac2a185450a8e0cfc6d689a90eda004c40588250c0630845ee8d9f1346372c00781f702de10642118dbb1b7a12643178d4315ea245c48a82b51a661a8c4758a910bd62b2404e84f3186a2f245968c2c804b268c4d4802500620d5462b40319346000c30c88570356263c46d8a4f106a0d346b0800e804b26ac05689b0803326ac18c8067131e35846cf8a1916fe13dc10d400f93521db400489ab0eaa34bc67b8ce1167e10d460c80cf02ae02045758911168e004c40588250c060c6461081ab17ba367c4d189b11b96063426485470516272c0088afd1b5a0e4c5a980190a4a26ac18c8c190bd62b242798c35179230b4346800e803323ac699821b0d9219ec38481ac8007000c4d84013819e077a008c9ab09920cfc18a838b06cd000e4d18003035618944c889ab13522ac40564003935600240c680090032112c03f80190892112c54f81ab1b9612ac6d680111a7e000c5d189a3118a) (ReplayFast.packedGroup 6 0x5a06cc00312c6213408040458a4a26ac4d884c9033e269c0fd81b7138e0aec2e8844b008a1d9200bc9b1002e008a034c0690005026e4da809a80d3249404e89b3136226ac4d184c90632149406c819f032a069c0c981a5041e269c3d285e913da14144d285410a9e000419388770be20b8419580690baa012c0e589730d7e0a7408740d981b203c2087c5fd08e503c604e89b30bd2268c4f6857f136226ac4b9872b06aa043c04e89b30e5625cc28289ab13620c6426489a304120b6c06b80ed157603c457d410f82021d2c4ca82e5021e084c11889c9089202cc54f8abb0bcd043e04e89b312e61cac0808505135626c418c84c91346035c0768abb01e104064d589b109922bec2f68935091d03c610585b7108a187c20340ed936226ac11e82410562270c4e440d9935626c426489a7138e14142a085d0808b083c02240d78bce24d415780d701b208fc2a0846a813f350c4da809e809f268c462804e813f03ac55d809a812f024404b820081171f042af4067936219fc4d58191121e10c416d833f013a26cc457860509ce016c045844b0a8225cc54f8109013e019c078408b87620ed4045820e813728e4421808901360c0200bc9b11356005c60540eb9472210c04484970137074c04d8d9f125502764d88547042e26ac04e89ad015a26c419f84c9088e14540018319110211ac0fc81a7134a090429d8a5a813b0274075803f000503ae4d8844713562f641a2834317f205644e4409d81d6027410b89b1088e26ac18c83b3135213244d181e710b60d542828003139207e449a82410a9e069c0c188c2813b085c4d188c5135226ac4d884c9088e079c1aa86bf013a16241c0820d032a036c33888cb001102764d881e712e6268c4d489ed124a26ac26484470a2a0c64133846f08d604f4001809d02c61012075c9b1088e26ac2e889a681cf2b243a18072819f26b40288bb0813b1afc067405f934626b44f689b100be2fa2005c00b00f30274283407380e609a4238851c80e334fc1ff80710eaa01e2071c9ad11ae2852027c623009d033e3ba877301871f942fe407199ea01c4670892e817b195c4d440ad889e0ef413e40ab860a2e52054c9a30f4a06ca050c9b302e605da01ac17502f200d204ec435052e055a04dcdc51771025e6e181d48123370c5dc40899b96076a03fcba903c501e65d4882880e3159c414406f96fa1d02008c0110d1101ae5da800280d31ccc0cd406195d60224111404f809e268a02ac931033e0d1c440404f8b0a232a016c7070e161692012c9b109c2132421f89a10c42026a00ccd3f07fe23d200ac55905a1004e10889b2801f34fc1ff81ce8007000c5de89b08007004c4d5800f1346006400189b1087e138426485251342030c1a683b501221c7c2d540139346005400780030032237c523801313621f2c55d84490896008e54f8950802b26c40098447002a11344d1800f1356008c4f3885f10c2260c0564023800600644d5800f11be268c30c8013002a067c2258449088e132418c8525089a268c04e82df0a0a2a7c25584b30a8202ac178803300aa246c504856500460edc42f83cd00e2038c1658469045e0ac2011ca85100e06fa00ac98d000626ac55d809c8027003c00c88df1356000c4d18013148e231442689b115762fdc2934013935600644d1800f002617444d383190a4a186446f898d0f42144436d86d90afe18ec52784850c55004e4d18003003226ac00785d119c22cfc21a8c190026033c5e484410102202c6108d2f18ae2bac27a860318ae2bac67089b1033e290c67a89111b9627240ac8319099211bc29281dd1a5e186446f8d611b5a367c04e8abb0a8e151400a85050a9e12ec27484db004a00cc02a8a71005a07dc0548b47186a342c0118199185a0d6404b83c9044d009618c82d3041e21dc5d0832b149e05c411240159362132418c83470049003e00189ab001e00544d8402d8a4a2dfc016809707fa2a3457b4045812222a2016c5251b7a2dfc251809711510096292885708061a7c04b88e8801f268c00c802d0f96003c00189ab0a0a030a007c003134e26c40cf89ab0992268c016806b00de189418c852505be1e842828045089a112c2a0854f00660154538891b001e12ac5048071076e279a007c9ab004a268c00c802d00d6269c4d880450a0a1504178804f000601540cf844b0a9e29c40198dad00de18946b08ce1167e10d460c8013019e2f2422080811016367c6e5821d0c2633d42728069041230b403f806115620ff409d8bdf16fe003c15640698006067c4d585050896153c30984e5043a33d41778dcb004a150402a8a710066113429282df005a0a8c15982b502020184034842b052614b413681ed0e6e25cc07340718aca0f345058adc80c311346d689ab063214946708b3f086a306400980cf08820204405802d00fe279c4b984f512222f3c05e83591a15013e1e385b90375011628289ab0992268c001802d0c4a0c6429282df05461e840ee89c908de05642a7804f00c201540818071053e0a242a2854301420bac34f849b028e1254211812f008901c628289c902b2067c55740618a4a0b4c107830b1455013e0278061020501be15189b1042e0c6429282df033e151c58d844715c20acc11c8071034501ae4c6802d805a000c4d58015136101660ac82130f9100b64d880031346)))) (q (q (ReplayFast.packedGroup 6 0x2c0ac81a7059d00fe4d889ab088e002c09c803e80cf0b9416d8994809b26cc003885700ce14144d589b1067e26cc00389a313522a0c02684c90cfe063455d80bf07ea13a417889c70bd20052033c9b109ce26ac19f8067000d01364d980071362215c4d586c5063a1134178804c80cf02e426480910d89015e4d382c900822262029c8c7080d013e1018076807f10ec4d9403181b22682005c00b136100a64d889ab006226a404f8025131a0b0c4d38041170900964d5802500520ecc4d88547067e10842648447015a12dc07d89a503460344047833707be0a92014c9ab1362009404f8057009a108401f82870a81009606689ad009e019c0128029006201bc4d3809d13521afc04f89730e560ecc4d88547124a26ac18c84c9088e144c4408bef034e069414e8ab5065623f444f8b1500a60bb2014c9b1135602142a382bd12d6183c0148804804b013c4d584211362027c39583190992009455d82bd01321494282820b007e22040ee89c9034e06944d28237041e0c2c063869c804b26ac0128b0280cf26ac4d8843f099211544e4806514f608dc0af80330309013e4d889ab068a0d0c0278abb057a242c031c13f00cd013e4d589b100c6013c075406380c603aa027c343009d03ae04f89ab16061cac01240658a0a0192031c9b1135601bc4d38343068a28bc4d68547088e0e0c15384b516320434172814d0706018c01889a9034606f42978207016210ac03c406f80de26ac18c842112650366274829c80df26ac06689b100de027c4b1803f0ba1035e1de830f060d035649286ae816f151c57f8af11349015e02b88048153249451e8638813f2ef44d8409d845618b204dc08f066e041407f407f877e1a6a03ec11f007a0e4452e407980ba168c091811080e3153c3ad406f888e151c4a6839680d32d940394067934a0aa2022c4df06520cba00ccd3f016e01fc0228aab0031014e3ae82e50ad5013e0d381a51039004e4d9884d004a061c0094045936212e403e403f889a156a018c03113620adc4d9803f0e5602144d5831909920c0c2a080450a960094581404b869a22c2022c9b1033e23b410f8aae80630adc4d9872b136200c42a58025160626aa018c2b71362067c4d584c9136625cc395812916062134018888106860adc4d9872b1362067c01f82bd0132149448582af11220b9422581590802094c360816a806310844d882b71366150414385ec804b26cc42686a080271ccc18e400f899218e456b400b888e2202003c003136200944d6800b00b60b7c2f9843113560cfc007809d136625cc13d832b0352139c39584c90122156c00388fb0e961bd44ca400f8006003c28289b1004a26b44d5833f013a26cc4b9800b09ce132405c804b01220424178800710c2217c20a400f8a0a082401289ad086226ac4d8833f001609ec19184e7070e014c4d381b703220aec06b89ab136200944d6833f0016139c05c805300cd002e00189ab004a26b44d189b1001626a404e89b306aa269c0c884d10e6e25cc312898d0f3e2e3c36e86df063215fc00989e703de0bcc226876914e9002e00189b1004a26b44d5833f18ae2cfc5ee800b00f2055c4d48cf7013a26cc3a98d9f0cfe03643b68031179213cc0378aeb09da097c0078025135a26c44d5867f0632132416d804515761414104809e801f30b44eb8ac9166201c404d8abb131226140078b5700d234bc4b1804f0152156a034c9ab004a26b40c68dad1362358425c8cf716621d5404e8b3f13460354034801916f22aac269813700f9026e04d8d2f01d5011601289ad01fa36b416d89a901b21db459f815717ba01e40188bc909e601bc0058c5715d613b412f809d136226ac19f867f063213246cf8d6107fe1d5467b8d3f013634bc1cc84b90a0a14944d2804501da15142a188e9083203c410482db093218bc4ed82b5040a094c0ac8a9e81e301f455588f5168e338448840eb804a26b44d5809d1ac206346d6875519ee2cc40348ce1125d036601889a681af05541284031935600944d681911362141401840a9909e092c2ac409f934a035a04dc003013a26cc4b9872b156d025e15d81931005024622689a081132694307407d964207cc04b406987fe34fc05b8019155614245bb809e801f009467b800f19c224ba007c9ab004a26b44d889a3013a26cc6b0818d1b5a0ffc3d28d9f0c321d5469f80b7003212c40078989130a2aac59080eb048a26d40448d43078a2ddc0e98d2f012202a421c8556801f02744d589b3004a26b40c68dad07fe1cac4b987551a7e2adc6978b771a86003c6b0809a809719fc0a8404580fa0fd2017c8c5109a101a012c09d136626c44d589a300d226a40cf89730006132401f872b05be0c64292850501b201143d280ed11d2107c4228007089a006c247846f03ba009400b8163047608c40ac8abb0af2153c51a8af7153e268449d85df10ee13a42ed83fd005e0cac50d83ec800f26a416f80031362067c01f809d136625cc395850501da036429289ab063213242ad874f002e2aec44580070bbe12ac2a083fd07f2075c01982ea800f26c44d583190a0a005c2a185450006268c02287a50a4a0b7c264819f091e077411d823102b2090411b85790a9e194c45485df01b626840258419025a0fec0f48007052503b611980ec802f0b7c4d589b10992000c0cf80d70426) (q (ReplayFast.packedGroup 6 0x10c007898d00121dc44788025109a028451f844d0a4a0a8c0018029057a0d540208a1d135a101c4d588c7099202545678091053e1a7c0e68015179901061aa858101621cdc4c680090ee223c4012884d014228fc19e86bf0f6a1b4c007807b12be256c226852512e60a8c00182bd13561324567863906d6071437f808300ba1c343858005008e00a42188040808f26b42af85a90aa9010e4d48a1d05be26b404787cb080e26ac46384c9012a2b3c14f869f002a0672020c07d05d627bc1468014801f26340048771089a0094426807b001e00243b888f1014228fc50e89ad175e101c43680ba801f26a436986351356003c023402580d21cdc004898d004a05e40ba8046804b0d344c685250f96213402082a300060af44d58343068a2b3c4858025001223cc4b985ce804b28fc130825917c6015401282f3011a294c03a8043111e0b84192896100ba23dc4d44069952a26b202ac90b099200a4169854102b211b400a898b05d501064c6834d01ba0202004c0091361009615e808d01a203d2004c0091722000a004c04112e6151c4d480030012009410b82bd0286015435f806915a201c405b807f10c21cec3b1875d0ed607240448003001202dc05689aa811326b41c0892501160f0c0fe8b9d0fca250c47e84070572211404c88bf062220ba03fc009000602dc02080250286085c2a38069057a26a40388ad100aa01ac4d680ad135501ae4d486bf12e607041c08925027a0d42034c0030199015610b854704cd00264d5804113521ed439b8447000625cc2a384c900160af428a8055042e0a8c004806b0566069c0d286bf0b0202a429d875d0ce602c411681c512321b1c176805d134a001406b853d07c6046a02ac1950da622e2024c7bd0abd010600185471356012422b845901a601044d2808900121ea2024c5470b810106068807e801700a4009400985be0104004802902860b7c4d4828100820024014800b0842027c04c83730a320a541aa805501f22912020c2df1352002c28c8281052a085c02480030052108404c809f0082269c1aa805501f22912020c4210082026c13a400b801626b43e589a300520a041488547088e220428a834506862bc4034809880170cfc14885470015027e1de896881130af4044409d899605844c585e0811f03341b24027804e26ca043c9b3043225cc356408590ae26ca040ca95135901ee39b897309f901de15e82e680e3065436982a88013004c004403197de00c200ac01502be11b2037c9b312e62cda030c08100c1012602489a900de01c4037800300521e3a038c9a706aa268c04c8029057a1494070406f85320a7c03789b113560cfc427406f9362263402489a90e6e25cc4348071131a25cc39b8869136201244d487b5013200a415e837301c22cdc1048213042a217c430889700de15fc1788a7480e3268c4d5800700260d5419f885715e6269c2a382bb0326134412780b3096d01be4b986b900ee2d62024c05b009226c202dc02900250126273806f01320124292805a80df268c4d5819f036e0d542ec405b80b610c416f89ef144a0af45f64049800600a404c82bd0a4a038402489b106960d2448540498e6e00a404c87b7057a1494037804901c201c403d89a702b6062412380c504ee265414681d880f71cdc3db898d057a01bc0708973042e2b0c10a821311161dc442f8861111e01ec08986bd00ed01ee37182f105a619dc4d5407782c60502038c9b109ce067c14f814480df098c104824c8093037c024406d935633843aa806d104901a64858a1f05a5018e066806280cb042c4d48bdd0eda01a202fc0cd023901562e180f912162b94175404d9216021a024c0e9048d009e55d898d1241008e26484550252019200dc9a7059226ac02084d10b4e275403881b0802f0b943da8204802b03940ae40038006004e003804d135a1fb44d889ab1346005400986250c46187c01189a906d226cc1328026802726ac4d8801509a201344d6800711ae005c55d8013002e151c4d840139366004c0d08857030e0d1c22688f1149e1cc442e831911061da41078ba0802f0054003804d135a1fb44d580170092006c00a4049936609942e8844d003d006e4d889ab088e174200bc9a9002e00544d889a900360da200bc055002d006e10b801513620a8c31b82de802b01344d68015004626a449289a30c3e188c4d380070fda26c44d5801b009a005401189a91346187c4d389b100be2ef200dc9b30bd2006c58f87d106361afc17a8339092613242bb846e807f006c4d940239346189430f862301b6001c4d8895100f62aec4d98857063900564d189a7009a26b400389b11356012401180e3124a00fc4d985e909920c6435f8a83067215dc1cf8014807f268c4d380490046013400389b11356111c26483191506017c0fc803f068a2332024c04d135a001c46b89b113562aec2a38013034226cc22688571392293c1218241063223a2011c0491352005e4d583191362067c0118215002d008e401823b1392112c2248022809326c402689ad000e235c4d589a300922aec2a3833b136606843958857089a23cc244839b139214a418c824111d101264d48055136226a40cf804d135a001c46b87ed1356268c22384c9126e13042a6812b0091015600389b1135626cc4c6872f00a9013602685191362151c4d5833f1636) (ReplayFast.packedGroup 6 0xc3c3918541000214f40a3846e8003000c00589ab0992084c10a854f12160c3c39185410002051c2374001800626ac2648213042a153c005890b061e1c8c00a843713521efc53082e50002004400780090036033415e810300ba00ac17582f7152e231400f80070da209242f88992803f249437e88371295005600189a90f7e0b944d584c9042608542a7800b12160c3c3918541019a0054015801f0006084c4d5800b12160c3c10a854f09921c8c2a0853d028e11ba00fc115003e051c237401f814e0baa00ac003001626ac4d484c9042608542a7890b061e1c8c2a080cd0c0e14f40a3846e8023000c00789a91356132400580cd057a0cfc044853d0022005c485830f0e460dbc1ba86068023000c008844d13560cfc044853d001e26a400d84c9019a06344d0802106f60de41ab89fb00590046001800f1352002c4d5801b019a0af40088003067e132410a890b0a820c3c1bb89a08023005c0c689a9003e207c103400f8006002c4d5801b099226b419f80890a7a003c10a890b0a820c3c39180031352033402a89a109d20db41b886bf0c0e01f405180b10029003e00189ab099226b419f8005019a0af410282e3001e150c01b87230631003e001800b1356001406682bd040a0b8c16a89ad067e022429e8cf700da35840098c1917ba10b462b801b09923384616800f00a223741148aeb122200440018ce119ee002c4d5800518ae004c60c8bdd085a006c028822915d6244461688dd019a0af44d48071001e081417182d5135a0cfc044853d00da3584264841d13a6109c01b804506c636b418786bf1b3e0b4c04680690eb200e417580cf007613a4027401180fe004403a803700be03bc0228723016a36b418780731b3e013401cc62f135a10c43aa8cf7133209e45648b17125e0f8400c40378006004c15e8084804b00940014033934e2f244dd8a9917ba26a40028c5700263064616806500b600a45a08b5713da011c170402588aa018a010c9a900921684103401b80060af404040158cc6045a005c003002a14f44d58003034e201408380050006033415e800b0bce081455d85430242132418a800c802b000c0d382f10012033415e8949135618a40548345100a00cc01b89a9135a017400d8015003a0bac54b802f000626a400382bd040e00fc5618016802b000c00382bd00aa01240488093089a00541758a970c3e00ba00dc00313520af455d82ab040d00564d584c905ba0c5412a400f80060af410981a5055100360038055008611ba005c003019a151417185e68013000c58189aa800f005400389aa800b022c01c801500de023c00189b100720054055808b1356113400580050996026c2928b3b010e02340078056800b000c006800b0156058416489b10072005401089a901160154047806f01421b942928025147e02943f8819317ae006c004800480370bcc00d400d8006002c0558161059226c42658039002a00844d4808b001a0154047806f0dca149422687f1013a064c00781b4801b00344d640ab934e003c01c407f8006150c29182c68073000c58189aa804326ac00189b110ce008458180028043287403f401d8042007418a8038801b00344d840a98006069c06540078012001a007c009001d01ae004806b13650156004805480cf002403389b2804f0024013402f801200bc4d9401980120062050c009014100fe004803e806b002401a401f8012007a024c0090091011e004804680870024021406f801201ba04fc00918210106004804081370024244409580122af2049c0090b6d00f6004803c81230024356402d801200b2012c0090049023e004857a802b002400a408b8012071a03ec21904121d8a039c429026a10f2028ca991376025c5e4403b80a201f401d89e2808b01144d64009801226c202dc05b183201ca014c029134d02264d584c904b9001600289b0810f05841648a1303d5021629a826f1649013e05e86ff0dfa0b945b0403b8076047c027407f936200244d68005136101ce5e489a7088213cc03f4007810a0edc349800680cb201c0ba817b13521db45ee806500e62d5c27980ab168102064d38193117101fe46e80e680c70af4031407b842e021a025c4bd1576012c25d407584d6268a026c0d30099017e15e805e80d3085452d402997920192009c0290025003e00789b2800b00144d9405592e626ca01ac0351365007e00f89b2809304f44d94047818226ca021c0b3136500260048bbc80831f544d9403d8ae226ca016c5b51365009647889b2802b21344d9400f9362003c002800d1359001600286310012000c014800f01260824012884d0546263415e89ab0992014c3e58525175a03dc01e8adb062a1a7c2268770800b003c002800d13590016426800f015e010449280150da60a8c4c680050e7e1e4439e87870c7610dc507836a800b0024426898d09120014203886e800b00244c6884d0912257c4ad800f0412000c0148525175a02bc0208049124a005436982a30f161afc2e683c30ce61c2c45f85c900ba16a4469875f0c1a20340028125005a0bea00ac00f004a263450e8015135901060078025131a26a450e89ad002b002400182db0052024c104884d057a1dc40508525089a23c451f808f080e26ac56d88c705ad003e012884d054600240018029131a0af43b880a10a4a11344788a3f001e))) (q (ReplayFast.packedGroup 4 0x7e4d4800518ae004c60c8029006603545ab401d800626ac00d800f1352033415e8001002e2aec0048a0d0a86007c257801d0a7a00540158023000a081417182d50992001c1038357014201742d0802d000610cc23d8059085603242a7402d88de0c6c1a780410c3e01d200ec003003626a406682bd002e008c264800700aa0c5400e802100561afc492820700961d74237859b103617f200fc003001226ac00d800f1352033415e8001002e2aec01184c9003e0c54391814708dd007e00180091356006c00789a9019a0af400080171576008c00f8318805726a400380350042081c01680a10b42095a011c055089a10fc0108090803f000c4d580cd0012003c55d853d002a26a400d8007003e27b430f809f000626ac26489a9001e006c391846f019a001415e8001040a0b8c16a8543002e00d4219814b07460bac0538079040d007e00189ab019a14f415e8461013100560018007057a00bc02980748003000c0078009001626ac26480cd000e0af402a82190426085448585410a9e0c3c0008abb012a01ec0068acb045e2d7401f802e800300044d584c9042608542a7800b1216150410c800f1352006c02a8bef124a00c400a801f000626ac011401f8d7e1d740618082802b1324187846e8003000c4d584c9042608542a7800b1216) (q (ReplayFast.packedGroup 3 0x3cc0af8bc101c2085410c8005136203340038abb004e26a40048003136200140668c03134a019c2f340078006004c00082bd0132057c4d880e1000e015402189c9135500262a081a700ce179a000c9b1000600240668007057a015400589ab09920014000819f05be009c49080770d6e01ec021821906860c3c04a800d0e462b2c0a3822f0a7a2d7452189ad007e0052000c003001226ac0028c5700363384066801318320af402a89a917ba10b46b0800f002233d40008017003a01c404b80510d6608a403083a115d6244400f892f003226ac00e8001000a009200ccdad004201ac35f820d0eba367c01e86090031) (ReplayFast.packedGroup 0 0x26c40008003000a229a000c5250006004c00082bd0132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900800100000800000000000000000002004a000000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900800100000800000000000000000002004a000000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900800100000800000000000000000002004a000000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 85, 87, 90, 101, 183, 204, 219, 228, 231, 234] 0x4900800100000800000000000000000002004a000000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
