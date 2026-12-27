import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbcd722e2)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149862))) (.fork (.fork (leaf 0x101153) (leaf 0xf3de0258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x102145) (leaf 0x12589a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xea1cc2a853)) (.fork (leaf 0x13225c4a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcbd9031e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102159) (leaf 0x1308b0)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe5dc4250)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x14227c4e821) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762726c)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfb5ef3dc)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4688b1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683504))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe05b924c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b434)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11a804)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xdd5b324a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023e440879)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21bc3582f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x122814)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13e25c0f817)) (.fork (leaf 0x12e25449883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x103e00260)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11a62d26e)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc7d8830e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2744a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x114621440)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c434851) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x124818)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x720dc1a833)) (.fork (leaf 0x10f195) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10615d) (leaf 0x109e0c416)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12b8a6)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb7d68236)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12263d272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d88a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x20220438841) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdc5b124a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xda1ac32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239c71867)) (.fork (leaf 0xe21b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7a0d40e815)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf21dc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe75c7250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8d3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x118629450)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61bc3582b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc658523e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x640a813024043084)) (.fork (leaf 0x19623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf225c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d439865) (leaf 0x146685508))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12789e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2744d895) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11361f26a)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x108a0f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x108e0a264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb5d64234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x139842)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x102169) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x6704e)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144681286))) (.fork (.fork (leaf 0x104147) (leaf 0xdf5b724c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17627c4d893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c53867)) (.fork (leaf 0xde1ac3382f) (leaf 0x140850))) (.fork (.fork (leaf 0x10813f) (leaf 0xd1d9c244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1422741081d)) (.fork (leaf 0x16626c49883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x105603262)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1021e43b869) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11c63126e)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc9d8c240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1322240c809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21d42a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe45c124e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x115623444)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf61d439853) (leaf 0x13e675282))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd8daa248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021f43d85d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf1ddc256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xb9d6c236)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 2 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d21a433829) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf4de2258)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4728ad)) (.fork (leaf 0xee1cc29833) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x105145) (leaf 0xdbdb024a)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x20238440861)) (.fork (leaf 0x1722644b889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1da1b435865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x121892)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf21dc39867) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe65c5388)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 15 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da39471865)) (.fork (leaf 0xf61bc35863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11f80e)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf21d439865) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c436)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1aa25449815) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10760740c)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb4d62234)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a432829) (leaf 0x13c848))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x5602c)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf8dea25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1e61cc29833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x12689c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfe1bc35867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd0d9a244)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x131832)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x106a0b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe95cb252)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11b62f26e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x120810)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744888d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc024e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2b5))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd7da8248)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf0dda256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0xf21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x5)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12d8aa)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdcdb224a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc35863)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xe21bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x13a2540e815)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1cc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe7dc8250)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc6b8d3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13783e)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1da3a472865)) (.fork (leaf 0xf61ac2582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc758723e)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1d439835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2844e81d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021c436869) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd5da4346)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x10960b414)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12163b272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1b43582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x73066)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfadee25c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4778e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x110e1a432)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1bc3584f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd259d338)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x105e04406)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xeb5cf252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1388c0)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea39462865)) (.fork (leaf 0xe21b435865) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xcad8e240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x19222424809)) (.fork (leaf 0x15e2444788b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x128820)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba354668c5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1368bc)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61d439863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xde1ac2784b)) (.fork (leaf 0x10d197) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1338b6)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43a86d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12c828)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xbbd702de)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d21a433849) (leaf 0x126645274))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbd5732e4)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf45e1258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1428d4))) (.fork (.fork (leaf 0x103145) (leaf 0xdb5af24a)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422644b889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10ce12422)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xda1ac3282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x121812)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ea1d432835) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe65c5250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ba36c668cb)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x11762744c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc4d82302)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf025c)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe05b9370)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1be35c4f897)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x107607262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb4561234)) (leaf 0x3483905a0a814a28842024)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1d21a432849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x87)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf85e925a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1e61cc31833) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xdd5b3364)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c71867)) (.fork (leaf 0xe21bc3384f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x122894)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e003fe)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1298a2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11ae2e26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a472865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14620c11803)) (.fork (leaf 0x19a2344580d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148689510))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe35bf37c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2b3))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114e2226a)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c434831) (leaf 0x13d673282))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x124898)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc1a833)) (.fork (leaf 0x115195) (leaf 0x151872))) (.fork (.fork (leaf 0x10815d) (leaf 0x10a60d264)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf05d9256)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xb8569236)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21c434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbf57723a)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x20220430841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d82a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b1360)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xea1cc32863)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe75c738c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be36c6b8d3)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x118e2a26c)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61ac3182b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc6d8623e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfcdf23e2)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d439855) (leaf 0x144858))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021c437869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd5da4246)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10960b264)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xb6565234)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1398c2)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x6a054)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12e8ac)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdf5b736c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da3345688d)) (.fork (leaf 0x1b627c4d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1de1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd1d9c336)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14227c1081f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021e43b859) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xeadce252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x138840)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xca58d240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44680d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfa1d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe45c1380)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xde19c27847)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133836)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d83d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf25dd256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xba56d236)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c6b85f)) (.fork (leaf 0xe21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11d80a)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023fc778df)) (.fork (leaf 0x2022043c841) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf55e3258)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb035e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10d613424)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfa1b43582d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcd593242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1025fd3f8)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf21dc39837) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc6250)) (leaf 0x10e1bd))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a8d3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11862926c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea39471865)) (.fork (leaf 0xde1ac3182b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x11f88e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfc5f13e0)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d439835) (leaf 0x146685286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde19c2782f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1328b4)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb5563234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x5b036)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf95eb25a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c5786f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x143856))) (.fork (.fork (leaf 0x101147) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce38c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xd159b244)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1a625c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1318b2)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1021e43b875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe9dcc252)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11be3026e)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x120890)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44888d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0xf21d432835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x17e2ec578ab)) (.fork (leaf 0x13e26c4b81f) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11562326a)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd85a9248)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ae0e264)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023e47b8e9)) (.fork (leaf 0x104a07) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb956b236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc05792f0)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x85)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf75e725a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdcdb2362)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4e89b) (leaf 0x154878))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcf597242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff3fc)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239c728e3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1378be)) (leaf 0x1be36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc758730c)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3cc59873)) (.fork (leaf 0xea1cc32855) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394568a5)) (.fork (leaf 0x13a2544681d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436851) (leaf 0x141852))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd65a5348)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622bc1882f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10215d) (leaf 0x109e0c264)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x145683286))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b627c4d88b) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd2d9e33a)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x106605262)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12a824)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11de34270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcb58f240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4888f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x130830)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1942a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1288a0)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x116e2626c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d239464869)) (.fork (leaf 0x1e61d439853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x12581a)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xf61ac2d84b)) (.fork (leaf 0x110197) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x110a1f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xbc5712e0)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x125643484)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b327c4cf4714f53e1e7a38a789f0b3d1c53b4f839e8e29d27c0cf5314b13d367a68a489eff3d345234f4f9e9e28ea7a1cf4f14713d5e5158f571e8628727becf5714313dee48785e29ef3244c2bd4f77921e15b27bac91105293dce48882929ee324440a54f6f922205227b6c91100ad3dae486803a9ed3115c231891d1ecf17ac31c4f658c7a177430d4f638dee21bc38c4f619e3e158c3a8855a9d4f301c3838c089e7f2fa47918bea9bd303e46f480fe9e7301f403a4f3b830e18727a4c9150c36265c30c4f4595a23c845694f4195de2bc479ec5ef122e051c48e4f4b95be25845704f5b95fa3ca457f4f5f957e2af44ac8a949ea303b45544f5d9eba2ae45548f511eba3d547a38ab91ebe29ac53d8a8d1eba3d1c7a98ab91ebe2aec5508aa3152a2a2453c8f5b14d13d4653f895715013d7e5548a6112a2298a7aecf5d1ebe3d1c53e8f5514de3d4452f8f4d149e3d2c79e8f411e8a3d2479d8f391b7e36f44ef4f399e7227b279dcf3b13f53d267a48a049e8b3d145094f419e82288a79ecf3d14653d2e7a58a409ebf3d1c7aa8f531e9a3d3c5488a9314fe2a0453d8a6b14da298452d8a4914763d7c7a18f3f1436287450b8a0b1d4e28227afca2b01ea28927aecf471eaa3d4c5528aa7152a3d645468a7b14da3d6e52c8a51129a294a7acca9514fe25545404f579eae281c78e8a089eaf3cfc5054f4794e23c9c5394f559ea63d4452e4f539ea63d547a38f431e7e28b45178a271436287450b8a0b1d4a28227aacf4f14793d4e7a68a4a9ea33d447a78f4b147d3d467a68a4c9e9f28d47928a369e9b290c78f8a449e973cf47a38a309e7b3d0479e8a209e833d147a08a109e8b3d247a28a029e933d247a58dbd1b7627727a5cf3913d53d2679d89f89e8f3cf47a18a1e9e7b3d0479e8a0e9e833d147a08a009e8b3d147a38dbb1b72276a7a3cf3913d13d1679d89f69e873cf479f8a0c9e7b3d0479e89fe9e833d047a18db91b6e27627a1cf3913cd3d0679d89f49e7f3cf44fe8f3f1e8236d46d989d49e833ce44f14f3f9e7627c279ecf3d1e7e36dc6da89d69e7f3ce44f24f3d93e63cee48889ee9e7324344f04f37801226540054f358012264c0054f33801226440054f318012263c0054f2f801226140054f2d801225dc0054f2b800a24f40034f29800a24ec0034f27800a24e40034f25800a24dc0034f23800224d40014f21800224cc0014f1f800224c40014f1d800224bc0014f1b9226243c4944f19922224344934f17921e244c4924f15921a24444914f139212002a788c90700153c3e481800a9e1b24040054f0b91f2002a784c8f700153c1e450800a9e0b227c0054f03913a002a780c81300153bfe408800a9dfb203c0054efb8e2e001a77cc715000d3bde38980069deb1c440034ef38e1e001a778c70d000d3bbe38580069ddb1c240034eeb8dc6000a774c6e100053b9e36f80029dcb1b740014ee38db6000a770c6d700153b7e2fb80069dbb17d40034edb8be6001a76cc5f1000d3b5e2e780029dab17340014ed38b96000a768c5c900053b3e2e380029d9b17140014ecb8b12001a764c587000d3b1e2c280069d8b160c0034ec38b02001a760c55900053afe2ab80029d7b15540014ebb8aa6000a75cc55100053ade2a780069d6b15340034eb38a96001a758c549000d3abe2a380069d5b15140034eab8a86001a754c52900053a9e29380029d4b14940014ea3800e148c0024ea1800e14840024e9f800e147c0024e9d800e14740024e9b800e146c0024e99800e14640024e978006145c0004e95800614540004e938006144c0004e91800614440004e8f8006143c0004e8d800614340004e8b8012142c0054e89801214240054e878012141c0054e858a060022741c50100113a0627e80089cff13ec0044e7d89f2002273dc4e5001139e627180089cef13840044e7589be0022739c4dd001139c626d80089cdf13640044e6d89ae0022735c475001139a623980089ccf11c40044e6588de0022731c46d0011398623580089cbf0e2c0044e5d8712002272dc387001139661c280089caf0e0c0044e55855a0012729c2ab0009394615480049c9f0a9c0024e4d854a0012725c2a30009392615080049c8f0a7c0024e45853a0012721c29b0009390613780009c7f09b40004e3d84d6000271dc269000138e613380009c6f09940004e3584c60002719c25f001138c612e80089c5f096c0044e2d82c20012715c15f000938a60ae80049c4f056c0024e2582b20012711c157000938860aa80049c3f054c0024e1d82a2001270dc14f0009386608f80009c2f04740004e1582360002709c1190001384605380049c1f02940024e0d81460012705c0a10009382604f80049c0f02740024e0581360012701c0990009380604b80049bff02540024dfd80e600026fdc071000137e603680049bef01ac0024df580d200126f9c067000937c603280049bdf018c0024ded80c200126f5c05f000937a602e80049bcf016c0024de5805e00026f1c02d0001378601580009bbf00a40004ddd804e00026edc025000137660028023000d375e0028021000d3756002801f000d374e002801d000d3746002801b000d373e0028019000d373600080170005372e00080150005372600080130005371e000801100053716000800f0005370e000800d0005) (q (ReplayFast.packedGroup 6 0x29b47a88a7f157a03ac5304f5194f629a453c8a8f15423d4455a4f879f0e2a247c58f5f15393e267c58f5f1f122a8455b8f5d159d3d2e8998b16a28b2cac594914516323d2c58d51459f262ba47cd8fa31e9f44cc58a4f939f263d3c7a68ab7228a3e245514f4f95963d345588aa915922afc4ad8abc9e9b451454f8a9d1eb2451e7c28a84a28b3e147c38a8a9f0b3e148a291471e9a3d3c8a18f56a28f44d452b5145a256299a8a1ca252172289a8a0cbdb1e5a2f7289fcc151e56305a89ecc2321c2309289dcce7100e339289ccd55218a355a818d0311b0212cc6bf5031a06224827c0cda11e6a368a89bcda91e6e36aa7c4cf87151e3e248958f5514d53e1e7c39137226a3e0289bd12b14d144d6528808914a544ce5859133161618145865133922a2c340b7891e9d4f24646048c071d4e0a4448e51318402245a897c38f1fed44b65c88235172544ae5308fff14c544a638e87f30a5e1cba893cf271e314496490874f21fd448e37c8788a24314d430e511f8bd618da88ec7310e6e14dc7768f1aa2371fe43fb892ca23334e42058d3aa22f3cf47ff8200a22b18d476d8eb71e35444e48d911113921e1a888c77f12353b6e3198edb0c69443e49088b9139222fa886c20b122d442e6ff8e0303bd44267088e0b03bd441e24e8920a20b185c48a5103809e0b4a880c1b903763c5287fc8cf102e230287ec6b9047e245287dc92b0496083410350f9841e04b40f250f78972084c0f050f582860802879c1bb00e943c62218399079d43be1c983d121db0fd41fb8f18a1d70ebc1d68f14a1d310fc223892aa1cf246416c894505b9439639c87411e35438e48d86fb0fd21d3c46790dca1c3247c15c8918a1bf246c3c289bf0f0d43763c0891aa1b712bc1cb84a2a0271e9c809879ca1b3083c10450d78402081c70f90d584223c62869c08701bd4346121869aa19f34e44398d3aa19b246c78d855f1f9a1e1a865c64d125943260ef894903c5431e260827d107a0f42862c445123d430e0979016a1830ae421a50bf87ee04bc1e950bd923e10dc4be8430a1770fdc09783d4a173015448c50b7972208945c950b58cbe197449650b39c3a3c62804c769201142c6300866d0d3542be8138f170c021a82856c5970d6a17f4368869ca1571c6c78b50a98ece1c6c3ec50a38d6a428a818cd7f1b0240c446a891aa14f1ad434d50a58f7e1ee478d50a38bfa1634366869ca14312fc191509fa04622e284ec2d7123141f6404907ca1372d145ad5099972208545c950978dda1e1a84ac70321271e9c4d187a0a123247c1d1845720ed423e3c4891aa11b225c83c508b872e4032844c91f0746421e22c9076a10b12dc0f15083882224aa840c60120ff17642e8507d8daa242a83dc33b125541e648f842f131210ca7b4c4611ed141de217891ea0eb24744778fdf10c541ce6b48f311ad541c62ec8f16a0273b24809506f9a7234ec43c887b1e3541b61278102a0d73c6c37a8788a0d320147f35067929e03f2810d021123d419663e8c92a0c733cc7978cf4a0b3362c82c50618746125a82fc981093d41761cb8498a0b7246423082d6a05b40b46ca5059a05a364a81dd03b1235415e436886b12593fce2fd85ed1fe541561c89040a0a712844b98496a0a3219448e504f9dda3bbc396504d8df6246a76ec9150c2e3b7430a504b923a21844e98864a0933cc449550479232115c16c50459232118416c50438cc61742820c921099a403281fc469029940f62cb87dca0770c9c4bc8328a07317f4364863f0c7140de31f8643125940d669c83f91a7540ce48a86250c5a185a818cd7f09823602817c7bb125940b66c78f331b2140ae38d87670dce1b92814c4571239409e337866d1e2d408e3b19022a04b07ec48b50238ec23c5a810c891072e10c27b9cf73203f1c1c48e501d922a18544d98612a0370fa40ff83eca033239c476892ca02f0f4c4bc83d4a01b24840de900ca02b1e944e6879ea0273bec78d50119722086c5c9500f828a11640cd4ff991223fe27e7cfcf12354036258849ea0171b3434e50098ece3c5a803c919200a25ec16b500585b62462801cf3309cd40061bd89189fff024c48b4ffd893624827fdcf330676139a7fcc38f08693fde1e783d71c4e0fd478c4ff5922a14dc320861c9fe73c8433585d70ba13fc60a283e49fdf234c45d4fed8cae19747e64feb8bda18ca7f4c7030f393f9e3d289c10f453f9647787470f393f8e2fd8fc69fc3233444789049fbf20844118f169fbb23bc4904fdb87463f6626684969faf1ffc401892c9fab133c48b4fcd8f563f327e9c7eb0fca24b27e8c2fb05fa3c527e7cfb90f0a3f363d78f1a9f9718d47e2891d0746116c21c4fc9922e133404882009f8f17b441185d09f8b18ec4d886349f87041c0848f189f83238c469849e9f7f1d143a48f169f7b245c1058967040d3eee04889169f73246c3c08ef50f093ede17a82f11e293ed62f68917099a24727d9c2f905ee3c527d8c37b07023ebe3a187dc9f5b36c46e04f3f9e7e2fd27d5cf3f17e53ea679f8bf09f4f3cfc5f74fa59e7e2fb27adcf5b16113e8e7ad8b069f433d6c5824f9f9eb62c0a7cecf5b16013d067a08afa9f373d0457c4f999e822bda7cbcf4115e93e567a08af29e8b3d1456e4f939e8a2b6a7c8cf4515b13e3e7a28ad69f1b3d1456a4f8b9eba) (ReplayFast.packedGroup 6 0x2c8a935d26b1e9e3e8c7cd8f911f262baa935cf9f164d49a67cf8b249f5b366c7d6502d9b1a40b2818cd7d2061499e6bd9030a2f335e48bc52659aee45e2839cd5320e5498e6a89072a287353c8a152619a9a450a7becd4b1ef9497e689913ba4ba34127a1cce31e853dfe6708f7ea0c7337c831913b19d9418e8318cfaa4bb496c92e8cd9227633a292ed06319ed496e6619259995e495e64c9255990a494e639925198ba493e6238ea7a27a30ca7c7cc051f1d3e5e6018f969f3330047cc513f97fa3e8289ecfa5227a44fc5fd8ea7181544fe89f8c18a27b44f46134f3f97963cfa7d5cbc91f55458e5e38faa9f532f147d4514197823e9a7d2d24d1f4a45045df916317a145068a08bdea49b2ea4925cb9524932dfc923cb69248b2d64921cb431f1b2cbc7cad13316393e76561912aa26744e48998f9d1f2a2b8c5608f8ca26744cc587513995563e065418a969f07285c7c15137942a3e0a7d6cfad226e3e046d35137a26e36ba7d6cfad22723e046d25139a26e36b2839d0731ace44e46ae5073a0e635c28a1d1431aca44e46ad5143a0e635ba7becf7d1ac644e46ac4f7da0e635b27a1cf43227633c27a1d06319fd3dfe7bf913b19dd3dfe8318cfca26b44d489d8ceaa26b418c67c4f8f9f1e44d47538c12a26b44fc6104f8fa27a30ba7cbcf971f1e3a9c6084f8fa27e307a7cbd13d18593e667cc8f971d4e303a7cbd13f18393e6689e8c2a9f433e847cc8ea718193e6689f8c1a9f4344f46144f3f9e7e3e848b18bd89f4345045f34fab9f563e848b18bd69f4345045f24fa99f523e848b18bd49f4345045f14fa79f4e3e848b18bd29f4345045f04f9f9f3e3e847c88ae71f313e7e8998b12a25744ac7cf8f971f1e2b92895d13316213e0e7c1912b226a3dfc7a18f7d228549066af91531ac148fe1c08918a1971eb43d490cb1f993d4625884c3097e3d4286bd0d7122d43ce78f809121e548f67908171027e04828b9c3611236233c8b9523b9e3e157c2ad52399e3e15942ad511f8c7a447a91bcf1f00f601d291ac6cd22b148ce790839502520482890c9150c824482918cf1f0156024403a507f9e4241fa861c3f7218543fe87f8920a1b3245c09c90d8a0fb3cdc83e502b9e4640aa917c8ef123a23c47f889169ecb3d9448a522d8da2095a7b1cf2b1ec548ae49088d1103a22ea7e3cf211f8d3f8e7908fe29fb73f6c490522988a63cc41fd82e308ed3d862d186651ec1489e22e8f3706f213c428252258fb226ac3f052239c96394c1e952219242127c4c1849aa0cf419c0804ff390463fca90fcf270151487624f8920a437125c49052198942248290bc3e512393cb679686d8a42b187448a52138646246a908cf230dc9483e79888a2a41b218448e520b90d22472904c8631239481e79988faa40b3cac38c520390be2472900c867123947fe79a84fea3fb3c9c2c551fb8f0e246a8fcc78312353de67ff8f789ee33cf47b84f6f9e7a3dba8fbcf2304e147d63c2891aa3e73cbc40a51f19e4204828f7c321123547b6192891aa3d70c9c48d51e98656246a8f3cf2f0719479679485f8a3c73c7c03a51e19e3a00c28efc3ed123947761f5891ca3b70fa448e51d99e52058a8ebcf2500dd47560c58914a3a7063c48a51d1832224528e7c437123d4736218891ea39710d448f51c99e4217428e3c205122d47161038916a387080c48b51c19e5a09828dfc209122d46f616a8918a37710e448f51b98c3224528dbc613122946d630d8914a367185448a51b19e6a24128d7c2dd123146b61698918a35722fc49051a99e6e242a8d3c8b9124146964608920a34722f449051a1917624828cfc4991241467678f855aa3373cdc282514787f60ffc4954f4d922a190c4438618a33300e429d89149f233e448cc8ac7157e043c55e5199a3323d348cb914715362a0c7c1912b226a3dfc7a191431efa28544a08a16a3333d3454a8a99228e465e53f80b1150146565de90fd1775464e65590a51959464634d89b70d3d463e35a90b0a31b063448a518b85620adc78a5189851e0a347f2891ca30f02e405b8f14a30b24548828edd0cc23f328c1c7d713861f728aac91f086e10d44bf9154a3032cfc3228b40a2ff0e6c78a500f9bf237b48074f678c7a3d9a76dcfc51db6190478d517d8f821f14496517b923e10dc4bf8434a287450c5145031a06236128bcd0311b053d367a68ab2a26b44d452a512ba25629928bbc91b0df61ff43c0517583c2258c0f2517392360d9437d8788a2e304c471681e2a2df32ac3d88caca2db1b44403916b8b7a03ea8b4c7f321521f6438e8f16a2cf438415987d8a2cb194c0d98f1b1e563c628b1cbcf0da22f328b0cba116fa2e128afc0df12a603728aec8f111de247414683eca2b71b3434c51598b421a628abc6ad0d35455687087d6a2a7118c48c5151828a0faa8a7cfd10945453648b820922620fac70190eca297050c48b51499fa61f727abc7ad0f5224b27c5c7470e963f667ec89209ea322f47acc74712353d1e48b820d04113d56230816908753d4e298872ea0a7414c4904f5d826a43227c3c3370f62246a7c4c2d912313d161f3891c9e833c742954f5b8ea21d3478b4f4b98b20bbc62d5145a28a3d2c7ad8f411f262bb47a28f891f0e3d747a98f551e8e2b3455e8acf14fe3d647a88a7f157a02ec5284f5194b2))) (q (ReplayFast.packedGroup 6 0x4f4e9e98737223a3bd43d053e3809e4f82776cef51dda1e9a9f0c03523c14f7e2eb91b2a7bb267c84753db8066010c8f053d9922a222c2f0901ca7af09dc9eac28d23ed4f4e77b8eef0f414f4672a833d1e313bce7799202a79f129425153cd888647329e5ce2b1e314de69bc8736a75b23bc9d653c985ca3c629e3c4cd09454f1648a863d0bba3d944cd9214a78702349b753c1887a24aa9dfc63d1e354ef6699929b26be4eee6a08d43206a349469653b98dd24842895c08727393d7e6968d3c9f273e4c7af912a9f07466429c80dea26f44dc8cc8f82a76f30e462653b5967e196c5a053b39a72220469d4def81c637bc06f53b1967e06845a053afa19647cc49653ad9f9a424c7f387010aee3c6a9d5c91d1e8a25ec8ee53a99a3234b29d3c08121d94e9648d86fd121a09fa9d1c081045245d29d0cfa31f214d76816917926b94e7e59f865316814e7609981dca73712c42514ec99d923b0c8fa539982660f52765d08f1d9643729cbc6ed24214e569b5879ca7270ad41578f14a723023c90f53558a6e22449aa538f967e192c5a0538d923a349c81a92951a6235049af538b97ee09f45fc538991de134c48e538784ee3c529c2cfc301c94b9666a92e519ad4e0e5fb86fd17f14d6e1f9935aa7031e9c764879ca6ff1bec421537da33203829bdc5d323914de64cd8734a6ef2afc55e8115022e3c629bad1c91e2d4dce3028914a6e3328c65c536f80ee478a88accb919993abe74e8e991d5e44529b6c45723754dae14791f6a54f4a9c7b54e619cc224aa9b4c6f124213ac68d98eb123694d9e4d69104a6cb34749b1cd311a814d867c38f18a6bf4a74930902d24ca4d767d190591f214d6e1f8892aa6b317ec2ff8f16a6af2dbc5c252ffa5fe247a9aac731137a1cca9a9c56323394d462b4878aa69f14c478b534d9e463c5a9a5c5370e623adc88253498a5a3d02759c72f1d661cda835c91b1f9e3f342b4906aa68f3f3478d86f523f54d1648f844321794d0e25a919e9eab110c7aa534192361bec47090dca67f15e48ce533d889e10ea99dc44f087a46ea997c6b5265d4ce648d8569262945de48d88e122ed4cde05980b51e294cd68e3896523894cce78b93271e814cc6356932f8bfa1a92980c4af26014cb63058698a6571a644da869ea65314bc7a053278c12181c78b53258c164732991c16b1e294c8630186011e2d4c7e2988f40a63b0e541c98f14a1a700d4869531b824e4c660a091f0a62f246c2b188e1262941fe300907ea62b246c37d92d6a627206440d8f16a6231bbc908530f898212bc8d1530d9be237d4072530b9e2a440491e530990de21c478d530782d2245430290a6a60b11f49805303896a4c0626091a0a5ff47344b591baa2ff0e648bf50d38476434a97ec24904a224aa97dc6cb0d521a7297cc1c9038e3c5297bc23b00f6037a97ac27723ed4bce123869ea5e304fc8f852ef87560ea478a52ed833a067c78c52eb810e484a974c9150476049c8c652e78b324672972c36b0ffa246a971c2bb057a3c52970c99923321fd43f480df25bf021c48d52dd903a207c78b52db8386049c0ee52d984ee09e496bc91b0fd2437296ac5fd0d5a1a82969c6090b4a1a627f0c6110c1a1a8279ac7f11e6a1b0c7f052d181ce252c07052cf8286485a966c08301c54b2e68a8d2ea593345469451359a0e336c89a52c799623312962d25119414b0e6438ca0a583321c64d52bf98be31d295ed13d18914aee61a8c48a27f30d46274fa79f4e44fa8a0d141227d4ae65cb8baaa48b2e5c5d8524da4862e027d2cb6b17013e865b58b869f1b3e345ad5133a2662cda929cb1f166d49768998b30a4b72c7c598525fa276497c695513ba276496c92e8d08a27744ec68b525ba4b244d492d8cdca4b3495c92c8cc6a4af495492b8cb2a4ab494492a8c9ca4a349449298c88a4a3493c9288c76a49f3a9c9278c609d4f44f47538c4aa27b44f47d38fa11f4a2ffa89ed13d186d3e9e9258fa7249a2f0a925d24924962eb2924d24724922e62923d243248e2e0a921d243248a2db2921cf8d24862d7287dc973095a245c25390fa9f1b3e547c68b469f2b44cc7ca8b329e733c7c6e48fb31e7144ce7ce913316414ade0b4817522ae24527fccff9123d459632581af22c94ad630486cd0b3a1a62821c60710363c842f685db20854206790881f0cda4202959c6c31e6a1fe444788df12094ac64068572a55f23fc44d52ad91fe15fa955c8fd0d8d4aa647e856ea54f11a401f52a589aa0a12951c4f705314a8627b81b6a53f13d420c503189ea0dba7c0c4f5068144e627a82809f0b13d401e4f939f263e12895cf93155a44ac89c8ac49f3b3e4c7ce8f81155d41ce8399030a4c7498c8185267a0e6499a94ed26324cd4a6e69b8d46a53334d46a352979a6e351294acd351a894a4e6878d22a523343c690528f99a23d0a946cca9197d4a2e6538cbea51332a465e5287994e32f2942cc7d19294a0e63f8c94a5033154635527f98aa31b293ecc5718d949ee7c78c409e7f2edc79f527997723cfa93bcb8f174549d65c68ba2a4e72e3c5d2527196c62dda937cb6516f145168a28b52a4db45145a84f85955a3e727c9cf931f0a2a1a7c9ca8315353eb66cc8fac9f23365c7d64f9b9b3236727d1cd971b3949ae9358b3a9e9f49ac59c5145a4d6451459e4f9f9f3e) (q (ReplayFast.packedGroup 6 0x52dca5986ad294e38548e554b3a96a169479085a31e2e165c2d085a729661d6c35086d1297252cc35086d1296a169479085a31e2e165c2d3875b2396385c0b58e1528c644c473d8fff29623c5c3ad88d125ba51e448e921728d21c6c8fc54b1879e0f541878e4d1c5a3c649e28f251bde429471894b1202a3f9c8ab54b9a9724b74a4f9310a9731d6c09581df03ba0f3c1ea8e7b1c620c3c7268e2d1e323f0ca5880e51bce03f40818e571ffe4d6c48e88ef1fd152de2d28f210b463c5c3ad88b5122e4b3c38d93112422514c94fc12b079d4b3e3818705259e2472988c71b2621527e3818705123a452c90b51578e0a485aa5ad4b3296a199c8ab54b5a96a1ae40ee8e15239552d68e59191122e17f434e8e171c5e518c73d820f296a527c94f82eb123152d678c8e471ca2439aa59c605239552c691f89190092427472f94af85d624aaa56c6670d5a4642a54ce171c2652a2a55ce171c26529c35686b32953511c8e88e1d2921529e12181dca04b51bc7e14f81a3324072a52c08709e613a4277847b0912123c2468421083e106ca52812b23e138be33389171e8e083471781e0a92b093c48b54a59c2652942218915291e5244709948b087a52541e894990eb637347908f812306525c3f054a583be077473d8e1f1c6252942cb85a70b4210f4495946d1cae396c19780e51e32379c080902501f95296a4f8e65253d528e45b90090c061a6aa50c5fd20154a7e3ad9183247e246484e948900924a7aa4fc92b1cbe395c1978f1912325276024909ca9371c0c38291dea9331fd43f49212a92f16942d190aaa92b1d6c35686671c263c84a298917289624748c885a50b46524e78b8fdf0e061c6c90854919c263c647268e5529160f42a47c137122d52362cb85a70212039aa45ce1311a2199c3ad94831186205c48e8143122d4a7e7238f189f03246473b8dd31ba23c9491f8049235a42741ef8f7305ce247414b8f81253e0cfc20b887b2149522648c8f89128a46baa41c8ef2905521e40b948591de230aa41c91d2896245aa40c6ad0d66245401b80e0a8ff391c72a83d7102e477aa3ec0fd1c0203e2a3dc5a5201151e6477902311853bde07f9067011e01248764eb38e6e3acc77b8f1aa67f166c99f547792424e243ad91a2a8eb3f0c1ff946ca8e7037c70380e0a67b10f499e5471967e2d040d781b31e3151be0ee8e2503c151b6085810d125551ae3669330a0bb2484257905ca8d30a4448c5467a7d23e72a32c4b1278d518e36891bea8c312d4909525fa0ce5054a02c7f5247e0d0c3f0500b8b42402a8fcd2dd26214f7648d93dd23f14ef62cb9190a48349049de4f8d8b1a1a8a92ed38b165a44dc54a925d21364ff47c6538da4824e329afd24126bd498e9209262a5cb4b94a02913727064e2c92f528fa5ca4a3a89ad40525ca44d27bed2411ef944ee9c5940525ca44dc9c1913b1a5d418e9729062a4d34e2c9345141a706450289ed38b270644dc89e8c4e9f334e0c7cc5249a71644dc9248bb09f2f4e0c7cb527ba70649ea7a7d38b1e9d3e7e9c58f9ea26744dc9c59132a4d74e2c9355251a26e4e0c9c5925119353a9e9c59383226e3a9a7d3d13727064e2c7d352bda26e4e2c9c192bca49b4e2c89b924ca48f4e2c89b9246a4ab44dc9c1938b24a9493e89b938b2706493c63a545fa26e4e2c92e524ba71644dc925545da26e4e2c9248baaa8b74e2c89b8f8c9f2b4e2c89b8f949f3b4e2c89b8f9c9f274e2c89b8f92a4874e2c89b9243170d49c69369270a4df49b493752c5a7164e0c89b92c4a53b490494e5073a48241ca933d24124cd450e9209142a4c349049305293a80a4a4a948d40525213dfe9728f7e9e874b946698f42a8b350146855457a80a3432a2ac5910b263c5aa29c6fd04fa246aa28c92b26b610f41ea544f89a211541be825309e2466aa26c109006e039aa25c14323e1512678c90ed04f60f42a23d18d1be24742a22c91d288705148df544192363c5ca1c86ed21b950c684c8b9ea243245489085350c8250c2a1fc68d0d163c6aa1ec0e5127e038aa1dd1f9137a47d2a1cc7550eae3c5aa1bc0af01fd50d67268f18a867245490a9431935e4412a17c91f08c205cc83b542d8da2245c0de8fbca8572e441198b92a8530a443d354279236021c25f91eea84b2afc2e08abc9d8b1ebc76287a2a8471b048d954219a724fbc69d541fa26e4e2c7ca91812135507611d80dea837021c04490dca8331c74a0bc7e90fb15056070894901c9504e040821103c944ae25f912aa8231a74350859d204d503e6228c69281b31346188c38a81750149728d11188a30ec6268c6918f6323c6518cb9199a3dfc6868d1d280234646859063199232d464f8c8b18f245166328c31257550069208d3327764a6c9339261280740b49329059280550264398405123949b69c5926d28122cb4a039401228950267a79144a80f4ec458c5405923e34041ce8d02a7172b7c09a8ae0a483490448f5383a7064e2c48d54039b3e3eb2a00cf9f24d54d1e9a3891aa7ff167c2a0931ea7fb460458d53fb88ae485a9fcc915006a110c9fbc13323194fd6186830901bd4fce022803323c14fc66228c4ca7df220443f8f1aa7db0d9c1b4892aa7d71fd41b09224a7d32afc0878abca7cf0fdc1fa90ed1f8600cc9684ef39de648029f2c36106b544762cd859f1e2d) (ReplayFast.packedGroup 6 0x1224247848d0256387aa3cd48328f2482438190269c3f3c8480494d11c3e52b43f490a9204e230ca4184210c0a0f3c34d86fb2836529a70fd4d11e42402448a87e902d642a481394831185534648d91e9129647b2a5bc667296d530e79084f329964024a5284e909de11ec244848f091a22bca6194d1247e460aa68d4d111a6233c09590c91c3e534437e8f2120123bfc469812b010e529c8c84eff91a604ac86488c711964cac36891910bfa456c36786c92982245c04494b5042608343f487dd2226246477f892d1e6251b449594cf23ce02f407f90a91ffe48e478b4e1f922a05ac221823b23e20f54a238e1f29a5530e247847b091a122427994a5299622bca6888d3119e04ac86488a71e4240241e783d10842107c20d84431c5a460c8f889151e7a4cac72b92092986247478c870729ab394ca4454d39c9e3c62a67ce4b05ce3c62a68c91b29a2252c8f694cf11a209eca569490a9a3246c04391eaa99f52c448a94c12321533602980fca92324540b584430252405c8f88e211e32511c11f9190a9975294279847b091a532c4569491299622b42799418a923246c38e87d90fea021c8f550a7a642429aa65ce911d1a13cc247847b0912532ca5284f308f6123445b9491010e506438e939723d55246a0c891aa997532c48a93210d3653243a794189bcf3a447468de6a993246c04394c0a99705ac093875b2906230aa1ac05320b54e5e3fa87d8a93f247490589b12411529627994a5293e4e5ca1a902712361d3ca0c543582564e5ca4f84f3294a246c3a78f2108f61224241848f2306506478b943526561b44a6594c31c2e181434d94ad22625324a5354cb922e246c3f4874f2322532c46994ad262e158c86e94911229532ea5a94a71e3202247268e5521c60f42825d15308ae1e6482554c99ffe48e2a61c91923e252b448b90c903e20424a61543592361d3c48a816b23e252a48648e1f296208eca1a8089119e4c52a54c91b0fd21d3c46994a8a97f012483354b7a96a245a764c91b1d9248eaa1ac9150886511ca1a83cea9534c5c2b190dd2923110c37e83cea91f247484e900522a61c1c9014de78d5a4c8434d52cf8cce234c4614e57a896245a9cbc71b293e13cca52891b0e9e1fa43ec549fa94a527c2d285a31fbe3c8478b891b0e9e1c0c9cb54b58246083c864509780920402a4fd49f294a13a4277847b0912120c247891d212e1084a5a8143122d52d68ee83b723e1425e48e85a51e42168c78b909725ba52d40a18916a12f24742d085970b4e246c3a790970112395c33388d32296165c2d385a11cae04ac2d28f210b463c5c48d83cf23e21bf40b5891525aa1b4448b87b122624b3c6f350978b4a3c842d18f1712361d3c3d89096a977529ca5886a10bfa2452a5ac91b0de61d3c3d89157296a1f249084de7a11e3ffc3e387a49caf247409583d503ba395473b90ed07ee0fc411b8fc31256395c72d94151bce419c48b549fa94a169479085a31e2e246c37687e90e361d3c3d88919211e115c455949ea12f246c3f49096a72f1c6c9cb547f82560772a4fd48b123938be7928f1aa96b246c37988cf211d529623d84890906123c04394a5296a10a471785a51e42168c78b947b293e384c38d947f0e3652f48fc547f879e0f54a2983db123a3f7ca45549f8b4a3c842d18f170e3651ec8f8949f0b4a3c842d18f170e3616842d3859728f60424a3f948d1bde379ca029067122d527e0938915293e52ec71286672709527e78c8e4d1c8e39547a283d70e0647e2717d4b50852529404384f309d213bc23d84890906123c717949f291e47c4a5681271229527ea4f8dd31ba2384c0ee81df21fa464445b8917230607c4a5889150bfa1a747e1949122d9527e09591f09c5f38bca4f9191295a1acc48a94a9296d527ea5d8f19066a0cbc48c844f1256464487e81e1041a245aa45c703242152f63819029123151fe0e794c4a923012448c548f8cce4644a5686b3295152ae46888c29c5f199ca5d89171e320cd41978919089e24ac717820d1c26077aa5ad4a5010e13cc27484ef08f61224241848f091a52d421694aaa9831ab409594a6a95752ac48a94b529821d6c48a948f21c23c843569491291e384c48a86ad0cce1d6c79085fd295a4b5480585a70b4a168c48b86d128fe3c5c96791311e323f0c7ff8f25278a42943d2923f297a2462a48d1f12942520ca48948b1e4a0f3c18794b3021252b42d385a50b46039478b8de70bfa4f1448b949f214a52fc83354c182561d6ca4790e123e2077c0ee90fd298222d448b944b03e224742fe94c90b4a409c38192110dde514c1e754c98eb643843ec87d70d3a24643fa87e92426393478c8fc32985530687091910eb616942d194c0a98f207498851578e06455aa62c917237e253c8e354c3809245b2a60cf211e2e3cf48a5949f123a41d47ef9479242220bc13e83cea97f48fc3d354bd809203f2a3fce4d1c8e3954a3f83d7242e2344a3c5385a8c64b52a47d48f024647c2a5dc12323e2387c0ef54aba96a4384a5594b10eb6049ca5991f12916523c1e79491061e52eca5654aba956165c2d394b1024e47c4a4594a9079e0f5449f830f1c9a38849c254ab824e52c433391f129564642a5dc5a7021250f2a58c127297308ec0ee54b5a96a24540b591caa967165c3f987d8a96f049c8f854b5a96a)))) (q (q (ReplayFast.packedGroup 6 0x5436a7f950d02662452a7ac0ad02ce4f8288ad287251e4a4488a94f4aa53433c48e5527a9f253ec49555259f2a516c84d93b11659548e7e180e2aa07540c8b7891aaa4320143ee551f8fda1f72a8ec0ff128a040aa8dcdff1c060782a8cccb52a2f51646649062aa2b375c6e7869d0da2435ca89c08f122d53ae70594eaa66b375c6e7891721aa023c99a4e0190fa34eaa88c7e922cd5436a7f848108f2122ca8681d52a2217f47009507122d5446a7f950d03aa120423c848b0bfa53aaa87d335122d543623c848b2a16122c23c80811c0e541c48b550b9c1638440f04e079c0e38340f053bf8c824efaa84d1811699541e6eb8dcf21aa023c90f54eb9c223814a754e019c1a3804a75c1e121fa53aaa82cdd71baa373c86a9390aa0732ac19e8cacaa03375c6ea9376a9ff245c23c848b1bae373c86a90c8a9fb236c8d85115a8ae328c88a8f7ea9f73164a798c5aa9f3316c62c82e9123153de58c8915165a460475354f59232311495d8c6518f2322c64f8cb51992418ca2c8d1f29de44d496392c1257e316462d82e905da24aaa79c2ed123153c69639134a9df346ca0054ed8e42316aa75c69d0da24712855c71d215553a66888d18a9cf1a644d286a0a9cb24741fb813d2755538e7288f18a9c3077470481e2a9bf2e145cd5423922a14e4a114e17897e021c0f35467952a519a9b2d26128ae4d9272bc037033e064a808c7e1134e1f5a85bd0b7202224aa9c8cfc32721435610790d4a953084448b5217a42e39248ee50d386c202d48694eff924213340de9220a9b336247ea8d86a9071d643ae8f16a0533c5c81385a30d3144be25f827b225d5306085810d228e3f0a974c5a125d14f0622093c09e271fa43a7941921523c5a974c75b100a460a87fc8ef21fd536e91f875b2305505e3a79416a03f090c80550839a7234ec88c9082a87f2e44a1f8b92a8d351a480f54859fbe521296fc7e925bd52466f98df701b9482696894dd815602b478a4e2f87f2104c48e8f1910f238baa52ccb91a82530e6668d311efe51eea2b8d1c9dd704ac775947b29861234241848908f613cca5294dd2412123ca48875b29b55246a4892e923063c8499586d11e264644a6086a90d6e40a4044891b28323c5c8ce8fff0ffe1e6c3cc88c3122e44c47858143222e24b47819202a5d324540b5844307aa104c20a8f19006e4ba2a51cf311fad5246790874f1236452ca4894a32053021ca604e1f8d6222248d854dba8f6530c246847b09e6529479094db298613cc775848d0906122423d94a529ba123c70f88d1119e4b7ca5391909c3f3a344618e1f28a6464481494ad122a05aca415029a9ae529aa6dcf170e3a536c3ec4eeba9861234241848908f613cca5294dd091e22ac459812b1dd612342478483091211ec27994a529ba530ca3d88b320523c8438e8f17025622aca6c891508860f3c1ea8e4f1dfe5244a545029a98613cc459848d08f65294a6d87d89dd7205c775891ca8f7530c246847b09e65294a6d90a8a987168c79085a51e2e1c6c2468483091211eca5294c328f648242479029104224741fc8e571c264eac48c4e578912123ca6c8e56a053484448c90290e06384c70b891d2896245aa6ec8b5116e245ca6d8ef70b4a530c813871b24222464814870302862472a6dc7e925be51e277bd0a90fb21c74813514d810e438aa28c1432755412e2b38f1aa013247422c9216a8eb247422c91dca977100c439891ca4131234247848908f613cca529209025622d445988ab29b224540b5844323e2395c8c8823f2976460c79e891508861acca2391d11c3a3c648a587e928321f64a3a90e11232402482591caa977077477f912b0112438c1e7504d8b4a168c78b4eeba3223bac0b58915295a529ca6b808720993baea258916a297246c13d94d0a8eb3f7c96e891d21da0f5272bc91502d616942d18fdf123a512c48b54d9916a22c445988ab294a3c8427984e909de11ec2448483091e1234a6c8e570b4652b272bcde70d5a3c8478b8fdf1dd2247472b92d528ea1b448a587c7299244c272bc69b0c0a395aa6cd0c90bfa48d4a6c85a323064644a6080870112246ca1d879123395366a6c85a70b4a530c7ef8f1725ba247477594d703ba52eca3c82370da2452c3f0891723e248fc1098421085251441ea914d1232044c77b54d99e424644a6080870112246c3f494192881535e043808925ad4da607c895301f553267ff879ca63305c498c54798fea1fa48f54de78b4a379aa3ac6ad29423c848c892d50b4e169448b86d11e2e3f7c96e8eeb123a1f84a25923f08420f541fb83f128ea3bdc48c54d38f221e2a804c5a31ec248e4a535209891a120ca528f21241251ec2d285a31e2e122423d94c31232123c80494d320521c0c70b891d2896245aa69c48d08f65294790920928f616942d18f1729861c6c90850099e423c5c48c8e1320521c6c90854cba2a6115c48e88ef241540a68ab87032051530e2d28f210b463c5ca2986ed29a14826095920929863c84a65900908f6122424794d31e42402423d84890906123ca3c8e1708521814a5694c926d2409aa64c69b2992529c37e87e9283551e679091f11cae3cf4a3c891ca9a724540b58eff0cce520c46150b3a3a2511c8594eff922a52c4043808912361bf496b5369a2ae1c6c9b45209a98613cca6594a508f6) (q (ReplayFast.packedGroup 6 0x245429c87e90f5a1eacac995b9026a3d247a692151e1a1afc2d48fd71f5d573684786f52b2656e409a8f49242a1c8c2d49416a09f413c3d355b79f8e56dc8e455cb9e2e165478955b9879e077486295b8a6bb34fc9ae55c98d521adc49655c7ab663d72825d04b1235564e31e891b0c82564c9df55c58c7e190c7eb55c39e563c6aa35c66728d5570604080e8ab7f24749fd84571c42477aadec45707dd56ee71383d6ab73090c882504ba0963f3aa75d4eb2a0b0204a82555d92361eacaae53fba7f62472adbc91d1e7a4feaadac917090e11fc24a8e65810253aca825045922e12347208e3f1c7a37346e38fd105ee246c791849508fe121c8228e64a01324740a290089ccb246448f805308c2536c8d65045a5fe247c82685a5204e2464ad0805308c223bc4119045235a41dcaa28e6506fe0ddc0b4891508821804ad98f5d23923cf4a6255b38426083449555b1811e547291dc575247556be12186a0ab5b245c107813d298956ae48c91af128a3e229aed2611efa4d72ad4c6a70d921a82ad3cc5921ca316aad2c91908ce568e02991aca6bb41cc9ae55a1923a119c7f8559f898612bc8d5559d86f6013c8f080cb01f949ae5de824317754a4e949926b2b362cd2935d26b1699566e59f8b4112de2cb2acccd391c5e34eaacbc5932651565696e9374ab27159c7e755918986233c8f5554daa9a41daac7c1dd1c62077aac6c2e51231562e0dc83a728955626043823b03ba561e4b881daa5c31ccc9708736ab0b454c22b9200a72f0d849cb558386b60d8c1ae892aab031fa43fa94791c9a484aabfc28923ed41863338669122e248426682f309e641827f8c91d099a3fc2abec71d26914d0e4908fb326854db61d1936caaf705b49f14f39a9ba3ce2845d08b124155e62cc859d1e2d55de48c805306f646b2abac79d138a1e7aab9cf1921aa0214ab8ce072a16546c90f556f96924604ab6cb1b24a624545a48b4b27622cb492d556b8dda3d6c90855698ec23fa2ab3d5172acb45bc65a502f8f6640baab1c9150c7a177c8da5561871e2472aafd4692359557637c93dcaab73f3478d87010f4d55663ad88050fad555e5c8822f17255556a378f18a4e749cc5be8b88aaa71fa43a787e29f33130c4678efea8af02c434d53df98b21cfc62d53e1a7c2245478e91e11e2e46649ef528fa51e515a7a1cf4328ad4a467a192909f533ea47cc4f4f9e9e2d32949d26b169d515ea2b9292aaa3515c68f4f8fa0c632c46655259a26a4e0c89b938b24b13e5e7cb93831f1e310aaa7cf97187d51667cb8c3ca0c7418ca2c4f7f999e3dfa79dd1991e7555368a9891eaa97134c48b548fa00e523aaa4c919123a219c43188970e0e0b4a88ad2e322294bbe6e592eea723375c9c855478212537407251f99d2a47e29ebc2af05e24f5aaa2c74f259d4bae48d84bf25d552063579480a0572084380902aa8ef1334a3b55439242199c9154f8d8d9a3e32a22c91711de4e24a2253ff8bfe4ffa9f1c0ad27c5550629785310a66507448a553f87264f5aa9ec6650ac64b9a98dc165263554ee49088cf102e22ea8a8c91d099a454279ccdc31e71541e1589506a9eb0134a7a533f8eba4cfaa63c767298d38be20a8e2ea6330e9c98c543ba876246a7bbc0891eed494e9349252aa73023c07f5537a4021e5c828553591de4692a99c8d3234554c61d283a71e2954be33391a0aa5b4efca1952c7924243ac8cf53d3a1d647da957c8cf12413dbe37d88e10f153c468cc93d8a22b43843f487de9e6723bc48e5507874a4f5287ecccd1efd3b9e26991a49f7f3efc78b8ee70f4d53de3a485791fcd4bbe97793d4a5071d1c4904e7f8bce4dea93bc3d107ae04d486291b2aa130e7c1d08f14a45b0dec1ad4faf8fda3eba8cac48b09024cd48ca54ff81fe250c080519598624654a15848b16aa2d9c9388b2d1e9e53fc916895d122a54245b08b7324ee460458c8f9f166a2d245af8b6f1716458493c927b1cfe073c4c1950d13562aa491f95032a02375c6ea875f18e233042468d75090211e448f84ef174e165c2d38bb3152a29fc8b182371f86491c9218f9725722e6c61e9141175e3ea47cc8c3918a644fc93e8c6918f64a0ca7b8c31232a2d9c2458b55165a3d3ca7f922d12ba2454a848b6116e6460458c8f9f166a2d245af8b6f1716458448f8ba71766458c7cb8c3d28565404a8689830b4e29fc4d58aa90b2e2a549218b9b175e3ea47cc8c3918a6491c95c9141227e31a4938927724f249ec93e875f18e231ec9418237026a17f487e85a309de04ac73f81cf03aa1f1c3e695030902361c660848d1aea3524a83899b1116221c44792151a2218fc3af8c711232013c7d98c9719023f5c6478f332229541e48a8dd51bae3f0c2fe8ff5203a46d48cc863d0c8603947938f1b217237546eb8fc3247e1d7c48b94c52a0e023c79e83031cb603fc48d836d0da21f0c37a83730c6647ec81f8f1122a63ddc7b78571255a4abc7bc889910b64f4aa7bd06702022dec7028c9729ee4a1c632928f18f23114648924f1946323465c8c9f199a32d47bf8cc928ae418c94994591a3e35248ca8b671b0e53bca0091351a324b1c68892510782400ca93552ba51e4a42916c91f29fe04cc24584792a16546c703950d135648fc6e784ef0b2e169c07f810101024e8ca8380e7245a46646ed92a704b1) (ReplayFast.packedGroup 6 0x4782877c4ab23fd42be01b92d0a75f247c1d191ca9d8b247c1c795378886472aadcc14507dd3eae0fb81f122e9572e159846120f14d76629940e9fdf24843a78fee9f4f2484937c75b234d399609883f707a939b67378e6d07a9536625f81dca97752eca048f18a5cb0e7448f4ec99faa13349065359967e19845a04ed1a1322e6aab7c4ad23fd465e48e9203139e4832720cd2507ba349a71fc7af1d861e8a9d0d26b1a4a24747d08b9b175e3ea461c8c4d18c631e46458c9f196a545caa88d3125363e9495c914125764afc96094f11a3634b46a1926120e640b49d0905922f23df4822cd3d1a7e433c68892c89f5f24647d7808905ee246c6e68dc71fa21fa46189045165a352448f849516aa121c23f848d0ebe325c71c8e3d1c7e390479192e91e1a2aa48cb93e91f2649a49498b3516c255bc5af8b751da2245458c9359230217f454a925d16e22e2c8b092431d924db422b95ab25ca38fc48c891f091a3c8c7208e391b9a371c7e882f7192e1d7c24a847f090e35248228b2d18623ebc7688915163238f49ac8a9516aa4ba48cb8aa91f2649a49498b61166a55bc5af8b7527d249745b88b8b22c246049218ec926da115c86285fd12361fa4786808929b232046608e6524de3f042eb86ad1d623d94835526fa4d630c48cb8f9324d24a4c5aa8b6124de2cb459a956f16be2dd4939927924f624548c08b1927d2311448c8c7122de2d9c0ef9247173a2e9c48b8b7d2b5a2ed45d7909904223e9c8b18fa91e9a30eca2c928118a64194943926b122a460458c8c4518622cb4638916f174e245c5be8baf2132493c95e8fa71f524b0461d913f281e53c46328c7b206a31e46478c8b1946327c65c8cb521fa545c7a195511a364a5c69993bb24c241cc81693a120b245e47be8d3d1a5a4b2c69390711a214b968268f131f62158c8d6804921a2078448b8457041a084c86a8e5305c256f40f5919b2781399609a8fe3076e477a764d26b25d2465c5548f9324d24a4c5aa8b6124de2cd4ab78b5f16ea49cc93c927b0bfa46049f4891b0fd23c34622891918e253648b78c811982247469288ef20e2344476488d316ce491c5ce8bb522c65164628927d20ca4a1ca958e65209a3f1c09a8f5d07a238b45d3891716fa2ebc84c82111f4e3ea47a68c3b227e503c9728c6318f631e46478c8b1946327c65c8cb521fa545ca3d8d191a624eec696929b26b9399693585fd188a24640448cc121a20774a3781351fc63c4c2af8917213239949228f4d1f52319c61c8c7b189a323c6318ca318f232e464590fd193e51ec65a8d312a2e4a6cae54ec9a4d63e4c934929316aa2d849378b352ade2d7c5ba927324f249ec2fe918112361fa47868c45123202246388c811982230c411904d1e263b242b18b67122e434492390991cca51bc5ce9245176a3ea47d5954f18723144626927d281e419463d9287191e54ac6518cb921fa51ec698929b1e9a318c63c8c8b193e32d4a8b95cb9a324eec696926120e640b49d0905922f23df469e95999a7234ec43d95989e9b316462d8f4b279141c646794869da33c8c6e68dc71fa21d7c17b891b0fd23c342468e3f1da256d4467948712393b4648f847f1c7204cc87855b5923e4db44b490909f5f0bdc48f847f1c72438c7d7813321e13ebe48a82f71b9a371c7e890e312361fa448f848708fe1254246875f1c7a38fc7208f23123217f47868faf08fe0bdc6e68dc71fa2438c71c8e41026a0f3c86283d11e461d7c82289150bfa246448d87e9123e56d4720847f1c720bdc6e68dc71fa2438c09a83d11e4638fc71e875f092a121c82289150bfa246c3f4891f0bae174c7668ed11eba38b4838923f10061ffc7a6891b0c7e190432195cb1f9d3d3682786c91e9a245c74c8f252b7239948768f191c5e394ca9b91532b553d3617b875f12361fa4ae690e3208a247c23f8fcf1e36229c46388cb1e4e3d344965071a1c604d448a85d71eba246c3f485d32b9a3b347498e8f0fba1f84838863f0c82190c30793bf1f9e3f3445388c7119647ec762871f275e1b3c857507187a239e471683cf087a110486289150bfa246448d95b91f9a47ec48b8725041a4414347863b0c7242e48a991ad06ee41c2adad04d2306505c7d88f1310061ffc8ce85750f221e6c8fa91fb11a622ac46388cb0e3e1c94ada95c5220a1aa449690ef1e9a483c76c8e2e9f5f3ebcadb8fc71156247486e91f51f72115c9b687ad0f5e4efc8ef90c52b260edc1fc91b50e4a1c9c12186ad0d521adc3f094e11fae48fc877920e9f5f246c3f48f0d122a17f48269183282e3c4c8ce879123ea47ec46388cb0e4a1c8cae291b89e1b3bdc336904c9e9b390471c83d1123238f471f90ef0c6e42e48d684572b0a21d448e50ef923238e471e8e3f22a6224c8d6891d009243ba827c63b0c7242e48a991acab97231c4658fd6a0e30dfc49555b9879e43141e889150bfa3c9429b91052b721a3c040863b0c723c6485c91531ca63e22894d2151e93266c8da5593923e3f1c8dc891d218a4db2aaece532b55573674e8ea1268d4d6648a853912361fa448f80890ac215ac2b393592b9a24549ac891b0fd2233caae888b0df6564c7a4912920e15736ae688a71156231c46588af0ee6572cadb8135079e56e486295c5209e4efaae6c91b0ad6022448a85390fd2573448d856b0112))) (q (ReplayFast.packedGroup 6 0x772b79c0b10d315bc61fb94c1274d5bbe5d99162a97734e4a5d8d3aaddb0e448769652ac1304ccb0456eb96925972b74d5b303c15b9e8b28b40adcb318cb3056e3a4b6426ab70c1c1038a3c52b6fd23f069e1f82b6ec97123855b6eb588d3aadb3077c4ae81e0adaf426c5b851d982724762b6ad09b1f495b4e62c8c5b27be1cec49656d1a2f24162a15d42b1e995b3e61d8c4cad9b3e94b0756cb993e5b26631966119155b1e62c82e518b545168a29660acdb233cb3656c5967e2d04a388f272cd55b0e64f9518ad832ebc7d456bf9c06079ab5ed09b16e22e12b5dc07923c55ae686a81e6ad6f43f494a947b2d6b34c46a096b3a4c2500a925d24b22814d8e9b1935ead63104c20a8f18a74f505401b93a728795abe37d88cf1d954fbe69c93ef1a755ab631e85df23715aae12680fca5e3071c97856a9a8da41b2b53d46d2a395a96791904c9d0b419c9b48e8528d95a8eb4b92c0aafb14f4abe529f89624a7ab50c8df11b224b2a9ec5792a795a7e366915b13721a72b4ecc31249d5a6e1b191fead33131c253921cad2f4aec95f56958dda522a834ce991f9a15dc834552f9242234ca9756939f86419ab48c92105e657d2b13cb912c4e2e4a8d4c6cf23515a3e92a916f29e15a360478f18ad1723948d25689825647c2779cef3277d5a1e7b38f1b0a7e3b6ab42c70121255a0eaf595d6ad0324742f5887b20a159fe184831b2c9d59f6b0f869aacf72cb4a2f9670acf33f342b390deacef433478b5675a286500ab2ac56b2ca959ce0e09664a0e31d1c8385671a1364ff4b115145988a30ec6269144acdf202c8d4566d8df64372b35c64b0ca63c6aac5c1272b1559a69c484cd234958965c896251725599e40287e2accb049c8f856639e4e3c6a92bc13d23b156de09995b6a79f131c9e75651806659429c5d2bd257d44de43a887712594e0e9b58f14a08b24746928d2d208949969329058a26b1fb43a193a0aa4b248425284c7243957ee25284a912554e862c788050fbd56de26188cf079d3db685c8f6cac5b58b4adb562bac5a58ac9d05623ac4657eca9254efac5a53ba831d62b2c4657ec8315259ac5657ecb119258a4d758acafd962324d644d49c191372716495c6625241ac5a4902a00d62d2801502eb16962b28154976afd962324b9507eb1195fb283d4e36b16938ca6bf58b49af513bac56588cafd926b22754afeb1592bea27b588cafd926b22794926afd962324914a16b159284a0cb58ac8325133abf644ca928d62b2bf6588c93592509d4f57ecb118ea6a57b57ecb1192bca49b57ecb11924ca48f57ecb119246a4ab58acb1195fb24d64952a2fd5fb28bd492eafd962324955176afd962328b9516eafd962328b53e56afd8f949f2757ec7c9509bac46426a921d6232bf6490a938d62324e149b6b11926d16c62de2962d62b2c4657ec93592c4a05b58b48165059ac5a4162b30d62b18f1597eb118b60acbb588c5af565bac5631eab2cd0b920cd595e26184b1234159563fd9340aca704cc25883d8aca301048f0564f924248644ba919eac9b0b24833564b923a17ac4389050ac93587c8c85647825247c2b22c13309620f3ab21c24b022254e2b20c13723e139861e98e611ceb0f3c73a83d2a49f588cb1595fb188a493aa01d62d24ce500ab1fd09916f54fbea5d8f2727dd58f64678087123558ee115892aa48b49147d456399c9e47bab1bc92111a254bab1ac12b29b1538e72a8e2d1e31383e7078df729c558ce37d95e8ac6324843a79532ac5f04cca6c562dac5a24746c388f51b1158b66c3954b1b1158ae637875f18e158a65c59160a86b50d448c5301895e2484261930113a6468ab13c223122d5896119822f1e314bc609492f0ac472d54b0f8b56a863245c5be8b892861588649084af05e6467ab0fc1bf122d587649084f305e64172b0dcc590e72316ab0cc3d712c60f4ab0bd0d522e9574665a95d0ac2b1b34a084ef38c42189c779536599724d92b09d47b1a6158467e9908ea64705b4991560fa572450277cd3f321a93bbe7778ef9293d58365c8821f1725582e5b3909916de537ab04c4b103c5581e09996049df70e5c25893989de33bc477d949eac0b08eca095603abf62aa49f48f94ac031e844e5879eabcf165caf355ff9e2e520c90855fd825648f2a33c91908c20acc8d65439a872246a886d0d522193e76afd8f9d28cd57ee53f80b1150157e65b88b851da157dea2c8c50a223246c3fd856b222157d6257839720ba25d490c55f38ebe41729b2d0fd26c957c6a369066a733110c9cc55ef8d9e22548d455ed82665622954cf791eee4aa42be55eb8cc6199478b54258262077a7cecf9d1f26509455455e992361fa484755e78d6a1a729ffc71d27fd414682889c1240157960b881731fa1578e9e091baabc305b40b58fd0abbf24841d18efeabbb3c6413d8ff6abb7042485755d98b2a4ca2aebc6af232157563339190aba73ea45cd8baeaba3545c68c51e982520f3a705d2131c1647a2919c1432465418e935906327164e0c89b925719953ea69358fa8a4b349ac92c5141a4d645028b1d26b22c549e693592789e7f49ac79f4ea7a4d63a9a95ed26b2579493e935924eab9f12fc09983cd130e0f3aac9c91b11a643727dcc58f0fe61f8aadbcd25123a55446989241253634649af8d11219e350276cc0b9009a) (q (ReplayFast.packedGroup 6 0x5dfcb3957b792fa238448e87e922a64c5cbdb92e52c965e84835577f83e6079abd0d04321565e74bcc97a0af6f1fa498b86fb2ed6238448e934512d24c9482190ab2f3a1f84bcc8f170f1a4d2483585eb0f1e465abd7d54f18a1482e48c8915123e482c48b977912fa117422781bd04761bec057957b06f65ed4bd788cf29ae5edc253977f08fe560c106824b03ca47040bb97b8af5f0dec4be957b015e117422781bd04761becb4c93452bc25d2cbd792c72b06535cbbf820d04964142bdcc18121795ede0de94b12db23f4410682132b055ed60de83af21d63f44ba5505183ca05dc8e0520b922e06f490589150476021cb1757b3896a06f4abd8fb32e964b1abd8d0b91f89482e48b86fb24165eac48e89152ef2247c7418919122e06f48a984c32f6205b40b58427243a3f54bd9808900f63c547919050a417535c25897b2ae275c4cad350518df61fa48fd891d104e20cc828920b0bda1e3482687dcaf6706f448a823b02660772bd8c91f2ef20e5c9a289149d071fa474157af92fa130c4678f91258e109c9f157ad839248c2bd5c91f08ae2462877c24521dd4d463d79350a6eb4c9c9ba577f895a5dfabd4c5b127795e9e0b59664af4b4c4c9888f16af47461c91657a1a64e55f478b579f9e524392bcec8192d29562e0b5958aaf3730ec6189772af3316942d1904d26265e5e379948a9f23130c467919e9f473e8c7c857958cce1abc9de57938bd64832bc8c56121b95e3e1b180d72dd15e36323864912595e2e61896969f1b1abc7c657899f26496abc3cc512f0b319cb2f5783992e4b027eccfd11fb15e0625a808703c15dfe253946caefb32d4b7f8d40aca721dc9034f6fac1e3204a05564d858e5932bbcc915123e109420d97792c895dd668d8d2d1a864984839902d1f5a5b447be90351a793a0e8388f0d0e361c0c8fc5779923e13ccbbc891d0fd23a0cbba87d90fba506438d90431e2e158c7b087911edd3a0e48f891709d2109420d84291d0624642279652aeeb16942d193132086413438d9694a9c730c4bb9505998623d3482c5653837a245411d81332ca612c4b04918d288e0774ad990d529c6035406283772ee9559e9619566aef74c9cb4f5779923e115c48c517781ce0384968808922ed5ddea0696e4aeeb394c8f356f796ce2dbc7d096f6a3e7329465c511ba23647ca9f8d3f12dc95dce89f9661188a4aeabb8cf2120993bfe1c884b11dfd5dbe7948fc2aedb2d9c923960f2c7e5172b91d4f11f1e5c8abb5c7e92bd25da64d091faaecf023c9b45765a17203f2bb1c1ab23815d860a194c4aebf375c04790d69f93245c1278fc8ac772e445c9912d2c755b9eb738b3ea50b2cfcb358b40ad67554469890351a824a6cb594f9785f64f52acec0b5056a567279ccdc91b963ce2ab5c71b1d2e55aa93cd2791f2d3cfe79f8f96a4f749e493d4f9b9e7e49ea816d02d1f353e8e8168fa2acb7596c942575dacb63242b2fd65b191d3d3e7a7965ea5274a4cb2f5163976a458ab2ecb4b2cb93f2e8628fcaa4ef5c6493b542ba8562482b36d66d12355ab6b568914ad5f5abc48d5699ad322482afad5f51241573675195ccaeb7246491f805321394db69b6891ea8d71684a3555cbab96247a977cdc725dd536e1bd94daa72337549c8512f9bae374c89751f99d2247e2a5bd61f296d4c169729304aeb3090c3625141ac3e19c2978c3a125e15c5e2759716acab595448d55d98e3a5762828d051123939fe2fd8e7e9e7704d479d53d787264f5a7bad4691ee93dee09a8f7aae4f5c9c48b54e39c22538aafcd5f9122d4ae695c9140a6cb328c9b25757881a103c7e157559a7234ec423887b20255d4e7248fc2ad5751b4b55892aaea351b4a1b54bf821252fa90cc37b015e24840e481c712ea3f449c98f1524321fa48fb84c320d60b441438f292d255d3e0488f14ae9b071403d81dca69314f49a4574b80f648c29cec23b27395d2603d94a6a26f44dc69d57478962467aba2ccb9192e328ab97ccb52a2e5544698940125363464b978d10ae8730c4b4b5741850e47dab9fcfc301f95cf6121869aae77024407c573980fe43cab5dc08b2d755176a2e9140ae6f04b40f3573598a2319ab6dd6db1a715cce43a8d3aad6f54ac65c96b6ae6332e464690fd193e3d0c65a92952a2e5c14b97d0cf1f5235046ba96b2ae5b44c470191bea35323cc8d4572b8da21a62b94cb9b24895c9e5be95f8ae4b325c64f5723aaa253ba902cfcd2612481478d4fa9a04e41c2924d2491f5150ae2578fb32c9d555eb4e92bf2aae50aaa84c4b12a12467ab90c07b273b12c49ce5363a52a4d8ab37c6d52cdd5c7e84d8fa0a0d33a7c83452b9a49a426495c571d8a8218ca8bcd26122f1481638086f92409474e8e8893f23a555b6ab6965cacc33194b30571b8da21a829c6d47b2719416661c96fca2f341cc7be902d22f23e6c82c8facae330f5c4af83d0ae2f112c2548363048a47fab8ad46d01f95c4e7948f4cae075c0c8a057119a7234ec8379127882a104c89352f182ca4bc2b87c24f01f142dea7c9141216e4ae2b86cfff1ec13b467688916ae17104c1eb5709a1fa51eca0057078d021a0c8fa5705aaa234c2b81d6d525715c061e9898b07995bfe6988f7f28f538be43d8e2eadfb3134b7256fb81621a62b7cc4b707e60f42b7bc91721322e6ab7ac48f08f6) (ReplayFast.packedGroup 6 0x39ae1cb84611cd6472c23098172546014c8d68e3502e605c478a974b122d39ae1cb971509625fe4c0f981725463ff40298461235a38d427484ef087a0f1c73580ad01564c2c48b4e6b80a6245c83384c728d94a8e0de8916afb35b34a05580d846208b478c581788c25fe4c0f84f30e86446c6228ba715523e4c934929324da2a549f49133302e2dd49398c311f361fa466084e909de45bc64b84b1072e014cb8a8d75247e0ddcb6f8fb10e361c740588d49209a3c84c06981f0fd23ec42d187432dbe1c6c990904d06ee13a427784b1072e5c5421e97d9037a245abeccffd2fb2131c48b57d9a78251b41268917046e10f422190c52fb256cc35685d725464702c06d1cb02e605a458c941f16e22e2c8b096ef28b2314493e980d037a245ac06cffd1faa60347c48e6b099a245a735c91d1a4a39ac07b80f1122e5d2c26395b129e63c5462d8b7d04ee319cafc8c812cb65b04b2f92871872328c6268cb92dca43f46458f43193e5cba735c0b100a6245c263906d303a04247e18e671cd6435409891d8a99f19647ab52a38c8a46d2c0fc7432ff20e5c25880532e2a1184c0f8e3906164a8c71c805308c20deca6793a53032601c8d652a3a2364e94141913925460c0417f81c51bfa37ec90e9821072e11841bf83772376110421e981d2a4a245ac10d1ad26d204047b98255049a043426293c126d9607e1cb84b12e2a593c48b581da8da24ac126951caa1f245ca87906d02124352c0dc917049e5fd2c0cc3a305fa504a98dc1c12635605ebf694072dd5479e08691e6b02b35249305813827651d2c08d0b5220938067008d38b01f38d48d64f6ba3323daac06d4691c6a55d478a8fff3017071491b579f8102039a7c1c0e31f063f0cbcf872ca54b0db49528370b01316942d197a4b00f3dccbf5d139052d4fc61618c5927e14bf67218e4b1f1155c60409570a9e7392ca7982ef21aa24ac97e8f19046e5faabfcc3972ff16016a3491acaff35fe427982b32e2a118448b90772bca12c4b275803911660064e387511eb642ac7a957f98e865fe2bffc23b03120772bfec1c1038a462abfdc2430d6a037abfcc8050b42460abfbd4691f115fd648b84cd028a44c2adcc4cd2b71510e48b84cd28855fce35695eb0d355fc60de8916afdf390c72590e6a9bf2dbca6f96c0afdb494c8c096eaafd7068c8e05715872e5c52bf4c24301b95c562fe9714afcf3f7ca4557e58fd242acb6f573fa99e5cfaab4c131219238b41ea57e38122547275bd4cf2d255ceea34879ca99f390c72582deae2b5c543f494cf01625cec029874f08c2245c12795b11d6e438471b82b70fc248fc9b480fd2fbe02447e1813126153ade230973b2e2a014c48b824f299e446c0de85a30b4a02c475b84b12fc613349c4891d1fbe5514beb9568afc7245c12781bd2736436471c8fc32a3a0244a0955b1820e56c2ab4c0b11f863c64833951d1e4a48fc7ff97db2ad24132a67ceb72e765c54a4a94ceafc322348dd54cf8e9e544402984610fd23bdca6d907723761a6c0b892b7223646b41218e35282653740e2807b01fa3f0c1e1946e9d6f3adca6757ddafba2472befce431c9646f2beec13b07ee4eaabebc20f2fad3ade246973b2e2a123c48b974b09064cd4775918b00a6093c86c85a301621d3c23087e922363f0c78c80fd20da3c9491f96df1ffe42acbed8eb702e65942bedc7e90b4616943a78fdf11de3fa47f38f0d1f9a4dee2f4937aa237390c72595aaa99f5ceca674eb7ab425d2c71a8f14a99f5c54a4a848f0906245c99a90d91dd61d3ca88846100a61d3c8c194db2eb646b47258e351e325374a5f541388c250bc7459076ae675ccc69c573bae2a4ba28c3c17302e23c548c3973a9d1705c478a57d782624322b8ac91709e60acc23083972e2a579483b571589620e5c0de84f3056611849cd93cf099646ec220843d2e2a118415991bb078e10f483b860502e25f5c2d088051d160dd4aa995830e361c7499b90271c6a4adc86891af2192504ca675715849e0dec05780532e29533e10794ce9d6b197c85a8eb51d6e3d5c88d57d9888210f41e395b321915f5e83b91bb0c0a110421e83c72b664324beac6670d5a5f3abe9d1a313a64682be8c1072a715f3e34d89a90d415f3635797cb8b2e1a6abe4cb9b22c55e1ea2c9786af8f538478c57c5aa163c628a9d153123d5f0e54a9602a223271488857c198ce596abdfc6fb2c895ef637d872eaf770e5c9a250519e9a3c9cad357b986ba4d6a9eed3dd20954e8e7a693a32a4d5e867e686511ead3e5e1578f96a7bb1bd49ee53f784764fdab39d4552bad3eb635886a0ad3712ecb4d502da05a3eb2bd9cfff26d15ede48a97b7072e110cb224ec9a90a168c3ee538391de55143ec88231042413290cd61f0cce486ab25c1c724655e7626188d32c9d4ce6258964eaf572df4924520b996a3dfabdbc91f2f6e118448c57b792325de448f97b712fa482c1b082f32efd482e48f920b2f562454bbc89172f6e1fa49a08089123a410c98b90ab11c24ce44be91532f3a5e649938f171e3a55f483593092c9617ac9728817268a05acaf0971d2432486c91893831d915dfe057922cae3b1b34b8e57b792322454bbc891f122e5eac905891d2f6e3a0c4be977f075e5ecabbfc4b52c9e0bdc17c9323096a06f490e88e10df6535c11d97b3024e))))) (q (q (q (ReplayFast.packedGroup 6 0x93c0de805308c224747f8828d051605147e494431d1643540cd900f034e401c1bb95b2a6cb05a4976819aa95f55ec78a512d97222e4c896962504560b9ca5757ff96ce3114628927d186230e4a0796b7189a596c6409287010e54acbff929516324a74a0f902d1f4a4994c2c9364b0c31d0c8ec51b18d6e46c2c2fc37f2b65617635685e12369616e1458fc2b0b35b94bcd96c71e965894b0758578e86235c3d69632b08f24849779846b0ab132c1bf919aaf2f2064bcb5853a2a2245a9cacf1f0af24e54a095851a1c21fa43f0583bafda60ec7ce5835848660d2bd9d7b30f41613e32091b8b09b234c835584b8992477290ad5c9242961260638104b0231eb4c085847adc25d1ac22c4cb244d610ea349576b0831dcc3d0583fa79e4f02b42cfcd2d0a3c6aab0c28b1e3160e62c68a94b00f1bb4c039210b03f607cc1c82b321c2514cab08921282e168c2d287e90e9e4b941c7891d11de5f9c786910eaac3607cc1c90e1056624843a787e90fc2489491f8917306f014c127982126d202448c54fef9242199c7f7583ba1462a52c1ec0d930795cfe74595ca9f072484333930b91a65f4aab8d0d52ae23c62c02c8ef221d60860dc95fca43f020490f583d81aa076a71dcf15220257f273ed4f30bb2213442154558d6a5152c1cc5fd30715d2648e814528e95156a2a869aaa431684a9051b18ff246c2c1cd839303e5d2473e839b25ca2484477910f2c3e1d1c8d284c32a5e38ec48b84612fae60f4c0f892130724b9473e88ef221e19bc33696a8b07b014ca6e983d1d6d39f6c1c838f12395aa62d088052d5160463d48fcd0a6e6042b54d0ab2aa560e6ba48917303e24843a3945308c260e4029824f2d5223bc3f48e7d049e014c3a3846106f64da4c1091ad1ffe461ca3497150f421ebcc024e7da23660f49b49821235a50d47ff80911d1651a473e971523961e841e387af261602b48f09067019e032c0628f82ad5360e40299749122e607c490874708c22474b5481452e7e1ab433388d328ae468ca3b922f2fba4eac71a8fc3076a60ec836573fb03e5cfc127805318621184c1b981f12421d1cb9f87e922de325c23084c3119e34446a49537163255845d393f0b06f54dc58c98371a9224843a387e922de325ca6d96df0b4a168c38d97e5204e468440f8d11174e4fc2c1bd3693042558404883c3306d60f63f4892129b65b7c2d285a30e363f7c813910eaa6724843339532b07753dc8e5556188c25aa448e824f00a64da4c1094350122023c745900f1e325f740fc97d6a7e32aa47c9926925262d9c5b997ed16de2e2c8b096ef28b249b49398f9b188a314493e8cc1123a40d469393e9049e35cc490923f29b640f40588a952b62507cb7b96c11872503c626965b250e54ac94a929d205a49949308d411a6251ec87e8cb919465d749f896e5305a0fdc7a6573f923a0514127805308c213b427880af06f6419cb9f9821021a5584bee5839b03e24842d088052aa61c7438d9027246960de74591caad97545cb658cb4afd75fac9d256b798724d74629965f24fa328cb2d928d2d6d60d6ac394a6a9ef024474557f982d23b12ab0c4c9230e5aac0d2819aa6cb5d749b250ff92421d1c87f56a99c9e390cc1651b1919646c2ba4c917303e24843a3945308c21fa4ba480532d524b9471d952f071e0e6c1d883b3123a53744778fa72c3e19b433790c92156083ca458eb706f63c32b54c7e9303e24843a3945308c2543c7a991bb076a10f422096a911de558402987e91042208c7ef904d1e3e3ec4bfc55619f4e19b433790272156522ab54c46120ee05c4029891d305a051471a94752826537426484d101225aa27a9c71d1ea55d2649085a1100a554c38e871b204e5d2497295611f4d5d262309077237650bc95b869b076a0f1c1e19749100a24843a38e3522ba60b488794f723455d26a0991012e9155864779560a9ef3f7c99f877329ed60ce49595b3046e0782c18c4d104a2489ac17ce2703b53ad629b8eb5237160b648e814523b54a96368951c9cfb39f4952582b8da256ba952c3191cba4a949d2580580a6514c3f49805015e525407c973f1ffe3ca4b0095750f9e3acac14d71b01f1609e35a858d0d396096775918ab047066c09a864522514d463a19350b04338d48d64dfda06a34f2c03d48b28d25682c0cd4031ebe450aa9bc1692a6d476640285a123055cbe38d95ea9ebf247469390351ebd461630295caaa1f43148dd5769a0d63f34bb44e8b82e63a2ab8ad0c523955fe623094131c6a46b2c0fd81f0e865fe40589510aff35fe42308053303e0acc3a190e10fd21f8491f97df2ffa38dc25883972e2a543cc0f91852ffa0adc71b84812e5e5d2c48b572f872e3c54afe8916aa1f3ff418593a522720c0417f8dfb2a1d4616c0f82b321c21d0c3f487e1247e5ff425883972ff2014cb8a919f122e57f4127918b1bf603e2c0fd7f900a61184c0f87ed0b2e3ec48d68e35230a0e5c48b81bd2bfa53728c2d1ad1c6a51a482d911b0d6a0e5c29c8917037a57f4127906701f251f46fb8fff01223c6478a90d9027205cc8f085fd1faa066c8e581832c0243148c254f3a39241fc09a83d4a5470fc41f9981cb02f1ab4a534e6b9a7234ec88c84113039607ec0f84f30e865fe40298461223639ac71c830b0902122c9d2913906020bfc0558dfb2a1d) (q (ReplayFast.packedGroup 6 0x43240de8916a5f7614cc0f83972fe21fa42588461247e0ddc1bf8fb1016246ec21e8441032e4f1c7ff891730c606f4b27974b1fca4dac74553c789620e5cc05951d303a3a2c8fb82871f8604c420783d0a30b11842799079072e13cc8c292b70fa6168c6f395e50962245c0de964f278e5e74a42891ca30b13cc230918520f15f3e83393cf099651b28c2d7f109620dec2798053072e05cc0b895e52efe245ca21c0af049e419c0de9369018e0344a21914eafe361842d0846109e6611cbf892b720f15fc627984b1072e1684bf8919f0e8e4e6c7ea918521a23d54c29981f08c25f3c99592fb0d6e1b4c48b93c72fae132ca87891d100a41a4aa993950e3a42ac7ef948526f6231caad8f251d6a55c409a983f07a20dd41708e49235d611e27995e520f161ee029971b01f9600684e98779c8a46b2c3fd8431fc93f2614583eea88707d40f0583f89620e5c09a8f5d079e0834c1f58538bfa1184c2986ad0d4217841cb888b2a6e18a48da5853b0a6510c7e4882b104a0e5c230987f09d213bc4148827104a12c41cb846130ee206c8e583c93002535cc1a8916b0ef0e5cc31587f8d4254dc31491b4b0a7510c2798fc9303e614c2468817103a207c48e904d25de3a2c78f8f12b0a7614c0b48fc910562094c3f83970e86209c41494d70fd2014c258824330ee0e5c3a188271052535c25884610b461694c3d9313294e0f048a88916b0ef4cac7d898810da24da448b81bd30ee45d2c3fc6a10c5246d2c3bc1f51ff9614ea2184f330c1510e230907900a63f24414882709620e5c23081730e86535ca218817103a207c48e91bb209a0f2434d94db294e614c8d65443a886607c1cb81731f921184c3b83970e86209c41494d7096211848dd83c9306a245ac3bd8770d36168c2d291bb262661fc1dc9846b0a70a34b705847adc22474c23828d090a477aa21cfc9072e1184a21881723760ee4c294fc991163f2427784e92fea0e5cc4157f59f9213cc3f497f509d213bc7c8805309620e5c23087431f6a122cc42805308c202c48e5843d0792432448b82132e4656cac42d1831f62472cbad91ad087a0f2472290c930ca245a7dacfc909e61fa4bfa84e909de014c258839708c21d0c7da988509620e5c7c88fc92fea3ed47fe84e909de014c23080b1239610f41e490c91ce651b448b81f520d962168c18fb123965d6c8d6843d079239148649865122d5f2e35a97caa60f165c9835883a0e2618ab98d46923595c8ea36837720cd3ed60de8916afeb3f24bfa869b1f221d0c2d186a10da2515c02984611f6a61f4bf2862f20fd3ed6bfa869b30f60e5c2588ffd122e5d2c7458f231f6a4132c2cd5b3122d3ed67da907eb0f706f448b57f59f923e445d38aa91f2605a458c97ed0d6a2a549f4941f2dee5b042798b6724d24a4c5b98b6f17164584b77954f188a3144a07927124e649e493e965b22de325c9438d752fea35240b88173198212c46188c39189a61ec2408fb31902597c6518cb921fa3d0c48b8b7d266a42647d298592c1e322c95d97d71e9a327c95f8cb52e4561ee2798c45174e2aa47c9816916325fb435a8a9527d2507cb7b96c1186230e462686fb0fd23d4c5b3926925262dcc5b78b8b22c25bbcaa78c51281e49c4939927924fa596c8b78c97250e5fd41218d49198213a427784b1072e3ff4c3d90cf122e2df484c97d7099a131cba58fa51a4a4e8c74598592c1e3c8cbae92bb19464afcb98587b872e13a42779862b10305c4029846126563ec4368988123595c8e9609722b10361f4c3cce3d29b95fd60de89169f9312c41cb84611f921d3cbfa874f119e12c41cb8461048661e446788c31faa12c41cb84613102128c7d78e8b2e9a41c41e09852b0f310ec1e486fb29ae62040ee57f5afea41e27e4c46120f23e447e498790d3661ecc3f57f5919e230c7ea86a131021b442518faf1d163eec83897f5123962060de8916b0ff0e5c8b7817302e24d0c6408c9716ce2aa47c9926925262dcc7aa8b192fda2dbc5c59161174e5bbc2cb8a9527d2507cb7b96c12a9e49c49399279198211846228c5124fa503cb2d965f250e328c65c90fd1e8646ec618839722de325c258921d16ce11041e490c91a9239cc48b8b7d21324104265820d2a4e58aac3ec0f9235a37ec71e8e8ab0f706f448b587988c241e4c3bc4b1072e5794b2789169f93118483c817102e63e447e48cc116ce2aa47c9926925262dcc1cb8f5516325fb45b78b8b22c21ad45d396ef152a4fa4a0f96f72d82553c938927324f235d4c3b81bd122d61de9a18c97190245bc6228c5124fa503cb2d965f250e328c65c90fd1e86245c5be909920823e94b07979b1916327c65a95171a9258b2c3ac0ad23c13f26230907909620e5caf2964f122d3e467c884f330c13e467c8846128861d1c46198612fe212c41cb907902e605c48a79389122d510e258839708c25fc48cf874320f257948ec4f919f2213ccc304f91872e1184bf88f9130c2579483c4ff1922e093c0298461123a45447f89443028a5fd4146828b1c0638b47e48e8b1e3206a40cd5445924246848d2961f2889429eb0f90a6b0e7409c8d05871a0ca4a1ac37cd2507c2349ac36c917037a131c10991c4b0d7224cae45869a1561f62c33c4c928d9402648b891d124240249179669234619bc96e5865a1aa0b9cad95863922e) (ReplayFast.packedGroup 6 0x607c23097150fd2460c3f08d492a6e41e48e580b10b2e168c38d8b1909d21234240848b087a30c454a93212fda35d47cd941f16de5bdc5c5916122c65b04a2c981d1ffe58ec9f998752332546c6eb96db22e20a2c6928b7d2ffd45c679595ab1ca60f448ef81351fce46e43d793beaa37546c121823723664f04c068f5caa37546c78c813122e158ee8128461072e614cbf8918519822e9c75a8753247e460c6a49537239641e4274843d0b2e2a542d197e5091a35d4688916f192e30c45548f9324d24a4c5b38b7316325fb45b78b8b22c24fa4a0f96f722c6516493692731f363114628927d2d8230e49ae965b250e54ac790837f06ee58ec7d98c812816583c5be8fa4a2e345c41e8581d98622aa47c9926925262d9c5b98b192fda2dbc5c5916127d2507cb7b916328b25b041bf83772c7602c48b78c970962607473592fb07a204c4b5b8c81060a400c1098916ad6f34445548f9324d24a4c9368b7324e63e6c6228c5124fa30e49ae965b250e54ac029940b2d6e583c6928fa516f641b4c2d95b8a04b17f41cb8eb5230a4094058874318625fc45d38aa91f2649a49498b6716e61184a9b8b192fda2dbc5c591612dde516493692731f36472c21e8d49243e014c99586d126d2325c3f487d922de61dca1a93c709d213bc2588cc127d2614c688981f2f96434454a941f2dee5b04c31813502560edca6e8d3925de247469289171ffe06f4c3291752f0248e464090ab2d6e3f1c6ba5863922e06f4c3156bbad763c52c31d86521914096c0f98532fe2014c90f846130ee554eaa9824f122d39de9b494ff049a04340848fc302620f3c1e88e7727814f1e2308eb520f161dec3b9434a43f1fa42308eb5072e5c54bf88aa91f2649a4949926d16ce2dcc9398ba70962461466093e900a6614c688981f247e0ddc1bf8c9722de1d0c7d887e1188a02c42cb85a31a9254dc83c91cb0e3642ac54a8b1909d210f46189321283e5fb4b1d8f9b16e25bdc5c5916122c65b04a2c8c3918a24d7493e965b250e54ac90f8fff01ee4f1c9f99875233240941e881352372618ca3487a50f5e1eac9df58638fd25fc47d88461072e461491f87432a6e3ad4b8a8053303e472c2d187e12156614c6608ba70b2e16946a4907909d210f4618921f1ffe03dc9e39875233212c464b916f01622aa458c93e9152a507c1bf83772c763e4cbf696f72d823114934929316ce2dcc5b88b8b22c2458ca2c8c511a2230e49ae926d24e63e6c93e965b250e54ac9f9902507a204c469c95ab30c656c448b58639e320b94396891716fa618c0de95b91fce34943b797ff290a35d2812c4b11982014c1db902516ce020488595b11c0a380c2478b7b307a35d47d2832d1edd4096c408f191ca63924a4458819c5638840cd53c7896246247908f152dc25d2c48b5189a3ee4dac8c495751faa3ff40de8916a43f0dfc1bb80b1303a61b412789169cef103c73c8e77081a3f0c90f8f189d6b3ad49e397f102e61814258805308c21fa4c409435235a02c471e8e4530fa3a2cb7086d100f637ec35094ff0486409275ad7f106fe0ddc91f817102e64f1c7d98c8115523e4c934929316ce2dcc0b48b192fda2dbc5c5916127d24c1c54a941f2dee458c5d396c12a9e49b49399279303e0e5c3a1916f192e12c48c28cc130a634442309183188a35240588c5124fa503cb2d965f250e328ca958cb921fa51ec75a84e90842123424596191aea55a4a0594011a32545c65a8c9f19164a8c07b8dfb1d1638f4ad58e672c76583c7d28b7b2b624162951c37f06ee39ac95192972d693ad6c298d11230a33041cb97f102e605c48b78c97174e2aa47c9816916325fb49f49307152a507cb7b96c124d24a4c5b38b7316de2e2c8b091632a9e3114628940f24da49cc93c927d2cb64a1ca958d4906fe0ddc9e38fb3190211848dd843d088258ec75a8dfb1d163ebc6ba8b7d2fb13ad61cb97f1230a1d0c230923f237611041bf8377087a460c058981d032e61b2b5acd252d694bee1db8e7921914f1e9e38397303e12c4c2992fb08420f3cb0c8e271a9213a427797f115523e4c934929316ce2dcc0b48b192fda2dbc5c5916127d24c1c54a941f2dee458c5d396c12a9e49b4939927902e21d0c8b78c970c0a461466080531a2211846229435235a3144729946924fa503c7e1965b250e54ac75a80b12de65374868918328321b44977916d1ffe394c8968e6722de12c45b3891716fa06f4c3295711f4a45d4bc08df905ce583c91c8c81238224aca058e6f082235d483a91be9d6b50d47298053032e554a83acf3d20e94f1ebf88377247e0e5cc0f84b130a64bec21083cf2c32389c27484ef260e1d0c8c287e923061f8405885a321564f1c91f839709623ffc75a80f11ffe02c41bb923f303e0e5c0b9860509621184a34936b2b5660fcb7093951ca6399c11b8f1926b624ac792891d1cde5f6c7fe583fab5647dc7298e8b272a01ec78c8df301cd3ad6aba8fd5122e618c0de8fe51ff94f1e0cb951d278e101c7e152fb872e1d0c30284b1230a014c23092fb286a46b47228eb50162254c868932b230645b436891bb122e06f4047939b279e5f5c78c84cb03ea37e417391c127813ad6bf8981f25f650d40298461235a3914c2981972aa54e560b881731d165aeeb7094dd2d75554e258839701fa3f0c09883d11c5a))) (q (ReplayFast.packedGroup 6 0x102427896aab06302bc48e838f3062245ac22d0ab1f71462609a9834b0ef5f5cab8532f8d9a4cba7f2d81d12423f94337866d2d513f967f286cd26555a6e22084ed04825a6a7f2d81d1242607c23080b11fca4b941cc838f1312247448b85a100a60dec127947d01f2461c3a390ff11de02448d2917f09864fccc3b8f19026262041e654b9826652e27f2c0b1303a248423085a100a60dec48b824f01f23ffcc1898430fa23f92c16c4c32fad60c61bd8053049e51f48338461123a60c40a2982d051a461cc25917ab05b2474c1682df1bee43b2c25c43d08822474a5f946d21da612ac23d2dd234160164908fdf3009510e3368f12b03b1184c0e961f2886611c02991890cce245c12798450cca198c3568397303e5c549598e230ea642ac3f487d90fc202c434b85a5209a48fc40195b10dda601c98398531dd23ca409c988126ca4544c0897a52ed612bc73b4e23922e093c332866300a60e5c230974321561d0c3f48e23122e587c1cb84f3015e0decbbf933d24320d8cbe74e238fb21f84058923f20ce614c085810d027262040cd9151034a388cbcc9878b08b0e5c27980af06f64cf421d952520ce1104c22946cb0f357ec1e85189b08e245cc0e961f09625f5c1cb9821049e014c23087e9231261e48c49847122e1d0ca7b846128860e5cb8a87e9192e6074b0f84b12fae60841278ba700a602c42d186970d22614c91f87e12a6e42aca778ecf190246cc7d9919930e961e67d891ad30f2614a8c4d847122e1d0ca7b87e9303a587c25897d7049e014ca21839708c246241cb8461303a510cc2394f7122e41e4277874309d2325cb0f84b12fae093c5d380530162168ca9b91cb087a614c1bb97e529de19b46408ffd010e131cc1951899f623bdc9b49877213a3ff404781ff1e3237e40cd585381fa61dc7e1582982564322a7bd44309e6572a812c0cd30e94f2617793c8b08f611c812587d8fd242ac912584788c2611cc305025a04a6072ba1c91709de132c90c5443b03a11843f494430ea65794c3080532e86198c33289172156093c3ec87e1016248fcc3e5743a88657940b8817330c2014c7d98c81192e1d4c5d38169303a118425894ef235a38f4a6e987d049e245aa77cb191f3e4a4cc308aa91f265fb45ba8b6716de2e2c8b0926d24e65bbc93c93e9188a45bc66087e92c3e48fc7d887e10162165c6a4871b152a3c3448b8b7d283e35d412790992fae582c7d295b12d82583c7a6954f18765e6c940935d2eba322c83292891946327c65c8cb521fa545c7a1955129de53c4ba192c0a8871fa4c0e902500a6510c3318665122e42ac127874329ee6074a2186672c3e0e5c27984b1233d53de3ec87e10162413491f80f91e4653daa21d81d204a014c3f4961f072e607c23084b10e86510cc14839709621fa4b0f923f1f6202c448b824f2e965f5c745974130a64622c14d877286a245c127974b2fae4da47458fc3011e3c8c78c8f0d05ce37e41758ffd233e132c26381f509d260cc49589492381614e7e197f19ffe5472a21c37b288540968129860accf1d0cb33544380a605c40b984f32efe510c48b50258962587c1cb84f3233e19b433796a8b03b6074356902501624642812c5fd204a607435697f100a6614c1cb981f08c260a42309025072e5c543f4980b0ea66074356918500a648fc8c187e10b4654dc38d90ab27c23c842eb8fb31d6246cc7b287252ed160a6c14987b01de4c1c7e18e77098612bcb80530780a61184c3b502589624094c0e92b70b461fa4c058753230a1184bf886050d5a1a84368805330fa48fc3f090ab0bae0dfc9839853072e607c6fd8fd50d5a3cda7ead1bb07ae13a47ea4dfb88c21b44029987d06ee05cc0b88fb32a3a37ec7458e3d254e3e227eac407081a51b2812d81d30161184bf886050d5a1a84368805330fa0dfcc298397303e4094c0e92b70b461fa4c058753230a1184bf886050d5a1a84368805302e605c4c3e923f0fc242ac2eb83771f664c1cc29981f2a3a37ec7458e3d1f124a9e0b48173072e118479b91bb079e13a40ec81d701c6039c1b691991be64a9c1b94f3782d21814862862923695c061cb97150fd21ab43a198771f863ca4c40906b0a6e19048828443025e5c0273bd88107a2388c70d819aab7756ec1e7580bb03a1ab4c0580b12321602ec05839730a65fc42588e771ffe3cdc029981f08c261dc7ea80ef1f8604c4c4083d09fab602cbf8805301fa093c48b5025821604348128fc29e6f12c4c0e92b30d5a5fc40299853072e607c23081690c0a1a84c3d86d1021604343a191ad30ee51a47e18f29026240941e78f3709de466c8628fd530221e8273bc053303e11849b4825530ee39dac05d7f1096260743f486ad230a014cc298397303e118491f837706fe1d0c7d887e10162168ca9b871b21564c8479085d70d421b44c058fff23123fc4c0f8397096246240b98e8b2dc25d2c48b4ff1ae2a46d47588f6527c23f34b708fe71fe1602e2588053072e1184c058103021640947e197411d163c54b8a93e0a04b04c41e783d1081e4f02c0ed81d204a3ad4029839708c2554c8d690791c7a122ca6e95fd122d554ec0e97f100a6614cc0f846130ee554ac0ed7f122de409464b837f06ee48fc3a98eb515523e4c934929324da2d9c5b99273174e12c48c28cc127d2014cc298d11072e) (q (ReplayFast.packedGroup 6 0x40fc95f92c1196e545caa88d31208a53c465687910d0a46727b8d3e916fa4ae4a68891b238a092c7b88d251906246c4a5836718624aec87492bf2e6e3d32874d2c1196e545caa88d31208a53c4656833b0f7a43a44954f71810e484a81fcf4d042e549a874cf31125937fe6e58dcd23164f5448e875b0cce246ca778e0b1bfe1fd4a6883391cb6245c8e2824b0da243a449592d3089e5c043ec932d21815c063338f23209a168c41197009cbb602c13b891a9fe34e4410c82211255568e48c94db2b45521e3ad94869bf746648af4e83a9b646b2b6cd80b1236021cc05848d08f6123c27484ef131a5b64741827712353a0e90994ef23da396c6e68dcb1232462cba089191d065b62ac9d3272469399e22791ca9d931fcc11d9859806e457a741ce8329b6616486a8916b0b32464024985905d6619448b5859a13a113cc2c4e838b2e02c411d946f289a3c62a0ec597016250727c4c6c90d9e3d5ab08cf572c21602e279980b1c6e38d423d8483091e13a4277898d12323e242798f23301638dc71a945308f6123c4c6827704ea1d3c741844311de24643f48f0d1d921d3c741844312321fa491f8e6711de1fa43a792cf2706564c41187cd1bf5399ea5c8efb2ad20224040941b22263c64455878d0f5e012471794cb23593b268c185a5209a3b2441188d3297208ec77d95690266022404091131e321ebc7928037268e38bc2f49585291237e473f91d49f1324749fd95bf08ae52248ef8f891232247422b8e371cce05a47624e679c6e246422b911b0b2e3f0c0588e670fd21d3ca298dcd04ee0ef47f8976b2b261ec4044943d1cba0db49ad8373047240fca268f71254e3c627f8d0c930ca245a7c4ce351232247422b91df1c6e1d3c88d95bf1e461fa478694db235a012478c919104861fa4a29874f04ee0ef4a7086852b254a9e10c93909e6f233c3c787910eee230c8ce92dcb0f31184c3c4fd5a2a6115c2f692029bf7158c7895701a08661ec09a90f0b0f717b49ba518584764354ab8812d2191602e23d917909e612344c68dcd1b961d3c7418919123a462c9ea5179826643c2822cd251a3634b48228d4322f13f967f289209d9f1f743b687a69bff37fc70291eca9df384470491eca9ef090cb0f869ab0f36074a9b8914af332454221813325da05a48e957cfa1da495e78c90d524ad48660a09646a67b3e749348b352dd65c9a73bcd4128074984a0157a5922a17f49e251518a72222c30f530786c25dfac03c6652339388e3059076ab3b0724ba55187811201f4a1d5355974e5bbaa2ecb7d28b944de89b8d38ae1f0244b8751d3a3a62452c21c07b29713b6678a92e31db161fe13d92eca7e32aa49f4945eadf30e3c87693989c7745fc71d581f923e0e3c22c91ceaefb4a54645935f193e5df2b7fccb52dfd610648c91bd12fa40127a4c915206e17f490a95c91e91485648a85fd206e48529b6d0e126da2462c25c91b0ea24c5aa38d4712302245273ac1f103d603e2c18cfff0b7203e2a4ac053292a536c07e51c3924223bc7d34e299c3a38a48e153f7a7ee24529fcc91504764fe27b2cb67122e2df484c8ea6a6a72d9c48b8b7d2132494295ecb67122e2df484c92bcac7f2a5455493e92ed95b365b3891716fa4264b6658199a4e346c6968d4330315ace69396b3123953f63f594fca49306f448b56f79f3a49a459a96eb24b6426cb7b8b67248e4924b1f9244aa5f247422b95bf23be46bc8d68ded1ca655c2c1bc53728656076c0e98370e865442c1bd81d05660adc2d08053306e0e5c490874f122e6144127923f2a5e45fac1bd81d056616843a19851247e60dc48b552f81224da2a3ac28b23793f962668ffcb03b60744908fe528ea4b943a3952ea8eb60744908fe528ea1d1c7c15475a8ea2474c0e89211fca199c356846126a660747f2892128ea1d1c356953d21625aa29a9c053292a536c9b48fff0e8e54cc9a9954b2fba3d9405790b11e253d9648e947d01fa04247e19015a1da0a2c8ef5475816224747f286ad303a24842308917028a1d1ca999389245e5f7490b947528d20a342d08053049e3f0cad8906720da43b49b2923f1ffe024479290151d163f34b8a85fd1ec93f96c0e84611fca60c40298e75292a612c1c798411239612e230981d1fca60c40298e75292a612cc20c92111de1d3ca0c87e929b63bdc8d693692fa66014a348fff30824672c25c917123a0514c10981d124260c473a949500a63f94230941729b646b49b4828d011e0244a6e8e8b01fa614c86097dd09a2612a804c13107ee0f4273ad81d1242168c2d28e7525ca0e3c48e9805204e1c0cab54e758b4a168cc0e89211cea60742309009174e2474058983100a6245c8b7824f2b62325c618981f08c23444b7c8fe50fd260c4c0e89210e9e11846a4953716324fc2b7cd067297e614c085810d21da04c4bee96192df213449e04e759fbe601481387032ad540262d285a312421d3c46792dd308e402481394692ad5611e49088cf308d60c6c308fe59fca6074490949506f6014c9b4983111de1d1c23090ff015e03f4086981f30a639d4230981d12423f94a4a837b00a64da47ff983130fe1d1c47798430f421ebc0579853286a3ca48728fcd0f9e4d5273ac131122e02441078e7525ca0e648bf910f234a461cace961f0986078a73ac131015e5a6cb0c8e752376) (ReplayFast.packedGroup 6 0x4e0c48a956904ee37347918dcb0eb61234241848f09e6263448c918b27aa4dac799891d1d9e16942d1904d0d2a61ea767c9170d9e527c3688ecf0ffe445c3379442a22f230c8c888c70eea57243d08f03222e480aab4c2772ad222bc6e68f231b964e0c48a848d131a24648c593d5123a48cc4c68dcb1b9a24648c5848d27aa4dacab48f230eb64e0c48a847b091e13cc27484ef123a22bc45385fd293e3f1c3648f0b209a245c8c894ad0486021c35b978121ee484c10687f506ce24aca5187dca4674cac2d285a330f64132799cdcd1b96462c9ea8f32aad313cc13b8f230eb6123423d95692137021c90987f51e1955a613b875b091a230c477891d2a0e2462c05d82501c5438e45b8f0ca7074e0c23d848f29724e0c8718efb131a110cb228e4f301611ec247956901023c6403d93233016373c775909b24660adc48c5233806604cc221823b032637acc3a509b80f63c529b7c8af2469486688d94d11ca2391cad554d385c256caacec08928dd3ce604394b1295d438e9c1980b091a11ec24790e32706602c23d848f010e52c448c94af1e72024448b50e3a1c60224a588919122e5674a575671a1c2472a9c1d38312314bb60ce92ed1f86382e041943ca7074e0ca2986673016123423d8483091e2e9c2798cc11c162cb4bca8a951f3a49a49498b3524da325c9748aa927e24fa4b2e967116ea2dc49398b8b22c25bbc93c94d31236320c90c936f301601f4041909aa6df4dbc9198667290e24740a18916a46752bcbd68916a6df3444221827b186251649b79323295e3c847758e132a06245c919808f123a34945be95f92d8230e49ae8c532cbe49f46519065251a32e4a9590fd28f634c494d979b0da226dcad891c528ae384412186ad23d602fc8c6579b8eb65e5454a8667174e330496a92d31636524c2d1919123061ac435387ff100635246229137189a35049309073205a5b447be8d3d1a5a3464a8b8cb5193e322cb72979b2c364bda90cd4d312362634c05848d091e48649919647295d4bdeb6292b8a9271d6ca49536faf5a245a90cc07d2f5a245ac12c36726b5534e4c684f327061d6cbca945330161234241848f11a6534c48e8457304a02c490c84f330164e0ca69891d28a612349b788d30eb6245cbd6808900fa4b5a9b7d4af0286245a90cd1dd24324dbc87692f706324b5c04497ad122d4bde01b80b125ed48669919647295d6096279848f0906602c9c1898d091a1d6ca8892e929a6247422b94db2236247422b8ec5264602ac9b78917297e539478c54d391a61d6ca2988ef2a8a208c410904d0fd23c4c8c18f610ac6534a84dceeb295d382e70584f3131a1d6c84d898d09e6123cc0593831c165e54c12891d02d2486472e94aea137246cc289736b04b1d6c230816928a6110cc12875b0b424552c12d825088611840b48f210eb6460c86085a50b465f9c8265825a9ba43043f087f50fd2246cc12909b295d6096a6e9824a13701f479c80f12879382e2309383301648fc40280532fbe382c97889169c17537470554afa31652ba705ce0b049e245a705c0fd28fa245c7e1813926c96096029973723165c3c48b5383a70660949c189191c16426ac12c7e91235382e3fa848d08f61fa49098e0b00fa609284dc91927061fd4c05848d08f61fa49098e0b00fa3baca5753838eb64e0c27987dd100a426c9c191e33016537479088d109e61f743ec86670e3a42ac98b94872ec21bec2b18f370f155d8648e8eeb091a11ec241848f29de5d8448b509baf2a24649c191672af6478c333980b091a263484d9487123a115c7dd8699122e1b44ad88eeb2b3a3c5284dc6672322090c27991672af61f64c05848d0e36426c4b486673016123c4c693271e3e3c54775810722ee521c0c2891d2896245a84dc699122e1b44ace95b12db13eee30591caa3c7263448c938322ce11ec22191e93016123424791e33016263423d844323d22464abd8f150122245a8f1d57b29ba3c5403d91e2a6df022c9b753839232602c23d898d270655ec7dd8f15246e24649c1957b30163eec78a8f21209a168c2d286671bfe13cc85591f90f2e1f8291bc44323d13eee058848d091e3eec91b538389e616840588919091a11ec247898d21c2107c3f096df2706246415b980b21363c54775808f122d4e0e9c185a30b4a199c790904d23d247e43cb8dfea707462c79c91e326de246c04488d327064c5448e8ff70212425a84dc091122d37fe46892dd118539767dd8f389fef110c7fb56d99dd63c52c05c48d08f6120c24784e909de13cc4c6980b2db239746e68f231b9624648c593d526d65d0448e8dff21361694b80509b8eb6246c84d871d272e021c909509ba8e22474477875b1232199c48d8cc12f2a4644a568a9504862c6ca6891d923062aa4b01923f213643a47b88917165a093c976846100a650d49b293691cbe04e40f88fff1e323f0c8e0960105d641ea7b8d4ad16363e7c9499795152a3e74ab68b7516e22e2c8b0926d24e62e9cb7792790cce464435386b1192e311464197272d82553c628927d281e4194b2f8ca3251a352464b89170eb63dc47ff868523395cde2309536a90f2344a4350e98cce3c5c7ef94850d0661ea7b8c91d10061ffc89b93e929a2090c54a875b1a4a311448c8c8316fa4ae4bcd8c8b193e32ec87e8f43252a3dc473d8c312576)))) (q (q (ReplayFast.packedGroup 6 0x1694a0c871d27094fae8e4898d1dd63c549f58f1d1c5a3f8c1e88e971d2a514ca4953eb9dd624749c189152fda389423d848f1e2a3c747f188ef1dd63c54a6e875b08f6263438d93eb123a374c13d83d12d621c0ca4f53eb9e323f0c01980e527d6518aac6ceeb0eb64e0c48a848d08f63c8c38d86ef298e3fa478a94691e325604b6f93792b1a24640279840a03724542fe8f2304ee4dd41e78621218a46d29aed58f2fae5124c1282772a0e2462c12cf150066399caa3982507a93fa66e98eeb0eb63c8c38d94dd1e2a505c01994052a8d4e169cb92129fc717f48138fe3209a5fcca53869aa3934e0c48a85fd2fda38943ad848d08f6120c247898d03be4724a8986671bce1ab4a3594ad1ffe515c9c289170b463cf4bd693751e461c6c7f497ed091a4e0c48a8e25091e11ec0ef89172f5a120ca898eeb0cce379c9c28f3d295a168c9ba8f231e2a1c6c8e485fd0d5a515ca35875b131a229c477891d027a4d7448e888b0dde531c4219469297a0fe480d891ca6bb51246e9810900664d74a0b4fe9a95655144618fe9091a5eb4775875b08f6263409e94492db2374ca314fe9923a5f9c7f49453218e48fca688e211caa505aa31d405282d4d76a0280e49ccf00cc0208421083e61d2a97c20f2db152ae33394aaa2d356ac84e8049009e3c641438f14afdb1d6c9c1891509e6165c8c797ed0cde45a2bf6d383122a1ad49de56d9af5a47ac9098f151c9a3c640199546a7ab0b0c8eb5117849e56c2a89d5132393199c96a86d123893896241848f1c4a24648e4911727aa123424789172e965b645d3938316323e7c9498915222e2aa47c997ed16ea54bc9f48a95283e2dc45c591612dde2df4afc96c12a9e123c48b9099239249b49399279010e325c7338c8308f613cc66084e909de26340588c3118724d74629965f24fa328c832928d28c6106c230844f08ae3524596891d1a4a460495c97731916327c65d90fd1e86438c7e1964d18b2542ca97898d09de13a4247847b010e472448b94630836113c22b891d21c63f0c0589383122a1ab40eb902501c5542e5b3924f258232dca8b95511a624a6c8228c4524d55b66b6c8f15009e542ca6d8e511c8e6102a85d6d929ba4e0c48a94ad091e123448b974b2706245423d84830bfa542ca6d9416adb3120c2478eeb1c263844a62550baa2a090ca8550e39c9a0cbc72a833507ae60cc3339486a8c7399c247848d122e5d2c23d94631bae3bac8715463a7aa54bc8e480b1091e123448b974b010e4e0c48a847b090626347e19463204a090c35692d12ae6542c01996d8a8c73f0c07280e32332090c0e794c51c263c548c58ddd2e2a4072871d18b243140969c18915091e120c9ea848d2a5e245cba580b10bfa3f0c8e485a30b4a445c3ad9025270624542fe84f30fea123c246974b222e4f543ad84831b9e52fc77594051e2a1c6c01990e326ea4b443508f3d039e518a812d0d51e32531486b8e130da23c54350804f0cda419c85594049d6f594478c51c9810e445c73393d5091a11eca6891eb06ce246427987f50eb64e0c48a848d0906123c27484ef122e5414ba58eeb23163c54a6e804f239248fc75b9067085240928e4c919009e245c8c187e10b461c6c85590e32642472479e94c5039e56cc22792fd1e323b3e019948caa5f4e0c48a84f30eb617f4ab453f39e2a3a2c9f954179f863bac78c8f150082419c48b4e259c363894a6255698b2e463cbe5866f22d1445e3ad84f323b1377e279875b23b1435e6e78e0521ad399e9ea8e671bbe199c0438e911232245c336866f0eb6123423d8483091e13cc4c695231b8a02b415b804f30fa5f94376956b20ce51a4b9891170852032cc3a4ddf9cce19b43ad84f3204e4134a0c5523922e1234241848f2e963c547758e1304225312733d383122a399ca9189191bbe090c2479383122a1ab423d8087131a3a4474a8e970eb6123424197e50dda55aca34812b222e245a6efd383122a26342fe92351d223a5474b875b09061a84a2b86d1122e56c4bf286ed2ad652fca349493123a56fc22b8f1907ea526aa91d383122a548c995875b09e646441218ddf0b7a460a6efc48d1bbe55a403e97ad122d55a69ea9383122a537478a85fd1e3a4e0c48a952326561b443ad847b0906123c279898d2fe655a404397811e2e51bca0b918321c2246491f804f306203f48ce8fc30efa245c46188ef2a5e39d472493aaa22f2464bd6918b292654ba733c6b5277939f6c0e89189bbf4e0c48a9523091e3bac04185fd0d361ab4b1a5523a7062454241848f0b2e02c42d1904d2642472479e956903a65312ab4d1c91e7a3c849ea875b27062454246847b0906123c27484ef131a55a4ba58916aad33c54ab48243039e518c3505569810e51bcab4827b2a4555a604381e128de55a404381e123923cf448b90f71bbe043408598332782101c1eb88cf0df6222c4618e7d123a113490b4ddf841a039c0718ddd1bbe0d9cc1993c11cce2462ab4cfc301ce00cc86a8916aa470c64a9153d5a7aa4e0c48a956909e6445c9ea9383122a55a413b8f230eb6123423d8483091e13a4277898d0b4a165c05885a3209a409c99086a104861ab40438ecf119e230c79989189d9f0784a378f23204e4c8413b91c91e7a61ec48b891d041a3b3ca60980aa22f4cac33794429d9f0f5c20d91dca7ab) (q (ReplayFast.packedGroup 6 0x199c48b94eb12321d6c24684f329b63bdc96f95811bbe52fc71253f39232123cc15848d122e5d2c8c5866d0cde22d43ad847b27e616942cb85a1209a3c8c78a804f292a24647918f15009e462caaf9218a92b123cc158667091a245cba5866d0cde22d43ad847b2abe246c04397ed1eba0844a4a53f39232123cc158667091a245cba5918b0cda19bc9c189150bfa11ec24184f329d64fcc48b891929b6377ca5f53f39c4a3c4c90c555fafca557cab5582b92324e0c48a85fd091a11ec241848f09d213bc4c6923530564fcc78f85a3295a434448b90d71dd6462ca548c97174e4e0c58c94a7165a24548c085fd09e65f2c54a923515524fa4a0f9335188a3e7c9498b352dd62dd45b88b8b22c25bbcaa78c51281e60ac9f985a3295a58fc8a2975d19462d9c48b909912322df4b4e8c8d193e32ec936927324f249f4b2d928d198243f47a18f1f091e120c23d90d71dd6462c7a580491862536c9a994bf282e32dca6e95172aa2346c699929b2922352482254a99c4a52a4a6e8f15009e3a0c0278429089e61d4a6d9067021a0314b744e839bb22464a6d8e831c8a45a2a54c91904ea5d02a48c91908ae0a348d6582ba70624542fe84f32f9624643ad848d08f6120c247898d1e3a16946f390d1122e435cba58eeb1e2a462cc158e2512320124a0c871d29b6246c9cb80872922484c71a9840b0575d04139941912354fce9c189150906123c9f9982b2952544ac15cdd71baa373c9c189150bfa11ec241848f30554fce64b8ba727062c64a538b2d122a46042fe84f32f962a5491a8aa927d2507c99a8c451f3e4a4c59a96eb16ea2dc45c591612dde553c628940f24da49cc93c927d2cb624643ad848d08f6123c66084e909de263477593f31fbe521473380872fda30c409a86891eba2d9cb1f891716fa3d948a290992e96084caab975d207e32346519353193e4a3465b8cbb2a2e43f4aa88f431a92505c68d8d33253641149ae883b0bb2524a733cc97174e4e0c58c94a7165a24548c085fd09e65f2c54a923515524fa4a0f9335188a3e7c9498b352dd62dd45b88b8b22c25bbcaa78c51281e49b4939927924fa596c241848f1982246c640916f20e2234cb2f92891a2258fc651952b228a32e464590fd193e51ec65a95171a3234cc9dd929b1cce45bc64b8b2d23024fa4a0f9335228a322c64f8cb52a2e311448c90352db63d2c6a4904529e24b0495f8c312575399e7338d251a924984839902d2da23df469e92cb29e24b04ad68919188a3d3495f8c312575399e6968d3d228641cc81696d11a923df29f9d3f3122d435e6eb8dd51b9e60ae48b95052ae260ac86b5251a4a2505ea78926b1fd345bc64153f392322634241891d08ae539480a8049270624542fe97cb0212374c775848f091a5d2c8c592350eb611ec27484ef27e6021ca9f8fe929ba3c54a0b8f170066399c91f83771daa4b4412182370d424d6c36891df29e651a445894c8a7e72464241898d29ca3d3448e90351a4e325c5d393831632529c5968915230217f427997cb152a48d455493e9283e4cd46228f9f25262cd4b758b7516e22e2c8b096ef2a9e3144a07926d24e649e493e965b0eb6330448d8c8122de597c9448ca3197243f47a1929527e61ab4b1f91451916327c65a95172aa234c46a4891d22de349cbba94f125824af495f53f39a4e247481a891b22de2e9c58c8915230217f4be58a95246a2aa4a0f9335188a3e7c9498b352dd62dd45b88b8b22c25bbcaa78c51281e3204b2f8ca3197249b4939927924fa596c9448cc121fa3d0c94a891929ca3d345be92b9228a322c6a48c9f196a545caa88d312eea53c496092bf257a4f149f95015a02a24729f9c91b11a61fa4a42906b123a53947928457202b405478c4e25922e435478c90c91c365312a4ac20f1fd243527e3c66d1f8d436633392d4a66b4cf4b6054a7a7062454a53891b303a2462766d19923ad37f6b689045259637f47be54a7a94e123403e97ad122d3b5676a8ecd2fd9529e241848f294e4cd477554a7810e13cc974847b091a24642309383122a1d6ca53918b2432014c241848f09d213bc4c68917049e43647e19495123213cc3ad92e90162445c127847b091a1184a53918b2432014c4c68e251f863c649f992f528d238d479994c8a92b52548c194ad29b6568ca6e97312eb64da471a93351ffe3ccc8f692131e32580472d82eb067660ca86cc917049e4362a53d383294e2452c09c91d1e3243b4c0954a7b03a2462a64d4c902054fae121808703b95fb604397eca393607448c4e25a47e24648c5846100a6614abf6d7ed1c4a1d6c9c18915091a11ec24784f30bfa472448b97ad04224fac44594a7122a222c2fe86670d5a3cd496a94ad11a252ac6f39457236a1b3c2d186212b2a1c6c37788431e1240dc0e887e725c23c043f054a7a94e083c80591b5203a14c4ac690270d361a842d186212b294fae9f597ed091a123c23d9383122a389448b97ad239217f424184e909de2634775935d0cce1ab496a94ad1bce515c2d1901b1e2a4f9c73395ad28914f9e1ea90ed27ce38c4c1253eba39238943ad9383122a123423d848f09e624749f58e1128f23f8c74b8e951d221c6ca49969528a653ba7f1cfe30b4a1c743ec53eba7d65eb448b53eb89e6123c23d848d270624543ad8e25123a4fac79182771fc6) (ReplayFast.packedGroup 6 0x494b205885a2a64f9a7dac12b28954f6648a86ad27b13e4648c8f192792620e14590e6afeb325c8b78c9f197232d4b1dd0fd2a2e5ace7a196b2a98353041fe840128d945962619398ac4f2d0459f8b911726589c3469164afb76034bed980d044e58eabedd63b04523c629b9d3e726e641dab85c27b2e154e562f08e5cb07f04f48ee543fa87e583a8dfd1c3123941d61c7891ca87f589ca1f4e6f871e45ea896cd31252e39da8dbc9b5236d45b63a7953aade7447485587daa4df24848ee954b24dd544e86195131bae382aa70c12b1b9a5b8425894e09eb304d4099901ca0973a8474c8e9f098612c425f904b1eb22482becc921102e58daa1fd43f122e3c94b068f18ad6b130c25f84b112361d3c79950599d1a42ac98f52a38c8214f431b4f6f8a7e19047e2579390f65e4a843c73d0ca2421ac1ec04f1231380e48f918b20ed442e0de90c8a4734ed4b319470a873022404394392339618e3ad9700aeaf5d5ca3653c7a3263c949b0521f84f60fd4b0c57ffaffe2482c2dd2dd2c6d5adea4193f2a5f73f7c8e1584792421d54c234e6b92421d1cc2357ffa5ba23448d5517186c2382aa89d0c32a254c3eaa5930ea9eb0af4a7a551b8886607a807c19f008e042401b900f23ad58ee228845f125557f61d78fd0aaa73c548bf96469d6b09dc87857bd8fd25ef2953c27b1f0e47ba83dc91f056656d27b8c921095e0e447f2535f923a13341c894e4adeb322c652928d2a564a54b7a935ea1d302bca0a56ddadba44c2bb0d61f2ec15c0647795351376469a7fbd6e522ef322ca974f37aa2e5e0ebc18cb6aec3124c8d3531789e6478e159979aa41b587c333912aa63f180c98f4f75a6422452bf5ce352fd63dd2808c7d720221f8405887f51c15544e78c90ed2a25465e8cb920d10ee0f5272ec915264246ca97bd54b2116245aa17c91f056e50bab0dc743100623cc3d157bfa8a65efa844d81d12294c7698e9688abcb5794844579b85e64c1aa51c24f00a6066a9c4c4cd271148ce22190c29c173f0c7058f18a007084c2069002a25708ec895580b922a04bc0ce91d2ac47071c0e4918aacf73e74b3d5161897e4582a0fd41f2c462452ba3d7471241552eaa588f512394bf684c8916a04b16342b387fb0b7e542e29c86b50b693d462588f511241593678b85412665438ec1590daaaaf3a3caab4f4f9e9e2cfc9498f9f16362c644b68b409c43246c3f7836ca67b246c3a582feac23584448d5811b0222452bc7c35d2f1d45a68b48918a9e71804a795339a67224829c4d389124161ee747987aa7bb246c3fd93dcaed35da448d5465837a5192a2dd45b2679431e48e8917027a531471693aa9db33a2c76c5335a8b64cd2c3cd879123d4d2e9a58914aa1354244905413a826247abf3ce952fcd5cdeb9b891ea7e720649f953eb8d5a4faabfcc4592ff154dea9b891eb0a30accc28532f8b1a4cba877c36921dd46a644a91a8ad2b1d14b4a5633ac66246a90dc3ab038e512a82fc92120be486a8d5c921235627348d056d991822482ac0c2f92b013f1e3038fc6b0631b44c1851b1911e46c2c2bd857123560861cd9820ae6348fcb98574b83765d2aabdc2b72af53bfe77f89209f2f0ea47cb553d8e9254f2ab5ce912ad54d869b08caaaa6b54d4490509f9d223a5c49088ef213d518e279891ea70b374c6e79470a71b34449c64fe3a332037a708c4c311a258f4a58576baed6246a9e5c3d527964742c12cf29218642ec78d84c31d9538c68d78ded23594f9e48f907712d246ea80dd027290956367bf8cb5196e45bc64192c09e031ad4a4a52e1a77e3f12843c893241d5f4e490891f2fa6468448e92e5210d3c2640b9534a8af514ca0d54ab9dda3c6a72dcf29232547b646b88db12593b5676a891aadc71ad4805567bacf65b8a9c4d38928ee27448d355a3a202245ac39d87312413ccebe98920a57b23bc3d35775a6425fca76ac4b5037a246c043921323d651bc7269570a6bb37bcc3b53758bce17549ba503f897e09dc8bc5557923a17b4c3d8831240159d669e8d732ce9477e48e91df12ce476a7b2c3971ea9399e3309104aa2709ecb8c562f826612fcac3962ea6c332b4a819360add305a448a53cba88e4f2a741c5d9210218848da557792320acc2309576a08b0e3c9ad9016a3ff13b48ff5417820e4b328b0c08503bd529e139957ea95309dc1e850d7837a56cc0f154eba9d62472868cfc3043a51b290cc69d13721a62aafd61f0cce43e448b5121922a1ad42fe9120a92b24542fe9562a21b443448b4ddfa5ba24829e9d3d31e29560603e97aca9d335ccb59955121fe53a4a0054eb85165682a97cca5251a54ac94a929d205a499493096f59a8234c4a3d90fd2fdb5c9465d509b923248fc87389472009510e91f837b0eb64042ab6d6eb230255b2b71cb2d122a2c648c096e2a707462c8485523889a1154a364eeb8f6a1ef44965451923a1334a2858199a4e55446989818a7e71bbca45582b88f6123cc158667122e4fcc6e28dcd1dd6548c9c153f3b05619bc3ad848d08f613cc9f980b129ba3c8ca21891b04ee426a9c1d1092a094fce9f993831232115c48e8429091e60ac333848d122e5d2c8c5866d0cde22d43ad847b0b2e41347918f15009e61d485596951236021cbf681351eba5bd410880d92a5d4e0e247848308f64e0c48a85fd3056))) (q (ReplayFast.packedGroup 6 0x5b8403d923108fe64ac58c941f1f4a4914aa7927d20ca4a1c48a97d730fe0bf466080b11a2254acba6923f12323114c7794bf2cbe328c65c90fd28f65c3c5969181315239fc78f8fdf2d2939fe8a2904d19163f1c64f8f5d196a0844a8b8f4d2db634645d392971a6630c46a48e7eae9b372c6e1992d12361d1cb70807b122e48c4c3f82fd0fd21f82889c7472f2e3ea273fd26b1bf95c3e029970eb0ff2464c96891b0e8e23bc78f85a51fbe4b3c48b8dcb1b865b8403d923108fe64ac48a987f0bda42aac3fd87f210242aac3fc0b111de61fcc9685a10b4a245c78f87cd0f9242ac6e58dc312361d1c78f8fdf259e5b8403d923108fe64ac48a85fd090e02443368fc7026a60d435086d1226239fc6e58dc312361d1c78f8fdf259e5b8403d923108fe121c24880910f5e38fc7df91131f8e514c09a8f5d07a25d341e781eb0482247c731951d325e5d5a73fcdcb1b861d1c96796e100f648c423f992b122a121c24880910cda39fc7e3955b026a3d74792974d042207ac71282412a3a53cc086891f087a56ccc97c37f08ba466ac96d581122d64ae6e58dc32dc2610ac3fd82b123d3f4e7e98fd70fc147a648a812902ca47a4c3f91d2b253475c78c59279c5a43226fecd111a324eec93090731bfa40b2c92d80b1f85648ec8e93caaacb4b0cab25553a646050caa95921a646554aaabce970cda555c461591fa1c2462c79096951e2d53cea79991d9c9e0f3ac8dcf191f860104833539b837a4e6ac8cd82b1f055f9e35e8f2ca12b1d1484a50239d2e408cbf35917900a1f82904cdd71baa3f0c9045915922a4efc2fe86ad278a3c6c29b8ff5220a04d486283ceb1e763cc4905913888605a48bd5911af0645bc65a590fa18a1cdac86c13121aa385abc1cc8325865e0aabfc38f057609d4abf4e6f88b239baa6cc08729b137b66f68df720cd3f9649084b1072206f47f2590b896a441cc1583a309455986b308c4525756426043946eb20f06f448b590586fe11948cd52db8ac64b6ac81c91d051a56829e8d0a51e4a4f42850c91b00fe42828dbd1b7237147fe25e823d06be47fab32c3af2cc943e611d90f8b20345fc9a258ff92423fbc4e99630b1fb3f7c4904f45923a04f41fb8f44b1f7021c87b4e5d922a3a44746888b0a623972c7cd54b11de417ac7bc215122d63be62298eeb1eb24843a39532a673247c4908397267163ce1d198a0b1b7110cc6d58f1a4fa30c4a2c58efaa9e3144a07512da8f644b273bcd311ced63b61818caaa1eb245c26690f4a5b7246c96d97b6a3fb04b488558eb8212012408258e9b1d21ad458d5721a1aa416e17194d2b1d31abc48c98e920b62484b9082fd13061ad448a891f2bc255ec8759344ae4363a482d89212e4213cc48f5573810e539e084803701d15c8682d89212e421ad448a957b123d5c86b9081bd122d5c8682d89210d6a245412197212a114b6ea2990dca3eb246c88991f528a656da99fc91906f6569282dc5b120b61c6c38e98e7204e4cfa82dc5ab0eb616cc40287e2ab83041cae05577923255dc159837b00a6391482d58e7a04e564ac74d8e90e86246c3ad89210eb2247c7cf85b10b6616acc7388050b5a090c3ed90e10d5e1ad436686ab0d764c9c48a8087096a4b6c4c694e72c3e6384bc081dd28de245c266957303e6085448e91a931d62cfc5a096e70caa15dc8fe58ebadd62cd45968919123e05a423091cb233f0604a5151fda05e47f296dc74312361d6c49086af096a021c35a89150d9a1d7c12194e72c3e4b6c8cf83ad122e5604a578918b1d320142d585b30fb9639e402875d0fb9639659691813195638ea1896eeb1c31d0c3af891b096a441a7fec4f30fb9441e883898d1ff9637e49098052fce409a763cec71ef163762268455125542fe1c790beb1b70e5cbdf55739b9e375cab9532fa04e4cbab3dd67b1f49636685c909cb1af38c478c58d58e0657fa72dce5b26c1497655493e924b93bae7758caab1a7247414583f523bd4c6e1d5931ab1a312c41c8921ca4fb49f46228c50b19f4e4cbcd58cd923e1184701525b9f3a496a768ced12d81632e59a96eab1930dec48c58c79f263e74554858f152963163a39668a6eb3a3c7498e970cda4dd2c61c8172385630625f97d69c1f383c7e18e4b23dd62fe0f881ed033562f6aa584cd123a556c31e8fc4a29b02248a658bb91de1d1c46158b98bfa182c7628914af730d8cbdc58b782da3b12c5ac24b2ea162ce48d8743211d62c65be92b8b15f1bfc37595feb15b2e245cf58ab967e2d043278655125948e69ac9238b1532d9c84c924a9ec71fb42b585b49ddf130cb1e9212aa3f1d3ca8f4ef1923a1c047788eef1ec5629e025819f03355c06b808920ab4b246414695a4b113622448a58a3923e115cc5158a5923e0acc84858a3856641dac50c921099a417a7eccfd91241627e1399740b12f1174c4b4f019e022452b5bcf1721565adac4eccab066632b2c4dc805308962662ef9150b12f132c8cd5895923231147a69280ae6b24646228f4d2e69624e490866d238562463ed89cb0fb141d697291c320e9623e926909924893bae7758cac9c3b38740c9588d898612c4799542391161784a1155f38d5a021cb1a5135a26a1fcc48d95f32741622e7ef9700b11314e48d9588784ea5d02b91c7470e965d1aa67cfed299d51fe258947eac83) (q (ReplayFast.packedGroup 6 0x64b47908dcd209a42ac38194c72ad64e0448d84af30fe24542fe93bf03824a7c09590c527d6441439591e30fc148c62d185a51fbe1d6ca29891f072e2464c9688ef016248fc3e387cd24621e3477a8edf323e462c4be82b112363c84257980930fe245ca5f9623259e24542fe8917095e1e341cb982b239e431409583d124364faca4f934b2d6221ecb314edfa4621e3448f8397123260acc968edf282648c43c68edf123202c491f8917297e3bd461887d119822aa47c99269252649b49f48597152a44ccab68b7524e6168c2d28fdf0eb6514c48f8397188a60acc968c9711de2cb492e8b712c5249ecc1e91531faa115ca65904d30123494901956b1a2217ac48d8c8316fa12bcafc987f22c6245458c98f128b246048328c51311e3524a078c392cbe3134651928d2a564a6ca298397082a04c41e8529ba6c2414465c96e521fa322ca3d8c9f1a6232d494d95171a3237f49dd8d2d29e249849609073257e3e8c95d96d131523df4c8a90e51a7960f66188aa91f2649a4949926d27d2165c54a91332ada2dd4939925d16e258a493d8b2d24621e3476f8919016248fc48b94bf0fa233043e687c70b4616947ef875b28a6247c1cb8c45305664b464b8e23307a3c840e3904d301255ac688891b190612bcc3f89151632543c8c08d4920ee5c9c70a8ba722c65b041e893eb31e263bc9a590652cbe396cb888b7d19464a1c65c92b92a5643f48a292bb28f6322c94b8c9f196a545c68c8d33277637f493094f120e64b047d192bf2da2316c7be87271a7a3b74696905107ee3492c1ec5a30b4a3f7c48f8397123260acc9680b121123c54a57983d122a4274833950f1c8a04340858fc323763ca4220843d1c3255ac48d84af214a534424384952fae4364368919b27825d5c8688ffaa1cb3c9cb6d50a58f7e429487285370e6138662d185a51fbe23bc82690271fe6567c815c1bd2fad3b7e2d185a51fbe1d6ca29891f072e24644778f231f5e541c8269027293e61eca42959f106a3b7c09a876f07a2246ca68841527a1422648c91ad009e4222918c7d119821f343e3923f0b4616947ef875b0b2e514c48f8397123264b447780b1246232b461887d119821f343e387ff100648fc2d185a51fbe165c54a875b28a6247c1cb8919325a23bc0588f230e0640aca63956b0f42246c64184af1c32462c967891f325a0e5c257875b11de1e8455493e90b2e2a5448c987f1632507c7c99269226655b49498b7516e258a49aa82b7231624546568c970162352448c98c7165a46046888aa91f2649a4949926d27d22a54899956d16ea49cca0f8b712c5249ecc789065250e54ac6228ba7266a63bc61c965f189a328c65c90fd28f6568c1608c592dca322c64f8cb52a2e3464699929b1bfa53c496092bf31624aeaad1d83121b2568c09590c92d1239d448b4e1995523e4c934929327d244ccab68b7512320e5ca29891b095e61fc58c941f16e258a46418c313056325ca098b2d1c324d54846976d21794236846839707a20f3c22190c5122a17f4848949f2d0221dc43a95c9122e4d2ca5f9126a46341348138f21290a567c8c5883d246251a4c3d85ed122e04d4a5f83d1079e110c48a8ff3221643542098e532dc148c648c8f21231632b43ad839730561e847ea90771ffe20f448c8f212316567c3ff880328a60e5cc1592311f5e5d04a838f0b12323f54acf923f1eaa231c465917930f617b4303949f122a04d49018f032b8a0f447eb84150d925ec4ba94f0b92363f54790918b072e60acc3d85ed0c0e527c09a920327ce3c0c78594a9122a572420a86a11f864a92918c83d12323c848c5959f247e2aa47c9926925264fa454a91332ada2dd478a94af1d1660f448a8b2d24ba60c4300987b0bda2dc4350860f0c7258a435b86a9112638644638fd6adc3561487352cf884638541e758b1b162245ac63cfff00a64da40cc95a32d1161fe91b94aeaedb34447c99269252649b4899956d16ea49cc5b8962924f663c483292872a56514c1cb8c451232110c1db8915163234e48c085fd1a9242446929727252a245c5be988f31de30e4b2f8c4d194632e487e947b1a62350493090731f465b447be8d3d1a5a3464a8b8cb5193e322cb72966118b662a439386ad24ed449e8938f1a9c3330c45548f9324d24a4c93693e9226655b45ba927324f63ffc641891b1a22514c64b9323122a2c645d391812dde4cd46a498f131de4194b2f9287194654ac65c90fd28f6386455493e923022e9c99a8fff190634446228919192e385478a983d3062040486c8109020e5db4b6d8131228a4aec94b8f4d19164afcbc192c12a2e53c468c8d331bf938661e883cf218a107470c841507ee527a70ccaa927d224548c08b19174e4cd43058d111862311448c97530092013c78a8e1927d64d2c48b8b7d2e224ae494b91452576322c64f8cb52a2e34646998dfd29e24b0495f8c5b20a21c9c76e575382025d4c8d650899e2a3ebc9e95555923612bc12186ad010e505c95392131bde1254aaa4f559eaa4222a58c087096a52c2a64c0fd247e5322a58c1c1296162ee1d0929eab3f130cacf98bb123564b6c96891b0b4a61fc889992d123645bc64b8c81318e49a494985a127d22aa42cb8a95226655b45ba874711de3c7c2d28fdf259e2d9ca18926d24e6245c5be960b22c649e484c8dcb1b86) (ReplayFast.packedGroup 6 0x39bc48f566582d65992bddd7bb123d3c267848920b16f62dc48f58c3b1862482c68d8d1124157ce12195f29ddf233c7774fb583723ed2801c4b72005387e46e8e1eaf275e4c48e58479d2a611a747ce8f20b145b68b68920b0c7618c49054658722519291dc74924755ce605b9738a0473a448115107a20e24829bac81f26e95d869729760a9c33714a7057eb9c865faabfcd7f9123d5e5e3a297969c332e9c7ce926925263864ab6960aa4872aa49f49242a577520c8ec4f3f8e361d649f94fc19f8241aab05d60b1e7d60e6c1c8aa8a72b24543569394b1c749ccc714f3f9e7e4aecb77562badde3cfac71d8e31e7d4aee5ba9430b1df245c5be909924e95b367c99268b15b245c5be90993159582e9368b7524e5386655493e9226546de8db89149fe724741c798d2aaaf130c25896d8a90b41a4b4256e9b03a5ba2a45c60722b555163f9859731215ce617a9738a25344a448a4e2f82fa05ec0735771a47e53fac96c5a1325948c62fe860b268a2452c96d92d123e2464918977111de38bc2d185a50eb63f7caa2891b095e522c78b90271e4261eca428135107e605c48a88ef325a247c91889192ee2245c7179545123616943ad85a31fbe522c8138f1730f6521441f84af1a9230c46888c833056555c6608aa91f2649a4949926d27d2165c54a91332ada2dd49398e9f1d32464c7938c45192e3fcc70c8b672bda3d345be943121322dbc58c8ba72c1649eca0f96ef2d825b34c4a98ef228a4aec832965f19164afc9438ca32fda4b04bc1952b21fa53c47c7947b2c56346481a8ec2b02f3ad4a574ec39a664a5c6fe548b8e06522c3e69380a10317b4840554591de247cc158919246264b4bb88e2f0162245c3ad95570b4616947ef8f270f5e551425881bd2fae1fa476195ed122a605cac288cf22261e2c3e68e3eab0b02c4477992d123e48c448c9771122e38bc2d185a51fbe551425883970fd23b0caf689150bfa1ebcc15875b2aae09ecac287cd27023efc7f394690e0619b4c3d85ed1ffe04d4a7983d130be5572c0bc5fd1fbe021c3ad8fc31e3252fc024923f0fc23efc7f3871b0cda61ec7ff81350206605cb8d55859fbe0e5c48c948b0fc23c5c813923f1e4261ec2f6813507a2104c724958521113b0e05888ef325a247c91889192ee2245c71785a30b4a3f7caa284b1037a5f5c3d7982b072e3d543ad8f271d9647ec45788cb118e233c0448ec31c7e52e43d0961b247e1ffc3e6891528d21c0ca5f90370bfa3c5c78c987b0bda04d482794f30d92643c7eb93c91e0a5b82aabc7d10f965e6c48d87af2b3f38fc8fd4e2fa462168c2d28fdf1c5e3a5c336987b026a23bc2d285a31fbe567caab903515523e4c934929327d2165c54a91332ada2dd4a18926d24e62df4c3f8b19283e57e48b1927931e224542fe9181122e48c448f8397188a2464c15992d192e524c6a48e970bda3fcc9bd9081186238645b3910b2b4e3444a2c93c7213251947d282111f5e4914b9a94131872596c5968ba7189a4a1c9a9969d2dca3234bae8ca5193e32e465a92911efe3e3ca3d8d19252e34cc6fe94f124b2527c6604e2f8b4a168ca49549faf363202aabd87f122a17f42d285a31fbe1d6c48b9231123e0e5c48c982b325a23bcaab8441218a10f4a498e971e4219b4c3d85ed1fe64dec8408e192b3e04d4885949f042217b448a85fd123202c471783d11faa1c0442593bf1e363c9429b90d5220a09d434794130c713f5648c8fd522363c647929013297d527eac2949f2fee51a402489452b5643547259088aaaf61fc48a85a50b463f7c3ad89172462247c48c88ef2aae3a5c855948aaaaf3f7c1cb982b1e2e409cc3d85ed1fe64204acf813522160f541088e2f2b0a46ea809d23f202561fe2d285a30eb6245c48f8397123260acc9688ef08866214c3f9557264642f2aabc4431fbe0e5c7918f17204e61ec2f69557290a567c09a92011d6a43c41ea891b04ea38bc4698dcf21aa442ac3fd82b2b695dc62d290e12316408cbb8523191de1d6c91885a30b4a3f7ca29891f072e2464c9680b130fe462c95e987f11de1d6c77685a30b4a3f7c2cb8919123e60acc9680b11cb23be479187030e3655aca579381123624549df98cf0bfa1f8439495549df3247c48c845722a664b48c585a30b4a3f7c3ad9453072e23bc058904d204e61ec2f69557290a567c09a95850ede245c1e883cf082621ec20a891b088610749e8891529a23fcc7d98ef922153966c3f85a30b4a3f7c2cb891f325a23bc0588e591d2e19b4c3d959f026a21041cb982b1232462c71191a90eb63bb4a2983d1079e398c2208443218a245480d891b320e4efc321863f27021efc81794d1122e3cd488597f7009e3eca72cc91f072e60acc96891930fe462c71188ef0eb63bb42d185a51fbe165c058904d21563c8c381956b295e4e0448d8915277e633ca8795550fc14af695e8fe728d21c0c7ff904d204e4c9cc3d85ed2b3e04d442083d1079e398c2208443122a3fccc2f95ab211239641bf97572a3a1b44350824321ae245ac2fc443122a1104731915308c21174bab951d0da218e430786a0afef51a448c97f7235a3964c2f501b8dda1dbc80d5907922a1d6c3b898cf2aaa1f84c83872527d64412aaac91528a61fd43959555220961fe477875b1dda168c2d28fdf28a6247c1cb89193056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24840de97e1123e115c97298d12376205c49084cd078a4872c68c8172fc22484266891f2c466342bf0d7e11036471c89891c726263c7440b89212dc23ffc48b89cf10a2206c4298859123e5f84b798819209a450436890f5215662443f48e0912354506969961f124213347ff981b0c124b4c90c869d0c7218cc8a08ead1dc23aa433a867331224ab49558f0f1ef23b1cbac98e11d3e190c3eb8fd7104e481a898d0ab2a89471e48b8817124206f440b8921123e5b847ff8ebd1032206cbf0904d238e1a6436890f5099a115c89883e326e63afc75c8f1f230648fc3c8910305ee414a9b9d2e5102e248448f96e12fc2206440d904d1e3e3af475f91c71ffe1a649b986d121ea133489883e3238a13bc2748457230648fc88195ab23ee5fbc97757a18f5a5e34bd050f5838e43d29b9c6d12316245cb1190f4a38f3c7c48f91c72316245c2fe958b1229471e4db96e11d7e3ae475e8f1f1032206cbf088171242247c82684ef09d2115c7ff92e52656245499691cb230610fc91f8791122e1334ac581bd238e440c6e38e0920a7246c3f490deade75b842dd85b72fc2205c490881b1032460c75f875f2de6271c829891aa62b2484b118f70a0a7247c8278916ae3b1824b8e57e1923e5f841598918a72b24544459394afc35b84bf08ebf1d72205c49092e520a60bcc48d89171f324c52829c91f102e248427992e5122e133482957e1923e205c49084f325ca5f8422b8918afc34f9c98997e1123e205c49084f325ca245c2669052afc3245448f8817124213cc97297e126e6215c42c885310a21d7c17995e512364a8c73c89172dc21e4448d92e51f3258ca73cd3812ab65ab4752911eadc35b8448b4e099f66413ab70d2e5102e2144429885910ae247cb7088191036413449089191c1239e4844937320ee5ba4ada8915300642e48dd84cd2c0255d43d787ab247e4efc8d6909d0c720a2c1f186d1320a06f490e94c51d024bbac2ed85d1229600e88f86370c8257e273cc817124206f4b70885710a655d473c89152dc2246448f981d0bfa2164428903910362064826885710a6600c3688f670d3a18e435b960110065e82c01d23f1cf22454b708919123e60742fe8817124213bc274881b1032413470484cd2112215c42c885310a2600c0a194c52c021ebc3d593bf0c6e42e48d6909d05164bbac01d23f1cf22454b708919123e60742fe8817124213bc27484f3103620648268e09099a422442895ad30061bec3f4941911164c4c78f90cd2b5a24646e78e3122d20f8c17594d329894336baf8f1f247e246478c8f911e560a2c88d872d235a440ca8385372172013c7d9911f21994bbea6982eb21a939e648f881710362464b708819209a38248448e79123e3b14490885710b2214c42892ef10a6215caba923f084224648558f1f1ec24c8c8ca828d1c7238c4b7652ef924224643a1860b2dd213343ce923f21563c7c991828d29224bbcad68e312172446c78c863321aa023ca164e79923e205c40d96e11032413473c5865adde63c2a69d4d330c9471e48c828d05160f8c78a91c7009e619484e4e79924213cc3f498909c131d0ca8858d1902e63428bed17d277d57e67e69600adc3205c49081bd123e422440b892112365b8417b82f90ebe214c42b879d247e2014afc92e5099a246482f84e909de53147048e79043a0884ade828b2e6a3c62704d6e10ebe214c42b88171242246c3ce84cd123e422417b82f9247e57e4972905f1032206c3af891b0f3a201426694c509de13a491f960105ee5cd410782f905ee413448c8e09099a2464125987f1e320a2c88181431e8d382670484ef09d20be43af84cd2316459c0a187f5298a435419b828b228e0fba704c4cd298a13bc17c82f71232382448c828b29aa0fba704cf192e5a543470486d1243217f4304860b1f762454af5968326f6512ab9ac91900925cd4216909d05ce0bacad95735923252fc056931d29b94916ab69430a6f7090c8c855f982860f8c8815147a28e394c8f351039232462c8818f14b0ff092c10c808f23895b8640b891f1236413c490544b887e092ca5793ed289606148af4f059e3a05b4bf98914a40f481c3dd87b71e35643e304969ea09f13340de990aac37496cb6a53958a624e52c01c6fb3005422648f845712315c6ec7b91e4aabb2decb6a5085925656cc842585f88b24d92a79c91716fa42647dfcb852f91444e333982b2ffd49f65d38915163246047cf98cb2c553e4e7c996eb2cba566cbc452bfad9a2cd4b2e98e516365e22888d1111235595692996d723022c6a888c6fb11c24444b2a58e3a4e2638ab15cfa12ada49cca18962aa2675b34899565f98d2597abaecc692eb9596e634965a9d4f3a9c95f554faa9e49f2ac2d54f18a55166a2c927c9d8751646295163973a458ab60cb9d2d813d3e7a78b72ac173d3c5ba526d9e9e49b2949d29316e555b69498b749f434a4c936541fa83e3e827d2d41f1f49494ea0f8b709f3b3e7492952699f3a49a27c9cf9324a5623e86291532375465e8cb891caf1f036cbc758afb15e3c5aa2dd45b311d50e67469438ac9b05d4350588bb1162482c80d901123d6386c708920a5f74bec49052a7a54e246aaf2c9832bc94c766e4931ca7074e0c48f5579aaf25932bd5d45b2f5561ee74b987aa0b317f436486a90d49644ec89891e9cdf) (q (ReplayFast.packedGroup 6 0x245c5be8c9721325a748b792c12aca32e4b5956ff9bba378c121816d122a1ad435681730c1648d4bcf8ba716323e7cc72956d16ce50c4b7798e316de46045968a9524b63c3caa7963f187656148fb8d112dfe24646229201189a021c25f975d2ff630c41b08cc11cf2320c188831919564a24a958c45237e325c6518cb921fa53a4a8b8cb5193e3234b4b8f4d026238b41e84e7982da245435a89192402378c6ee80872ff60d8466082430d5a05cc30592352f3e4b4408496db18625bfc5d38b6716323e7cc728b6f23022cb454a925b1e1e55b4a1896ef2c7e30ecac28c45189a5d7468898e32a9e47dc6b98f1d19163294946952b192e39e46b992fb0b46245c6a4975926c2502a73ccd491cf13f5634880872ff61fd41b08ef6a71b32ec65a96b39f1e3dfcb5957f58d6a248491a93e9174e1ab48c0963f15522a545b38d731902320c043874f2a765fec61894e31a920d84188913f198232acbae891716fa325c9449099249e328c64697f4adff2e9c0b689150d5a2d9c0b98b191f3e63945b79181165a1ad454a925b1e1e182c91a963f1876538aa74cd4929d15c2668895652586545c65d8d192e115e7e083979ea40348040b681731242182c6f18de11bca371c78e96ff271a35248df91bb087a3f5480994da9fab2c645968ba7122a46043568b670d6a2a5449092352c7e3e7cc728b6f24b63c3cab694312dde30ecac298e32a9e47dc48d91bf0e9e6234c0093530212041c0858fc302623f5480493a50506245c95097cf122a19140da4fd5820e0424b6d8c3b188a31348a2975d1902246c68897f71ae634949b18fd528f5404e2d192faa71b5bfc5d3816d122a1ab45b3817316323e7cc728b6f23022cb435a8a9524b63c3c30592352c7e30ec6228c4d2ada50c4b779585228a5d746408c8b194a638caa791f712363444bfb8d73192e45bc64f8cb9196a3dfc6a4938cadff2e9c0b689150d5a2d9c0b98b191f3e63945b79181165a1ad454a925b1e1e182c91a963f18763114626956d28625bbcac291452eba32046458ca531c6553c8fb891b1a225fdc9008d731bc637846f2842108563524b7f8d73246a246c6408d112fee404c9a981071242246c3a7988d1876311462691452eba320468897f7246a35ccc0093531f86042473296db1a4a4a54a018d411a623f54a3d56ff923a349c81a9295192e500c8b78c9f1a8232e4b7f50139902246c1a79012a37f4b941c791bea4032e9c0b68b191f3e24540b998e52ada1ab45b394312dde638c5b79181165a1ad454a925b1e1e553c30592352c7e30ecac291f71bc637846ee8dc71b8a109c20e84291a92480435a82431ae6021c96892092ff65bd448c845731862472b7ac109097e5b6c48c8d1106c233041b48457089e117469296f4a403246c64092011242246c3a7953b123a115c48c52019a222464bfb8ba70d5a2d9c7cf98e516de460459686b5152a496c787956d28625bbc91a963f187656146b9920108ae34946888d730212041cb6d936328f62e9c7cf98e52ada1ab45b394312dde2dbc8c08b2d0d6a2a5492d8f0f246a58fc61d958527d22aa46189773227e322cbae8ca5293d48069a9837b20255fde61d8c45228a3134645975d194a4a34948916f1971404e64b8cc122de502a7ead23527d22aa45d3914519163294a4fd16f122e32e484c8f7f16fa5a74ab25353a0ce245aa25ce652bb95bd6bab96f507ae0c64641537ba5f6168c34d59019ede5a12b4fc5a12d3d51860439460adeb30c489f97732cbe5bd26e4c91f1b9237140b59900b09b613448d54d58d5a60d27a3c0ad32355d6625f8087318204c41079758b0172454221980ab0b7616c490587f9bae37546e782430d5a55c2b9ad0e1247e0d343eb55bda1c21fd41a387d8a85b247c23093e69d8730e476158d1a172634272bc23b0266110c0b48e56addb4fa454a8aa9174e24548c08b1916fa4ae2c88c7d921c256d448c4ea99d52246a7afd6d11efa3d7c68c99112a2d5e9648a86ad2f49607e862981ea9a756b47e190e8a47b371497c923cb05f30ec89f564588865912ab2d5652f0538fe74c8e3f1f9d38b6716982e9c631efcb89568d922e5a348864f4d9e9a24628fbd1f72cb543367ce98e516353a068c097892da9600e1079424a113555cc214e79a27e5dccb2f8c8b25454afe59692bea547349ca9755e5a4725b52bf7d65f23ef311462651c586f652fa829c09100a63f0c055906caab31684aac5177acbe45da75fc561021e542abc8c91b0eae5e429b9c6cd0bfa5a1a9d0c7f327415d66a7b81daa67f514cbb55393adae4ff4929582d922a222cc44526f923a0e3c7f990ed1e3204f49af94e524de59a4b0f8667305951567498e950cde51526e6c9191b9a372c9c9933e9bef37dc8034ec78da21a72956c38f2c31437e22181332c320f34972838f098654d448e4f5b92363d6c86f559ba5ca5cdab2ed61f0da21a628a3ce55228d3e767ce96eb2cba566c92d5409a8124ab2aead92d2ba9518e40b946312413de632297ce9ccf14dc7334f0fae3e574cb6092aba1325572956d517278e32d2754c36125d53b86b7594071f2543d63f387e2a2835b54a038fa4ade712fcac456e1874a0a349fd51c7923a115c8ef537f91164dfac1dcf9330762aa2bf0d7e11231606e48b92f930355f86bf08916b1a3014c31957e1902e) (ReplayFast.packedGroup 6 0x6394ab69181165a37dc54a925b2dae58a4b77926d24e649e4ad7954f20ca4cf46ba8d27123a246462297af192e40d4688940318b2316c7a587411862396c61c9287189a54acb2f94a4a80740d4688978519464a34a95929528063504698947b21fa5fb4bbb8c8aa94b4a5465194a5280556be5d3891716fa534e5c29465a132574a896c1352251637e0b68b191f3e24540b998e52ada46045968df7152a496cb6b962924da49cc5d396ef24f24cf46ba891d206a349cb7f8d1131be13cc6608d4930c22aa4b7693e9266a553c61d958523ee30ec6229145189a325cbae916f2259637ec6f8916a25b328c9448cb92a5643f48964f0f96ce3c3aab2d5652a2d637eb7f933d072e410448e54438e8641aa6fbc60b02da245448b96ff12324d7c48e84570d6a402c26697cb2c3e165c99e83971bc637846f28eff2a2a638480a9183247e37da99ec91d2dfe0e5c0b689151bc637846f28f1d0c164cf435a8597231e4ef485194551e2e245cb0f84cd2b5a545448c84570e36510c80a8df79bee419ab76d6ed122d4cf648b816d16323e7c48a817331ca55b48c08b2d152a496cb6b962924da49cc5d396ef24f25bfc6f18de11bba182c99e891d2dfe1334c158ddd31be587c48c8ff328ca0d14a6958df9bc637846ee860b246a637c083808f20ce040c1a186d12b5e51cac6fc60b246a2474b7f84cd072e637c48c533da67a5f549bd9234a67b2aa49f4891d099a2a541cb891523022e9c58c93352a9e4cf436886cd2dda30ecac291f712325394ad88c971e9a30ec660891d206a349c6888c45228a3134bae8d49194630c494696972a56323494a8c9f197643f4a3d8d311a8249848398f5f20594cf648c90d9037a12c49bd86a130fe090c91a97d7123a60aca32875b1b8e370c7f98fc31e8e497ca0a92d106ee4cf4180903126da1104710537b837a12c4beb875b0cde19b49bd875b23b14dee48c8ff31f8642ac92f58dfa9ca3fcc1bd8f46adff05b458c8f9f122a05ccc72956d23022e9c5968de31bc237946e38dc51e3a370c30589212dfe402c554891716fa50c4b1596ef31be5f2c350869b152a5bb436893e9266a553c61d958523ee246462291452b623134bae937b0eb6247422b92df0fa20dec8e291033062600478c94690f3a552c8df94e4a5bf325c651928d12421d6c58c8aa9122a460454a93e9266a45142d18d7319824b7c660891d192e328c9468d2716322aa448a9181152a4fa499a91451ae6411c7418920a08f344481a952b252a411c6418c8b1a924a8a96fcf1725be550cc238b6719064264645969d2fda55946a4963aa5bf330448e8ca3251a349c5548a9527d24cd48a28d731a2240d4a959295208e320c6458d492545411e48e90351982349c8b78cb921fa51ec6988d411a92500a741c91511163a0a9f9d47729c9637e3058de51bba37846f189212dfe587c78e902731be24643b3900b1b8e37146e1871b298e4fcca34891708ae411cb98910306f60dfca2194050fc2497c96f810901e603c48af8fbd04825c829f9d3f3123960de48a888b2ac64efcc1b8f1ab1bf34445d3816d122a05cc58c8f9f31ca55b449096ff28625bbcb158667165a182c8058aa92f124604b6b8b671e1e553c48b909916fa5b54b078c3b2b0a47dc78e90270ece587c6b98de31bc2377438d98df0b2e2a549f4913d24be04240838919299649bc7bc8d49018e0344b0b96c72dca5d747bd88210e365a527bdc91b19060d846458cc118623294bf68ea7251a4a44b844f799242182cb7f900b122e587c78e90270cce637c2cb8ddd1bc2378c3b3871b24be2464a658de510425a547ea526f8cce3c7481387670cda19bcb0f8915123a3fcc22b991b24de3ca409898c111523b947bc891b25ae57a489487af1ef63ddc95885e49fab246c04384bf3182383c7e1827b284e391c80254cb8e361d9c91f837b280a1f843f492df123612fcc608fc31fe64a9c47787030f4d637e48c96ff1242182c34e86d1174e05b448a817316323e7cc72956d28625bbcb158667165a402c554978923025b5c5b38f0f2a9e245c84c8b7d2daa583c61d958523ee3c74813866f2c3e378c6f08de529b6325ca3e98df010e12fcc01991b1fe620843819801084e1074b8594cab1bf1c6c6888c3b12421d9c6b9891b19021bb48b798df188a4514bfb891d1a4e3134645975d206a329464f9295197232d47bf8d4928f639da7f9c91d08ae3fcab7fc92102da2c6448a8173174e378c6ee8f1d0d5a1ad4b7f90270ece3f54640891b1f3e6394ab68b6728625bbcc718b6f23022cb454a925b1e1e553c490891721322df4b6a960f187656148fb90270cda19bc8b7909916ce2a5492d96d52c1e30ec6229145189a322cbae8ca5251245bc84c8a95124235ccb5486ed29262aa49f4969d192e4b0c9608d4927195bfe5d3816d16323e7c48a817331ca55b43568b6728625bbcc718b6f23022cb435a8a9524b63c3caa78de31bba182c91a963f187656148fb96ff174e1ad43569181124248d4b1f8c3b2fea4fa45548a9516ce35cc6229145189a322cbae8ca5251a54ec622891904861ad435692352f3e4fa45548a9516ce46045d3808725a25fb4bfd8c3102120d84a5d8cc121fa3d0c6b98c973186349c48b8b7d252a426492792c12aca545cc0c94f124a232ac7188cacaa77246c3a7953b1a92))) (q (ReplayFast.packedGroup 6 0xd8491f8cc11862538c5be87dd2a563a9c645875b1a9235d4b8455f5b1f660ca858d4a502da245404396ff095e06f4c01860b1bba37846f18173165a2e9c58c8f9f31ca55b4a1896ef1a224cf4b71978b2eee320c936927324f2553c8328c97228a54bc7a696ed18765614bc2992d1a923444651928d037a5874660952b1aea538c64590b12e1154be48a8087095e06f4c018dcf1bae3c9cc3f821129423d74b7691291fea3f0c0479505187618f4b8880e502065614ad3836106061b44bc28cc129c6413c34e8c8b1a4a64b46ba8d492a5d451648a808716ce12bc8c08ba70d6a5f2caf39145037a245a8a2d4a10da2245c5be980321325b54b078c3b2b0a24646228df719464a34ad88f4d2f0a328c688914519165fb494889191b8a3c746e195f509e6633aafad14519163d34bc28ca31982551438d8d49204e35d48589708aeef5bfca5284af02da24546f18de11bca182c3f497772bea13bc27984e90852618448c91f70b2e5f2c8568fb1201a587c48b947d213a6004977991b010e50928fbc91716fa05b448a817316323e7cc72860b165a5b8cbc596ff2eee57d427998612dda451464b916f198234446ba8ba72ada50c4b77926d24e649e4aa78c452f5e30ec8fb92872a563524626975d194632e487e947b28023464a8b8cb5193e32349f48a9515522464214842109d213bc3a187e9294a12bc99e83972302378c6f08ddd1bca3c7484c969d16ce1ab4bd292b3201a168c8658e970e365f9492f94bf020e5b6ca258e76a1974134af585d70d4256a48948ff50da21b3c32190cb1fa61f347f38fff30da5474a3694fb18625a5a7e9c7430fc25b7c7e99731306223a4afc50b1988a3d3461896969cef4a5c6928e76a01b182cc48871b1e095ddea52933d2dfe05b448a8de31bc2377478e860b325a5ddca56900d2162409c48b8919048648d499581bd27ea5e0436890e303ea536c07c55f58e861fa4b7f94a5095e325c5d3816d122a05cc58c8f9f31ca55b4a1896ef165a49b493992790c165b8cbc5954f267a0e5c6f18de11bba37946e38dc51e3a2464afa86b50b2e14e4be595e72942587c36889172c42417482f98f931e63ec4a59830d20ce51f407c871b1d7e3d8c0fa8f173006077c76b8ed332363d64aa490c52e1557d6afa98df2dd957d661d916f1a22246462297af2f36451466091f7189a4a1cbae952b194632e487e947b1a9235d41cb89172bea59fc186954701ca041cb6d936320823492c6fd8df30c1529648b8d11123645bc64b8c81174e05b448a817316323e7cc72956d28625bbc596926d24e649e43058f1d2dfe63c48329287188a2464b71978b2f5e37dc6518cb925221d0c3f491811bc637846f294a51a22246c8b78c9719022e9c0b6891502e62c647cf98e52ada50c4b778b2d24da49cc93c860b1e3a5bfc99e98f120ca4a1c62289192dc65e2cbd78df7194632e494883972302378c6f08de5325a23bca568d4916ce2df42589099037a5b54b0791451916327c65a8f7f28f6403454a97d72162090cc3f8f4d2eee409c99598e7247648d4749959915524a5ca6d93e926a660c4c8d938b287260049609175089e117422b8f8f042651b4692969b1a623304618968f1bf9639e48c8f1d1fbe639c78b8fc70bda536c09a948f3236394ca3954a59aea52942798429198261846a4940b2dda165c85694b31f622df438d947d30025a0cc8d8b672c1a5c0aa52cba702da24540b98b191f3e6394ab694312dde182cb7f933d188a2cb4b71978b2f5e3204936927324f263c4832891912361fa41cb8d112302378c6f094a50da21b34bbe86b50b2e14e47d8906728fa35247b197f72b32170cb16577d82e652943668d11123645bc64b8c81174e05b448a8b191f3e6394ab694312dde2cb4936927324f2182cb7f98f120ca4a1c62296e32f165ebc6fb8ca319724a441cb8de31bc25bb46a4977ca8e7392c1e857778e365dda858c69b2162409c33790ab2eef1bb4811500d8d6a4ef48c79455204e1bb4a494f63821e3d8aa52c60b02da05ccb7f933d12361d0c6408d11122a378c6ee95e7294a41a46a4900ca94b05b448a860b2bce344448d916f192e32045d3817316323e7cc72956d28625bbc596926d24e649e4b7f98f120ca4a1c62296e32f165ebc6fb8ca319724a441cb8de31bc25bb46a4977c9e9712c4c3b577d9a22311448c8df7194632e48a28c8b193e32d47bf947b1aea502c660837b238a419c08396db26c6410469256e3a4b65e2454a96e3155158b62b3950aafef2d9cbfb500da2de2e9c48a8b191f3e6394ab694312dde2cb4936927324f263c48328c97250e0e5c806954b2082132c84c84b12c9e1d0c6228d7523022a5492d978b2f5e37dc6518cb9252258b465a8c9f19164514b76960f1ede5a14bd28b6716fa5b52b16cd251efe51ecb1693632a2e34e488c959919820204b4d83452eae0392bfbcc451bee35d448b8b7d192e426482096d522de328c692960f19724514bfb977ca8075e243668aa89bef5034b2f54dfa132537abc5d1812dae56babc1c8930c71490662289191906352461d9145189a322cb2f8ca52fda327c946929121fa51ec9208d192a2e32d4bc18cab195a540c3df97132f15637eb488916a67b5bfc1cb933d31be246c6fb84f3249258826fbccc11a92637c6418ba702da2c647cf891502e6) (q (ReplayFast.packedGroup 6 0x2bc127986706f65332be9c9152ff6418427989210cce23448d5881d103e4134a565061a0c25f4c95b97fb05662462c33c169123a11648bd8447087e513cc33940aafa75fecbe994f5122e093c057970d075a0ebcafe90eb01225eb4a16891906f6014cc2497a2a85b0acc48c570dafa65c34a168918ae1b5fec1598918afff031c07f57d3a0c22454c0e8918a56f24843a3866711c24adcbe95061aff6246c830891d2ffe521c49057ff85e645dc48c5061aff6246c83097ff20ea5c34bfd816931462462bffd7fb12360bcc8bb8918ae1b246cbfd89150d5a5c3417a82f12ffe0e9c7888ed8afff246cbfd97ff31462462b9dd54b2e76477ab86c91b2ff645dc48c57ffaff605cc0b88fb722ee2462807c169049e403ac87cfff2ea15fee48f97fb20863cfc826990f2ff6246448b8f3f2086413412780532ffe1d0c3f494191f625c3478b57ffaffe5fec8218f3f290e2484826891712325decabd83ad075e43acaa38f1f12363c5c3a19418aef7246cac09536b21f643c95d570dae1a4da2a9bc46125e2462ca9b57fbaff616848ec87590eba5deabfdd7ff1232245cad08917049e246402997ff123a051422c89210cce23443ad91ab2ff648ac40f985f209a023ca6d9368ab43247422c814502d2528c0ce824f00a655ec1d195a129d6640cc2f905325f2023ca579369233e0b2c9d757759d1e5dd28fbc46131221f84058923f2e1e462cc6753318b4202c4ad859178fd2645ac67d23f30a55ffe48a86ad0bc2397448c85fd2252191431497ff122a1ab42f08e5d20863cfcaf598ceafff5ffc48f981d12365c2448b57ff92425ffc33385a32661633e8269330ae1324741d19903028a1184ac08e8b294557d60298173056e61d2bffc9210cce5ffa7eacea71cb54c3e221816908c24304aa255dd923a57749879014a817513c0b484592e9245ec22394c0b1df49b4c77523d875e48f2ae1ca9527e15796af2960ea1df111c87753598252462a9dad3b526b2570a8b8cdd71baa373c0579170b1ef2e4cc7b8b909bcb37646eb8f4c9d4f3a6474d95a69fef3a8475195a6a343373c6e88f4ca56f247c49088d10cce4adc8d0922b103e4132bfdc91d23460e3caa59216b227247c22c838f3225570eae19470a163552c8ee4e1f8fe2387ac03c5750aba601aa97c7e93165465e22094c9a8da5322c8bc743322d49063f387e0a2ef0acc983571fae3e5192a24d66119153b8659a8ee0a3e3221c882519f827e467c8f85547ab0252ba782c6671241534e5be94d3122d521e3339486a9e75b5ca794fd992420e8c2798fd8a94f529c78a4f65856613cc7b25777815e5dda6eece552e31545e6419784a8035b94bae584d92361d1cc26528d81621a6abeed7dd20295fb6a329253170944febd78df6a9c732ac19d8cacafdf30e4bf754d3adae534a806d6d72e3d378e19b94709f7f2dbc7df57efab0a5fba9e6c91f072e4f327bec91f072e5cdab68d6d11a923df2a52c81b20fd5dde047810702055b8e3fa83610fc15d7e48b8dcf2ebd37d66f58df520cd4fe648a8f1526464fe2956d0ed25594e4e59692bf28be4e4a8a2c747118538760968e1cae07245c5be90992e055a462799690a67b05b448a8173267a45146a496ff0d5a57546ba860b2d3e2e9c58c8f9f31ca55b4a1896ef165a49b493992792dc65e2caa7977719064194a5284af192e0e5c68892492c3a33046f187f5201a30c42cb8c392dda5614a71913f19165d7465297ed193e4a3494890fd28f6500468c9517196a32ac656830f0f721efcc8a4de3a94a5bfc0b9816d122a45143569249267a5754b0e8cc1010e35246ba860b2d3e2e9c58c8f9f31ca55b4a1896ef165a49b493992792dc65e2caa79777190641941cb8d111bc637746e38dc51e0a165cb76941522be551c61d810703ae5b6cac294491862538c692913f22ed3c16a5296ff02e605b448a91450d5a492499e95d52c3a33040438d750c165a7c5d38b191f3e6394ab694312dde2cb4936927324f25b8cbc5954f2eee320c83284af192e0e5c6888de31bba371c6e29219201a3c1434d87f30fe21d64381867d2dda50548af9547230644a461d810703ae571431086272b0a512492088e90842465aa24c917095e1334ad69448a28b245c3058ddd02da37846f181732dfe2e9c48a8b191f3e6394ab694312dde4cf459696e32f16325ca529777190649b493992792a9e41948a28087095e34440de98032a5e3d3485885a12016201480f97fb2f0230c43fa836106ce0da41068c390fba330497495850ebe63846ba8c452f0a352482784cb189a34948418ff6a16352940b68915010e5bfc25781bd3006182c6ee8de11bc605cc5968ba716323e7cc72956d28625bbc688933d2dc65e2cbbb8c8324da49cc93c954f20ca325c8a2952f1e9a426454a8b6723022aa4b7693e918765614bc28ca3251a42c475390b1294a05b448a80872dfe12bc0de98030c1637746f08de302e62cb45d38b191f3e6394ab694312dde344499e96e32f165ddc641926d24e649e4aa790651bca325c8a2952f1e9a5bb461d95852f0a328c9468109021a3f0c9b08cb92522502c48c94db1faa60041b480d1089e1174afa540ba94a05b448a817316323e7cc72860b165a5b8cbc58ba72ada50c4b778c3b2b0a5ddc6418c972c3a35246608d7528153a9e07290670fea) (ReplayFast.packedGroup 6 0x247c8df83971e0945de8bb89151232568448f8169088611848609559123e45dc48a89192b423d948ec875d0eb24c9cb4f5559924245ecaac55a1922e45dc48a891b2ff62464ad08053123e05a4221980b08c255ec8609365049e014c047933126d2536c49092f1222d4d969b28ddd1242618c3ad86671042208cacd917b261e4c04826973523d24e5c8aa5365923245dc48a891f02d2602c48b905308c2093c0299365027e462cb9b5117895e093c0298083222e4cc4bbb80ad29ba62447d9827729314556158891b2316537403e943d1f86383c13d98411c925c626eec91b095e24546eb8ddd23d23eca6eec91b04f63772ad0c91d2b420e3c48f55a1ab4220142d0891d22ee245448d891908ce247c0b4844322f6472c8aa92e90ebe4c5448b55a1923a56841c7891eab4345dc48a95a11cae247aad0c91900a645dc48a891b2ff6247423395a10cce1d6c48f8169088648cc86095dd1bae45ec8e5930f20220ac491f947d29ba04a48e98917032a5d9aa3ec1071bae110c0298e0b28fa53fc1b48367049a09540459359208945c66ea8dd722e24042ad0d177122a248448c891f2b42245a8bbd17728d645dc79a86671bce52b43ad85a331153cd6554891f2ff645dc33391bf1232118448b98d3123a051402986ad049e17f494695b126ca2c647c98c97206a349c79a93e90eb6320c48d8d11174e464435097cd152a386492295af2dde553c83293c52ff61ab433391bf08c2014c48e85fd049e4a34ad898d3028a4d946f386a12322168caf18e8b20a65c3c1fb84210c5244b480b53c5a78a1b3ca51982b1a9230c4bf7928b24c256c448e8461238a0dec8bd84ed0fa243b421e9748a4c33304a959295253a40b493292611a82584c87e93712e763a6aa51c91d028a118435686672322168cbfd91bf31a6014c12785fd251a56c49b286a10c5244a409a93c52946379caf18ba715524fa458c8f932f9a2a5492296ef1c3256bcaa79065192e40d46938d11303e5c3c61891051cce5fbc8cc9193251657d49b88f15252248f46a495cb2986418ab9dcdd1278d530e66094c2abc73c8c78b85d70c5244a2b87c6670d5a247423085fd251a46fcc69824f2e1e414c048837f06ee53941fb951d0992477c08582cb2bc5622ec96988aae932474a27814508b25d24b9d84c9321d45de8bb86ad294145de48c805322ee1ab448b824f2c9a023c9989369247e460c3ae875926425dd4318869cac9b5934bfd891b0d5a248448f8919122e5604127805308c2640c1cb9177095e4eec331866521565d0c3af82f70bfa54dc9768645294604e409f91f71f66462ca6e87e70fe257d49ed9715319e466478c91a9203a3cac13d90370cee19ecc8a927711d21eecb295743a7761994331961f2c9a246c3568921123e246448b958132060e5c257964f2e86441c274954b098e17f49f08f23209a5dd4318869ca7c30e5ca9b85fd0cca198c127805308c21ab49f0813f304648f29f0d18b1e2a5374b8a91cb1e3a4f8421e94830e0653229ddd64d12361ab4490891f1232245cac08461072e17f48c892d50c5254dc89481350bae4134791923d23164eec78a52ed85ee56042309129026a48f47d9918b27775c54afa91992209593648f860b0d5a05a4bfd891b1242245cac08e8b04ee0e5c257817302e250ac21083cf026a44a4791964d0cc61994826862b2ee95936314964ca4e749cc9dd9261216a4bb481655afa4a656ba922d6cd2489501ea0398caae1342d481659038bfa2474490891f12361ab448b891932065c24322967d30be023c88b80ad3035617eb8480533206247422c8145072e133490b824f2fba617c6f891292bea04d491e8fb2acfb2484ac099031d162474266824f072e3dc498a961f2cfa4be494693312ca25f72899cf93280e44ca8bbc91b12420bcc48f84f322ee2462a67c6d10d41418e94c9062b0232454c0885dd299e44a2976d0732a7b4a64a3d90351a494a5e68c9272a0c74a746a08fa324c2499292ad255196e418a7c7ccb51f1d4b269648d3eaaa3554494b5673aaa234caa3dd47b252d49cea3d8d32a4eb329465d528b99464a2a938d27124e93e867d09272a4db49b4939529d9ae64a72933cd7324cd49966b99264b0cf35d494e57d39aea499a85acd7524c93bf63eb8efd0fb145ae91f86d122d54bbe044919cb1ab635478b4e3f9d3e38fa86fcefb21bd64366e8990caf431ea4bd054399d2650e2a8dc1692a3554bea97891aa37f0e5c8df5461a8c2246a733ce6712294e567469394a0b7416c97758e18eb6638298ecdc5263961ee749987aa1df13a48775691ad222482b6ed6dd122d5b86b70891ca83f494ca0f51ff888e47fab32c1c12cc93ed61ca8fb49d1f169474752539f3a494a74dc9151cb614dc48a838f195632b4a818e5b26c21ed48768e9b216a44140989463a18a405ab9dd73b23b95fb65548b191f262a54bf656eb847604cc8a5c0812d713e367c68a94ad7306f425896b8afbb247423397dc9bbb37748a550b5995632b48c987bd21695feebfd891ea26744ccb7550f58ffe43d2830d0652511640e48e83a932055feebfd891720c213cc490866711a246ac9729463103e2464be998672ce654f4b54567392365fec1b0891720c213cc490866711a246aca3189192fa605a448e814508b2207440f80af294655dcb3992ecb0cf)))) (q (q (ReplayFast.packedGroup 6 0x4f4ab052cd81064b3407282431f0146e648a88850c8646e2a96d1992a595da62f0891b11161fa437d984f2ed13a0648a8b191d0151963a19068aeeb2df448b977528c9510ea21891ab24b649448d539f92362cb4926939f31b65da2835c91b273e62ac46c906aa6cf245429b864126ce613a9e2d7892ab9648e221813332464e62a31c9150bfa464c9e385370c8204c488283f728c54056a729014b09f613c48a52eda6b25a5c87e8fbd2c26327c7b58fe925d95b9e5969335270a4a14b738f2b01064f1288ec80522394e0e8668b2d28be4e0a729ce5331ad4ff655492bf165a4fc49c1d38327fa5af2976d3a924c634f4b68902c9c07380c48f5537b03e42d2701c4571c05613e29b984ea8871fa4a2157438fd2158c3c5535191c21fa437d9350a87f5004a1f9660a16f500485b9660a3cf0b9c8f353bb83ea63aac81d1371e5e420abbad2bf165a245458c91812f125af2990d16f23e5455e8ab94c6a61724843a7930aac9b618cbab590faf0a3114afb5063834a3c62a61c28d295d48f68bf93232c813df67688f7cabcb37947fb912d2bc957d6b648e67a25a583a83ec8eb20f9607e7b598152a524ea274dcd3d2a524b22b9dcc9f24ea43f47a195192aa25c14b845749ac263daaa94d5291a2149b67a7926ca4c3582c93654a3a80e582ab60cee12c15557680694652aba5b02896cde523425892b87cc9726fd4d669b8972522de4d629bfd6e52e4a327cac651eda3da4dfa8d4c80323515dde1bd80b92eed52ae9c094aaabc75a5cb724de3a0ca61c4bf78cab195a540c6f194d2a78b04ccb5c55afb05e5122922d16f2511622ec5587c52509502681a8d252751447e88f899d1ecd4eceb09929930ce40b485a8f6b302a34ec9d9940927513cd6ac58e08a87f37947fb943eae133dacbae9708a6b3320cb6451d3a7526052a3ecd3d228544ee64b965aa5574034955513d9ed642d2b2acb672ca95176bd5945d187644f292bcdd11baa495aa03d269280e4332770d2bf2d9a3b82935d26b1a3644ea933cd4324cd5f4e6a197d2a0e7350c83958159a8660528a1cd43228557766a09266aebb3504be94f6b9a8260527c2cf851ed54a2e68d8d2ca5973464965558598765612c33cd4930cd4a766a4929ca4c7352493157c1af824a2ab2dd65b25154196832928aa50f5f049435629acb64a1a944d65b2511494e9299628adaf5b5cb145661acc25d727ded66119195b96b728c8ca72b4b948e6500f84861a6a81bd03712295956b2a900e9bbb377449051719b9e45c2787d6551e1d37b66f689189c7f38fc48d590d9bb264328aad155123d566eacd8920a2a31ad48a852f791de4bdab45d68b124145068a0967aa487490c55493e924a53a467489394acab44ccb2a4e0d918a239c46158a7828a119cc535679acf2246a9eec88b2ac5626648d891522421ad42fe989927b9469649088c511ce4692a8ec917011e54747068fbc9e6f24843b0881d2db14e4e9c98f36aff71e3c64b97faa2fb18fc321917ca26744cc8665163a2c64ae29d8cb2d249d3c3e78793b1283d47a649091e9234d5dde0279830a2ab115c1c793e6a72f24844778817119e1d1cb6c51e993a2468ac06cde530193f0616891caa707494c5c24fe9aa323fa4961521ba4364e0ab13d60f2c4e4ae27c5c91b072213347c58fc0ae6b3a9c8c9507b89e641ea79bcb851da1508ea118914a5874b0c79b5725ae4a49d2980d81d16354c3eabe8f1aa2a318f42ef85fd22a1626631e98989fdb3fb47ab52118ede4842c06d1a1301a549aa8dd51b123d566e27983972c9d618e22483cf07aa393c2048f189bbb409cc025117a1da445c78c4fb582ca3ed288bd7df2e31495e6ec864524ad3f268768fc91e31507e5b38b19283e4bf4ae94fd5a3423f52b7ecc3919164144b7e51bd9c8e46f2ae8c91f30565eea939c9211a22247c6a484f324e63304ae84ec59d8a247a8f8c91716fa4264b0d97289c0f381c78c4edba1723b6a762c4571d89427685596949bdb01246f6909ca1bf514c86f5037a06e47c4496568b918e5a2a978c561268d4d9662295f6a0ab4154490550196ce5a5c6f291a11e9a5894a804f65af0a37dc6f291a12c4a574ab0dcb2d2c355406a80924eacf359e478d51639bca3fdcb6252abaf924aac8b155cf8632573aaf3c5fd2bcd586e48a8b192302586a8a2d2dd22894f767e693dca2c308448b056759a8259d2b39cd1b2ce55c7e6558cad06660cecc6e500f922e403cb8f93fd283d5566a3d9299219e349aa94d0352a515d9e13d93caa01f519448b5737a77e3cea850c91b05ea4282866d269219948beb059430aceb51ecb3a56bf95524fa4a0f56a3ad463e3ac92c7432ed1501ea038f9caffb1d6c3af8f70a23b44748c157fb995a4dc27bed0fd227e4dc2c3cc32f066a24aac7ad2c11f1d45de8bb8743123e63d4402891930a261e448f91771232607448a98f5100a1d0cc288f7cb0f33fbc9729878b1eb247c8bb8743123260742308053122a63d448f91771232607448a97fb08865ba4c05805308c21d0c1cb8f7d2a226144058923f0962591472b823b02665ff4bef8f19324a0204b5f94feb1eb24847f78f8331ea4b9448e89172a9648bcb9b900f049e3fccc0982cb2ecd49ce6889272b0232454c0888871ead430649088e731e9568636886a0a38b02bc8e25177a2ee) (q (ReplayFast.packedGroup 6 0x21dc20a8fd71f8645247f380b12fe1575648c8c832baa55ec748958122221b3436896fd1a4a5c6498a56fd974e45dc59686cd15524afc91796ef190626dc48c93172f9a2a54aea93e916fa4ff47688e912af630c4bf796cd2c56553c1cb8d111982560436891112e3250aca6898712a564dc487e96132ab254f4c33902d216a3dac69c8d3b10f6105462296fca9a3344498b8cc1195632b4a8187bf2e265664622913f20ca54ac94a9867205a42d47b5961321fa4d6461893b6ae33110cabd84af072e60acc9688ef0eb657446e494db2646462cc0b8fb304ee4bd4ada91bb310a04bcb8c94d126d60b44bc993d12f655756748891922224c5c6608d1122ee1b3455496cd174e4afcb158b2d245e5bbcbba954f136e1b2436797a5122a1ab4bc698712a565f34aea96ed23ae349481a8c312fde56bcb3ed371193e59f28ebd58530e23114a9b578d922a32ac65691930f6a1ef49b38537111e40dab14d40d2c51396e9b890fd2c263dac85a902d2eba4a54a95940d2275421e6558cad2a066274a718eeb0f6a1ee43df87bd1e62224c4358883210e3c6ca36892b1cb63ca4bc681b1009200dc8eb542b9b9250aa748d11120863cfc8268919262e592c64b91770d9a2aa495f8b2d136e246498b97cd152a2e9c8888f3f2086413474893e916fa4ff4768922f2dde5b34b1598f1188a43bcabd8e1f290e433c66095810da2615436786c9190644fc98a90651a4a08ec0de81331862385c10682132a4e617cc4e90491dd5592e3f487430df62384c48918321565d0e7b087912e856156277845d30a94c5698a82f71f664c8cb254e91922a3a44bf94e81965a3a0286dd0db05ee1254aa950db899a436cb11940aa223444468892b71982565448d916f1902325c5d39177165a1b3455492bf245e5bbcb66962b31e261c4a958c4516fa26dc9f497cd152a4ff47be959512324d7c7f98fc3123a115c1d184cd0d9a1b44c15984d27ce3724158918b29ba5f8ac26c91b0fd22454bd294ad309a4cc479290149efb3df4c115595ab0224648888c9726be344495b8cc1123a45dc4db93e92f9a565448e8457074660ac92695d130b24f9a926cba722ee2cb43668aa9257e48bcb7796cd2c5630c4a2c8a95192e247481a935f1a22349c5be891516325e94bba96ed230249349e390511d8660bc943943f2a564a5462292ecab2b5654abd95bf262a0bdc2459553aaa63ecaacaccc1174e2cb43668aa9257e48bcb7796cd2c565e94bba96ed278e4144aa79585250e54acc1190fd26e2500462296ceb0b30ac499151d7a3ae483e9e4920eab7f5604abd891d07461334c7981c72c464be47d994c327a6627cb70964f2b7e0c7418b8fc303d20c4cb84939129ee616478c51119c3e4adc660891d1232349c5d39177165a1b3455492bf245e5bbcb66962b0d9e1b244db8c97188a63c48888919123a5654abd8f34ab2b56545d39177165a1b3455492bf245e5bbcb66962b31e2311464b92b71982349c4db89152f4a4f64a1197752dda14dcbd796cf232658a4a9b8c8326a2569ca10940126b243f47a1929530ce40b485a8f6b2e0a546464f96e518625a5a888c91b1902615c888984b22de1fa43a186fb11c25b4c54a98712bd258449f887ab0f525e84c458e011106534cc2e8dff1862617a6ffc74308ae0e8c333982b27ce6444c2885a50f1e37fabe6d5452f9a1c74b975537ad9e37dc8fb9735193e43f4a8c9536ab2b560495b891d1232115c1d184cd0da260acc82959521de4f9c158962323164c8c86394510286486c85e94c127f65cb490b8181030a0b3415f9928ab2b1d6c3338e1f0d9226dc48a8e9111161784a56985d0b46188432192dd1bfe565498890190e361e5c92053159ee24c54a05d53f25f14ade48e891908ae0e8c26686cd0da20dec05791c52fa24052a3ed75d275251f2c8ac4f32bc24f32c82c25332093906bae947da8fa3902a67c243299d5f5686c97d53229379e49086671bce4adc97d585b9242199c6f3985b256f168ca56514ba2ee2cb45d392b9167e4e14a38817902ee452ac2fd7ef30bd3b6e9b88c9f289249ca74ece9d1d32041cad890670da23b6ac2fd3b726e25b2487e8c9f30bd533687e9822a4ef54f493b5823923a349c81a9822a893482c64b8c9ea2c75b248b19448b0bf5464c2f4df1a6e25322b68d29524165b42c0dd449276559f687e95192cf94ece8f990fd1e864ecca94973aacfb4a5cb3e585f9e865c14b3ed55124ed5326a9590fd30474a54b68d61324ef619c93b56a5ae0a5a92a9bcf432e0a4a64c3395372059498e93196d0a7c35464b52cf6b2752498cb5250739ed641ccb52cd3d2da35b448165649ac925a9497c5653a1fa584c93bcf6b1c8342d48164fa3a52e54f4c338fa3216a3dacc0a8d391c824ea2c8ac6d12b615bae8bb8b2d27d22aa45d39335270a5baca3858cf988a4eda9d9d37121fa584c9d99299193e619cb64902d23423a9c85a93ef1ed53a1685c8e84ae2b4924ad657098162165ca1e530b8cce57549855559993e5cec8679272a7674eccb098d392ab25c228fbcc312b5d5ffe1df91deaf5b5eb404897feb07f24741fb983eb1af4c1c48d4fcb922a19047e59366a90b1b347b7911f290964062fe86cd32015cd69b8973526b14c1e7db93069f0353049d55561889e117416882cf2be14eae48e93ab238e) (ReplayFast.packedGroup 6 0x605e5d393e9155245dc5968a9529464c2c96a8b1b24a65bbc93e95812af643ac2d185a520865da4bd78e192a9e02c4aed992d285613bc98a8d25095e34448d48f711982325c87797671e42551c8c58fb3302e627c097936120223c643a18c312b62320cbf7824b3206396abb3c443095e1694ac0957b21d6520c82691711e46551c991923702525d9abb4d6eb04f6591286dc91924fa55ec79a891ca62b4c54c1590da9fe30d9c1878ff09ee34c5c48c5043a0865ada93ed177122a17f498586ad0d42198c33290ab0cce587c596927d2f4a2e9c64b89191ee2246c64087432ed234447c5967d22ee2e9c596927d122a17f498586ad0d42587c33386630cca42ac64b89191ee23e2c8d482b309e6246c3a187e9122a17f435686a10cc65e9490c92b3209a1bb4c92567da2ee24545d385fd0d5a1a8433186652156645c554977522de2cb458c8f9f2302632c91796ef24fa1fa4c7898710e861f8491f8667243259f4058904d1d3a5a52c92d76b324a60447fa86411f9619dc7558f2c9f1724542fe97a512361d0cbb48d1122de1fa46408b2d16323e7c8c098cb245e5bbc48e8f8b1982645c62298f1155261c4bba952b227e4dc487e98229f17115c1cb82b309e63e2ca8793669ee34c2c48a85fd0d5a1a843318f710eb254da7b8cf7122ee24542fe930b0d5a1a84332866324321694b5b8d11165a49f45d38b191f3e4604c65922f2dde246498b97cd27d22df480597ed2a9e5bb4ac2904d01625e948d4978d0cce330464b90ab23ae320c3f492b30dda5a543f08c45247e1ffcb6797f11d3a396c69288511092214c42c93790c7240e47578f072f425714b5092070cf21e2a8ebd177122a17f498586ad0d42199433192190b4a5adc6888b2d24fa2e9c58c8f9f2302632c91796ef12324c5cbe693e916fa402cbf6954f2dda5e948d4978d2c3e199c6608c9723ae61c4692952b31e630c4bf795af1db554de826869cafcf5b3cbf84e9da97e34ecb8896db108a3a72bc6c91523265e347fa86410cee3f1475597e69ee324542fe930b0d5a1a84b0f866712324c5c64b8b7d2f4a4fa45d3891d1a4e4d7c7f990351ee24f1c8288fc30d3a402cbe680b12fda45dc596927d174e245458c8f9f2302632c91796ef2a9e17f4be686ad20165bb4ac29287198254dc6418309061a311407296cf23325fc49ec8d111cb554de66097a5188a54da985cc97261658441cb8d111d22246c3a1916f0fd2320448c9111174e45dc59686cd15524afc91796ef2d9a58ac5be89b727d25e7466097cd188a63c454a987127fa54ac768913f26e243f496d962722ee444448c8e9112361fa43a19611072e4c2cbce92db198245bc5d38b2d0d9a2aa495f922f2dde311464089b72f9a2a549f48b7d27fa3b4489f937121fa3444b66962b31e261c4a9592b32e6651ecc33902d216a3dac94b9519193e30c4a21562796365eec9398c9f23ee4ae4b13938f273d5eee58d97bb22964154692514bac2654f4c33902d216a3dacc0a8d391a764ea42099519229647dc64f544392361d0c64093b72d924f7c7c498db2ed54b6e48d8667305664b447788d3118652b4a8894191fbe4b6c9f3579d872e3a4448d86d11232615488889b70d9a0acc279837b015e4714b8b991527ce4f34ad8977f2f3a113c1ae97ad2646621c78c8f2928865d8c48d87430fd2199cc9688ef118652b4abe92db1fbd5d8eb2784a52bf651b411c82172ec54c2e748891b22de32048bb86cd15525b345d392bf2c562cb491796ef2eea553cc389111122a1ab498597a52c220e5c68887430fd2246436786c9136e4accc08976b28a65ef469290352cfa13ccc51933d1f2d5ef648a8e9112364acc8b78c8122ee1b3455496cd174e4afcb158b2d245e5bbcbba954f30e24444356930b123226dcbde8e9112361d0c8bb86cf0d92245435689b725666044bb586ed22de32043668aa92d9a2e9c95f962b165a48bcb7797752a9e61c4888930b2c22344448c86d106f602bc8e295b12db63a943f485970ad65a0ca8595d9021e5d92bdeccc12f9a5ccc62296ed227e47dcb9d567da2de3304be6952b188a5bb489f91f72cf93e5e22b8397056613cc7cb950f25f24d9c7c54ea5adda47dc64f96d126e24d26622913eada34a44b6856119d22246c3a187e9222245dc36786c9136e410c79f8e1f30ae612c37d88e1209a5adc85598b32c224d24bd08fcd1126220c2f586371d4a5ef2748cc971232560474897152af630c498b95d5188a1d0c1cb9111136e4fa4be696c5072e60acc9695d1295a544499193e704ee5edab62ca9528564c54b628ba722ee2cb43668aa9257e48bcb778b7d27fa3b44bd793b7280237948d0823b0266021cb5c56c59a4a3304688916f174e45dc59686cd15524afc91796ef188a26dcbe68a9527d22df49fe8ed12f5e5b34b1598f12c5254ac9b88e5b21fa34e469d955910f2104c43d84152d8a4144b9992b316364ae4b6796e518625a5ab99d7330d9e1b2436686d11f124522b8ac919262e33047488d112baa45bc5d39177165a1b3455492bf245e5bbc62297752f5e5b34b1598f12c5254ac88889150d5a4c2cbd286cf0d9226dc36897cd25665bb4c0896cf22925fc49b88e5b21fa3494a3d84cd30ce30c481690b51ed64a5ca8c8c9f1f7a5a5cb8a9050afe330c4b3051498e8634e469d97330826))) (q (ReplayFast.packedGroup 6 0x50f48b2941aa67f514ca6b5779815e0d840714fbba7d2580c5549655266a612e8bb8b2c9d37496cbc48a95304e2aa2c95c4b13255649e64f9254ab6b247cc1595b49c4f389cc934e4f9df6393cb225815a516605474d92629f1b021c12084bd03c1418e0d390629d433a7c7509678a9a70e5cba3559b8962566aa3ed61328f95326bc296c929914f86b0993e0aeeb245458c8f9f31ca17f48c08b2d174e5dd4a698aa91f1a496aa04cf6b28126052985d4dd2bb549f693e89169ee35614bc2982f2b5e532689d9725299149f693e891ea2b30e5c366982b2462456293ed27d1ee2246c3f48743072e110c98586070bfa612c870871b21564c947dd904d1ec25de47fe8791267d612e98585fd0c0e182cc2583971ee2246c3a187e924fa246491884f30fb24134376976b0f6208ec258950532454c2e985927d1ee20e5c75692190b4a1c6caf584432f7d3ab67568d251ee2246cb8b98612f9a2a5470c93e922ee2cb455492bf261648642d280b120f61fa43a1984b072e49f448c92db188a33042218d1122de32045d387e1247e4b5464b97bf2bd62df491796950dda4ff4b77976b1da263c43d787ab227e61c494293712a5643f4aac961323ee54f495c9867163640b474e913ca5ab3dc448d87e92e2e1d0c3f087ff247e3ab469298612f9a2a5470c93e922ee2cb455492bf261648642d280b120f6612c1cb927d12324b6c6228cc11a2245bc6408ba7192e4b54af58b7d245e5a549fe96ef1da263c489f987126e254ac87e97bb2c263a7493b52d5ad8231148d4891b0e8645bc3f48c81174e1a8496a95a90d622c6c89b938f24a64cd4b7797af227e63c4b148df0a71f4e3c8354eada61648642d285a322ee41ec7b8891b23523ab438d87cd215657ac2f686a12b521ac4bd0930b0d423dc483d891b0e861fa4b83987b10ae214c3d34eada61649f47b8984b20f62464b8b891b0fd21d0c1cb92db30c2486405885a520aa13bc22b84432dbe3ab4af597beaf433d5cbd097829d5b52fc48d87430fd245dcb4a86ed10b22144bb598d10c6618e43d787ab20ce3ab4b3598250216041c0868f19222e48a4afd57bf92361d0c35097bf21b61a1c96b5717a4fa24641cb84f3015e0acc1bd9717322a3724c4293e7245a113c1ae9177261649f483d8919312e0e5c90c969f0b461694c96964f094a57eca36824b20ce5eb485c94af1fd64d3283dcf71123641ec6228cc1309624649af8ff31f86325c688916f190249f498593e922ee2cb45d398612f9a2aa454a92bf2d824fc470c96eb243202c448e8457099a110c1cb891b0e8645dc333982b1f5a5744ad495b51b92588cc28918b247e200ca5f9067202a42e416693c300ee4fec23f8e2f1e7a0f3c9a0863aadd75bac58d94312f165332b75d177165a2aa4b608ba724a65baca66d6ef2a9e44fcc38937129994d06a2997a12ed541ee48e891920f649f2c25cf7112361d0c37d976b0f62612c3f4927d12324d0430486072d6e42ac48e84cd0746115c83d99170fc248fcb2580b1297e541480a53419ee24c2c48d87430fd24d0486dc67f0d0a1a82c8ac35332293dc6ac0927d27d245dc5968ba7192e3dc466090db0c16182430385fd16362464abd90eb21de4c5491895d1123a349495d8aa92d823114b418a9524a65da4a068f7121b6182430589192b0249f4abd90eb21de5a0cbb3923f0c0e4aecae88443095e520c2fe930b0fd25edc30595812af643ac257860701621a4c82694bf2c923c8caa392372c8209ec18c8e0aaf6f5444c488fbb0e365edcaf5827b04ee0c7c18a830b25e6551c97c91070252591c0f993912795503670c96ef2a9e320c6889769227e5ebc832952b281a34446558cad2a061efcacc971318624a549db986726b2594aa06d3711cb643f469c8d3b2ab221ec20a9051281a5b22b41d5450b2e1c6cb415767a1b6181c7b88609123249f487785fd2906460c2cb85a3215608ecbb350efab0249f448c957b22ee436c2fe8b1b0c0e1824a418f711982325c877930b27d22cb45d38e1f1e6a46a4a4390cf1e7e5adc82695eb300e410c40297431552311464192bf24c248bcb77927931e250ac27796830d3e4bcc54a86a7210e61c498a96e71a4a44fcb9d8c3127d245dc5968ba7276e2df48b1542bab0255ec8759230a087436c3048f351e7e181c82694831ee2460a79ad27d123255ec79a891ca99b54aca66589784a6625aba1c9cb0df62384ba150dbab0249f448c957b21d63dc498597cd24325a7c05885a30b4a436cc969043095e50ac2779817247e52fc80b961f2bd63c8caa39323324248dcb20827b1c163c6418395b103fa441a80bd30b243202c4b4f94bf088612bcac0957b21d61a8496a8243202e0bdc158989f04ee3ad497a95bb1f864b44833817d1f81405e22184af2b0255ec87590ef2a8e4c8c97c92370252590413d901723a246347058f191cd203547f85817a4fa2464abd958121d64c2c90c90db325a45dc2d185a520864c5469284af165a5a7c7b897cd152a38648668aa91982325c9f48ba7188a605cb0f86632bd62df4917948321563c8c38193832dde1f848b8954726463b44c7887e9246e5904641945304f63d3489f8c3131aa404483294d11e4a5d54c2f5817988a49f448c930b2432436c2d185a520865a7c7b897cd0d4256a412186b1302e42ac790903f2a8d) (q (ReplayFast.packedGroup 6 0x50e48d1954b23564b94799891d2b8200dc01a893f1c2213b41aa84f1069202bcba5958b1e2a5bc43ad97a912324b64a8356f1aed65bc48a6943d1f022462b78c91d015e488c81f84432de23c647a292ad27565faaa1cd5c1006e00d449f96051c220d3c1aa83491daa24843ad80af098650e426189212f2a41d446888d31236110ca89891d2386208c410904d0d0e4642a1cd74b287237546eb810701025dacab897092f524b9c880919d2fa23c8cb8b543989863b5449094390b46169497d891d2a625be47cc914d2b22246c96b8f18a87346448df84c31daa24843ad84432bda04cc48d98350fd2233c044943923ea5be491187af123a3c6497d8f290c124d1a96bc12d2b114d1eabe9346a467110c0979233098659341ea523388863ccc48e9233217e514c96b55c1ac0a3844276834f09e20d2476a8921015e08ecae0941d011245349118443026646fc7a8875b021250549738df5277a1ad48ea4f519e32618cb5a8f51039a2474aa595aca5cf1684973948b3135618e9cc8133088608ecae08f1930c638acbab819323aa505430597caa83b08ecae089210eb6539c06f941d01d2575c9de89191f02130c09998349f033ccc8d591a3123a4b94aa58f80ac0b3844276834f06aa13c41a48ed512421d6c05795412c3e199c336866f04765d2cb0291472abe3b54708834909e20d541a784ed228e2484057875b2c3e199c336866f2e9658148a6944109864d1448c54419242021c48d87e9229a488c044866f0cda1d6c05794410b4a1824abe93e72ede3f3aaafd4e701be557c78c891924465644abd8f09123a562ca9894a72f215dbebb79414a28f2484333823b0cde19b4b0f875b015e466401b91470112021c8a680c51236488cb5487e930ee419c26190b929ae51042d287e9124219b433790ab0cce587c3ad89192f9a4ccc7729534a28f2484333974b015e1d6cb0f866d0cde58140998037006a08ecaaf81dd03ca3c64261820d24463c2448e958b2a62451c78a8289238e2462b02c23b2156041cb0280812b825dac0939709233200d43f98f150fc63c8c402965926654f9e490866f0cda199cb0f922304761d6c2cb87ed12324d149f384c320963c64b0b97cd2a6a506c7948fdf0dea4c3aa91c91d2982548c9f1813d2161384670898d7123159b6aa0915512395e4622b891b0476233c3ad86fb2c661ec4a8295410fda5e44b36941b2f5216bc336955f21565aa48e28f910e69635eaa091551239384648b8ed512421d6caa088ef123255ec7d3961f260e38449a284432729384687f8e1131ad4d16333823b0cde19b4b0f9223241a61dc9f3891aa60f24847d38667047619bc336961f2af623bc3ad954102d64c1c48d912524464f9cc3b84c32aae20847ef904d2c0e246c305823b2c2e3c640448f290fd255f47e753e7ad5247127d3d57b06f62484477875b015e55047d391a331864b94411882109864f9c9a28dc9209a110c918844f08ba4c1c996973d246a246c36891c52a6656dcad8969b323a4e6486a98771e325d5c7159101081e470471c95829dab645493e891709e655040578ed52ae6636cbbf8918b0d761ac9b958db8e8649f40de823b09e655043fa8343072e110c9cd84b12c1252e4c6d932503de07d4063941b26de03faab9d74b037a13cc48c957b2a113b56057823b12363b541b09572aa830acc48c53e39ea25be2c25c0b5309545feb0f81bd1e653b5648d83611da93f8e7f1872e9e133c2449055238212041ca9184b72df1488e9118ff31231488e911917f27c62462911c44302665a6c7279223323a248426184bf096e246cb5a87430cda19bc8558919056655049f18f832c32101c72495351fbe20841bd95ab0b4a401422e9327217251b498f9333265246649fb90e926460d14c435395a72a555a7c1c9190476393c490991d097e246c3a18f832d6a587c3f484c328a6506c8ba82750cde19b425b84432a824c8cc908fab03d607cc9139535056642acb4d8821272a45ec9a7834f089e5d42c8ec443026664749cc55419fe64f8c8bf8e4f12421d6caa08f832e72246aaa0cff327c645fc72789210eb623bc059807b03763c7c22182b302665a6cb7998431236623425b95570fd219b47ef882121565aa42d28fb101225d2c1a283552a8246ec999844f1d0945fe972839722fe24840dd88ef0eb65c0484453e385664cf49f157cd9fe62474221823b2c0e5f34b0b92ad0986515aacfcfcd2b3e3c6aabccaa927d244ca9a7d34f2af246649fb4e4da2ea076c261961f234563eec7d93ecab2356447268eeea0fb225483e522f9c9a518296ac75b12413c263ad8f08a5b760047e1571b96ce5c6aacec1bd122d4d3e9a79578a3f71ea44008fe6aa0312c4bc48b67122e2df4b81902b2a015c6eb6495e523ed3d561cb82b31ea94c2698493bf1e3617acb8d5025a04a2a52b89c91b2e263d343d78ecb23f6130cace507ba01a486270cc917099a56b2be6cff330ed38464908e111e113efe48b909916fa2d9cb669293315a3efab8bd3272cb95efe9c08eb2a78b3e4c59691812789442626188d322113efe7c98fbeabd7246c13b8ea8a4334bf4be452ab96ce5b3494992bf28622cb448a8b1923025e24955584b857a05cc9ed56bd9f3a4d5cb5e8b673096496a756d81d16595dae040810701c54fde48a844327ed459648e838f2de2) (ReplayFast.packedGroup 6 0x585cbdc915d2201469e48e810729824eac48c587b8b42471448c5829837260a2bcbd7971e2e1764c3d55e18fa6645448a95e11242468c8d391e925ca4cd42d185a51fbe572ca14981d123150a61ac834f06aa13c41a4891d08b216842cb969b09861f543e580b1322a245448d8ea9010e50a413d91eb1fc639bc7fc843d0e5e4664a0a8109020e51b47389812ab974cd405895cb266a645448a981d1231572eae5817102e648b2ae5d5cb12313f8e26181710c1605cc2108fe31cca090c7e195a129fe03f4702804728953f8e2618361010e505c7db8def289650a48628fe2a45b246c1b08fb712320acc9165335a66a2462bd5c91523022cb458c85a10b2e2aa454a93e92f5550a6a29877b25d540269db971aa66b16849f495e1266a40248e28916a01302c4af089210fa6468c26191e90b2e16842d191a70b4a3f7c1b0891d06f6645448a85fd25ca1f543e587d1122e3fcca6790ed28963c648e390c51e524024a34942928a65efa99ac7d323d2168c8d389210b4a3f7c48e9035322a2c642d08aa9122a46045968ba70b2e2a5499a8f9f31ca582ca1896ef2dda5614618982f2cc2349c9308f9b28b2344448d8c81248a56bc9909291252a4a7481692651ed6584cb2f8c97193d597e8b7920aa99f505ca6797d0abc3645448a84f312324c5c48d981d2bc2168448c9317123645bc61899151632165c48a8a9515523e7c93e8b6725264fa492996bf24322e9ca0f8ec3190231149db965f303a2cb4b7695af264246047d08f9b2a9e49141bd82b30b4a168c27987d30faa1f2c3e880b1325a325c64f920b1e86245c84c91c526720bec17e95ef0da25f445be969d31ea41fc2d285a30bda17ac82696b70dda1c0cb4a8d1127021e9c9728fa32a1e3aca83fd783262641fcb5b55ef992e245448c891b303a57bc2fe9181165a165c54a85a115522e9c58c86a10d521adc5be969d31ea45f42f685eb13624134376870326f24e04757955aa2fb2464c0e85fd22fa1e9ca348703209a3c84a5291031a223e8aaf0cd27123a246c8b78c31163216842cb8a9515523e7c93e8b6725264fa492996bf24322e9ca0f8ec3190231149db965f165a5bb4ad793211f423e6caa792450b4a168c64b8c9f24163d0caf09035252a3d5cc7a97051ed6498c69e93a9228a3442af0c91d20aa245a8a2c8cf22893d5e48a9181174e30c458c9500af07344482a96db1a4a5b428bec7ab22fa5e0c7ab50978212425aaa0d705302b4a64c0a5255b1ee4952c7ac91b190245bcc7a4f5589e64c5c7aa891aaae30b949bc5211a4221e9a7f1c0871fc5522e336948aa3fb435411d91fd2ae16456c8a892109e655049e6991512420e5c25884f32bc2593c48b5915b22a47fc05798c91daa3ffc2219307069213c41a784ed122e59b47629919047604ccb79939711de488caf394e70112511c78c8f29287608ec05786d10d9a3a2407f810d018a064c70e81ad1c52443449597611cd950eea1d92232c3e45fcbb095b6a87761dc26196b52aae50ec75e866d10423f347ef9327209a55f2a23c23b015e00dca2381931bd660c2a73c1330476539c86a8e4cabcf08440408e4ca88f08ec01b8109288e579c87455b7898608ec05795b72796618ca29932b1fc246643e587d50e5d3b1648e966d2a823b1448c566d922e4c1c27684f1088659b4c64842b1d725ffca3b823b02665d2c9119323274e042408581071f864214b0f9522a74f47fcb36891728ee5d2c99187e91d72247476a8fff260e0d3cbff860b09da13c41a480af319255049d385971232524402497cd2c3e597491a9436a74f24749d390df22c951de9838429122e10ac75c91ff11a624743339477307e182cb4f99152c625e54bff84ed069e13c41a484432cda02bcc648ed51ffe52043ca943d123a110ca608fc323be55fc721932307a6461c0bd817d22bd50f607f943d0da20224996921f28755ffe75c891d260e10ac214816b122e59b4ba593231232530cbff95069d7364548ff90ff23fe59b448b98c9260e6464ba593230fd204cc11d842b0c1613b41a784f10692110c0578ed51ffe488c75c85a50e3a1f8c2dd8e8925a6587c842810121723d04acb937ca5a704cc05798c91daa3ffc969988d0da24e646f494372fa2593275cd8c923fe4c1c48b92232cda5d2c9918f230856182c276834f09e264540578ed51ffe409c91a8eb91d26601275cd0291e2e1b4475c8de9286e5f449195085821204347e198772c2e4214261808908124b64b0c5307922e246498388ef23fe64549cb98c9088655047d35307a60e2462744ce891d0e62d2983d54122aa2472b36d541319264541aa89172cda110c48c930711de3e9a983d54106aa455448e4fa79f4e4c1c9ca9344acdb0d54c8a91ff272e59b448c5915b22a13cc8ff80af2a82245cc6d977f123147fe48d91ff262e24628ffc91b23fe0d5417882f52a824c8c221920d237e473290fc5a30b4a4bec48e90c3243e382aa40c0af021252048c885a1238a24628ffd1ff06f624628ffc0af0476246c1b0808729ce47fc48b98c92a824f9427894392f2a5dac071960521a550e648d823b010e58bc48b50d38476488c81f90d31e31581633388d11f022462c64c75b015e1d7caa0892109e61d0c48d98c927c96436b0f95aca46748cc7e150d3a1a64404c864ed5922e3b54490875b2c0a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe479c950f1c32325c6418cc1016264b469392cd1e9a46cc1818c4519565a5ca8c92c12e0a53c4c0a51b3a4fa06f4ada891b209e12d448c82f91f5e3ce405892cd325a24542fe8e1930561334c8280870746115c72a8109297e37bca0a83770486090411b9199006646cc78a81352b8e3c840a194511cc641348ab9044a00f5454a6d92db02865314873905b0482077470a9076a1cf439c803828b0092389296dd4dd22d2440c16292daa59b5414083821106063d749664e55a7563c6472a9638aa2b61fca8a578b92325b8493e95b51236413c17c8faf037a12d479c89150bfa1d94ab455b5b0561334b70927d037a4264ada891516322464c0e8b2d18623e7cc7287470bfa55a454a925b2f161fa491a98cf27d246045d3963f16ce4a4ca1896ef1d865fc4c719459248a41ccc968d27188a45bcc828aa919822df49278fbd264243f47a191b721f64b148f095192a8146de5d396e124fa2d9cada8b191f3e4a4c48a8919303a6394a1896ef31c630c4a2c87470bfa55a48c08b2d0fd248d4b1f8a9524b65e2c76198cf2fe2491484c8aa9099a06f49f48b7d249e3ef49908cc121fa3d0c70c9073325a349c622916f1e9a4b148f095192ce6605287dc211011e3c9c48a85fd037a53e4a7d8ff721f64efcc3f8f5d225141ce622916f0e8e17f4ab49181174e49f43f492352c7e2aa454a91b116ce33048c18ef716fa38643ff88030d32416492786d11f7a5d7c9908f4d21fa4b147a1951923c259ccc0a8d2720e244dc688955120e5478664b9250a46b168477b9234ab6b49f4ac589192b6a64ac8c556e192320acc22b84cd074660acbcd80af06f6246c93e81bd09624e6cbeb9159238a5b847e8804f25b55b860a1982904223f2296dd2db20cd58f63d587ad30d54b7647788952cdd4566af09159291619bcb54586db0da5a9a839d2cb20e55b76b0f81bd12e206e40dd892131861d6c48e9389049e5b7405885a30b4a4b74a2284c32c7a50cc48c56dd837a24843ad961f318624749c48145049e5b740478459037606e448c918b00a64644b708e8b1e2a5374a57819b27b6478448a864523324cacc0e914d1116536c8db86cd123604d4c2994d531024c149d55433849e24740a2845922ee462c02996e11d163c54a57819b23c2245432291990bfa222ca199189236d622648a86b5311157c6b4c95f0b15f37948d0968cabc3245c2d095e0a247246c3d59122abc302c43e887d32bc2587c2cb987b315e12c48158c97072e13cc5d3991516323e7c5548f932ada4fa454a92532dde3e8493c941f2a9e1a5c34886950faa1f2c48a8919188a4c5c7aa91c506f6246c6408b2d26c24d24c3896ed26e247dc64f920b1e863fd4618891b192e13cc48a8dd71e5637947f996db2d2e64b497b98f51dfe5544692947d1a22222c37d934b2ac6567a7fad0d51f863c64c148f5d20ce3c9c7fa90b9009e62f48a758afb15e471448c58afb15e34449f48aa9322a165c54a95e1174e61eca0f8b191f3e3e4cab692532dde42645b397c312422df48a0960f2b0a16948138fa124f2553c3ea8ec106c230c448d8c810dda60bcb3095af22de408c83091f3123a349c9489035252a325c64f920b2c2657748168f6b24c93b062d295e11242409cc3d86970d22165c760961f0fa61f543e587d10162645448a93971fbe2474c60891b1e765f5cad684c32a9659a471f8ee51dd2437495495749e774e5cc8a891501621f443ea87d32bc2587c76085a50b2e1a4434b987b1242409c7ef891d3182246c3e58f191f863c9ca8294150f623cec48d86ff0dd24ee4454908e9e774efc79d91090dda62cac60d44f071e5784c3d90d52d36169449090271e46165cb0f80b13182021c25f97391e323f0c07198291e2a4b8ca828331067208dcb7f93c131ba472a7efd0d511de408c7ef87032aae5f5c8648fc3282a3cec320863d29554e5e2d295e11242409c3e987d50fa24e5c45488a52b22408c381945324223e1aac8cff312313e1ea138f870f4d4e5eaf085a51d821f4c9cb8ff312314e5e4908fdf2a6962be2d295e1124219b4c3d86970d22165c760961f0faa02c4c8a92dd315e4e5c48d959106c2630478490012a5a3fcc48c53978faa5784490866d0b4a3b0496e98af204e1a5c34885970fa61f2c0589915122a233c37993971e6e57fc48e89192a9651a43c994bd321a0acc8e291732b5655c4a96c9151e323f0c793952d28295646af085a5204e246c80080870cda564426195e130f65ce4c8a8915010e0d843ea866d0b4a3b0496e98af0d2e1a442cb961f016243540ef8f5d296e3c647e18f272e6e5052800d1c5123152deaf088a509863b042d290270cda1a5c34887d30faa1f44c8a8f29296e400477188371d6252aa800d00125ba3c8caff9469297a440aac8d5e1114a130c48d83611d824b743e987d50fa256441a9834b22363e1c7238e510f4e52f48d7511ba3de514caff94bd22354bee8138920b0f749f478255e1922e64542cb85a32bc2552c05889152d3616842d291bf30f64becc3d85a1237e165caf0954b01626454279927d037a4e6c25892f7068a0d2cbeb8ddb1f863fcc48c4ddb85fa0bec258941520ce376c7e88e3b1f0a60a402c90d51fe63db297dc92125f62474a2791a70bfa24647f994e508ae0dec78c906701025f54a9c9643009e1b4435082432ed6) (q (ReplayFast.packedGroup 6 0x534ea698920a0175b24b614f33924219bc3ab8f32b1d3433495f8a95155263a48055403a8063a6a8fdc57723f5409e3a385fd0d9a409c2a08fc50c86585435486b72e3a447c7b796e1275a23bcb378fcd1002424c49688552d155f46be8987f1d8d5b86b70891ead87325c8b796c2af8b51bcbe251eba47e0dec3ee522fa45e47aa712cfc31e3200cc0725905887a512aa70c4b1072e5384a4b56e1adc2245aa4bc91502d6648ab71c7f52dc6525c3ee56e1adc22474c828e25119e41c4c159915122a17f43368fa90eb664b498b89152d6e58ccabe888b0a625ab47e6531792324c5cc154e25923260ac98b891a9f5360ac48c99052dc224747468e951f524c5c48d582bb05624628fec1bd23fa3894a8a8914b05749f4258982b072e48c40de99052dc22474c96875b2352453479f918329b652e43ff9897122a42044459569213607748ba813502560f2c1068e0d0cde3bdc8138f131e3a246c7d994989c1b245440b90711c1a1a6c48d95c91e6246e4c7d8dfaa1372454121900f0d3a409c74785312065648e48a823b324564161cb982b123248c4c82875b096206f41cb96e1123a64b484d9645122a49d4040987f2a2a1a6c24394991ded49d693a8c31320a1d6cb70891d325a460c622927d072e426cb2293e925d22aa45d389152ad22a54a0f93b716ce5b349498b1928625bbcbd78fa11f36553cc15923f1232625c258902b198242646888d25304260a4c5d9181165a084421e844116fa54049238f4d216e4b1293ac3972136591448a982b320a1d6cb70891d325a460c91f8919312e4ba4258927d205606f47a6927508c2014c127981d26d2246c0488087231650d4c0092db1e323ebc17382eb279e51841b49832a4eb30c4c82875b2dc2311493e8397213659149f492e915522e9c48a9569152a507c9db8b672d9a4a4c58c94312dde5ebca008fa11f36553c66090991a223494596918116fa5404962d6e5258a49d487e961322763fa464b952b24a2605284dd90525d22aa4b66927d16ce4a4c7d08ba718623e6cc15875b2dc22474c969183247e2464c4b8c45096240ac84c81bd11de0e5c6888d252136392c7e1987716fa62b46e791a1009252fc17396ef312a3d1c05595f72736246423098211c76462cc07539ba57e4d5cae993b7273604acc14820d0426416c9e08241264255ba9cdd4010eb6460c93e8cc1096206f4a6e8c971f5e09dcb2d939b12363204a95916f0fd25b249b88ef7193e43f434c95192c2645ac94c81f52d4a43241de8d38a13712c4c82927d2056426c62c94531862641493e8b6725d22aa4b6692930eb65b8448e992d2306311448c923f096240ac84c8ba71b9e374c9c28049021252fc7a39841015638d478a8e3b02562cb495f943116fa5bbc9ab95f72ba64edcc1a94012dc264143ad8b7d096249f4c148e35188a4ba455496cd16ce4a4c7d08ba718623e6c9408cc121324fa41cb8d111a4a60ac0fa81f1192e3dcc9cd96652cb60a5c48a8b192a5644e4ab4963f274a2a54b4b937f06164944b7296131906649cc0a5835a2d61a6434e88af29ae60d284dd36118b230c45b392e915525b34949875b2dc22474c969183188a2464660909927d223bc1cb8d11174e34945be98ad2dde57dcc3b8dd71c9e09ec72196db122a2c6448d8c812ad24604a888a9521364a22990c0bd03b94a26b6692931f423e6c9408b2d257e4d5cae993b728024a24a9592952d924c8496290fd27c161de258902b037a2474c9691fd30ee3c6486a89150486403c7938f5d0d3a22d47799128b20b325c25881bd1a225b8448e992d174e349493e8b672056645448a8b191f3e4a4cc82848705e6246c640916f123231147aa8b2d230217f4a1898e32b6a4564a8a96ef2a9e44fcbd79629155247147a693712f125b6c9489703252a47dca248c9f2d4a63d46189696b20b49f45b3991516323e7c94989150eb612c48158c972d3642640de93e9072e3444b70891d174e3494c15939b279e132cc828b2d31ca46042fe943131c656d4b77954f16fa4d5c9fd916f12323114159979b2efe5ebcb14933b190230c41ae8f6530665e3c9db937101022a549488f4d24b65b24b818c9f2d2e5634c7a9613302a4a6492c96a51e722aa29fdc91b262e246279cd0692b3164167aa8918ae970bf4ba555b5b0762cb45d393c52aba2aa43668e9aae532c647c98b67165a5e24806972916fa3a02b70d6e125d256d448d904f05f206f448c8457099a0e8c70c99052316050c79c80b1325a485c9fd8fc3059a0b2c8334f39ab6a320cb70927d155206f448d904f1f5e12d417c89191e722c647df8b672d9a4a4c5d38f9331c642645be93572ba6553c64b891523025e2cbe1970326924194c828c312b5e5c9466090fd1e863864266918b028653141088f4d193e438454a85fd27d21d948c191671dfa200c62287f12d2e3fa48038243039e1a7498c86c9165a4944b3998151a4e44dcaa88f6b24c634f4965926b1a224f749e35007a4fa06f4ada891b010e58d2c82d5b519065b8493e8aa9037a246c8278faf096a0be448c8f3916323efc5b396cd25262e9c7c998e321322df49ab95d32a9e0e8cc158c97122a4604bc597c32e064d2483285fd1c321334c8280871982115c61895af2e4a327c87e8f43200e60ac1d1891908ae5b8493e81bd2b6a246c8278faf096a) (ReplayFast.packedGroup 6 0x32041a58d25087a5b44265927d096246a448a85fd30ae0f2488581ef2b6607d4797975128ca61acc1b56d19a22537cbf79371188a5b42b43c91922a6115c227845d24fa13cc48b96870da21b3481280af009e4ce47e8969b0962422cc1481f530d95a1e6f2927d16ce645458c8f9f25262e9c48a922f303a6394c7194312dde63c462282b3123a537cbd78edd0bfa325c6e98dd926c23cac2798f672d0e4094bcd90b9190218d489f937131a2247493e922f322a2454c0e85ed16ce2e9c58c8f9f31ca537c48b9181165a0acc64b87431ba637649b08f2b1bae13cc31193bf0c825194554979b2f123204b8191f7193e5e0c3f48f3f1d1e1becb3b5025922e06f427980af06f65a6c1cb95f0ada32e9cc778f9b250261c494892952da2619c64f8f6b2d92584c9db90fd29be499481255df899a0e8caef84ad1232375c6e9944f015e0dec02793ab2982419a96ed1990a720392a08cddd0d9a17f4a0886a90d6e4b749418fdd256a15048138fc5112618f47f69901212647ec427968b12594a5e68892972a7a5024c33500996ce5574804540796ce3d3c618940728624fc49648b6724da30c47a7943124f649fc688912d163255eca589644a25b2d9c6188aa91c7a4fa49db8e5b28025f9c896924aa2674fa48998ba729bd642625a99089fcf3f9cb9896009faf1d0c7eb87dcab6b4604ada539d81024e72912cc312bc5546e5d38b6729bd5d168b79744aff35fbc8304edd992e4a1a812cb191f3e245477094073196409455454ed922a53b47a6905130fe3b72a5cd6971f7a5b0aac3c1330476561ca5c4e41810239029d1d4f929f64e8c4a49832a76b093c0fa9368aa133f44a845025a04a4ed2878cc5b0e3e5c4abe3ce272f8d46166f291a123093ed68b79060a0173204805531b8162165ca0a5913922a644c98d51a38ed61de48d1531b922a45dc98d891b010e08ecb178916a637245498d8fb5122d4c6e98d8fcd0fd2245487897f921c2546c083808b2449546e98d891f122a5fe43f48fcd21c2546cb6f8e5708861164bcc92ad1232014cbef50f1922a247cbfc918b12314c6e8bb891509624c6cc9590f0a44b48943ec87e101625dc2878c9150266247cbfc93f91c6e43c2923cc9726e149d659696eca14746045be8ba716ce574ca6f96bd1f262a548518aa89bf74eccb648de523423d2a8e9cba718623e6aa94d3b72d92327ca8c928f2e0a617c94c952923a6619a9c9cba722ee4e4ac7dd0fd251e5d22b6cc85d10ae5b62798d7112a7a63fa706cc9f1fd142d6a009358aa2f50049ac90fca50f4a1cbe0916f2a2d4996c8a8cc0ae93344448e8d27206a5d2294ecc83192e4192a01c915163217f4a0154df922e2df4a6f5839a4b660e4bc45143a6ae51d2964d07b2bed40b682893c72d95620e48c90d520b6620a9c3d23f100a52faa58d4b132564e1a917c91b010e12d41798361245d56e6145846707ea56e2a3acba72ba559e68909678ad0f5194b434fd9923a3f6490bc91d099a050c90b51bd9ca246f27a5c1bd1e95383e48c8fc31c1e51d27c6d0d51f1a60ca909d32b0d3a587c9aec24326b947c648a8b191f3e63948c08b2d24b640348f84e3d95524fa4b7b51ad9236021c48c84613042462c96d91ad04ee38f490955a592320ac4ad24e418422076a7d4cfa92136468a945d28b1c8240b4a9492c92285577664194c8ae934a54ba452679c762deaba4d74930cd5f4eaa898ff9ed6619a873d23f21ce2462712c0ad1c49379e93e8de6b0b749f4c2d5775a2ee5dd2c3dd87b24fa63fab18d27d1e0a58c2bcad27d2f2a2482816d02d2fa6499abaed02d2eba5772c33d02d30ce4a72c34c7f330d1517e12185b301c53a8615990e10fb1556694796e12ab15b8e1b096e29d333a64750548ba9162482787cf0f28bd631626698c512415ad625896b512413b9e2668ee6b0ab094cc2a5893ac2a624a84fd92d213d436686c8920ad3306f4b709698a8d749f4a358920a95b52b44904fefa4fa3fba83dcb6720f56196a1898e330c9595658c93c4a8bf2cb4a2f9654a05b40b493296e12169534eb7094d2a04f409c49055f1adc257c2bc1d6e12f0551f6b70947ca5bb4b74490559badc2566a9d9d6e12765606eb70981a9c835b8472056d1adc25b4272dd6e11cb5617eb70985ea9935b84a644f71adc23dc283ed07d12415ceeb70973aa65f4cbc49057d3adc25f4ac33d6e130cd5d76b70975ca4e75b849395055adc241527ecd6e11fb15a46b709690a8ab51544905081a1022482906d20d124163ceb7098f2a227444c4905339adc24ce27f2d6e11fc9441eb709106a3eb47d4490514da29a24829bad37512416286b7098a0aa3f547c4905747adc25d1aab4d5691241524ea498920a36346c449056a9ad522482a84d6e12a113bfeb708efeaa4b5b84a9256afad5e2482b0ed6e12c39577eb7095deac9f5b84b274f0d9e1a2482974d2e91241422eb70908aa6875b849a152c7adc24b1aa6dd4db12413c4e7898920a98f531c49051f9a3f22482814d02912415046a088920a31f463c4905221adc24882854d0a912414876b70921ca137239c490589793a6248298bc81d124164b641089209f53231c490582b91962482838c8ed12413b1e33789209f9b1d3c490566f902e24829d6c8c912415c7640f8920ac2b208c4904e9b8cda24827edd6e11fb5))) (q (ReplayFast.packedGroup 6 0x8347f28ec32fde5c0cc0691191a4a246464b8edd305e54ac94a9734a17b325c58c8f9f2d2249f45b392931f426394a18927b0bfa46045968135123e0e5c6418d111982462c85e8e0320420edc69298891a722a5492d907b28b261c4a95929530ce3dacb0990fd26e247c4bf751199a7244641de93ed28c13ff63af927d2a1a3ff491f980129ba3ada8e5c2f905ee3a2c1cb8919231611848e55055986256bc641981d12314926924905512314b0e11d89150bfa08dc1208243301a43247ae8131225218f48285055a0aa4b0c5d3969124fa08ec58c8f9f16ce4a4c7d08c311f364874a3e96ef28b23114afb95e51236247c2778237048212c46888cc1122e2df484c902b21f65a5cb0790830476245412194a0a1072aa49f495811f263e9474094df152a1184c108053049e4edc06185970fe6462cc29837723d6420cbfe8d252bb94156af28c83188a30c493e823b1632245448b909921f65b2485193b6a1f749f4258902b2bca246c48f921d09de090487d52c3922e5794641891b188a247c90e84ef24fa0904258902b21f65a4493e8cc1258630c45d3823b163251f4b7795f71f3e2d9c9498fa11f36344494097851dba5c94a9590fd252d43ee7a693a306725412a3ed27d16ce3e7c9499430abcb3114618969124fa2d9c11d8b191f3e4a4c48f8915174e3444660981d22de6184596986515524604bc4965525563b0c9db8b7d2e06579492292472a5643f4a3e927d0962245c815921d123e08ec27782411e9a4e8c26390faa8fb5a5cb7292972d223304b615735ad223304b9a947ca43b5a4493e891f072e5d1c90e891b05f20bdc64190551a4a24743af8c97174e08ec58c8f9f16ce4a4c7d08c311f3624542588cc1282650c4b77945926ca4a9c69c8d3b1c4e21ec82893c71dba5e149b890fd188a537ca94536598624d92a09cf9f1f2663947ce8aa928262a5487093a0a54f311490e8c8320aa3494b488c97186208ec48a8ba71a2233046fb92a730e254ac94a98671ed6584c87e93712f0a3d946f28ff72472499a953d21d1236247c1cb9747174e25242588cab195a540c18192a728e2499cc7b95d2a4cf49f448f83972e8e487448d82f905ee08ec58c8ba716ce499cb48891f072e5d1c90e891b05f20bdc11d8b191f3e2454a64942f282638ec8708b7b2d7a5b8489a54c9974e49f45b398e529bd499e5548f932caa4d5ca179266ad7b2a54b5e4df7ad2233049db8df729923f5472d521da0aa349448e9691123e0e5c93e84b1243a552cba3875f192e30c45b3823b16323e7c9498915174e3444660981d22de639462298650bfa50c4b7795f71d4e41a440299170d9a3dbcc80985120de3ca47b3891729be623c9db94ed2802396a753d691123e49f46228c31174e2d9c11d8b191f3e4a4c48a981d31ca50c4b7795f720aa24748c09865165a45bc6928c971a22330455496552f1258a4806952b1d4e5a4448f839724fa31146188ba704762454c0e8b67155259549db8b191f3e4a4ca1896ef2bee4154ba3986522de349464b8237048212c46888cc106120c1448b902b30aa5a649d195052802396c84196db06ee479a753cc811eca5d1487e95292c2646847538f30abcb2d9ca0095e52cc1415682a8916a93b48fca4e51afa97e4352b48d691123d57d65b391411e1e4edcafa91f6a7272df49c94e539ca646bab48c919122e5a4448e84cd09e6422ab49c37b2d255a4648b96912b36130c48b927d037a577c91780af2e960decbda837b122e49f4ba5891b1bc25194c8a89152bbe5ba430586cd1ede566c2618743037a0acc6e2933d22a6442c108820f1d466404902954b279248842139168af6b5ed47e892211c2a442c86a81ef27753a8e75185df2611454e48b891b2bbe566c99e84c3056613cc1cb908b2d360f248a991ba9bc349f448b959b0986577c0de922f238a02bcba5837b21aa442c70a8fd11bc2419c8158fc29fa313cc7e892c6a2a7577c6f080b5122e132caa587432dd206f4c8a89150c1613cc8a9844f084e593c1a595f128ca447cc80559babbe246cb74891724fa06f4c8a8915056648bc27984b121165a6cacd84cb05fa0d5c1a5952f28a61bd437d933d2a1260a4c5d905b03ea435420e909731b24b82a97d27d122e577c305991512365ba4acd834b068a0d5c17e84f32116132cb4d84b125ee1fa43a181bd122a0acc917952f29ae3b2c3d593bf1ed262649ae98369ed34cf4a84982920b607d486a90970d9a4b84c808f6931b1577eaef891d09e6629448c55df872e577c48c528ba5324a2aaefd5df056613cc83b8e7d06f602bc48b91c508ba113c8e6922f0882566c84595f1009e3f44b2096891e3207f4ad855df837a245a73ec2b309e641dc8e68e7d2bbe246c8a984610d9a13cc918844325ee5c8c48a8f6f1ece41a4b4255df837a245a73ed691122d392e6188c45276d390e7218e4b308151f687e902d28f95956b2a8914a45f645448a922f1cfa577c4028f2b123a0e8cb43922f0e8657842798917037a485c7ec974b1fb644541a590771bc26002aefcf2b123a0e8cb438917037a577c7ec4f2b9e56245a970c5fd0d9a51949704f2b9e560acc48c4f2b9862374c93e81bd174e2d9cc8a8b191f3e4a4c48a98e528625bbc5968c972d0e48bc6ec93611bca3cac6eb84f32d360e5cb0e96db29a654948458eff2376) (q (ReplayFast.packedGroup 6 0x46046188cc1096a6284a8a8c97174e13a485196ef30ca386476193b71e9a42d476e90fd1e86580c54a87f331123a84c0f8f5cac075a4493e81bd1c323d345be904f05ee2e9c64b83a321324fa45548c3116ce3304b0197032d2e3ef464f8fe92aa2619c7b5967324a22cb471d95b91e8d607e82d90e6ae0b5c1494c981f30cd3d266f291a124fa43540de8c5b18b21cec9ef947f230a3d7448a8f4911165724a7e592b988a5b3ab22cc45227d399e7b29064adef2cb458c92ab2dee44faaaecb672aba4edcbf38e6721694afe95f93011f2551fe93e947f122a247c1cb964532564924a7093f91c6a38dc71c84431df6393c09984b1273a06f448b539da73a5f1cba39923006e10a48ea8df9291151feb48891f28fe246c48c981d24fa2d9c596926d268630c462293b722de32049248d1119822e9c7cd8f4b24fa2d9c5968f4f28613d2eb7794592fde5fe4ba2952b21fa4a5cb6196c91bca46847a58916a6874d0cb48947f30c2246a9a1caa9123e2464a3f891b303a4afc93e8b67174e537aa3fc08728fe4d0c48c547fa49249f40e0947ea6875a4493e8b672686247cc0e8b2d1e9e30c45d3839731ca370c6e3933d056e1d0c622965520424bdcb2a891f31ca4cf46e183971c054bde48e92f72a9a4f3458c941328626194b7795f71cb62d9ca6f4e5b9cb65214b768539249249f435a8f592b3a5362a42c7430bfa5212b2ad8e526865a4448f981d23022cb45d3927d16ce6184554957b16325e24b818d112d22330464b9343188a2e9c48f981d24fa2d9cc7298612af62aa4b2a8b2d1e9e61948b78c31255657dcb14952b276e13a4277969119824d0c61896612e8a43f4622927d010e49242588917252e06f481590f7274652e272dcc312d224d0c62293b72cc245bc64b927d010e49242588d11198224746928e5b1a7238b4af158e5a68663947d99343123e56ec04380ab21e6245aaddcf15231656ec81f953f192e34948b78c45280e06f448b5407ad22247c8629343303a17f48c08b2d072e49f40439249096233040ee8135076e2df4c448d39152a501aaddcba7186249f45b39343123e6074596926d1f363d3c55494312dde51647d99181072e12c478a918b207e09dca9f8b192caa56ecb0c891d1a4a5e247618c452e06578ac72d69130c1578e68896911982325c8b796292a564edcbf393711cb643f469d929710f65b0c82895e2a687245cb4893430b2e2a542d08aa924fa63948958b1927d22d9c924808722ea247c2588ecf220e2df47d292692af255b47d094312d7e486493c8c3128b22e9ca0f8e7329a613a427781dd190634446609099041a3f94b079119301a34947b84ecfa4925a4493e808709626394a3793432c6a3ecc76793611982325c97e8c9f2a3234442cb8a9524d21684abc956d1f422d9ca18912b16325afc90c92791862516464198712a564fa45548ba7283e5fbc9b890fd252d4bf65d393430b42165c93e8c3122564fa45548a95190649f4a0f95af16322d9c5be8fa525fa583ac72c1bd122d4d0e9a181bd122d4d0eb48927d0962247c9a18ba731ca1ad454a926916ce4a4c7d08c311f3644aca1896ef28b2320c924808722ea441cbe297ef253a3b0ca3796351a223304a868dcb1b8e09dca4c94ef31223d3464b90e127a62464622986f051a4edc6fb891d26b234e469d90fd10f64f1ca94550dad2249f448f9343174e639435a8a9524d22d9c9498fa118623e6ca1896ef28b2534c6418d1119825fbc94e952b2a1a5c9487e9749192e327c9398cab195a540c3df959928f6619c7b596131a4a3f9448b57c596323e745d3927d16ce537aa86c91f24fa4d0c9248087096251bcb1a8c3131ca1ad454a8c832b5e5434be28c8318624684b648c45276d5f1678c97c5267a5aeabe2c91f2d2249f4a6984e92492021c258946f225607748ba8397174e2d9c86a8f192f8a58945bd94ef207651e4b0783c706ce6244b0d97db2ce154366f296c9188a4eda9a1d69124fa2d9cc7286b5152a49a4949891f1906021c92484b11a2233043af82f705f2325c9a1848b2a1a2e9c895963528de3d3458c8fb3186251f48ec933d2dde2464622986515525f0cb5f918b2bee4fa4a6e8f0f2ca23d9476e93b726c24dc4a9596c921fa327c9395343a68606f448b534385f20bdc48f839724fa021c92484b103ba44acb1a946f268630c499e891923165374b289361123e0e5cc6690bcb1cb247c93e8087249212c4ace81dd225658d4a37813516323e7c61898e52b3a49f40439249096245d448f9735249249f404384b12b3a077448f963523960f1c21e844105f20bdc7458fb30ebe51bc8ba83971232462c230805123de1fd47fe98cca3df014448f8461072e5a4425891ef1cf650bc27791d9230648fcbad94dd1cbe5aaab9ad1072e6a180c30094832d2247648c1923f1232014c9da8916ae6b49f492480870962077409a912b0d3a18a489458e5965a63942fe91290c7a5cd417c8fb3267a4f1c92d969124fa021c92496351f660be417b875f096251bc8ba84ef09d25434a5091831232245c91f905b2316013ca6e90f7308255848b4525ba17a2462b9ad2492d2249f404384b103ba04d489591290c7a2c647cf8b6725263e84618943124f64604a379175123e320c6888cc129a6441c5d384ef09d239ccb7794a128b22aa448b94df2f12) (ReplayFast.packedGroup 6 0x5bbc618947f122a222c660891d1a4a3c9462295289e4b3744792891528fe49f46558cad278e1ee43df85df292a4c241219780b0ab6154b488cc130ae49f464b8b6716323e7c9499431174e5bbc618989119065fbc9db8fd521fa3e8493d9459253a12d48159691123e49f464b8c31276e624464198552d92327c6608b6716323e7c9499431174e5bbcbf78fd521fa3e8493d9459253a3d0c0de8e9328fe245444585fd2302133470c98e126c25464a948d27219e5544c338f6b2ce653c496096972e065f0c2cb92c330d140ae692902b26c254a2961c5d931116156c2b891f24fa12d40de8de52342435448c978130aa4b0a7ead3591faa4dc2c48cc312d2249f45b38b191f3e4a4c5549431123e615c5d396ef1d863e8493d9459192e021c25a93e9037a3a4ca3f8915111617f48c08cc122de1d0c48c8c45303a4edcb148b2d312242ac79085d93112613c54a92752fce491c87e8f432e765a4487089192b022e9c93e84b515524fa40de9099230230c45b38cc1247e1f345be969d1f7a5b0cb828d25099a115cc858e192a2a0bdc96d573ba30602c4b9d84cd3216382418492cd152a325cb48927d037a4264a3f8b6719822df470c969d1e9a38947de92511ba65b0cb3993ef2fa55ceeb48891f123260745968c4522de30c4a3f927d1982247469290cf2e7654047de5891922a5a4448f891928fe222c3f486fb1ea61d0c74998910fc202c491f94bf232a4c4c48a947f2d225adc2ec87430fd21f843ff88033122222c2fe97970d2244a4a7e86430c7e415c8f65195a4fa06f448e84cd0746115cc8598f3232a4052c2bcaa92132246cc2b891523022c647c9927d16ce247c48c981d165a5e248069474b0af5a4493e8b6716323e7c9498fa118622aa4a18927b122a246c48f8919303a4aaca2c8b2d188a51fc44587e90df63d4c8b7985719024fa484c8e930bfa460466093b72c8a5fe464b974521fa3d0cc0d8d27219e46a4b5b85d916fa622454a924b2b5e5b0caa898671ed659cca7884b125823d24b4b581b922a246cb48891f123260743f4874322de3204a3f888b0bfa30c493e8cc130364ecc6fd96c904863fdcab1967924e93a4eb48927d16ce2c647cf92931f4224548c08c31123e51fc7498e950eba447455493e912323114a18927b1d324544b48947f1d3224748678d2524fa245c0de8b6716323e7c949875d1d2a3a4c88e8aa91f2650c42d18c4512323c7c48a888b0bfa4604618891f198212d464b8ba729be5bbcc328b7d21163b0c9ab90e12a22462caa28c83296a5f0c7b28e6720125cecaf99563278d422e48b9691123e49f464b84b51d3234942d1875d2306246474a8e93223a61540de909916ce2c647cf92931f4230c4554943124f6311491f8f1f122a33045be8fbf28b257dc84584c729f23b748518b191f2649f4a8d50a3a76e42d487e8f432e0a2e9c851927d096a40ac0de8919123e11848e48053049e4ed4c2993692f02030404791aca1175a442d1875d230631146188b191d2a3a4c88e8aa924fa3e4c48b891f1d3224746928f1f122a17f4a8d93b721165a4493e81bd096a441c17b8ba7188a30c458c8aa91f7e57dc5b38f9f25263e84a18927b28b22df464b891930aa4264a3f891511163304274975b08c2113c2148e81216e583cb2d8e0d24fa12d40de905b05925e04a62910b1eba090c709901d30ea3c52706cc59216a5a5c87e8f431f7a3834b82575b89d249f40de84b5122a441c17b95151232615491f8aa92eb6416ca62910b1c36384c96d575b974e5a446228c31163249f47df95f716ce3e7c9498fa1286249eca2c8b7d192e12d484c891919823164bad949d28023b7485a8e8123fa43f4b078dd92d2e4d847de9558a2a3246c640916f0fd260748a88b2d25562a54a2c96f71c7a4184b768c31276e45bcb48947f1a4a330464b981aa9f3021ca7c94fb1bca46847c650a39d02583cb4b8fbd1c1961d68cc98749d335a4448f85a30eba460c48c891730aa49f40de947f122a222c2fe84cd0746115c74c947f2d221d74851891b0fd2454454a891523022c6474a8e93223a2aa47c9927d16ce168c8c18919123e60745969789201a3e7c9498fa1186250c493d92ab28b26244a88916f1902433c48b84cd037a426462293e91d1a17f46608b7d28ea5914bfc98a9248e56bc87e8f431eb63aec807972b2ebe43c4b4b95672aa2619c7b59673174e5a3a7add27d037a3864a3f891b0df61fa4c2b8919123e115c26687ff1006245444585fd1eb6573486e87af0f62130c46d9837277e541435495c921ce415c449920e9d33349c74c87f331123a848a88135096a6284885951509d2607a74cd6910b461d7448b84cd188a30c448a927d16ce2c647cf92931d2a3a4c88e8aa91f2650c48c097c320f657dc7d0927b28b206f42fe8cc11d3212d4a8a8c97174e546cb818e19276e5f9c7a6913b216a5a5c87e8f431f7a327c7f497049d335a4493e8b6716323e7c9498fa118621d7474a8e93223a2aa47c9943124f624548c097c320f6516454a8917188a24649f4891f28fe330448d8c8122de6074b7b9061165a38f49db8b7d3152325cc0d5151923624548a88e9922424bc2851d69128fe433c2d1875d2306246448f84570746245c2668e951d264474c2a927d037a42645b38b191f3e4a4ca188c45247e3c7c48a888b0bfa)))) (q (q (ReplayFast.packedGroup 6 0x33049748aa91f7e325cafb97852f824ba45548f9322ee2d9c5d394deaf834edc7ea90fd1a22612c66091a1186231148bb891f1cae2c649748aa91f7e57dc6e88b7d16ce245c84c92711f3e4a4cc56927b1b9e625448c8c97250e54ac7c997c1123a374cbcc981d1906349494b96132532619c7b58d391a7621ec8169143276d612ebe0891d3126247c6e98dcf2f322464c0e891b122e6084c2591c51f6e57ac7548f1528a63c7c9ff9492af835f042d08917123e6084974984b015e093c48c8dcd29b65d3cc7557c196fa45dc5b38917213249c4618891f1cae2c647cf9293315a49ecc108dd31b9e5e648d08dd1155204240238fbf1f26325ca2c92d52b4a48fc48c8c45303a536c1bd90532bee246c64180b10b2e3304bc297c122864edc7ea9415304224648c58459006637cc71d828d29115056a0a96e3312663eaad2c917123e419cad294dc9d931fd476453fdaaf22cb4a51943116fa450c9fe93b72f92402c9d890fd1e865c1291ec0812c0e561cb0f96b4a1f3440487c807b247a3c529b4d4db26d1504635a85fd0d393c06ae291b4ae1f5a5cab2cc8323ee5b3cb9295652e1e3c0293ed27d28213cce93e8f32adb349f4b6c50a9a4fa42a28d1d27d23453f7693e8fdc9f5349f47d45615a4fa5852784d27d1e113e0693e8f80a91749f4a454e4da4fa393283ed27d20f94cbe93e932ea34b49f48d24f37a4fa3cda8f4d27d23d1377693e8ddcad1749f4b455675a4fa59d2860d27d21815bfe93e96fea8ab49f4a2a5081a4fa4202906d27d2419444e93e9112a3eb49f48fa514da4fa45329bad27d26e9630e93e98c2b12749f4c49551fa4fa547abecd27d2fb139ae93e8e6aa2db49f48b6509fa4fa427ac39d27d30e546ae93e91aaaa6b49f4a9a5569a4fa55a286cd27d21b1524e93e9492a38749f48e151b1a4fa46c2b54d27d2d51511693e9444a1ff49f487f56afa4fa5abab1bd27d2c6d3c3693e8f0ca5d349f49744ef7a4fa3bdc49054dba4fa536a789d27d1e25531e93e94c6a3f349f48fc54ada4fa52b2814d27d2051463e93e918e9bbf49f46ef5125a4fa4492887d27d221d4bee93e92faa13749f484d5897a4fa625a98bd27d262d64b693e992cb1fb49f4c7e52d5a4fa4b52c15d27d305541c693e90709d8f49f47634fcda4fa3f32b37d27d2cdd4eb693e93acae3b49f4b8e522ba4fa48aa957d27d255d3a6e93e8e9a9e0b49f4782555da76e57dc64b955d2fd14ec648d8c812fde5d12805d00b12355fa664b8fd4a48b491494e4f019e865c128a1cb67122e2df484c9142ad5b24542fe8f292d5a52547808fc323325fa282acc3120aa4ec47de4f9d9f3a4c0486651b9a372485293ed27d2d22246c0438e93047658bc48b5691a4fa5a440438e93047658bc48b5691ad2249f45b3986115525b349498919286231147498c311982320494790fd122e46145d396ef2bee5e14ba2528fa51e3204b48927d16ce618455496cd25263e846188919286249ec6228e93122e46145d392812dde5e1c7da528fad22330494799111a4a5c147ca89172d2224647498ba724fa320448f986115524afc6228c3116ce4614b6494df276d3e56b488cc12d856446640969124fa2d9cc308aa92d9a4a4c7d08c31123e246495f943124f64fa4622916f1d263304c888597152a3e5448b8b7d213246149ab9141174e4a04be494751eca583cafa97f9248e5a5c87e95651e8659cca788c97258159ceb39947f1a4e4a2aa3fd47f219e5f4a8c2d27d037a51fc37d87e90e8608ec6f291a1230a5c4c86a84c301024e443d896329f2b4fa45548f9527e23ab458d4f65abee2e9c7b25911ad22247c48c87431d261fa4c8884e909de460ca888457122e133493e81bd123208ec2589607303e5822749c9172d2249f40de8e9316ce2c647cf92931f4251fc48a888b0bfa30c448f8cc1205661848ec93ff2576407c48d8c830ebe1d64c7085d92f02642482795932a966224c2798ad03e607bcc578c97174e24746928ed7152a49ecb7790cf1de25f14a2c93091d863a7c76e93c7188a617a815d02b30ae3114c2a502b974e2c645548f9324fa2d9ca6f5857ad2249f45b38b191f3e4a4ca188ba72dde30c462295f730ae468464b8cc120564edca8b5857988a5a4448f927d30ae2d9c58c8f9f25263e846188aa9286249ecac08ba72dde51648d095f71dba06f448e84cd32160bdcc708d271ba2373c04384b5122a4604a3f891908ae4b6c48c8049123a5a4448f927d30ae2d9c58c8f9f25263e84618943124f62e9cb779459234257dc76e81bd31e613a427783a31a4e042464b8e9328fe245444585fd23023304790945122622a547dd9891276e320c85a90fd2a52374493e8087096a06f4a3f989d29c64f1cc1996ad05d639a476652dba3164b6ca6e923f2866460c59693c50b2e58fcc4893b72fce5a5c641970f2d22247c48c8457037a1334c8582f7021246846e88dcf192e56046188cc12316382496d8033247e460c98d98ed2a5140aec2b969124fa06f448f8c972b022e9cc488c8316ce2c647cf92931f4230c4554943124f65bbca2c97ef253a40ac266990b05ee4684660928f213251fc48a888b219e3c9448c8c45276e5b245be8c9f2a325544c338f6b2ce653c496096972c1e3a0474598211c76462ca6e93daa0574684b48927d16ce2c647cf92932862) (q (ReplayFast.packedGroup 6 0x50449b0960f20121b4464f95b124163d34b519296af0b4b542fe9568a06b311489f5427a70a2cb49958aa91dc24984b6092532302483458c97892dae53cc93c8b7d27d2320c54a945b2a9e509c9c28b2d26562aa477092612d82494c8c0920d16325e24b6b92792a9e344464b8c83123e24646f394ad2f4a49d448e8d272bc24f1c8289585206a3304c3897852a564dc461890fd305e584c81693a8a84f4d2494e942726564fa49c292532302483458c8a9515522cb4c548b6728b6344464b85fd123612fc0438c83123e3114b6791f72fd2327c7f4891925223304af08361015e47149b08c31174e484c9058de524aa4a5a7f4d32b15524e1459693e9241a2c64929918128b63444a958fe8ab1b325c64f958d2e91509e99593e9270a494c8c0920d16322a545548b2d3152516c68886d1284e3304a958cc11fd3325c6418c452d9e47dcbf48c9f21fa3fa4a819519252d3fa67a68c4518625a5c7f49296a84f4cac48d84bf010e247cb4d8361015e24648e282b306f656c478c827b284e4bac19783351c8e394417895ab30821174227804f220260cab3ad7e931f54ea69d49674a41b4b5492985fd2656246c25f8087123e08ec0998443241a46fc48b958729aa24646f3985b2f2a4364946957b123a3fcc75a86d1289a4404861951d1e31494e48b891f1236245490691bf25aa325c9c28b2d26562aa458d9789026664549328ee124c25b049f484bf010e320cac3891923a65e545d3957b152a494c61896ef28b2525cbec9637245647a470f8d272e3a4e4c6f1909b20e241349a4919123065fec3538c450f1e43f4b6993b7195a5b2aa4bc9150476021c75a991d2202079c10890d5292e4c2ab65cf432d965c12995d2e90b42246c48f991506c22454995891f322a24542fe901f0b4252b448d83610d9a12fc043827b04ee4cdca37532ba84e4bac995835306aa0d5c48f9915122a17f480f85a1295a0d84b4d84bf010e0784b1a8fb72dfe41e448c845d089e3ee4a3780e31c6661e2a37c91f322a24542d094ad1f7237bc071932b28de381a995c6cd2c3e4caa99bd3372df6587cb1a4fb9900a4b549ff8fb90e364cbab74d61f26554e1648f8917270a5ba42d092e9322a245448c8461303a0acc48d8087097e428413b827b266245dc86a9821266e600c0ef8f19078e0ecc8bd92ff1d160d549e150a192360d8497590a105e20d54b9f5331ac3e1b3499556e9922e093c9c29177123e608448c84612dd2246c04384bf266243b448c93312dd2246c48b9177097e57b448a808700a6247c230982125aa4e147df8f192aee3494ad28917123245dcb74891b010e12fcaf689151f7e55dc6928145270a247c1c7846126623f2426884c91e32624c7ee8053049e4b5405885a50b464134b5b8703225e64148cb55a5a9b65694c0095bd1c1d43b648e8ff3028a0e3c87690d51e325f748ed81312fae1324268828d03b65f3c0fc94dd0482418cb534fbfb126245c8bb81312fae5354b0f909f209a4642abbd89312324cc4b74891b00a6247c23092d5270a3c6413d95771f7e3444c618f3f1e1a41343fa94db237a509a7dfd38512324cc478c891f188a55dc9c29361192e30c455491772dd2246c48b84bf2bda2c647df95f7190624649988f4d2f0a4dc45be8b67213249c4b669293315a49eca2c98712db63304a95929521fa584cc7f533180a6245c127808f26624da2b74c919192e2df48bb8b67122e42649388c3115525b3494998ad24f64e1448f916f303a5ba448a8b1b301649940998fbf2de651646228c8130e257dcb6e90ff247a3444c898f4d2db654ac6929785252a5d1487e96131ed65d72b6ec91f2dd26074c058917049e4e1448e8ff332260514b6e968ca193021c864958903b63dd4a7b516da2da1fa477b5385923e4e14af0891928ce645448a981d12360d84bcc914d06a2245c8e285fd100a4b548c7901f1bdd519e48f9385322a245448c8917238a5784025979928ce51a4a6386cd0bfa4ffca459028a31f463cc225385821224640258c4523424e146e88dcf16fa45dc5b38917213249c4618891f19824ba455496cd192e4a4c96a98ad24f662545d396ef2bee4a1c72b8ec9122a2c64c0e983b1906537cc87931d0c1605c4ab495a52f863494b81970ea63b245c48c92e92342325c6e88dcf16fa45dc5b3909924e230c455496cd252662b493d9895188a2e9cb7795f7250e3b2458c891f122a6074641990f270a60eca6f8cc10212012c72b97992dba4b542fe95692f865c0cb4b95651a4a051498e95a49d934ba408489171232012c72b906701624b541279799229a247c0b48ec9314e3bdcc61891c9caf2464bcc914d29b602c42cb8e5725d22464a6d85a52f32168c6ef85970162245c96a8dd11ba6414c084914d123e607448d90af2af205c47458f23209a4becc4991e92606552ca195579986231149748ba722ee2d9c48c94db0b2e2a54abc94df276e468448f981d2f32222c48b8c971ba2373c5be909924e22aa4b669293315a49ecc4a96ef2bee4a1ca008cc10b4a168c6ef804b021202c4836923f25aa093c230914d270a2c64be197032d2e501485595653126349aa02c7e1280a4c3496e98bf288a517c41f901c9caf245411d944ca15f08ec8575845a8aa6112bccc91f22ee374c6e79799123260746418c451cae2c648d08c313096) (ReplayFast.packedGroup 6 0x4604c3d8b67165a3d3c58c8f9f319650c4c1c907b2f5616849f4920d122e165c54a8aa916fa62a4ac2926d24f2553c5d3909928ba5fc4922891f2c7e5d14af08cc121fa3d0c6939705241a2e9c9c2891523022df4c3d8b670b422aa458c93e9165a165c54a891721325174c54891f2bc23304bd590552d8558fe90690ff241a58fc2d185a531fa624c84e8ddcac7f2e9c9c28b2d30f62d9c9368f4f16323e7c48a9181319650c4c1c907b24f25eacaa785a10b2e58fcac2992b2fe24914782974524193c1648f95e1198263eac3dd20d1f9a4e14596891930f63c14b1897951fde494c5d3954b152a4b9448b98ef294653948e994312dde5e94906891930f6247cb18891722de2e9c9c28b2d2f2a2a54a5194312dde325caa58fef25ca539448e845731a64ddcc7791d324a63c14c8a844325d263c46228aa927265ebcb149071016216942d18e6b31f65d149a48c812186573c7055071a41a2464c3d891f2c62245cc8a8c45174e4e145969795152a528ca1896ef2a963fbc97294e5123a115cc69937725d22aa49c997af31de474cc788c9722de58a483890c116fa494c7828fcd295a46448c194192a222c6c35887ff0f364554c558f6122264ae4aed98faaf4b2454bd2977528d6616c828954f24ea5614c958edd280259d2aedd7e72e89430e221891d21863fcc7e180372bb60124a5f8239048a0dfc1bb904526b605fc9ea91c6a4a7247c66092652bc252b448a520d922e4834929942723d23c2441e883f2cdd47a68f4961f123e600c92985fd2656246cbc495e12fa22462bc4c91d2f1247a474d8ec71a4e600ca138b7d213248349c2925323024cac55492d530b65ca49558b67123612fc043987f123e3fcc48c587f9f8661fc855954b1d364b5477392d50bfa4c5c79b91a5275a20e441f901d236a4664ae296e326361f5a773d2fb209a1f5c773882b1cb93b9e96a85fd234a3b9c9d68839107e3c02b37cf09275a4b54b3791a531863b1c8d490810bfa42ac79f9493209a14c487a91b8afa302bc25f8ff3238a0decbe88f18af13247cc0197891f863fcc48c5789a3d2587c48e8d2730064e14929918125aa509cc2d8b67165a4cac554920d16325e245be96d51dc24984b6096d7255649e484c93e92e52553c64b85fd123612fc0438c8330fe53641fa83c103be458486a8f4d174e583cac293491dba5fa49c2920d26562aa492992d5284e616c9558c8321324604b948b67165a2c64bc48b7d2daa2e9cb0793493006325c2fe91f7305a5c9464f85df278e482c7a197052a3233048e28918afd32a54a2e91f72fd2327c8fc8cab195a1efc3dc9836a3f3482c7a197052a3233048e28918a9b3246c04384bf2656494c906909925aa4e14a13985b16ce2aa495591812e522df4c018d2723d261fcb0f891f123a0e3c5968b192f125b5477092612d825b5c93c954f192e320ca6c891b010e12fc9959253241a426496a9385284e616c5b38aa925564604b948b7d3006349c8f4987f1d363b1c48f891d071e04d472e90ab25f647e4a5e949aa9b353640ef958f22c2090410a8f4d174e583cac293491dba4dc448e838f278e5c7c2ef94950c7a47744168f3d23c94dc69b88aa92f125b54b0793ab23ee327a9d5cd2724163d0cb829519198224648e293aab0ff587c9c28b2d15523b8493096c123022c64bc496d724f2553c9f48c831236090c35a987f2ef22e9c93a8a951e9a3304ac28c451dba4d24b4e9564a3d3247c48e838f1a4e600c9c28b2d26562aa477092612d82494c8c0920d16325e24b6b92d5284e616c955927921325ca4aa78c970bfa246c25f8087190647a49c491ab26ea072cbe592751bbe3bac9a4987126e247dc64f920b1e863954b8281072a325de46605375a84e4b548f4891d2712247c1c79803270a2cb49958aa91dc24984b6092532302483458c97892dae616c955927921324fa4b94954f16fa2d9c64b891b097e021c641937504861ad4c3f8a951e9a62a4ac293491dba2e9ca2e91f726b2327c7758e54a6eb509c6939099241a494c9958c831bbd3bae35b86a920e24b546558cad278e3bac19b878f26ea2214b7196ac9cab349c48d920b1e865c14a8c8cc106c202bc48c8def1ca946ae929942721324834995891b097e021c64194d51bbf4e145968aa91dc24984b60918116325e24b6b92d530b64aac93c93e92e52553c5be8b67192e17f448f8ba72f9649d48c88a952b0a57842d285a328ba4d246608ddf248a47dcbf491ab193e43f441c883f1e863ac4ab191932a325c12c01d25325aa509cc2d891b097e021c48f98032c3e46fcc6191e92a96539448c5427a5aa494c2fe891b097e021ca138131041e495c7ee98931bce600c726961f29ee427c8265257923612fc9298087284e04c4a6a920d0bfa247c48e838f07ee495c8948f2912323c1434493f29e53483448d9385123e24741c784bf24a6021ca13813129aa3ca4a318c9719062cb49958aa91dc24984b60918116325e24b6b8c3124f642642fe83f724ae37546e8944b218a441429c8a9524865f24a2c98711a224fa45be945b2fde4dc49488b67315256bc5d3924f2b19509e6419385165a4cac5548ee1241a2c64bc4925323025b04b6b94f3284e4264bca9729206a498493c954f253a2df45b396d50b2e344464b8919188a30c49db97e925225e1405791c5174e))) (q (q (ReplayFast.packedGroup 6 0x2aca26948d270e547aa57c91f123260e448b958b2316483402494af1e4652448268fb0a6ef48347e6987b3072245cb038f4d1232247ca188ff326ee1fa4a388d2702665bcc84c9385165a2d9c7a798ad071e3114221991524ca49b4b2b910f2b0e02248fa878f0fba40f42d08a952b862aa47ce913329e65ebc93c98f118623b749fe5521923e60e4c8a920d1f9a5482b03c1330476581c720961f2cad50c648b8919286261ecc1c891f2b1648347e69511056e0ac48c585a50b464404c7e984309865b64ab59872a86361ecc1c8917247a04ccb798c8121324e145968b671e9e62b45be8919123e115c6229265241a62e4c5b98e9174e5bbca6f9865227e3ed4a1885970b4216942d18a95155263f49f491252cf63d34b0791f72e4a43f47a1891f307249949068fcd18625a5cab39297255e5b64a639872a86360e448f9915241a3f34a18891f30f660e448b838f026608ec221920d1f9a625cbf0961523d6083c73290bf1c9a130c99f51ebb0f660e448b923d123e562c48c8457071e64549068fcd0fd247ac77b8f132d6a3c7c9cc94c31ca550c63f48ef72385449648f8457071e60e4221987b241a3f3487c813d07ee0a341f7954b224a555c7325839922e48343f49839122a17f4a1886cd27fe599c38d92fb0d3150c69c28b2d30f62d9c9368f4f122a4604a188aa9255649e484c97292a9e5d6464096cf21fe34449068c45227e325c832974522de4a44ba4920b193e45348fb5759a7d261ec9c289150bfa60e4bac8ec719823e7c84c96cf21fe460458c8b67241a3f345968ba72b6a4534ab48a952b0a2aa4a45987cab0b3d3ca1896ef2b0a2df4c71954f28ba5fc4922974531f53b1e48a8ec72d525b3cc1c85fd123e2464057891d27ae5f44b49804f22013b1eb67891f1fe62462b54cf9f30724834a4596a89f3f3e7c1b09839122a17f4763900f097e021c48f96cf123a0e3c87f944f015e51548c89779282e37bca6a810b021a512c09893c11f860cd48014f9f99823b1cc3d909930722d9c9c28b2d1e9e2c647cf89152302632ca1885fd24da31145be93572f9249e4c78915b30f642645b39385165a3d3c58c8f9f122a4604c65943116fa4d5cbe4920d2d9e45bc64b90ff15525f9cc3d9385165a4532bf3d7292b0a5f9cb14974531f55b3e87f8d11307261ec5b39385165a3d3c58c8915230250c42fe920d1f9a2e9cada914d122e2df4c7196ef2a9e561484c8c452d9e5f9c92294a115524fa4ba28fdd31264a448d48c812d863c5c8d48c8106c2528448a85fd241a3f3448b9739015e24641bd91c5097e021cc49907d123e60e4a888e8d1d8e3ccca2a9029232246fc3be94cf29aa4674098812b2eee3c6478a8fb7050e4bd278bd20d294202bc48c837b270a24542fe8fcd122e47148d48c8130f62d9c5968f4f163250c45d396ef2b6a4534ac298e32a9e3114b6797e7248a43fc68897452522624c8b78c9720fa247cc1c95111e2e3c74747957d21725c449a98107252a5a6c25f891908ae513c99b988330514a56692929530ce3dacb09920b193e43247a69224ad87330487e92972d863e3c7638f3328aa41647d491a330562a547eb969d27be5b927c7cf132419432625f8131041e43228d4d87b16ce4e145968f4f163224548c09431241a2e9cb7785fd2b6a3f348a6958531c6553c62296cf2fce491487f8d112e8a4a448d498931fba45bc64b907d29424fa4554891f30722464a88891721322df48fb8c9f24164a5cb618f8f19824b04b4d91c506f602bcb4e91b1152a1ad4be594552822429c29c92fb21561b443648e8f21ea42e43129033206e03f4c189129218a5a2c3d6810b021a034c064813525ca3f9cb0b845d1c86398283ed92d241a1c0cab554a1a70a245490685fd307252848ad907d1d8e519493e8fdd212a1ea4b1e50ffa41a43fc48c8915241a1bec3f4888b1ea630c4c7a891f123a61ec48b909916ce4e145968f4f16323e7c8c098cb28622df49ab97c9307217f47f98c9722de2e9ca0195b5188a392cb6a955d21fa482c6608c9f2e36320480f94db235d400e2649002b1eb48348b78c9730f6245c84c8b67270a2cb47a78b191f3e24548c098cb28622df49ab97c90bfa56d48a6958524da49e4aa798f51a4e247448f8919188a3fccb6797e72c523f547a1970530f612fc043920d122e60e448a85fd20aa6184366982706c202bc9095055b072483448c94db27d2245437d87e911163d4c9c28b2d30f645345b385fd163256d462296cf174e245c84c8b7d23023f3448f8aa9235e3304ab496c3152a415299bd3d72e723c5280fd839241a2464c3d84bf010e24542fe98610d9a407cc13836127ae4cdc90951af923e246422b987b097e483448b92af1f9a5a6c9eb80af238a513cb9c91af30523c54881804f28d25a4c83394c71baa4bec7c058f59a4e4e14596987b16ce49b47a78b191f3e24548c098cb2862483448b909916fa4d5cbe492790bfa3204c7a97052b6a553c9a48fb52e8a3d0ac7ad8f51231453648a918116ce2e9ca019702b1eb320448f8917270a24542fe9181163261ec5b38b2d1fe6325c5d394032b6a5c0c8fb8c9f31ea61ec5b39385122a46049068b2d1f9a60e4a018ba72e06245c95785fd0fd246c48a696332d5e448c6229837048641ec8d093df2c2e3e24b74507b98625a5ac1cd385122a) (ReplayFast.packedGroup 4 0x3114ac5891d22022e9ca6f913f1f6a17f48c0923d123e2464abd90f91e9a3494c8a92652ad2570cb8191f72e4a43f47a197052ace30c4b4b5101b0f64834ac398392b16247491e891f123255ec3f491011e2a3c84bd385a3209a42acb4a4f15a41a61ec7e695873072562c48e891f123255ec8808f153086130ca9a5521a41a1fa4a9057a7b07204cc11d891f088664549068fcd073605acbd390b322da42a478696573239561eac3958b123a5854c9692e530f660e409996f30112413448f9839088664549068fcd0fd2460c78991f51e1a1e449775587923e4834ac5891d2c2a64b4826987b30726454ac384c31e663c4aac5c91930f660e411d920d1f9a247c48b958b28623fccc5b96072a220ac4c28918b0162440403d93872c2d581e48f987b3072246448b94312c0e62dc906916f192e3fcc09996f31902562c9c28b2d16ce3d3cc568457071e311411d991524ca3f34c5c8ba731d25bbca6f9865227e61c4ba298fb255e5c744149317209a53941dd91c70fd20a34a90941b0fba440478a923f2c2e02ac6f654e59f9a561c3f4941ab16f115c15b98b6ac0f50c448b891f071e2464c1c8443241a3f34b0394e52a966314aab92af2175581e9068fcd30f660e448b96071232247ca188ff3047664543f48f19006e4ddc74d94af00f6)) (q (ReplayFast.packedGroup 1 0x64549068fcd2b0e4e1479187e91e1a470a9c2d20d270a2cb4c3d8b6724da3d3c7e698ad21322df4a908aa91dc24d5cbe4927931e260e409996f31902) (ReplayFast.packedGroup 0 0x122e562c48e891f3072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088060000840800000000000000000200040100004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088060000840800000000000000000200040100004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088060000840800000000000000000200040100004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 76, 86, 101, 175, 182, 187, 205, 206, 215, 219, 234, 250] 0x4000400088060000840800000000000000000200040100004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
