import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21642b855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d21a432829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbe15c27847)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619431843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xba1542681d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0xda1942682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17a2ec568ab)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x120810)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf61742d853) (leaf 0x12689c))) (.fork (.fork (leaf 0x108133) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b4558a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ca19431845) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3a4738e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c848))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11e80c)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c631c61883)) (.fork (leaf 0xbe15c2781f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb0d5a2b2)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10613d) (leaf 0x87)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbdd742e6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc217c2781f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2644a893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433827) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec3585b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xc21742d81d) (leaf 0x12781e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xda1ac3284d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1a432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e434859) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f80e)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842e859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec798db)) (.fork (leaf 0x10d197) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb4d62234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21a433829) (leaf 0x132834))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345686d)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd45a1246)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf61b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b232463889)) (.fork (leaf 0xe619431823) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c460881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0x107151) (leaf 0xbbd702de)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5783f)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x13625449883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1c629c51883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcad8e240)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf617c2d81b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1b434865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f2fc)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2781f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a433865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd259d338)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642a819) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b63346588b)) (.fork (leaf 0xd219431845) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x5a034)) (.fork (leaf 0x14227c4b81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc33857) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbfd782ee)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde19c2782f) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e635469893)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1021f43d875) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17e2dc578a7)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1b432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c63867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc758723e)) (leaf 0x1ea2f45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xe619c32863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b22644b889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb6d66234)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4346)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf21642b855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1b43582b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c629451883) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc9d8c240)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61742d84b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646a899)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1a432845) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x13e25c4781f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc2d7e23c)) (leaf 0x1722d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x112a23)) (.fork (leaf 0x16e27c4b893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e636c698c3)) (.fork (leaf 0xd219c32849) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623c45883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde1ac2582b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd219c32863)) (.fork (leaf 0x1762b45582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d88f) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1111e3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11d88a)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b635469853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2d45683d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1da1b435865) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x17a2d4568a5)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1d436865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc658523e)) (leaf 0x17a2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644b889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb5d64234)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd55a3246)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21842c857) (leaf 0x12589a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x85)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbcd722e2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xc217c2b84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a626c49883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbe15c0f817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcbd9031e)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021e43a869) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc4581300)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11a804)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235462895)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0xae12423843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043e879) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x123816)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x1622b45582d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da334658c5)) (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1be2844f81f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239462865)) (.fork (leaf 0xee1cc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc0d7a2f2)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c631461883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x129822))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e195) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x108a0f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23a473869)) (.fork (leaf 0x1021f43d83d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x122814)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc21742a81d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16224446889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0xfa1b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc7d8830e)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xce19431823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21e434865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xba15426845)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x1171b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3d479873)) (.fork (leaf 0x13224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619431823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb956b236)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfa1742a81d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10210418821) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x120890)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x110619268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3346584d)) (.fork (leaf 0xea1b434865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x73066)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c71867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e88c)) (leaf 0x17a2e45a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c632c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb155b2b4)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a433865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15623445883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238440861)) (.fork (leaf 0x1762b45588b) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d236464889)) (.fork (leaf 0xe619c31823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x4e01c)) (.fork (leaf 0x14227c4d897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11d80a)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f636c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a84d) (leaf 0x12789e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12223c46889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1181d9)) (.fork (leaf 0xda1ac3282d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f636c5d89b)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1a432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e434839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11f88e)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021842e851) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13225c4a889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb5563234)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21a432849) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23bc738af)) (.fork (leaf 0x2022043c841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc21642b819) (leaf 0x12581a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19226444809) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac2582b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762bc568ab) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d232463889)) (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbc5712e0)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2dc5789f)) (.fork (leaf 0x10815d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a625c49883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f636c6985b)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x130830))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea15422815) (leaf 0xcb58f240)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2444788b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x640a813024043084)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3a473867)) (.fork (leaf 0x106a0b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc3d802fe)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb355f2bc)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2022043f879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd2d9e33a)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc71873)) (.fork (leaf 0x19626c45883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61ac2582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219431825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1be2844f88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c62865)) (.fork (leaf 0xee1cc33837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc05792f0)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19631461883)) (.fork (leaf 0xbe16c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1d239c728e3)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1ba1742d81d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224446889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c698cb)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1b432825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0xce19431843) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11b806)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1121ef)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x3703e0600b916c2a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5983b)) (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61b43584b) (leaf 0x133836))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a232463889)) (.fork (leaf 0xe619431843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc60881)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xba56d236)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfa1742681d) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xca58d240)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432825) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3a473867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc357f23c)) (leaf 0x17a2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2b81f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb255d2b8)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61ac3184b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xe61ac31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5602c)) (.fork (leaf 0x1be2844f897) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239471865)) (.fork (leaf 0xfe1dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbf57723a)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x118a2f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10617b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224447889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43582d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1da394568a5)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda19422825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x18620c21803)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca354668c5)) (.fork (leaf 0xd619c32863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6565234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63dc798e3)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xde1ac3182b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb214424809) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0xd619c31823) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbd5732e4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc217c2b81f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c23827) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e27c4788b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c71867)) (.fork (leaf 0x1021e43a859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc4d82302)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb4561234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xce12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043e841) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x123896)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x105133) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac5288d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19a32c6288d)) (.fork (leaf 0xca18c22825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x6704e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc33857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc157b2f4)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437869) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69893)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b452825) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f42e83d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x122894)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742681d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1622bc568ab)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x19222424809)) (.fork (leaf 0x14227c48821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc8589310)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac32863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x2023846f8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4768d1)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d52181c75b0ebe2aba180ceef0b163bc20bfceff02fe3c0217fc6ef13810bf642582f885f70acc51142f994ae0bd637787ce85db238c17642f38f3a1e6c0ab42ef953a084416642ed91c2055a16ac74d167e1d3a168ca970e4e2cfc39242cf898e2bfc264424d9a3a093468f427584ea2a72145c28b15410b361388a9c859723940ab42c986ca2a7a163c17f0b6909ee13d8a9c858b0c7418b81548113022432c8aa084df0c8c13742c3953629643e742c182e61e4436886cc857f1e44105ca3b14490816376815683df101c201815883d707bc556820503d61d3a0f7c1ef04161d3a15eca6b146a27bc54042bb9462292c15a42b9906220cc55742b7947628fc1e742b594562d6451342b3931e26440ab42b1953a172410c81b904e10a2648d8288853725a44b18aae85330eac1d681548517052447c8289923e058a137c31f02a909b63ab8b3b0ea109ae096812f02b109a654d859d013a08fa133c3a9074e05520a4caa111ea052447c426587320e540aa4263873a0e6c0aa426186d60dc40ac425d9e423cc20e1c1c31b01096e0e18d7e84b3070c6be424b838635ea124c1c31af104260848c94848f042464942438212324211ac109191d08ce0848c8c83130624643422f83123212116c189190508ae0c48c80844f062463f418d831a31a2112c18d18cd088e0c68c6484430634631421f831a318210ec1b7180d08560db8c04840f06dc6014203836e30020ffc0b317c906560ca8bd483f706545e9419b83362f1a0dfc19b1789062e5db81bf03162ea20fcc1bf174907de54a809f03eb118408f41f3874605520f0c6e50ea9077e3ac86d70e59073e35d86bd155d073643a89d11129013e0278154839705c432a88d30c9d07260918a94838f364c6ca81c585fe2a7a0e1cd75000235da0e0cc6b0dbe31b20dec7dd0fbe1f843f18163035722f44608aae834f2a5454f804b06ca00dc0914025952a047c01281248327020c03f4191871a100c17683fa814719b40518a9a831b31740b98c5e831331ec63e81878de62a8a0c2cc6b15be31b20c1cc971932045e0d3870f152d04266448179191502d661881091865002e0058c43186230cc08b800b031e06dc62180b517ee301c60c800b188a3084615411798162b6460640b5986630c45f68acf17dd002e0e080b5036e30240c78bfb03562fac0ca8bdb022e06140c38189031a060c0058f2f1e5a2daa005c00b16f1060e0c18b86831b06445c84189831a2e7a0c3c189175d06160c28bbe822f064c5e640b5836e063c05981950336307460f8c0b181a301c5fb8bf917da2fbc5f38bd5178e045c0c58187174e2ea45d18b97016a2e5208bcbb717622ecc08b81bc8383308461741bf837e2e4c0b68b94837f061c5cb41bd8d3e2a520dbcbfd02ee2ffa0c7c0b303562fa2059c1b7037a063c0c5818717722eec5d98ba717522e8c5cb80b3172906f60cd8bc8836f06545eb41ab8356066c0c98bca835706545ec419b9782000c5e14195979e05c45e84193830a063c5de4185831206145d64189831a06245ce418d832206345c741918322064c7968f2b16d1064e0058b768323060c5c2418f830a062c5d54185831206145cd4189831a06245c6418d831a063c7958f2916cd063e0058b74831b060c5c1418b830a061c5cc4185831206145c541898312062c7948f2716c9062e0058b728313060c5c04187830a2e240c381891e4a3c8c5b0418980162dba0c3c18316f906160c281871e4e3c945b1418780162dc20c2cb7f03072a3c5bd400b95162db2004c0091646002a0c0c0091642002a0bfc009163e002a0bec009163a002a0bdc0091626002a003c00915f6002a002c005157e001a0bcc005157a001a0bbc0051576001a001c0051572001a000c001156e000a0b9c001156a000a0b8c0011566000a0b6c0011562000a0b1ca91151a2aaa0acca8f15162aa20abca8d15222a9a0aaca8b151e2a920a9c983001505464c0800a829f224c003414d9122001a0a5c88f000d052644680068287222c003413b9112001a09cc887000d04de4428006823b1c14003411b8e06001a08cc6ff000d045637d800682271be400341118dee001a087c6f5000d043633e8006821719ec00341018cf2001a07fc677000d03de33a800681eb19cc00340e38c86001a06dc63f000d035631c8006818f18dc00340b78c6a001a05ac611000502ce30780028163001c3068004815f001c3058004815b001c30480048157001c30380048153001c3028004814f001c3018004814b000c30080008123000c2ff8000811f000c2fe8000810b000c2fd80008103000c2fc800080fb000c2fb800080f700242f9800a80f30c4c00240778622001203ac30b000901ce184800480df0c14002406d86060012035c2cf000101a615e800880cf0adc004406583260012031c191000901860c5800480bf0624002405d830e001202dc185000901660ac8000809f055c000404d815a0012022c07d0001010e03b8000807b01cc000403780da0012016c06b000900ae03480048053019c002402780ca0012012c05f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3b821d8c3b11daa0eec76543b182fa3b7a1cdc39b077a39c21cdc3131cf9096e12d83bd1cdd096e1898e7a84b309641de8e6a84b30c4c73b424b849609640e38d9e84b30f046d6424b877e36ea121c2430496071c6ce424b878236aa121c3bf1b7108d611a8243038e366a121c3c11b5108d61df8db6845b08b411a81c71b3108d61e08da6845b0efc6da41c3838608b41e48d64845b0f0c6b9422b84b608ac1e48d6284570f0c6b8422184b208841e48d6084430f0c6b742038496080c1e48d5e84070f0c6b641fb83f6090c0cd8c73045907ee0c18c9e83f307e411a822b044231c20fcc183193906fe10183b1076607ec0df81f9078906be76882fd1da5013e53c8a9d0a42149c0dd804e82b705cc0d7817502b50e0671b8e3907360e02249ca9d034a06da1d5c75907550eb600083ac813305c405d809900fd12460b8809d00fd077e0ef8a96839b00140e6448f87fa2b341fb448d92ae2cc44af448b95321f1459487c280ef01cc03b84c68147028c093430b93220c2a05cc177017111f63eb8a9a88f71f4c54d44798f822a6223bc7bf153111d63ea8a9a88e71f4454d4471800e2162237c72f152d0f3e1e78aa088db0004433446b93962a8a233c9c51545118e4e08aa288bf2724551445d8302178222ac8fb1541112e47b8aa085a70004169444991f22a82219c0030c8910b60b9815a879b0f3455043d187a22a821e9c3d315410f5e1eb8aa0885705ec23a43d587aa2a82214c1790e0d109e0b8807e81f303e4549410382062a4a07dc0fb152503f607e8a92884b05b40174315800a0c520ecc1d9152d074e0e98a9680e3000c03841d583aa2a5a0ebc1d7152d108e0b986cc848b091454d424184822a6a1afc35f153d10863958a96883f1cb454b440f8e4e2a5a1aec35d153d00260048a8488131ef454c412182422a5208fc11f152909de13b8a9c84f309e454e44058d6a2a52200c1710c9d0f863588a9484471acc54a4207801217a2020c0410c4e2a5a0cdc223040e31446298c49188e30845498135152a30c461b8c250336302c3458c0c840f081c61883e115263084612819b1816030c60641d183a22a5a1ffc327065a05521f8c95516a2256a1f6cccb0ec233321f5c48302a90fa600485c50bd104960928a9483c31d640f0411184da04443ae816286c324944958aae806f2a7c1ae836105e200dc0ac43c5878a2ed2103c20718750c061808ef487cb0c0477943e1840e30f21d9c3b317c10ec61d88bf086e7379c1b98de887bf34743f28d1e87bb2a643ef86d70f890f6e71b89211c710f2e00281588793356c0ff8d58878f34ac6968d1d1a3e344457b8d088703249c55743638f9e2a6a17ec555153d0aae2928b070a390a8e48e8919155d085631188aa83ff2a7415182ab1536214c54a41b7953a0a0c139418f843608640aa418d8dde1d320c4c363153d06160b6861c82532a6c37387df0fa5042617e8a9a820f234c467815681bb2a540e48acd025102d62028401155902ce6f383811bd1002e0c283c7021206240ca8c79031a08540ff800b0166063c0db8c59188e316c6058c21016a302c6238bdd01ba2a4a05acbe517f202d46068c0b1892311c5f68bef020e1a4c54a40b5980e2fd46028c1b185602d461f41ff83fe30546108c28842b308410a8c2b1882002c62d43c78306328a0c2ccb7196a0f1c6528185194d0f1e0ca8c75045e091c112c1831941065611283c7040e31040ca821518590f1e62b8207187630c46198c5518922b6c6234207832a3084614419b831630420cac18b03fe305a0c5c207078e0f240ca819b078a062a1e4c3b317c50f1e1d88bf2878b0f1454a8bb30c622ec21e2cbb100ae2eca1e1cd67000e35a21e0cda1000a368a1dfcdaf065e36c21dece67061a39a21ddcec70a6a3b221dccf1103023c4a10ecf1900123c6a10ac1ff183608741d8818f17ed07fe10a83b9076607fa1dcc3b117e90ece5ee8a9917be0224549418383062a7211fc23f15350ec65f680a117dd0bce5158a2d11ca0bca1d7c17702b10eb617b832705a50eae372875287531f0c54c43a59d5a13dc7574113953228ec3df410f9532044c08787be82231d340888750873b347468f87f915310e6e71b8e39066e24b455041f3873e07ca037c3f300de0fe21ccc729152d0e5e08b8a9c872b28dc4c28a2c84e32a7410681b90b9e0a7c1384389818a03240aa4387917623140b1432f865e2a7a07bca950d6603dc358438591ea2a821c1c58508fe15fa1b3cead13aa3aba1b2c929125e058a1acc32f0a450d5e2928b090a3d015e02b8a9e86a7121428f42579a3a095c68f42cb91ce0b2a1a8c89702ad00c60188a92869b23941a6434f9dee16a477c434d912e255a180ceef1de20c0451e8aa086970d8454f434799a2339a093c12715290d1647e8aa0868727dc19e43419536212c332879d05f109ce1398a9c867f13f4556433d8a3a2c5c290417d9db605f476e433b95ea09ca19cca95053e04a219bce37081238e219acead1d5e277c4f08162866704a454a412382c621cc47e40a3952a2b2c09140a18142028c54a431f9c16387a189ce7302f639d2187cefb061d0c463ec8a9a82ff05fc782430f82fe3c0a183c30715410c362318a9e86171c2437582c086132a8c4e18b5f138d0be617c8a9a85eb298417a430787a62bfc1ea43058eb6)) (q (ReplayFast.packedGroup 6 0x17f60fd800a8b6307c465241c19cfe1214740416798d631b40b381c11531059e0b38a968083010454945af8b5e16c45504445888a2a4a2fdc19b032917e634186650801066654e80bf054a066229bc6870c5e14da2fbc3ed194d011e0d183e08063011c01884248beb10f42218aac8bab25b421a848c8a9317542a481588be721a443e846c826b312409a8c468287050c22f45f1886a10ba067c0cf019a255a2f7c6830d0e055a2d0c5a11541101602883e18066109205bc405016e0f822f6ca9713da1b7416845eb8eb21b943a741438286118a2c6c58d0bd316042bf45e7953a0a0c0d282748bcb01940ac45e18bc22a6a2f1c985144d178652b854a8b3f167c459437986f205620efca970eb21b5c0ef8b2508dd177e2958aac8aef2a7414e85768bbb1d640b145db90d611b2163c587058d166e54c87e10cae11e654c8477166a11e212ec66506c5062e610818a837f0a0c2cd8a988083097402081be8bb337146ed45d799961ddc66645d59542021c203830683e3332c0f88ccc882f38dc20b8e388ba32a5c0ac81ed0072076208dc6e508be046c3aa45cd9d1e3a82063c18d0dde031a2e1cccb0ede33322e0ccf319f516f6152827486cb38dc1b28e38821b0d1408683848b73083410781548b6f15ac2998a968ad718944f8856a83332a74141819904e916d654c87df075116ce6658767199916c66c182e91b09111672d84451cb916be6c188791b0916b643b899e8b5734743fa8d1e8b4f0a141408aac8b4b1b3c21140c7818e1d522c5c7dd0b15168643988b302960d122cfcb251161152e54d87df0a95166e36e8a9687532a64143828307521b5c54b41419892311c0a0814702b1166621181568b2b04641d44591952a0a9408f458b8fc62aba2bece2f1c8515e654e82a50aef06cc16642ef853e0bba2bacb35073115ce3f081628adf1c2438681568adb33ec688456b915a2d3c45745698caa1002071c625115a038c1cc456790da055a2b1c6210309158654d86e30fbe11f208ac11d022a11f2145c87701b722ac06d88b282472a8414582890cae048a2afc1a50abb14cc1ab455b8cce10022acc5450a51155e0d985530a39155654e8281052609da2a6ca490b162a8228dcaa10cae146a085c40902160ea2188c3111535152e373847c8a1f161428741d9952e074c56e81d88a932a84172840307ad150e0dc81bb03e514fe0d081548a77115c060842e8a6f188c0c2452d95421954523851b954221dc15e4519930e26240ab451790de11b2188c6610fc20c4459e84748a2b162c2c28a2882b708340ad451393a2274c0b1451194722892287c58b14490fae24083ea8a1b0b74169450b82ea10b20f6c1e903da0562284c0d708ae10ba1a9c53106a5111622289711541141e4c5898d02ad14163c28a9885bf0b7416f82bd9542259c1c2418192d6060441982bc82072a4c0818ac901f9140e298831b0a4513e67468e9e84b33a0c72f825889ef38ec72644f5845a38b225cce131c5912d67098e26896737b470144b1838e375a257cdc11bad0f0e6e08ddc877f0f0c1df44ad9a4634e2255cd231a7d12a61198d0c894733dc68643c999ee344a113c22719cd060e0c18cc2878b32ac66143c1830632f21ddccab19790ee612484b91c79092611684b51c5108b611684b31c2908b610184b11c09080e10183c91bdd080e0e383c11bb1071e0e38203045a09246c541c7838e370a101c3b9040612bc6a843b9860212b469d430184c612ac6924263846612a468742338466128c67c4233844e0f14674422783f208cc66941f98306089c65f419382e2004c13181928307087c0c18cac805f003c006816d00a20b14017407f82e20314041820f00fd02362d5808c8317062c61b81f90776313a10fc18b043e0ee461c417d82fa0c021dec3bd0601131e0be84c689e30ef426344ef9d523aea276ceab1d7113ae7548eb889d33a2474c44e79d123a5a272ce570735138e7198e4889c338d472344df9c66391a26ece0b1c41136e6f18df889b337946fd44d7849637320e1cd45038513566a381c289a7346c69744d19a3234ba267cd1b1a6113366778d028017002c66f44cb801633720c5c4cb0316304a265cc0f184d0876784821c848f3c1c10e422f9e123c32112cf071e1906560ca8cc683f70654662400b832a002c664419b83f632ba0cac4cb044a091c117819b032a31da265c1fb196513260fd8cb0843b3c2c10e417f9dfa05fa180ceed0601131e775830087cb3ba41f244c59dce0f920becec502f90ef6761817c87673b041d943b19d7e0ec21cdce650735096e731825a8627398418983bd1cd90c4e1898e788973389425ace1109673804258cdeb079337541e0c1c71b7d092e6c8824a8487363c12142359b1a08d21dfcd890459071e12483bf0782361c0e38d9687830f046d243bf877e36ca0e1cd57038508ae6aa822a8443354c11043c39a9e080a124c4af04920f0c6a683c91ab90f0e1e18d6a895f34dc256cd210957342c254ccf5094733941e2cccf046732ec113c1831951087e62681f883070eec0c18233044e31bc625821e8307060c64d43bb986a0ee66078c22837f2e8c0df425d974206fa10ec25d043a0ee478b421d843a3c7a12ec25d07760ee478a43bb843a3c720bec17d1db20eec767417d82fa3b8a1d9c3b31dae0eec76643b382fa) (q (ReplayFast.packedGroup 6 0x19543c9840880bb2a6c14f824500ba08fa376c0bf15291b4e1cb83568c7f18fc557418d8c5e06322ccc081011e1c2436986e90b31024e04983328dc31e4c0e546df8f221e4c0ab43879bce0e1c6f446d58dae1f7c3ac8428887f111c21f46cf89a6288a366c54d0b0a28aa0e4ca9508b6014421280ed039111ee54d8a4f0fc611ea30ecd4b051a35220cac61d032a1b2c6604195832a3362365cccb199a2bcc65c46bf9bfe37f41c988d5154118ee756863b1d5d166628385988d731ae435f81628acb15342b28a2a8d930bf422f46c7885e10e42188aac8d8b22642b1428783520a1a05dc0bb03251b0e0c78489085907c665383c5152e335466b81f119720eea19dca9d067609d2177c2ef153911b6436810708d918c654d8a570f0a152c2b9847c80af18c402b8a9489a70e4c4688aa0831b212c0c64279953a09cc56b8278899f134c2678d1d1a3e34546848af71a0d042e54c8a3902151816108860489d328945a58a2c89cf379c4618de887370e6c27442358736139a110c221046907ee0fd8cd88c3b065466d44e98c3a13a2320c61d1d29092e1898e3b1ca1090e12185af0496373a30fc2431b9514de1218dc886270c4c30f425b9caa096a146c537051a2a4a29bca97106a2a62286c3ff02aa0fac286411b82362a8a265c8c70caa132a207c8cb0c8110163868536850f02f420241bf85060a1c0df840e8d8328dc4c28a24832700340c9463b8a0218ea16ec481071a0b741d6466d8cda2a72224c4491541011e064804681b3083c06c83a30921045e10981170599022e0448a8b01150f1626483c48d77174c51446b783fe0a7c239c47315351ad614f8a9a8d6729545164121952a049c56b81208d6328ec51446ad919629542f146a194aa0ad234fc26f0d2714c428f46919ca6096a347c05308491a360a181628b4b1b842d2464194761e143204489890e12240aa468b88b610ba061c0c31525096612c84e686cf0d9c551468986fa0dfc556468583f2089c1a381f119710cce54a8125158e0cca340ce3f0cff187c72783128bbb1d742ee467d8042007c0a08a928cf70cd4551437f9bce0dfc6f4437d9bd2379c1be8a9e86ff0dfc54f44f789ee07021a8c89906a111d623a8b3908f515362a68a988cf32a5414f81248cef286c50f848c8ceb2a6c68383df0ce73444693421f9526308410f424d84ae093455646718eb21b8c3aa42f585ea2a6a161ca9b0cd21e74161460191b6237c0ab43238376003419180350cb1177e29785de878f34b41e38d071a210d364b388d10c020d340ab466f871e16741c1466d84f22b54166465d91ba25e41f84189953e0624580834a8a1b0bdc1c6850c8cb729541ca465982aa0e24212465381a2109a19fcead1d5e0e9419f464f9a3a184c68f464d952e0a0c0e944278136109a05dc0bb017a055231dc4ff154605644ef863a887f10fc556464b8c3a3a4a324c5c91539191e2a985028c8b2a84172837a8c87047c56981208c83296451743f786362a7a1ebc3f916020fda1bdcaa107ae2b241e8407380e60dec0ac463f93e6117a235caa308d62cec23340a38096028a044c089152518f654b8539007e074231dc00302c518e6440846c8c6f26a44cf4517912e145a31ac1570566220444b846c8c6707fc23e455b930a2954517414b8be2009403781588187030c3458a9481b722cc06d814b02c5132e341855a8427132c1098a9a8be32a540968095024903ee07d804d01f91566295855884130e2c06684530be108066658ccd040208240ac462988c2027c1f942b785ce0ada313c1d100c2074a179ca5705e513960988133155911162e985c91449068e0d181d085f7295c17d421f8316087c09a8c30879f2a841e68b0d079d0ef60bc8162835f06bc1de4259888a13920e0c1c1088a09621d8c1af07610c4e22283128993059c26443bf8b5e0efa0e3c1670b5e01040e38ddc846b16bc11a430182ce01041808d3e848716bc12144d78b5e135a0fdc16703f5066e0b3819a830701040b38182832b059c0ca422d808216bc0b3822d1c4d12c602081670b5e12c2254c167008212a2131c1670082098a124c0410b5e059c12442038082059c2d782031c050f060208167078118860208167060234e2113c1670082089a0fcc167008207e210fc1670082087a0c5c1670082062a119c167008208cc68944cd8016133227ac1670b5e010427a44f1835e13c20bec1af02f9131e0d784c6876706bc1d944e9838213a2273c1c109cd096e222825a8737111472c839a8c3f0704742461d83823a1a174c87905d22a8230dc68311ce2552014c1d10052075a0d8c1ad03620552306caa102ae183443683848c3306e40dd81548c2f148c57785268c2b0f1c6788cfa8c271fdc3fa81628c232a5423081250392026c02881548c1f0db42158aac88972a5c14181a503a111262258b4f0891183646b88d902ad182e52b85e3946e178a209ca95018204920dac553036a1472205c40b08262ab2044c0891531182654d8a570dde11f2303ca9d03660a7413c4605953a0a7c05f82768c0701040b381f907da0d1a1b7ca9d0506069413d436d86da0dbc55646019132259c4ab41858c52187c0c245ff8a72067429145fd8f0a2a6c109829d04f517ee1b98ddb1b7a3712239c473168a0d8a265c7871531002e0b384cb0bfa32e42d885fb0015) (ReplayFast.packedGroup 6 0x386a0fdc1fb0ee506560ca87728457350c11546d999ae1db22d4caa314c616a454d44918b7212422f4cb490bd1047608e8aa0832f065c55046698db22a5a13ec21104f918163028a9c8b4b12142e98524851f0a3414740bd91a61eea017c0bd005d158e38485a4877f1ddc1df4413952a139420940a3952a04bc05144c58c56158a0a0cc49188e1d9c0a042eb898a3aba169c2eb05a515a6334856889eb13d41df47298f1e3ab2339c9d91d5d0c06339872884430c04110439d9a3a347c1ce876e868f0d1c1e4477799e213d20ebca9b14c219ac42586ef08e507560eb8ac103a907c60f8876c8ec737cc3bb45cb8b961e2a0cfca970506067c3b146738fa2349a2a5c3550691142e1308348800b0d1c002867304010c466248c470f8605020cbc87312521c8208ec657125e112208cc1970a15044e188854b02c5043e54c8a3b021e117c08c811d02251f5659581288fa705e405947c58f8a2a523e8c3df1a110ebe7568eaf066a140427f83ae8ecf001435c46438c862a52128cd1d1a3e09443b344159a12349c37b84150c9d095668e8d1f04aa094413046418c823a923c5c45306321e2a20ac5c3068d06de54e8389036d103671b8e39081a105455647cf9a8208aa3e6ccd50ed91f2e14f827a8f7719543dd47c99be21dda3e3ca3b0f262892326c03f0c991f1615681f68f8705e435c47c1839e144a3dccd270f711efe1dd83468f7b259c24647bb8f0617e21b5c36b06291ee66ed8d3d044237123c7c78f1d5d1b6e37389d30db61ede3ef84288f6b0d1c67e47ad868e128a1f2cde71bd2139c45f8aae877b38dc71c841707790c3e1f2830e895b12b425947ab9b8e376a1dec92f07791e86715879f9be21ddc70b411b818e046a35fcccb199a08040bb86be8f3334f41104797868e33f4688405d813e01723cac6df04151a3617b82d28237046c346478f89fe14040ac46d98eb21b64210478d8caa0522017c035005d1e2e1d08437019a10ba321c09f0c851e263c084b48d8b18ac36244b1896200ac259878786e636f23c0c4af096504ee4368638826f04ec09b83448eff1e043c181568efb247c224477b8b42058a3aacd1d0eaa347a3a8cb390ea11ad654e82130f0a1ad416640418082092471183db09ed176e43e85da8ef30e8421b853a88471ba4211411183c2058c31681108edf1fc4557472b99720f0439547678eaa05623a5ce37082238e2395c3470bee07021cac5a90b3a0e5235fc7670ede058a342cd1d1a4d18860bb81628c1b28ec54c45e98f221e4c306458f8b1e17a230ec4b1096516be0b0844a898b27644ee8aae84ff2a7413f829504e90ee6262830e862716042c18aac843f1cac10f41c18e961cac34241678d7e1d2c395831280831afc395874b0c3a07042d7804102ce0ee472646038e961cac30144b38d7e12ca0e3c74b0e5618740e343018e561d2c18044dd8d7e137218fc6bf063d060e3958182845b1afc395874b0c3a08b2258c72b0e9612c2254c72b0e9612a2131c72b0e96098a124c6bf0e961cac30e824887831cac1e044f58e561d2c31042278e561d2c11341f98e5607e20c5c72b03150d1e3a5834684671d2c3958232899b1d2c266400b8e96002c6778d04869f1afc3a5872b0c3a13d20bfc34f02fd0c3e1a7830e8eef1afc70347738e9633b23b6c74b19d51da635f8e088ae71f7c2b9420382c210b20b5c16b085900ae3a586bf0e56374c10140278056009c21540f9807e03e23b2c1ef154112ae25582208ec72a5c01f8a9702c215040e84761872623441ea475790ee1c82358c8d10d610d3e1a78aa31dee298c77c434f869e2a6a1e3cd17078d165608e85948eab1f9412a8a9a8a170584285474b99c2084c67147499536342468a86148da71214369453f8c963a9214dc29b068900ee220803a835306a429f44ad895e027625683be80ff02741c8807e892305541c48267092100ee01d83488e8f0fac30c851e8e8b12d427b43fd87f62b441fe446b82720534235473f83de0e3c1ec473d9a3a094468f467384aa33c468f8cfb0ce509f614f81a5050602fc2e4827c8e7704ec0a7846a8e6f0a7c05f836e8e671cac54a8c33026a07e2397c32f0aae2a7a396c21f0e57302c0618c0c8e5333f468886f68427084c54e47278a6e377a392c47f0b92157a390caa112ce0d12202c89908091c7e298847f0c2d1c6e0d285218a7214820d1ca970066068a1dec41112520ef201cca93025e00e238cc2211a4e34f238bc43302c51c561c681548e270fcc58683f48e231c4451144c382c2130a189c61d0626059c2d7804107723942110c61d04410efe30e83be8457187411544d58c3a13520e1c61d038512c630e84b0840718741014385954228ec1c24711969228b21dec3bd02b10a7654e829d05991c3e54e85c90c0d19e654a8103813e19e201cca930072040a1c9c39311aa2a82385c5330a451c1e51d88cb144d1c1619487038aa60cf2105c8d10415164654a80550b211c061ed8e228b8334ac1e383df0b811bfe54a805501b91bf613a833b0c65184e3098a988df714e40d2851e8c0f2a743038ad50aed1be6665877d199916ae2d58a988def34a467884a288df25e423746f590961bbc3ed46f38bde1972378ceb106f33ab475789e10c7502ce6f38de901660de2237c5ef02ae22644ae441f88de2c9420f44099532)))) (q (q (ReplayFast.packedGroup 6 0x1472407caa10b0a15221eacaa1010e0f52123c247154520361c4833a884715bc211480b9542153417383ce90131b0404e480786361c0a360c755100d1a3646886c089132614551447d8912055413382db85b61a3207fc47d01fe0d8a3a9c1b30e0903560b185dd01aa1d4a403c3df0c9e2a6c001873d02b11fe63ae862b0ea502ae05580a7152e177431283988fb318b43ae826c86970a842a7834a8f6f0ffc2ab40ef8dae1eda073c0ef01ce0f3a3b2c3ff0a3900460648035002118862eb862104011ae646e82b68663084454c8cf106611176142845c8d6707fc13a46018c0218e233fc38f1449012602480dc87d311941f4465f8a8e1544556465182aa0fac10142b794aa1acc5a48a22808b020c0228441056d148e33f83371c7d0ab6242855e83d30b5417e8522836b0cb40da41e7855a01540f341d5952e05940f481d48c07194432f840087e71cb41f941c18c06070454b4383803e006426988d10eca0f5a166c0af015a04d435c8a94853719241c141fb83f6332c0ca819b194e32945788ccc84670a6c550422184422a620e4c1c91541089e1668a9c8363089c1194011802206c2330c8d10cc1038e0718a96812302443ec45218a4207c21fcc8dd09a623441fc8aa08c73261c31c4153801e054a2b4c8cd0ad11df63be8aa08277232409d47578eae2a823f3ca2b16ae289223ac47515351cae04387f88bf3239c2fc43ad874e0eb208fc1ff023d0a1e196828688db021423646538fce07c200ec01d003208020f1c023003e08020c3c18703c61d4a2bbca9d0b7215da326c329153d0cae1958aa08a4313243f38803194a330465c85530a410fce39587be859b0a7c2dc82cc87ab101c1e9438d8106194a148ca970a721932147c30d08a60fc2046c28f011a0a4216ccaa1071a0b641ea4017802e0044133859d07e5201629a851e90071f341f681f0892f0e5c28f4495892a125c2bd81b68f7f32e454b8ca507da1efa237c08500fa0204237463990de18e23cec2fd0e3d17e63ce85f89003101418581568fff084c10882b4889f1e1452b82b4824b2a54099844f02491ff61ed8e0e8ff7390433f47ed91a22a8417286608c6b237431a47eb87fe1faa2ffc16f0fd916be2a9831b0bfd162e29984c2824f2a540968126802b026c00a44b38aa612ca2adca3908cf23742ad429b85460a6a0a6ca970a6616ba09cc139029a119a0dec58b116e06f21d6c495075906c60d8868e8b8333ec3a48d170b8103e6549828301f108fe0c386ef047d0fe600f8019012a07bc1fc47f9880e025409680b887b30b9c1ec43018b921aea119c72d099233043e68cfd04660c0454c47f7886a1a2a080c0f502021122110c26304411fd668484f485d70bac75641d583aa2a5a354c48508fe289a1afca95186604d41e042c9953e0d7c58482c88a5b2a84469852c887710ec549420184020fb454b411f81421aa408f439387260e2c246466189a6100c1bd450583de0dea120c213053a141454d406382da0faa02dc05b00c609022cbca570cc21f6a23bca99147211da2c5c58b117206f222cc96706a2123202fc06500be079a1aec58d0d8d0d2e22c859707d101b61a5806d06b90c961cf83248fe30c7c26f47ed833a07b40f347eb850e05523e0c75d08411c2e51d8122844728ec3e940f7844603dc3e0465b8cfe1e8471f42159196196a0b4c8990429054e0af816902a512ce0ce870a81b70d4406d42898a6a149a0e4c1230512072220aca9500aa0ab432143b39d7a0eca0c2c415096505160c2815680e3051403847c1939a273c3e04521833a148206fc15901be02e23f4c96706a225723f3c3c507da1f323ecc2b30c71024e54a812d0125190e54a84610c8519ce3398eac885f114c21747d78c4a22f445a47d394522d7c51247d19a4e08aa3c7c72d0f1d1cce5498c210e65174600d8019003a17423e1cdf509b91eee04e83df153112a654c84a907be02723c7c3c50f9919363268a968f170f9400386888ef311fc2ae46fb88fe1a7a08ac363022a11f2192c3250d191b0e05f85e6828723440a1426f8926086410d826e822b03fc08a467586421de2306c0b302ee0e1a137c26f0df50cc667d8674801325dc52f884d0011050e19886c315362a745518a570c1a1aec3c28a98822b117c0a1811502c50cc654b8533152e1b0c54e81a515362a8c52b8a9914761e14513848506ae2a7a10ec3310902147a0bfc17f04390af643682bc824f0254093457f8b3a099c2bf46c3952e2a740d2853308fe1b0c1ab8a9e8957105c27b422189561f44110477d8cae1df2086c10d01b60d1212dce3f04b51a2e060868a8e9f26b43a747778c3e377a3b9ce4104b5085e3e983868133085c04c442784ce109a28bc5190a2e055a3b7c0a105f11a163138158848f1bbc0a14225844a091a002c0050d091da633a87988d73312435c8c468e43015c3a9471783160eea37bcdf50ecd1b0e2e48a9c80f301e417883f48b33015c3a744559c62390a20acdd3095d0cae4b3872103932ca422a40059a122a6c20a80050ded032e065832b0391054e00b80130d8502ee4918151124a054c38b40158026005405d446d912e029423644d5814a1e6c2cc43238022003c191424389aa090a0e1c1c30485135e26a84d6845f070c26b417f82fe08ba112c17f044913763b484dc8edb1da470e47678ed2) (ReplayFast.packedGroup 6 0x136630f84d88a53187c6f045218a6e1362285c5371bc108ae694822a89d334a43cc41fb83f633fa264c1fb1a01002e0fd800a832b065467f44a3832a34021e4c195001507060e083c888fb07042514435838233f21e2c72d0789108e39684c88317062c1e243fd8a6a0bf4293411b82362a8a170c9ed05c1087e056821e86c70ff41b143e98b9e150c21743cd8efe108a162c31b07990886162847c836306c411042c18e120b02104c32904110c6618c868a871b1a0c301438b871610d21c1c8dd07050c5e51d880a85b70c5c16d431d85520fa2008c31d002106b61c8838c81231b0c54e4085810a02420a9c1ad02a511163c18568857b02a430941079542101408382bd02ad0b8636e851310ee291c4cf42bf912e236c31c421f8bba1b5c398420b8b8e19d20f8c44f154507b64c2844e81f7330400e87cc80ef2a740f88077152a11142e785c90ba607b407d8a9f041601dc22280fb153e34d406280c915de30c40c584c9032a002c0cf83eb19e2191c67f881b0385082e06280c90a1907b655088d10f8e0afc22c41c3899e206207dc44515de01dc618818b1a6a087c14184e9153e01dc618818b03e2111410f8283007e174c2e4820b1542110407d80771862062c0f88445043e14e4141803f15de0b8428580771862062c222821f0a720a0c577803f0c4e008c69a84c9032a07b440d86d11a02070c3e78cf10b81142e0b281da89d313240ca87850bfa1f1465c81c319821f3c401882885c3174c2e4820b1542110418d821f0a7200fc13082e7069100b607d802d05c2142a222ca9f00ee30c40c584c9032a0c6c29086d11a0234d40e187cf19e217020f8c0771862062c54f8d3503e212142648195088a329432986d103861f3c37c87bf0366191a222c485032a16bc40d86d11a02070c3e78cf10b8107c6264819503e21b446808cf10b82090c3e78d3487f70a0c1fd421f9a6a13240ca8ca50ca61b4468081c30f9e33c42e04077843e01dc39684c9032a34d432f81c30f9e13240ca848519e233fc2e08653194a16bc54f421f90561cb42648cb903f634d432f81c30f9e206c6808cf10b8101de415807707ea11140cc8ca5043e194a222c81b00ee209c69a80bf0336329414181a50cbe0cec0e187cf0ca20f2a1fac8271a6a1b4468081c30f9e33c42e04077905601dc5778a39088a2394473856f09d234d4294882b00ee28e422288e511ce2a8c6788d35017e2004619818b0992065432f8cff03861f3c2e0881b07ea2a7a294ca9b08461014619818b0992065432f81c30f9e0f2c6788cfe89d327b405f82130f0a1b7c54d8623053e06fc13d44458b92174c05f844509d2084c54d8d091a6a0a7c1b78cf1194a066c0ca865f19fe1cb40e18d150ca618543e7450f8f9e070a03bc07719e2133469a882719fe133c0e187cf0796170414f86c3194a1cb432943f987d61a7a03bccf1017e34d403b82130f0a2a6c684829f06de32940cd81950cbe33fc0e18d150f9e1854396865280ef33c4577882d0b9229e41058aa1088201dc03f80831536202c2278aa280ef2a7c69a83eb0a1a20bc23082dd06360b9c2208531007e0a0c2c581610692143c29482cf00ee076c1b883f90bc920be652819b032a197c67f81c30f9e17043968652905b00bc54f48199032070a415c82b0e5a07c2415cd35194e066c0ca86d11a02070c3e78cf10b8120a668087488feb1184342453b831613221cfc39f0a751be66808cfd078d0f2e54d8d0707be1daa096c12d010e041200ec755003a1be41e5466b8cd6298437a47c58016133c6788cfe8f770654368c00b1a02133a32fc00b099e19466788cfe88d71634235426384c6194220fc41f152d162e2c587ea8ca31eec3fa440388062a82322c5f30ae5100e201864488d7197c2ef8524835306a43284435886a11aa1faca9500aa1f1203ac2f100ea0fd2342ca9b152a027c14f805d029516ae41884708a0b1b7c2654093952a02fc14f809285db2a5405f80a281230294176809089eb2a841c7850485c32a5c17085390d09107604e84f50b561072337c6490cdd0ce654a80bf04d60ce2211c1570da2108a3b1c78511a2182a257c7631ba612ba345c4370d151c0e39681f0833b06743814827832a1cb42644825863606cc1e6482387d61572410c6ef15451d3e4d2874e8413173c1044787851a09da374c2250ba605fa160c6e90581184e0588612855f374c54f84d909b61e1c29b4207855e081a40fc12f009604aa40ec2cb05f5123e54e85cf03310fee0d2833a86c70fec24780a10b520d8a40dccb907da204240cc5c10f9d205e67885c08c07239c30143f387e6128a40ac38f02aa063c1c644d989b2374c6ef47658aa61d9200bc461013e0bdc00b43bb8e5a0eea409c12d012a04aa002c0050f310cc654e8d3506621e62408ccc10f99126624c8eac8ee32a8405a837a80bb017454d451d85fa1472235c64d0a75115e51c8aa3130a11aa081ca9508ae040a3b5cd151a551cee41f8855155d1b5637186d48e37332c666876b0ee22aba310c6f90c410e0e04b838286d309841b4460186361c6a07bc0f7152911ae2d4859d14550736551887f0e7611ac0e6456582ae0d4430045298b52159220ec73d02810f2e39e83cb0c9d0f3629885530a510b5e5508587083a0f32169c2b3056d05ae16b82d282bf057c0b5451d872e)) (q (ReplayFast.packedGroup 6 0x7b651c81ec8b2f1a043fe84ce8a4b02bc3c285248b2333c41a7457b9536198c3f084748af32a6c3c28a570faa17822b5c5fb0dbd1496377884b0b2d148e22e869089cf1d043b78590899f12e4291445d866e11521e8c33f000e0baa127c5d3153908b62a981b308b907d620383d082cf059c1168e0d066e092a068ca95054a03440fa40d381a6093a25bc195099d11ae3848690811f023c3cd82fa88cb186422ec3ff0679045654d884b15461bbc16a862d022906360c68156889b0544557442d8f32098a0c6c88105fd046e0c682b302350f4e65c83d287ab18343d04201882e08021e9ca97194a0fb423242018e9608021b8c4230ca50a5652c8294858b26140ee429d89921d2214ac8cb145108163f2863283cb2a6c6f38de90f8a1efc27388bf0e9a044a0eeca3b0f0a295c31a418f81060c5a01dc3710075054e1dc86e882731b043284073953a083414e4027804e2a5c54e8725153d009e2bc8a9d154606cc2e4870f15360b1454f8553004e02f44b3861308fe0cf40da83570e5e0c9c29a818f0cda07fc52b878511a2060433b848d14e201cc4b388730bb622cc0b48205027101ce089856b037a1822013c47f153a2a7c23581b30b92009c336407198420d3a013c1b30b920d5c14a82a715420e3c29285850886163422e857b0bea02d41ea844d096e0f4c04187b702a610b4407807303ca077401380708af72a841c785c9036614942c284430ee111ae54f8a9d0b92086410d857b0f6d117623f846a858b2a742e481b3058a2a7a21fc58308b910ae34186e088173ab475782eb09fa001c1b683a506f20cfc21f840b089a10aa238c83d08e11dd61d284990ee1130e25284f4878b130c1e240ef93ae1dd407740fb9a12171c07d876a8ecf1b7c2ad474d907a2144557470f953a08443874733839e10ca0a2c5ef02891c261de857c8af32a5454e82a5017e0ac42e48579043615ec3db8a9e89f703a4078830685af2a84173844105ad0f662c283d881832a5406084fa8b6306f42cf44c38b6220421dbce2b0f8a1e7a0c1c18b0b62060a1dac3b7076a130a37cc4ef1d351b2e74786ca8db31bdc2b487bf0df1059e1248e4102cd092e71f824a8c97330436c44f989f23aca276c64b09d91b2e3258ea68c7338c472244e39c5e138a268ce2f1c890f261e484d08017002c26844cd899a1342267c3c9099d13c600584ce898f3b9427844279dca131a1dccee5077100360068426843f02c410f45a38ece2a82026c0e900990bfe17f8aa2888716fc2214589865a18e2103c5a3040d070621a81c0871b1e4c1c64011801a00422a8c709153d10d61e28434876330cc652818b152e308439983b08307060c3e645478a261d340b14541863e1382297c5410d950b5e130836d010e0b5a292c52b0a8e149218ec5510639110e297858908861172409c46100aa204a414c2dd0fd507d604d81f4904f002c2678cf103f5165e2b985969033008c0a047698f8a0eba328c65101391be637c87688f130df43c4480b83ea2a5215ec2bd077d09a61348220812f025c20383d68cff134c33f48039a2210d43b687b48f8f1f143c042bd8f7e008418840239a3e0af468e40218046008405947c5814e02a41c347bf815e02c41c3401b8032006c05947459542383c19b87448f3319f410b478f813a0c4423e4783871e07bc1eb477f8fde10a23b6c1e30281107661083bb15261eb420e47678caa2334224475394aa1c1a3a6c875133d1cc604e872d895e385a301ccc10c0513062c384c08da33424368471584560f7c3e845ff8bfe0562115c7b504551c2e3e485368d872a8446586c287631bfc21a8d108457342468883b104551c263bb85688dff1c6400e84e88c2b371430a46f98c421ed2368c7b50da10d1e3da83468837106c10046158a5218521d8ccf10f590c3e1878ebd076118d64688a2e895b1b042564085912e21b404245fb90da18d22b4c6f70bf615a2368cd1109d1048e46381228d970b9c1a441a18026003c0d088228d871c2c55041d5952e14cc0ea469f879633cc2e0450b9b8a142a2f2c0570bc90b1623f82c48d172a5415286fe81172a6c130808b06d90a6e1c7829a8ceb086c30c45bd813a00741df43c39b8e0f0a17fca5705fd0e461c8871484f72a7405f85bc84ef2a7413d8aef04ed197e07880ed06910c762d1831c80532a5c2998028816702cc54f4653878a206c65345af997216ba328c6210f5918562b48dd31bb513ee54a845b01450c9654a809f004901a605a859300d1093e54a805103ed091617e86168117025c2c98253048901a612784fb058d01360268069011500061858aa11476041c40080890002185216fc2df064918f61be8780811b052432a808c85930bc4164408d86a2176c0ab408b811a022a139c28d04e510ae09f842a8c7306ec018461f842219ba30ac0d90c31012654a812f009112ce24284b28c27173c3a943c5878a1f3436c86cb077513a66788a990e3213a41ef8d090f59180e3e685b103150a463d685b108f9018614880610c7916b64f685ac8bcb01543a6436186c217722e3c4a30e9111961dd87ac840f119410341f580aa07d20c5c18b0f9a1b6436587168b5f14ec66086d91036329c38b458b952e32941f6878e838713340e1450f8792128c26787490a1d060e29d81828ad337dc3b345379bee1db226ecdf709b9) (q (ReplayFast.packedGroup 6 0x27c230812b00fe01640d9805b093a120c25083eb07fe039c347405b854a02fc02a8aa3004e00dc0f68a9b013e11840958133063a207c221824d1a1233c403f82dd05f232940cd81950ed6133469a87cf048604c440980691d3608247258e2300b2383c0d986471b7a06d42908dd3063e162c03540379546009c18580bf054a06cc54f855300aa204c23082dd00c6105404f807f02560aac2428b1709060fac1ff846502da013c16581830e2200dc2d4816f00b6079a155c06319e20a9454f82dd00fe0be4652819b096e0654221831d017e118404f881f00aa04ac099824d102604c403487291d3610541048e4b1d160cdc7118aa3004e0c2c02c8e0f036634d415586471b7a101411782cb1ba6136c0c187f11a1209643b581530f9e1a440da829685f302fc1b7820d0fd5093639e824d04a207bc27982e505e20ddc18a406986fe1a2403480b28307174c52b878505f60c042fc86650f661bd2031ca9f05ba2a8c01381830906121454d878514ae0c2c03185530366174c5ac8a71067a1194197857301a1018e2ab871101a2018a0c1c2a5017e2a8c54f881315360c9c01387850dde0f7c68382091c963a2c19b8e23061601647078135036634d43238dbd030217f46e985571866202c29d80a107920be423d822f109a20ec1f284db0fe20964610818309461a7c3e787270dee0a5c74d84c680c7018c1654557953610142ab45fd804e06cc54f8647030236f454d878515461bbc1ef8d070412392c74583371c46016470780bf054a04d469a85d316b229c40cc872f19e23294266819b045e06541e587cf0a421fc412c8dd30ae630cc405818b014215b417c847b18421c6441d847d0c2a17641f2809d052e1e7c3c087cc8ae7060454d8785061610141a081090846212c15981570d321a9430485f30ae606f42ee85778c4a10ca18bc441010e101c18b87611451155e1a0881c864f1ca41bc842300910aae05f82a5036619b4039820f0ec909066de8a9b07be392c68383371c46066c1e4822f032a0f2c3e78521036a1fc43e441b58dee374c393406b8e4e15b43dc842680b3009c4688a3b0bfa2a5c551830b00b2173c2e987d30f0a1e4c54f8a9b08b2105202ccc210bfa32940cd81b3017e0a946788195004e2a8c51d824104f604d469a858b07ea205c3e7805914aa0f6c35687531d16121454f88250e0a155c0da8dbd1c960c9c29085771536341c0eb857b07be16d42b68c33070e1c646e9847d0eee176404e870b0f021384350825908ba1a4402488130e52054c74d40599a6a06cc2fe8ca5033602fc1528cf1032a205c3e783f504f6009c120866d15462a5c51d8a9f00aa204c23082ab090a016422782b5153616a404f807f0e2604ac1ff806b105d0aae1048e4b0aa60cdc7118cf1004e06cc1208a3b1a6a155c0da82ab064e36f42bb85211536341c1ef81ed0b6a166c2b687191d160e1c1bc8dd30eee176426f870b04b20a5c34881531d3520be076865887731a841dc45fd804e28ec0cc80bf03660a0c2fe88d10ba61f4c55147d59c561f523e6c4cf0f9913b612d84ec905b1d1412c879f0a46054a415c79311c6289a3b7c6e10edd203e4e986d48c43136c29080210f7e18841154809890a185a276c23502a714fc27681528ffb3a6c213c3371c461c2c14b869107361e7c21347c984b21f22263c4eb098d1f6e715857d04b21f56340825b0c811f0e27586150f851f3634886408f9313ac3e1c297098f131c34887c30dd1109e7158681044a093c1b341538dc2109c0a94641844a3a6a1b3c64109de131c1b3817e877338ac340839b044b190427784c7044a0d9e1dc86e107660d9c2e647c38f860ee2100ccf104022a623e1c53f0dc1080634082010f350d9e1b38e8a89e30f1427847b7899213c21e2c3c50991180e30184c88f6b1764274c34709d11d9e67884b681a70a7c0694701857e1d9a26ec2f70b71121e35d84df0bb20df41bf824d0e31106e18f87f10c2a38dc71c841708361b421d3c3c30e590b6e24383a705b510d621a870109b91e6e71186810ff638dc71c874b096a24a436084b08e432a5404f880b0e4207da110c219043608823ccc7f313b610a23b8cdd30bb107861d58b2703c112ae1bc84ab09f11dbe0d785cd0dd21d7e758830e8e9b00843df880883f307e40c186d11a691d1619b84348e1f15cc0b186e30fb51c2613183c28a4b12bc0e3c2970d2106c60d882631b8e071a211c0a70a49023e040808e878b108c1e283708c0716bc29d860282fb3adc0be43b39d6e0eca213ceb5084d1b8675a83b28a53371c29444c79d7a131a0d7cebd035d138e3e184e289bb1374271431f863e138a26fc7c309bd1aee26e84de89c31f0c270443589ba13821e3c435078d14de3da83c6895f12bc29b46a1895e386233bc7c91c3112c62588a9e897f157c54f418d831a2a8a148c4bf152d03ee07d8a9a80270a441f9400d802600322b1c6df0ac50a5651d878505290d863ad875f06c1060e0c1837086d3118402a831b06d1187654d8d0707be187225fc533097e074208fca390a0e0ad2069c0d31529035e22d80d7023d0d8e4c286a0852f388c19b857c816b07fc14b80b506c5198e7118744840f153c103418d85660632329c6f70c2a00843df86bf0da1194654d86ef0f8a0f9441d86308c6b234451d8a270d760ab2319c4351a21) (ReplayFast.packedGroup 6 0x3c54f405391a21ef201bca550e0e132c159400f806e01ac54a807f05ba014c007820d02ea06a454b808911ce23944004089804e00dc54a861300d604cc2e9806d066e110c7118d35011234240298cf1186201fc0ba82dd041a003c0d48ca5031615b40d985c50906056c6e9853b0ece08bc0ca87490f9e1484393848702be05cc72585530312383c0ce806b004e00dc54a86130266174c036807f00a605d416e820d001e06a454b8d351862022465281b3088617142418dd3066e388c6848cf1031615b429d8767045e06543a487cf0a421c9c24381730312383c1f6818102be30840cc8719103207e20ccc727194a2a5c03581330ba6184c725803718622a540138d350bb2185414b8691073606647458985036a1c444188a5114963a6c1f28426836b17b44528de90ff9066619b8e2300c60664340802307a9066619b81b5016206620cec48d06b212ec2538e8b1d5a096474d81530d220a5c2b486f70e32008c306418980b21e4c22c406d8cba1a1c0ce405380d600dc54a81b300fe0b741ff850d0712014c1f08a9700da239c472880080db01ac03f850d02da04cc2e98613006e2a54013806d1c1e259c02c848d112e1b7a036c06b03660b741c4807f0a1a014c1ff83e1088604cc2e285890aa60624036824d06ea0942036c16d1842009c54b830b006e2a54309806b0266174c0ce8d35011234246788c31194a062c2b687190a7606543a487cf0c2a0a5c19b84431ba61c9c2e28767045e148471184871c961a441cd855300da0c3414781c1004e2a5c1858037152a184c03581330ba6067469a80891a1233c46188ca5031615b438c853b032a1d243e78615052e110c39385c50ece08bc2908e23090e392c348839b07e2186c2f782b30be606d2036cdd3031615b438c85d91c460cdc0368e9b084e0d9c3df8681062238ac23e87308383225c2f741b59c46062c2b687190c2a176414b869100c61a04715879f0e5a00843c7419d91ba197434182d282bb142c1e184268267154c0d9819c811302240998a9e8113022454f41198d02018a077ca570e22023c1f8898f0bdd02260358037152a022447388e501de120c106811910022a5a077c8e700d601fc1ff850d02da014c02382cb05660b0454b4089804e06d401b8a95011222640c14089836a00dc54a85d30b9e009c52b8711131e023c2f783f112f625d40ea81ed090a01ac1068119194a2a5c67881b302be374c3c283011462145402c8e0f1c9636f40ae8e8b07be30c469a85d51842066405480ad01621b9c19a8089066e388c29d84b7045e06540c585c10f9e14843f8825905ca0c440e08e9b03c902261e7808907ba03bc15c41e58e321f0a0ccc3371c4614ec25b822f032a062c2e087cf0a421fc412c87270c1a050437b81c1052e1c6434885d903310756013806b00fe00dc54a850d02da060a0dac06b00fe181c106822d153d057601b8a9500d62a7c01381b30aa6184c0ae85d3033b181c19e820d041e0ffa0ccc65b00c5064674d815280d700dc54a81d700d5057646e86b9011e263c379406b953601ac54f8133804e14c422081b30aa60c6c281801110120fac0c7844e80d733c4013803700d6174c0998dd31a0e30c429d8a9b07be0f2469a8dbd045e1e1402c8e0f0b9e392c19b8e2303da3a2c0ca83cb0f9e14843f882590ada1c640ae413395361e146188a95031604cc653416f95361e14099415d95361e1402c8e0f066e388c30a85d9052e1a4403186811c561e7c00d87c500923a6a09cca9b10961822035c1b300d6201c54f406b80d6184c54f406b9a0e00dc618853b15360f7c1e48d351b7a08bc19b8e23004e07b42218e8b14ae1e1454a81b31c9601ac74d8a9f1ba618d416e855f055a06740d08e0f089e0aec19683890722153451a81e50bce09fc26d8cf1054e1fc40ca825907961f3c39386f7052e1a443ba815280d700dc54d80270f0a2a5454b806b02670c2c2ab406b953e36f46838037186214ec54d83df079234d41178ca50316128c34f87cf0a42009c54b81811c960cdc7118a570f0a2a540d98553067a0cbc678856d0e32142c6e985d90d7604cc29a85a51d36113c15d8a3b03ca01aa099cb5900e50346618818b10062a52039ca9715361e141a084051096200437782b30c1217cc22787af0f6218c431282d080d7383c213401398622a543d6876d0025018e1b38e9a80b3234411140559d5a3abc27f89df027101260f683af1d16054a01bc0bf054a009c5518037152e06641b785d300aa1ae4024820d041e016454f40498092015202cc3ff0965015654f80bf054a00dc54b836f0aa60154143881308c2016404f85b9103e06442ff4059817e0a944098037152e154c2478283194e2a8c02c8e0f036634d40138a9b03da3a2c2e881d5064e056405982f119e20da41208e9a806f00dc54f405f94720d8a01bc05f006e2a8c185802711ba01fc02d841512f2018c35c898f0bde0fc2031c0bf0366174c039822c80bf00dc024ca9f004e2a8c02c80630d72121452a88dd153607b43c285150fa6075c05f82a5009206cc2a980551026118440580d109ce0b7405083ef05ea11d420187390f5e1ec40ac841f00be14cc3f5815d059d018e0eb81b30ba609ec54f80bf054a202c34583e707de13ea01bc037153d016e2e7838a806f0a9405f80551546009c01b81ed1536))))) (q (q (q (ReplayFast.packedGroup 6 0xeec29b87cf038234d41f685370f9e108c0d582af15423a2c19b8e0f1a6a36f429b87cf002233c427441c18da21484684850b00221fc47568eaf13c214043068427078633c402a41ab9d5a3abc339833513ba18943ae862d039e10cc45e81ab037a0ae423841b585ba01fc30c81a6833b1e7c3a683a68333174c0128a7114d62a8c55082dd00fe18640d381990506068440641999b7a34d4652819b001e2a5c40d87bb045e128c1f68aa105ba01fc30c861f1d361e142218e0f1d16392c65c84230cd61f7c3ee8dd3070e136c0da820d19e211941c485c10a9e0cec3e782810e4e066437b819d105906d669a819b0f7608bc26d84a31542110c7078e8b0cda0a7c150829318621c5c29b87cf0e4e1bdc0cc882d0bb233c427441b3850606942af81a1067612041c441ad952a02fc0498ead1d5e0e9439484ff09fa140402582ed0672114423482310b4e09da0d3ca95017e034c113419d87761ed20ccc2eb02f705ec19f4027954216147568eaf0a02130a012ca9f004a284450d8a7114d62d642e98aa31b7a003c65c8a9b07be341c0058d35045e1c94652819b152e0fb440884a30d3e1f3c2908aa11c1e3a2c72583371d36009c71187f104b201ac54a8c33026a049c38b871919e218543d68297013a1a441d3853f1c5613bc34085cd076605f4374830f09f2198c610802a832b2a6c3df83870ca2276c36a406b95360b043c285790682108c09c811500d620041a887dd0fc606f44f987350e8617cc55781630d7a15da013caa11d3616141c7840305ba0cdc54d800f1b7a32e41ef8d07001634d41178725194a066c54b83ed1022128c34f87cf0a4211fc3c28e0f1d1615ec0eb8a951866374c09387170e4e1c6436c854104b201cc1ab8cf10f5a02741d3845d0d2214fc27780271d5a3abc1bc8501094a006427a4073837606e440a40279a6a2a6c1ef800f1a0e049c38c8cb9194a1c5c09a8a9707da383c5508dbd19e21eb404e83a708ba1a4429f86e1035e1ba41878eb10b9a133c61084b0804b2a7c55083371b7a003c65c8a9b07be341c0058d35045e1e145388a6b16b2174c7078e8b1c960b745518e9b14ae01cc54a8c33017e11842d786030d3e1f3c2908027034a186454b8ca5035a026c1f6871719e2097c01284e90f5a17c439486150a16027400883c30af6085c41640279b7a003c65c8a9b07be341c0058d35045e174c5ac8a6b14e201cc61986030b5e1a7c3e78521152a02fc55186ef14ae3a6c55087851c1e3a2c725802705061acc37e8cf10bc203fc3f2856d070e1cac38c83790c2a142c3b8882c804f36f40078cb915360f7c683800b1a6a08bc2e98b5914d629c40398c330c0616bc34f87cf0a422a542308aa314ae3a6c55083370f0a383c7258a97194a0fb438b87970e3218542a081951b7a003c65c8a9b07be341c0058d35045e174c5ac8a6b14e201cc61986030b5e1a7c3e7852115420cdc7078a9707da329438b87970e3218542a0850b152a118455186ef14ae3a6c7258a31140a06642a68e8b1c9636f40078cb915360f7c683800b1a6a08bc2e98b5914d629c40398c330c0616bc34f87cf0a422a8419b8e0f152e0fb465287170f2e1c6430a854104b22a8c52b8e9b0f0a0cb4013853506ae120c1c88cf10f5a02741d3845d0d2219040c58681093238ac1bd8e23080e15ec1bc419986860bfc12386510332071454a80bf1d36383c5508e8b1226374c35b85d90be2069c394882c8333109c6e985d8832b113c0ca80e7074d06567458259152a02fc54d800f0dde0cdc22e86910c82062c3408eaf1c562684089857b1c4504ce0e3818a824f16bc65c8a97194a0fb438b879682270de419a85f1024e1d740ff859881cf003c65c871707da34d454d83df1a0e027467887ac80e73a6c5518a9b0f0a383c5508e8b001e15e40eb8109084604e41c380a10fca01cc299855f055a02242a68cf101ce2a6c5518785027206f43f183411096295c185880100d604541a885f30e3a1c8c4f987430e66044a073cca704823ab41bc84990936021c20380b901ce112a039ca9b15461e1409c81bd0fc6108c1a0884b14ae2a5c185880106a2263c2f9807300d604542ee8113164a27a43a1873280d70c2c1a88a9b0f0a212c40081390fb21912013ce4b1b7a32e454d83df1a0e002c69a822f194a066c54b83ed1022128c34f87cf0a42383c1978b5900e630cc38b87970e3218542a0825914e229ac5508a31004e0e9c22e86910c82133c6e987810f7e1942013ccb9194a1c5c54b83ed15360f7c683809d19e21eb2007ca9f0c262a7c09985d300d62a6c00780271541062e12c8152826701ac54d8133153d009e01388d1154610540bac05902b71e440c440e389a213b2035c06b004e003c5508a3b036602243238a9e811312140f8406b804e1e140078aa100d6174c02c8aa280d7003c5508027147606cc551844f090a1cbc04480e3017e2a5454f813300d60d5a071c0e302662a7a071c027001e2a8451d8785152e166c551844f090a1cbc52b896711a206cc54f83570a6a16840358a95054a09ec377880b051a16d4050816308e61d0407140898abe2a7a035c53511a201ca00ec1bd0b6d003e0078aa28023388c3f886150f91003e007806b00fe004454f401398621c5c6108a95083a175c00e8013013900460d985530a0600441f5400f9b7a) (ReplayFast.packedGroup 6 0x2a54049863b18661c5c05f83871a6a1eec11784c91ba617043e785210e4e13a42ec8197072e0bbc111419783f20e1c725819716b2174c0078a1b03e2005a0cbc11d1d3501be6788dd31b7a2a7c69a800f03662a5c652819b103632e426487490f9e1c9c3dd822f0a4234247258e8b07da388c0d58e0d049a392c6de8d09153e34d40d98ca50336003c54b881b0f7608bc65c84c90e921f3c2908dd30e4e06ac7068aa31d160fb41858a3b1c46091c1c386f7063e09641dd83d309d217640ce8e2b09a21a440cb8dbd1d162a7c69a81b3194a066c0078a9710361eec1178cb909921d243e785211c4634246e98727035638341c386f7063e09641f683bb07a613a4118859d0422342469a800f1972004c04e80bf053e027c230805d0eaa0bbc158881f02b206ec133806e84630e9c3c08e2b096a13443b98230832f190434087fb1c6e1d2c25a81970959093654a8c33026a1c5c27487ad0bb218540ce831f1c5609642688691002e1904610879a848f28ec32b838d020d08c65518dd31c463a2c1c38781096a1fec36586f91d3608b674587fb0b9a0ecc0be86e9061e12ac75841ab801e2a7c0d98a97194a066c40d83ed1a6a2a8c6e98e231d1632e419b861f1d360eec27487ad0bb21aec12c81ab0042006c3e287bf0d820ebc04e852502a506ae74583371c461aec12c811d0e16015414b87810355088e74d811c838f28ec0cc898f021a07c429a81c6821b259c44b886d021907e63c28a3b0b35005e54a80d3017e0a7c302801705621844074849083e3066442588970bb61f640b141e794762a8c30f81b5089e263c0cc41bd90760c1200cc5d31536009400c8a3b00822a7a08ece230e16138c0c58691052e134470687a080831c94044855e80332a8c7458e4b1b7a003c65c8a9b07be341c0058ca503362a5c1f6881109461a7c26b8d350f9e148400c8e0d004a2d640ca87190c2a04741ed854104b228ec5358a71037a30cc6e981010bb21e7c22a869103ca1e0425c868119e23a6c54a813518662a6c00783ed07be341c6de8e4b197214fc27785cd076605f4374830f09f2308402041e59972329438b8a9b152e0fb41ef8d07013a33c43d641c7872e0d5a08ec00f152e00645ac8a6b14e2009451d81011ba6388c54d8a571a6a38341ef8d071b7a0474715879f0bb21c640938c33017a1014159806a823b3a6c7458e4b1b7a003c65c8a9b07be341c0058ca503362a5c1f6881109461a7c26b8d350f9e148471180191c1a374c3938b5914d629c40128a3b02021bdc18f825914ae1344348853f09de071c71b8417023a0de40c586e1143606bc03586e918660c3c38b8eb10b9a1fec25a8781013a33c43d641c79d363a2c7258dbd001e32e454d83df1a0e002c652819b152e0fb440884a30d3e135c69a87cf0a42388c00c8e0d1ba61c9c5ac8a6b14e2009451d81010dee0c7c12c84d10d2214fc2778a570ba61a0432085cd14360ecc0be806b0dd230cc18787171d6213e427b84b50f0233c402a41bd86162a6c3c28967017a04e44008351038d065654b8cb9194a066c1f688111a0e0eec3cb41019536295c3c28de9032a06f4080847483ab36f40078cb9194a075c6198717152e0fb46838d35033a33c43d640719a0e0f4a00cc5d3004a2d645358a7100e2286c508801880e301c4551406795360f7c683800b03362044251869f09ae1f3c29086bb04b213ac38b87ad013a12bc2be86910a7e1b840d786e9061e3ac42e6868103aa38aa00cce8b15462a7c54d800f0dde0cdc54b847f1b7a32e41ef8d07001632940cd83ed1022128c34f84d71a6a1f3c29087851476392c16e8e9b00d62a546198135017e118403981270e2e0d5c0e087190a5633c42cd83870a16374c3d685d9013a1c2c3c087450d42096422e86910a7e13bc0f28a95017e16147568eaf06f2129427e85010032021c39585f10e7e019c15485f483cb1b840d786e9061e3ac42e6868118420d3a0eac6a1184200aa0e3c86d0b6101c6038802515362a5c51d87850ba6374c2cd8e8b1c960cdc7118dbd001e32e454d83df1a0e002c652819b152e0fb440884a30d3e135c69a87cf0a42009451d844f131e066461981270e32142c2ec86bb04b229c453581950e160a5c34886410d0238ac33b80e70f0107063ef85b50df901c60128a9b1ba629c45358a970ba6295c3c2857b032a0f6c69a8e8b001e2a6c54b8a3b089e263c0cc8a951c9636f465c83df1a0e002c652819b07da2044251869f09ae1f3c2908c33024e1c6428585d90e161d1412c8717026a33c43d6809d0f021a8422e86910c8201c434041ab8d421f520ccc0bd100100960128a9e80630ebc0c54025804a174c7078aa11d1636f4725800f197206ac00785d3004a06cc54b8aa31d3636f469a8ca50336206c3dd822f0332128c3a487cf0a4234241f68e0f19720eec3688615036632940078cb907762a5c69a8aa10886383c6de8e4b066e187c16e807f0a8218646e98031041a19b414f82a1052633c42ec8e8b04b2003c65c83bb07da383c55087ad0026067422e86910316089419f863d099d00c62ec8e8b04b22a8416e807f0c32187c0d98a9707da34d4707850d07120ffc0188cf10f5a067422e86910316089402a83af0f8e133a0d5ce23066e187c55181b51a6a06cc74d8a6b14e22a5c65283ed0336206c25187bb045e)) (q (ReplayFast.packedGroup 6 0xe3440040a7954601cc12780a703662a7a053c01916b228e405b851b00e6187c03f824f014e02fc057830b130a28e428d89ed0dba10141c68a9f1002145c16e886f0c32267c35a89a9023d02be0da8a9e814f00645ac8a39016e146c039861f03da003c65c8c21078a32940cd881b0e920fb41dd822b1b7a34d4368850b104e08bc2908d09066e388c05780a70c9e0b341278e4b18620efc1e184af0e8a0a5c74d8cf11ba61a4425883b881b7148400840b7803201cc06d8aa3147227b436e824f130a295415f85470ffe18943ae80e9153e02fc06181b3152a10844bc8801072e199c33681ff016d036e00c8a3916b227b406d8aa31b7a34d40078cb902a2209c1178d0900e601fc19b861f1c460e1c00c8a3914e229ac4f686dd07da093c72589850a8e189454f82dd036a06cc74d86190c5a32942f68cf10776066c14681fb0c9614dc11586d10676148428580bf0186032426f80130b720f0c336842703fe383c4b385ad051624fc07b40db81b60c2c551415180e6187c00c81ed1545048e31287c081f7259c091407380e6006454d86dd0f0a1f8407d8a1108ea03d423b40fb83da2a8a039ca9b0032135451c8b5913da036c03980fb13da1d7436e8625049e2d6454d8a590f0a28e435484bf08421c341cb85ed051a13540a881d71545054654a80bf0d662a8c54d86ef0586159207dc019153627b45ac8a3909aa036c03980fb02c6296450d81cc81f707b455140db954214b43ab896710ee036a039c01900e62a8a05aca9b10960972039ca3914e229ac5ac89ed0dba093c4c28547001e1d743128a9b14ae1bbc4c281ed0f0a01ac54a80bf01d2086c10c8a9f017e110c23f838f0abe0b741ff84610bda01cc23283430ab20a3413a854f08c6071405a40e993da1b7424985ed08420e5c13940378e320cc42498126804b14641e64019849e00640d5802501f6093c01b80191d1603a40a88aa2835703a454b415187b6065c6de800f1a6a32e4652819b10361edc11785b3099230cc38b85370f9e148467884e90a1605e47258a9f1ba6024c2ec80b30e1610d412c8179012602cc54a810f015202b433d8e4b036a38343cf84550d22054c74d410f817e097a07dc24f003209fc1278037003200941498aa3049e3a2c0128019006e29c45358b591a6a003c05480ad0cf616cc6de8e4b19722a7c6e981b3194a066c40d84c90f6e08bc07d824f0032009401b8b59153e06cc5388a6b14362874508861f1d1611fc1858a3b0dae1d644b381510186043c4ba87590dae1b943cc81ab057227cc4eb845e83571b9424585950fde18fa087c95d0fd20cbc32a8385113a227c210851d021d054654f800f197232941dd861f04220c2c36b815112ce0d440b88655070a0ba444e889f075a08fc16841519ba608442aa861f08fe003c3728a3b1a6a1b5c4b38e4b1d3608c41cb833b04e60ea420485950fde1fcc400845f10da27cc1a2844d0b3d03ee0d58e0d01f602fc61887170a6e1f3c290872702a2225c0cc86d10bb2185400d8e9a82a3374c6de85b3194a066c40d8cb9099214dc3e787270f6e08bc2908e0d080a28ec05480ad0cf6259c72581e7089e1b442ec861500363a6a07dc30b0dae1d644b380fb06a219541c2889d113e0b44210828d049903ee6de8d35001e32e4652819b10361edc11784c91ba61d6436b86e50f32101451d85b312ce392c0f3844f01f61f3c290872702a20eec36885d9044628ec3ac86d70dca1e6472583a90fde0f9474d811c84470cec1cb81df10620f941114293952a02fc1fd825f0b6602b40548d35001e32e461986030b5e2a5467885c10f9e36f405f83fb194a1c5c274850b07ea14847118e8b1c962a7c6e981ab012611842ec8e0d042e0bb438584350f3e0ef43ed427f952e09ee0d98a9e84bf0a7c10882ef0f0e0e5c0ef401b886a388c08e818b003611aa126c397067505464b3840503ce1d6436b86e50f3228ec36f85e90f4a21b42368429068a167c4eb89a502a22abc39d82d50b561a6c34a895c83cf1d6436b86e50f320c2c4c782b30bde10ac4ae86a30d4e25d42f589f313421dfc55741ab9b7a34d40078cb9153e06cc652819b10361edc11784c91ba6392c0f38cf11a1203ec1dd84e90f9e188428581aa847f186413942319b7a16cc652819b103632e426485370f9e1c9c3db822f0a42187c70682111c4602a4056867b03be078441882730f0e27cc0dd81b905420e042bf87f10b06160412c8cf10d1213ac27486f70bb215f43cf86911c5614fc340876e806f006401b8a9701d306cc54f406f8a46062a01bc025003201bc4b380e900322a7c012803700dd03a670686c3154602661ed8e8b1c96065c6de8d35001e0fb465c8a9f036632940cd881b099230cc38b85370f9e2a5467884e90c2a1f146e985d90f3e115434887bb045e136c285843504b204d43ae862504622a5405f829f013e0ccc069847f0422181417782b10b3a1e1c074839704ce08fc1cc80990e420ffc1fe42318c821a0425c87811842098a0f8c70b0e9a12ba0cbc30b118e259c23781970616231c4b3846f099617ec4004037918e259c30f8aa3036a0c2c2378037032f1e4c2b5413f827e02e2037c0190ba600945ac806f19e2006400780250ba62a7c55181b3152e32e47258dbd1d160fb4652819b10362d643c28a3b14ae1aa40f381f9038e) (q (ReplayFast.packedGroup 6 0x5600180b10366171416e833700322a8c03380b51c1e388c6de800f197207b44138d35045e30c430185af0e921f3c29087f10122329c38b8443034a261403f8e4b012e005416e8533034a0a0c51c81730f2214341c48a25006616240d182910c4e056425e8660802b01ec0b685b902aa0fac00a8e9b02be142c05984271ba6176203dc0b51c1e261451c81ed1c960b2c3e98a2d0f2629445258351091a374c4b2896b1d361c9c38d86d10bb2109c034807b0f1502de31482f70fd5005668480051842005205ac68d11a2056a048c6dd13da0c2c202809081632a8c033800300fe006454b86dd13da0c2c048816d080a1c343118a95037e02fc14f8277041a143454f4091930a28e416587d3145a1e4c36f851710de18da033c61f0005010e4f684050e1a188c54a81bf0c09009e29b83c703c616cc0a0400380062a8a011c6330bee1e5a00ac0d10b661e5a001ca9f1b7a003c65c8a9b07be341c0058d35045e009c05f87850032005402c8e0f03da3a2c52b86ef066e392c23080030b8a010c54d801503da110c3c2801900b2383c745816f0af204e42118109194e0e1c3f280a100463a6c6788240808730cc2d786030d3e1f3c29080ad008603fc3f081ff08ea0284678881f0ada1ca438c80111d35010e54d8785001e1bbc52b8027017e118405683370032005402c8e0f1c4636f465c83df1a0e002c1178c330c0616bc34f87cf0a421fc40f682171ba63a2c7258259066e388c39386f7052e1a4403186811c561e7c2ec871919e215b2001c003004e0a1c54d801503da36f40078cb907be341c0058d35045e02fc2218785003201647078e8b14ae1bbc0d28283066e392c0218a9b084615e41c38015003205bc6538a9f0f0a016470781ed1d16295c00181a50aba0ab474d86cf0d9a33c412083790932021c0fa40438d66024413c86fd10463a6c61980ff05521f9467880430b5e180c011856d0d3e019a056ca9b0e5608142f840678fa21c6406d4027953600543c28019001e341c6de8a95186215e421185af004e33c42b640279a6a32e454d83df1a0e002c30185af0d3e135c1c380591c1e07b474583371c46392c3e785210fe2096438c8615052e1a4403186811c561e7c6e985d880473ab475783a506f213f40438407004602e409e8aac802b172400181a50ef22a7a001c0030c92005454d81ed154500565518e8b1b7a003c65c8a9b07be341c0058ca503362a5c1f6881109921a7c26b8d350f9e148400186490f0a0cdc71180191c9605bc02c8c331c1e1c5c09387f10e32096430a82970d22018c3408e2b074e027467887ac80072a8c54d8785152e00641858a5700061b744f68a39130a28bc47388e50596017c2b7862308421d742a387e108ea03d423b40039536295c0078a97061636f465c83df1a0e002c652819b07da2044264869f09ae34d43e785210f0a0cdc71180191c963a2c0568e8b1536295c00786ef1b7a32e41ef8d07001632940cd8a9707da2044264869f09ae34d43e785210f0a0cdc71180191c96000c74d806b152a30cc05f80150e2e00dc013800f152e01ac54a80bf15361bbc3c280191476077404a80671d5e26840898461153d019e54b800f00d62a546198e9b194a36f40078cb903360fb440884c90d3e34d43e78a9b07be341c05f80370a1604d474583371c46392c6788dd30bb2019a013ce0f0fe2185412c82970d2214fc37c8cf10f5a027401383a7056238ac0ff86810bc2182407f85cd0fca0ecc0be872b02fe18ec3af40ad8aae1ac46198e0f0e2e049c3f8871904b2185414b869100c61a0471583a7013a33c43d640958b362a6a035ca9b14ae1bbc18587850302101405a82cb056604544fa806a80073a6c7258dbd1a6a003c65c8ca503362a5c1f6881109921a7c3e783310a16341c678801915361e140568c330e2e1eb41ef809d078607c414b86911d16002c26b85210e8a096454a80bf026a15c410d82190a7e1be40138cf11d162a6c3c283ed066e388c6de8e4b197228ec2cd80671d5a3abc33d83790a02000c04a8783153d009e23f8e8b066e388c6de8e0f074e38ac34085cd076605f40bf830f1d622a7c16e83ff0a1a162430c80270a3d02b610d82191536295c3778405016a2a7c15982dd07fe045430c83428047021c20c813e8033008c54b8019049e09ea00cca9b003202b454f4019803207b455140ad80462a5c0d2824f0ef102a654d86e30ac2070442586ec806f16bc69a8036814f1d743fc862b0ea101ce05880ad0152212c387406f87860e9c3a2806e80bf27b405b856f0c4619a2011c0730032017c01180a7154502de2b18156814f28e45ac8759015a02a44f686dd130a1b9452a82bf0a2610a40538a2710561b7c3d1856f0c46087a057c27d021d008e00c805f015a02a44f680af1546006402f8073014e29c45358759004602b405486dd049e392c36d89850dca144c3cc82e10852383c3f78a9f1b7a34d40078cb9104e08bc6848e2307da06cc1f28ca51d3633c40cd83bb03f60f4c40d853704561b4404e852108360572057caa10a5a259c43b81690a0e0b8455140a7815a02a450d861f15420b84551407380be006454d87590db62a8a02fc01900e602dc0538aa31472093c4c28a55057e1ffc0578a95017e0a7c1fd80e90f0e017c2f686230dbd03a636e824f143a08443c3810a815f) (ReplayFast.packedGroup 6 0xa5470783df1a0e1ae44c28e8b00da30cc6de8e4b152e32941f684a907860e9c3a2845d04b21a4403184cf19e200aa010c021042219ba014c3fb04fa030c32e8a94804f010c3804021953e3084551800300322a6c3c2855b1d16392c0078d0707be075c61985c9152a02fc01b8dbd026a29542bd847f0042329469a8cb9152e0fb425483c30c0616bc34f87cf0a16002c1178521095e1d1412c86ef1d36009c0078a9707da32940eb8a95026a2a6c61983df1a0e34d46de8cb919e200aa013c6a108ba1a446e9853f0df2009c54a80bf026a30cc54d83df1a0e34d46de800f1972118405682170b21009e2cb85cd076606bc0bf830f1d620de423080ac80473a2c54a80bf15361bbc1d3845d0d2214fc37c84cf0b9a0ecc0d7846102fe02b4378830e8043172425f401582462a5a008c37119720f040114005833a38aa001ca9f1b7a34d40078cb9000a30cc2d787b7045e180c0018a95013e0a7c05f8135002a3a2c72580930666118405181311d361ca430f8443036a001c67885c5152e32942e0806907da1c5c3e784e90a42308428587090239001e14f807f05ba0be2002ca9f00f634d400a8e8b1546000c03f80191b7a392c0078cb905ba18640028081014a05cc18589910dd61e541ff850d07122a5c6538e0f0e0600cc1438589008e33c41418533036613240ec81d10c4e30c40e185c10b8a1c5c3e785211d36001c74d80571c1e110c725801109a607bc29982f3109615343f6854906f6056421e849f070609142c981ea8023374c0184007811e374c018400585ba000c03f8011012e000c00881b3004e006403d8d351546001c0028d3500f6009c00180110366001c653828300fe0b7430c88d109a60b2c0b6850d07d616e40d4816102be3a6c01481ef016d00163888a571ba636f40078cb90b5e342400c8aa30312383c6538717002a3a2c010800519e215b2010ce23066e392c3db822f0a76171c3e785210fe2096438b87270ca60a5c34880630d0238ac68485d9074e1e7c01087bf06221afc61083be800f171400a84431d162a8c00180191b7a392c0c0840505961c440c4818314a2292c707807d07ca001c3ad806902ee02c203ecc211ba60cdc711800f197216bc3db822f0a76171c3e785210fe209641f687270dee0a5c34880630d0238ac3cf85d90da20f0433e82cd06f2054c74d4011804e01ec69a80151d162a8c00180191b7a392c0078cb9152e32941f684050336204416587b70e22062411785a914ae383c68485c70f9e148403e8c31017e0a7c04f8461103e33c474d87130ada0bc412887191ba6004203ec0151d16392c19b80191546003c20282cb0312383c7118dbd1972066c1f688110f6e08bc2e387cf0a421fc412c87170da2185414b869100c61a047158dd31a1236f42ec819d19e21eb2013c2dd000601fc05a8405152e025c00a800f016a101454b8283000601fc16e861902da14340b08029090a16e40af81ef0a660b3c74d814d04062a8c03d898f0bde006403e834d1c1e329c69a8e8b1b7a392c65c85af0c061c5c3db822f016e134c1da828f1842374c01387cf0a4200c411e8239047608a41b7807901bd02de6de8d35001e32e42d787b7045e1c5c0cd8e0f00f600547458aa30006392c05b85c70f9e14846e98031866e388c3f887270022194c36882970b861a4401840b7847a08ec1eb4011866e388c3f887270bb200443b48426816b2a8c03d898f0bde00542218d351d16000c00c8dbd1c96003c65c82cb0dbe06241f887d31c1e25ec4ba8a351462374c38d80b500320fc44bd8975001e01ec551898f0dbe1f4c51a8a310e36374c1598b5f002a0b7469a8e8b000601fc19b8dbd1c9632e418180b706e20f142788c31045e0a7c34e86ab0d5e0be46788e9b080232942e087b307761f3c37a85ab0da218841758010816f01ec55182b300320fc46108975131e1b7c3e98a35001e28c44bd83030e36374c00a838d088634d47458003066e388c6de8e4b197216bc30187b7045e02dc65281b30b8a060c3a487cf0a421c9c3f8825901621bdc14b869100c61a04715879f0bb21b441e08c49188e19f40a38729032102de00c83f11ba636f44bd8975001e2a8c4c786df0fa628d4518871b0b5e32e4159838d002a3a2c7258cf1066e388c3db822f0c061c5c29b87cf0a421fc412c84e90c2a176414b869100c61a0471583a7085a1e7a05aca97194e06cc0cd85c50306204428785c70f9e14841dd83371c461fc412c87270da2194c2ec82970d22018c3408e2b0f3e0df41e880111d3502c61f28387042e1e2c36b86e50fde101c2c98253058e13f4214409798620a7c17c407b8c3e000a00acaa3130a28e4001807f003202c400a8a95017e0a7c1b78213041a115c33f80b7153d019e54a80bf08c202dc1068684802b02c4001807f002a02fc14f836f041a20a454f4015953e30c400c8aa300ce02d404880b1034a0a0c4c28a39000601fc16e8015066e00645518067016a383c7118dbd001e32e40f688271a6a08bc30185af0e921f3c29087f10122329c38b8d09130a28e472584d30cfe28b43c8879314a2292c1a8839312ca25ac38d8c210da2142c30a82970d220e6c74d83671ba61a042ec8e2b084e0af41d34015802a16a422b87110ffe1e44165816d02aa0fac0d48161029a057c11b802903de0dbc07080e5060d)))) (q (q (ReplayFast.packedGroup 6 0x3c65c8e4b1a6a30cc54a8135153e000c1b9800b002e180c2d78cf10b821f3c05f83fb194a0fb438b84e900ee136400c8d091c46383413185290dee0c7c01e8e0d0f3e374c3d5403d99e20fb46198e9b1c4638345508e2b0c721a441cd82251ba61e6a019ca97003702fc51d8aa30086093c1fd80411535006655087631545005e54d8aa10ec62a8a006c00f07da002c54f8a9508c2000c18d8373197230cc30185af017e04d47068aa11a6a01dc7258e8b0a622a8c74d800d01260a7c176867919e21ca42e087cf0032093c0218059194a084c3c2871704ee342436880f101da136461082630a521bdc00d81b104aa005c12840199842003c72580031a6a2a546198135153e002c745800d012611841768729017e0fec65280771972180c2d78cf10b821f3c1f6871709d2136474d83731542383413185290dee006c6e987aa802f0b8c1a4400d80062a7c74d8aa31d16003c0058a9508c20dcc65c8c330c062a8469a8a9b1a0e0f2c1ef878514ae1f3c31a8ca5024e1c64001807709b2003c65c8c330e2e14c45508a3b011200c4377878507be0fb454a80bf1c1a392c678859b0f5a044c04e85290dee006c6e987aa80172a7c54a8003017e172400580171536002641085c9152a118418d80bf08fe14c416d801900661c7c34984970c32003417e85450a9e06e404d803d001216342f284e50241005636e8aa113da259c43b80150391002e0d284950015010e05f804300061e140ee8059090a002a021ca9b04fa0a7c02c821306dd00e60288322806f1a9416a4033888e14f42dd843e80630fdc122402f9a122a6c65c8a97194a049c38b86fe805703ec55040299a6a027467887ac804f273c4ce89cd0465006616d8019044100260ff884b0c2209dc0048a94804706942e4800b018a1bea00cc675005d002e2e4826e80130134006400380062a8401188d1001600247118d3512ce383400c8dbd1c96003c65c8aa300b2084c3c287910f263424413818906a208bc54a8c33019e04d414f85af0c060dbc6788749152e32943e783ed18420ec429082630c2a0e9c18f8e2b0c721a441cd8dd30402018a012ca95017e1fd454a402380161724011800f0032000c5508009001611fc2e48a3b11a2259c0c08a9f1546005c185805308b2091c1978683085619541f886a70d2e1a8c1c28449029225ec44f889b06c209b4219851d0bd6058a011c27b152d006e00d87c50239002e0018aa10016006454d878500b22a8a010ce0d0c2a17647068aa10afa13441db836480172a8c54d878500062a8451d800900162a6c52b8785147617240bc85790bc216d40548129152a07fc0dd81b9014202fc13b82670ae2052c2308a9e8017002c00c800315422a6c0ee85c9055a2a7a005ca97012a0e1c6e98cf11c96000c7068dbd15360f7c69a800f1542065438c85d90f3e2a5c652819b103632e400c81dd131e066461986030d3e0fb438b87150c2a00247118e2b0c721a441628e8b1a0e002c1178521063e0964038809d0f0212d43fd86cb0df208b474d40119542259c2968a4710ee27b4407810d02d20092004cd350006383455080191b7a392c0078cb907b6231c54f8dd3154600240368059052a085451d8a951866084c54d8d09104e3a2c3be8135017e14ec2d78093053e08bc10b85c718420dbc67884db0f9e2a5c65283b107a6176430a819d0b7a150422a878104b21a4425c8118801300642e48009005200240018aa10b922a8c00c89671c1a2a5c0cb8027152a02bc04c86c28013000c55088c714761df42e48aa30032374c54f83db1a6a38346de8e4b001e32e454d8d0703ae0f7c20782c500162a5461982ad1d1608bc09a80bf0b5e180c0938a97194a00dc34f87d107da060467885d90c2a14840ea854108aa09643488c21096212e434086cb0df23a6c1168249020227d40044007952e18943ae85750029000e54f8aa300420064001806d152a00440038a9f1a6a003c65c8aa300060064010806d1866180c2d78a95002233c42e087cf1b7a329438b8a9707da13a428587b7045e148414f80bf026a1ae44c28e8b1c96024c01187851a121eb46e98c210bb2098c0f887451d3600cc037818b1c1e1a441ed84550d421e043e28030804736f40078aa300060064010806d186616bc54a801119e232e465287171a6a2a5c1f684e90c0617043e780591c1e1854049850b0f6e08bc29081350d7226147458e4b1842098c1e183a70e8a117412c869100c6133c0118d0900561cf40598dd30f0100ce54a8729009604bc06e403184c612c43c087bf0c9d008e0078aa300060064010806d186616bc54a801119e232e465287171a6a2a5c1f684e91b7a01647078e4b0d72261474586030b821f3c30a850b0f6e08bc290829f035a01bc74d4011953e2a8c0018019004201b454a8a9b017e003c65c8d35026a36f461985af0f6e08bc301869f0f9e14841ef8d071842004438c850b052a383c30a8031050600e435c89851d16392c6788033001e2a8c00c800300421ae44c2806d152a295454d8785197234d409a8dbd186616bc3db822f0c061a7c3e7852107be341c61080110e32142c14a8e0f0c2a33c41af857b1d16392c1f68e9b0f5a02741e1806f0e8a0cd412c87c5030a008a019c3f3194e02741e183a70e8a117412c869100c6133c01585c300923a6a018ca9b1842) (ReplayFast.packedGroup 6 0x1ca419b81351d363a2c1b98e4b0e1613840c5869108aa374c33b8cf118421872019c3df024e1c646e9877680532a54011c97903ae2374001801b01dd004e0058a9715460c2c0018a9f063600242208d3515360b9c22185310076004c0018a9f00122a6c55180230052007a009c07f05ba006c30c8013017e00e414f8461003e089c00c850d07d616e420285c50502057c30b82cb011607bc2a281890692197c079860f0b0e0f3a009c0031536006c19b8e231d36003c65c8ca503362a5c1f68811053a1f3c684830b06e601dc7258a95186200bc26c84050596062470787f119e2004c29484271ba61eaa016cdd30bb1007e14f80bf0a6211840fb801f0cf100a654d8009153e2a8c001801b00d9008e0018a9b152a01b400dc24f0a620b9c18d844100fe0b7400d8746803f01fc01c80bf06360b9c16e83eb0c32185c00c83550cbd006e02780350a960c8a00cc5b90f95002e00480190016093c32485c50b7e2a7c00f80030036008c05f8a9501222a8a011c4410046021c20382d9033e0e22011c003007e0a0c0d2806106361104130852e803f000c54f800900461104141803f0a72069403080288037000c18d81a50a7200fc1418441003614bc00f808705ae04f407c402983a60c6c01680fc80472a7c011800300120c6c0d285390506006400585c50b7e00a4127864901222a8a014c03f0882006c297801f010e0b5c09e81048047000c54f831b001616fc2e28649049e069429c803f050600242208a95025a006c51c848900462a6c39b8213041e1f9c288845709a6019a011c1ed1545006e173852f04c205940ed81fd00ca13041b6400b834a000c29c803f0012110454f831b06ae180400581a10a5e12040db8355008a196200cc8d11476006454f87251546002c127817480332a5400d8a9e801701040d98a9a8013002c54b81a500062a840cf8009049e008c1fd81428013000c0058a97033e00640048aa111a22a8c02c87910311008e06280c907f1006623f80228017002c324824f00122a844688aa306160622005caa30016261418580091542234451d8027001e002c0048017930a0c2c36e8aa111a228ec296840512ce146c0c085ad05c227b443b83510a2e17744e789cd0c5a1f5c39d874e8017002455088d114762a8c1858017004e34d4007800b153e06cc652819b103632e45508a3b00062a8c00b8019089e0a743e78d09061614c4745837300ee374c26d831b07da00244688e0d1c9606041238189032e17745388e23005234d414e87cf0366329474d8aa30a620c6c1cb8497067a120c24085450a9e0e241dd833b0da20a141408551081a15042be8691031605ec205402987761b443bb8029068609140dd83eb02e22004083846d136a0ad43d387a9083d00a6652800f1972002455088d10776000c54f8aa30616062453882470bba065c0c089671d360dcc03b84db07da28ec72581e10222058c0198b27000e18943d588a713d200a41a280bb073900ce7458387023a3ab475786730cf62774312875d0fb218b40e78433117a1cea00cc01715460c2c0048aa111a228ec013800900162a7c0018aa3063614c423f8357037606e400c800f0f3a125c0f0821102c604442ee862d03fe212c0c38268804f2a8420289670119006618582471541005e0058a9f0366000c551830b0a622a844688a3b0da6005c00c8aa112ce1e341a8401995420024551830b048e002400780030a622a8c242803103c2058c4518006802f002454f8aa306162a841238aa31542234451d8017003219544b381488033263c4004017801e000c2988aa3090a00c436981e10616263c2f788d102c604440a2842b0d4e259c4ae400d8a0a055a005c009001e2a6c4258aa1017a1e144688a3b000614c454f831b1546295c377842306021aa424b8031023500265508a95153e002400d8a968013003454a8017053e0024550800b153e02fc51d801b15460d8c10a8793049e045c00ac9851542234415f805f002900360018a95002e02fc2e4829f042215541588a9f00720c6c23f871f0a8a153c006401780122a844688a9b0f0a005c005800f0012000c54f8aa31536296455088d114761e14180831b130a119c3778a6b14e214c4354871f0f3a125c36481bd004d005e3058aa28013006400180771a6a003c1f68c330b5e32e43018aa1152a2a7c00d8ca50e2e14dc3e7800919e213a426c829f01263a6c745800b07b60dcc05f81351c1a392c230832518421ca413185290dee15040c58691002e115200cc003152a2a7c004829f00720c6c05f85c908fe1c7c10882b10a8a153c2aa800c802f32e41f682630e2e16bc2748e0d0f3e374c3d5400d952a027c2bf81250625002669a800f07da30cc2d78cb90c062a8454a8a9f0036329438b85370f9e002c0018e8b07b6383403b8e4b1536341c1ef81271ba60abc38c87770ad2150412c800d1542000c54a8a9f0036002454d400d801e000c2988aa31542234451d8a5515361e14354803107be30cc68381270e3238341f685af1972180c65287170a6e1f3c3bb85690af61bbc74d83db06e62a5405f8e4b08c2044c0a9869108aa1e7c0f287aa80172a7c54a8aa10066002c54f8a9508c202fc00680170cf200641278aa3013e11840018aa111a228ec0f6839500b2084c02e826b00f201d4178836b08221d5a00ccc21001a)) (q (ReplayFast.packedGroup 6 0x1bbc1cb801906a2004c1fe801502c6035405385670b3d001e1a18357100a044c00a8e9b021a33c40b18dd30f5a001c2ec809d0ade10d43cf87810caa12e423c8639046a13ac00b82c3088a21344a8801c802f388c25a87730a7e1b840d786e9061e3ac42e68c2102cd00565508a3b10e604dc013832a8027001c3bd400b953e000c1048e0d0b9e00145518a570f0a2a8451d832911a2289c00583531b7a003c65c8a97194a066c40d84c907da007c61987170a6e0f7c01280170fa2002430a87b70486148400d8e23063e178c1a186ef019a114c0068113070e004c74d8e8b01ce374c1d387810042005200dc003153e2a8c1048aa111a200143c28a57152e28ec513898f090a28a400d856f12a61112009c3290b9e033408181a7067603c41cf400b800a2a8c52b8785153e000c1048aa114760ca42e788d1144e12145148025152e1bbc06683970026002c21d894f12a6006400682b30d8a058c43985a1026e0cac1fe8027829e0c22012ca97152a000454b801f1529008e4d289a108da0f32000c00515462a7c001820915421bbc2e780cd0f0a295c2bc8a3b00e6199400081c0803f2a7c001820915422a8c00285cf001e2344211801f0b9611fc0e3401f800a003c5518423153e000c1048aa114760ca42e788d114ae1e1442586ef144e121400f8005001e2a8c2118a9f0006082455085cf11a203340098437038d007e1a182d512ce18b431781630f1a0aca00dcaa11476003c5518a97061600143778003153e0ca42e789670d86001c4f789e907fa06f405380c7031a213415185a2802f33c41a3400b886e0c84005400d83f22a82004ccb9194a1c5c69a819b152e0fb44088cf109d1001654d80030b9e00343268009153e0cf4002854f0a8a114c06685cf067609c414f809f002e07cc028842501da04aa00bc09f053e114c14080cd0a121b1c078859302560d6c3144005952a30c400180cd0b9e2a6c004833b050a2a8c0068a9f0c9a0fec54b8209067a153c1408545081a388c7068d35194a066c0078cb907da2044287829d0f9e0abc3f88dd308a600142e780cd042211fc1d0835c800b33c4684802f0aa2003c1f68cb90e2e1eb40018209000a2a844688a3b061626140138016800b3a2c2e7833d0a9e15142068e9b1c1a001400185cf04122a8474d833d11a228ec706800f06160fb40668cb9086e14c41b983530d2610bc10e802709060e8c0aa8017006a0c8c745835506920b8c24c86c10622308400d80e2800b36f42ec8004803706c43d0400980062a6c006864d1546173c06683fb152e06ec2a18a9f0412114c0098aa1087210c451d88d10032000454a810300120a7c103809f026203ac2c980d90bbe104c1f585450a4d00660dd81710caa18641f582de802b08d425c84b50ee6054a006caa31536000c2e780cd07f62a5c46e8a55153e0ca40118271053e005419d82ef0d6a0034001805b004500365508a3b0ea60164354898f12a6201400c830b080a003200cc0c10126032c018856f0b46241c0e54005800a007a00aca9b00460a7c54f800308b6033413883290b9e0fec1cb81bb00322a8451d8015042211fc1a580af0532163c2aa878700561b1c055854505110056007802915462a6c00185cf019a0fec54b8397153e0ca401182710376006400a8e8b154234d465c8ca503360fb4408829d0f9e143c6de8521003630cc017850b0182342467887170f5a00b47068615086a0f6c04988dd14761df410b879f08aa08d4394829f08b629541858025090a00c414485450a9e3a6c6e9815304b612e43c081030a86027409882570d8d00c61948a9b0b9e001c015817903be05643c385b903e605aa014ca9f0006008c0668a9b04e2173c01c81f30631009655082b70ffe20ac4a9894f0f0e04ec0ef8157098a00aa00ac52d0029008e0018a9f1536173c06683fb152e2a8c1858a95080a00341048aa0803f15f412d823501c6190419f80550f12092a00dca97061610140068aa10412000a006c0850019006613287f680270ca41f4400b8b9e150c284400995362a5401280d309ba18a2001c00300122a7c005838f0b920c6c220853108fe0b6c28f86750c320a6c062808303260f8c1ec400b80062a7c18d8373001e32e40058ca503362a5c1f688110992002469a80771c962a8c00983df0f0a295c37781ed1d160b9c298803b1d36008c0148009153e2a8c00981ed00460b740018e9b063614c4173803b08863a2c00786ef14ae1e140058ca5152e34d403b8e4b00fe006c30c8059062e383c3948cf1006202fc01c8461003e089c00c85b90a1a0fac42585c50502057c0f482d702b2015c16440319972066c1f68811099217043e783371c4630c438b8dd3055e13a42a887f1026500a668383cb0f9e00cc05f803908c200a40188cf10ada1c6426c803d0dde212c01b8108807b30cc05687170e521eb404e8529023a374c3d54033801e2a5c0358a9480531104044818f07d5008e0018a9f00122a8c007800b152e004c01483df197232940cd83ed1022132469a80231866007c68383cb024e1f3c38c8033007a00fc38b83df013a33c43d6403f9ba61eaa01ec00300ee34d40078cb9001632940cd8a9707da20442648009153e2a8c00981ed0052008c00f83cb0f9e0f7c6198d07024e1c6426c831b0a620b9c01d8a570dde1e1405f8461015a) (q (ReplayFast.packedGroup 3 0x2a8c00386d70daa1d643ef8a9f0006082455086ef0652173c066878514ae234451d85b50d5200041cb86fc800300041a183fd0842188c00c802280032a5c0038001000a2a8c52b8785004a2a7c001800f0ce20eac0ff80570c86035c0944007804a04d40078cb9152e32940cd881b0f6e13241f68a9f000608247068aa108a6001455186ef06520f7c2e780cd0f0a234451d801f18661c5c29b800b04160e846de8011085e060423f896709ae3a2c69a8009001a1f3c26c850b0c2a0e1c00380cd020603c430240079a0e001c0078005153e000c1048aa1004a002c2e7820b12ce0ca44688a971546003423f830b1476) (ReplayFast.packedGroup 1 0x153a2a645498001153e000c1048aa1154600142e7878514ae0ab44688a3b0e4a289a000ca97000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008006000040080001000000000000860008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008006000040080001000000000000860008000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008006000040080001000000000000860008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 101, 102, 107, 156, 175, 186, 205, 206, 219, 234, 243] 0x8040008006000040080001000000000000860008000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
