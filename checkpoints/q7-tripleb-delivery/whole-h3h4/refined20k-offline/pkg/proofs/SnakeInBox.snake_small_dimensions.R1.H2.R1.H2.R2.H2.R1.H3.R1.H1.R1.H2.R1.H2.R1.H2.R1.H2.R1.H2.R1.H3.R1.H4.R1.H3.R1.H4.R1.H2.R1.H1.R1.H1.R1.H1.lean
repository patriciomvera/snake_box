import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14ce92522)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2b853) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c69857)) (.fork (leaf 0x18622c41803) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14f8ee)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c437831) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15e6b5294)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15687c)) (leaf 0x1161bf)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45282d) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1488e0)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x6a054))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c23646a899)) (.fork (leaf 0x15626c45883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1528f4)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124898))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762b45582b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3298)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3446788f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x63e)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c456831) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(finish h)⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x150e9a28c)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae15c23817) (leaf 0x7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32849) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f81f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x173ee02a0)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x161ebc296)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1da1b435865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023c4778e9)) (.fork (leaf 0x15629451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x18ff1862e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xca18c22825) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c71867)) (.fork (leaf 0x1b62744d893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 55 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 63 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15a6ad292)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1742d84b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2344580d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1548f8)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13225c4a889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45582d) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x10815d) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ce38c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e879) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762d459833) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1468dc)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13224444809) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x150870)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14b866)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1181ed)) (.fork (leaf 0x14227448821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15787e)) (leaf 0x2023045e8b9)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x157ea8290)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2444688b) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d21a432849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1538f6)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x14d8ea)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1422744d895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235462895)) (.fork (leaf 0x1021f42e83d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x110a1f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 47 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x5702e))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x15623445883) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x176ee65ca)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14c868)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc21742d84d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11718f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43282d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1662ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x2b9)) (leaf 0x1c632c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1762744d81b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ba354698c5)) (.fork (leaf 0x106a0b) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822c456891) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(start h 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14a8e4)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da374688cd)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1558fa)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2c45688d) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16bed029c)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b81f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be36c6789f)) (.fork (leaf 0x13625c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de37c6788f)) (.fork (leaf 0xde19c2782f) (leaf 0xce595242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762dc59893) (leaf 0x14be9051e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14d693524)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xee17c2b847) (leaf 0x2023f478881))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63857)) (.fork (leaf 0x18624c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14227c4b88f) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x16fed829e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1aa2644a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c428831) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15eeb6294)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b616c2984b) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1f636c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b435865) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10e1ed)) (.fork (leaf 0x1822844e891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1887092ac)) (leaf 0x2023045f8b9)) (.fork (leaf 0x101163) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 54 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 61 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x156ea6290)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21842c857) (leaf 0x79072))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a432829) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4781f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17aeee2a4)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xce19431843) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x10f1ab) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4298)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233c4784f)) (.fork (leaf 0x10616d) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x10ea1b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1478de)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x4e01c))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433865) (leaf 0xb5563234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a473869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1518f2)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1021842f85d) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1626bd296)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11018f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x109147) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2b5)) (leaf 0x1c631461883)) (.fork (leaf 0x1ca19431825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(inc h 50 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(start h 2 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x15b6af292)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2984b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a23346288d)) (.fork (leaf 0xd618c2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239452865)) (.fork (leaf 0x1722644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432835) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14e86c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ca2b452825) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62d459893) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14fe9828c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xee15c23817) (leaf 0x5))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433865) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4781f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x172ede2a0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1616bb296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e23c4580f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x18bf102ae)) (leaf 0x2023045c8a1)) (.fork (leaf 0xea19431845) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc33857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 45 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 55 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 62 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1498e2)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b21e42c857) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3346588d)) (.fork (leaf 0xde1b435863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1161e9)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e6f52a6)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12581a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2b45588d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x168eca29a)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x10315d) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de37c678cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a26c4681d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea3746a895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128820))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762d459893) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1546a128e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x5d03a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19e3346584b)) (.fork (leaf 0xf21a433829) (leaf 0x11b806))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e25c4781f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1776e75cc)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742d84d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c23746689d)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1be3446788f)) (.fork (leaf 0xda1942682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2bd)) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1a432825) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba35469895)) (.fork (leaf 0x1021e43a869) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1e22c456891) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 46 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x15deb4294)) (leaf 0x1822e45b839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x103145) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1857032aa)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x16ced229c)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xbe16c2b84f) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x12622c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023fc7e881)) (.fork (leaf 0x1762dc59833) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 60 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14d69328a)) (leaf 0x1e62dc59833)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x14624c41803) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x16f6d729e)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x15e6b5568)) (leaf 0x1f22e45b899)) (.fork (leaf 0xb614c2581b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x10f18d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1422744c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1568fc)) (leaf 0x118a2f)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0x12681c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2f45682d) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 54 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 61 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1566a5290)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc21642b819) (leaf 0x72064))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646a859)) (.fork (leaf 0x1962ac45883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a432849) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a6ed2a4)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c32863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1656c3584)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3546685d)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0x10216d) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19422825) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 47 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14785e)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x87))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d236464889)) (.fork (leaf 0xd219c32829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f81f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x151872)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44e895) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x161ebc576)) (leaf 0x1722d44c839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x10d18f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x101147) (leaf 0x2023c4778d1)) (.fork (leaf 0x16629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2b3)) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431845) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x15aeae292)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b617c2e85b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da344668c5)) (.fork (leaf 0xde1ac3184b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1816fb2a8)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619431823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d432835) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x10915d) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x121892))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62d4598a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f69728c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x20238460881))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c4b857)) (.fork (leaf 0x15224444809) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1508f0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x160eba296)) (leaf 0x1822e45a899)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1578fe)) (leaf 0x2023045e8a1)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 45 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x149862)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23646a859)) (.fork (leaf 0x15a2744688b) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1101e9)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17def42a6)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea39471865)) (.fork (leaf 0x16e27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1686c929a)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x10215d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca19422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422744d88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x153ea028e)) (leaf 0x17e2dc53837)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x5b036))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433849) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1776e72a2)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842e821) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce39471863)) (.fork (leaf 0x16e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xc21742d81d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c62ac51883) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2bb)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1b434865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822c456831) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(start h 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15d6b3294)) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2581b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744680d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x184f022aa)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe619c31823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2781f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1171a5) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x20220438841) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 60 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14685c)) (leaf 0x1e62ec59893)) (.fork (leaf 0xbe15c23817) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1706d929e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1151df)) (.fork (leaf 0x16a2744a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15eeb656a)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b616c2981b) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10f1ed)) (.fork (leaf 0x1c22844e891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x188f0a2ac)) (leaf 0x2023045f8a1)) (.fork (leaf 0x10a163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 54 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 61 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1576a7290)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf21642b849) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1b235464859)) (.fork (leaf 0x13a2444688b) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21e434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x153876)) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e639c71863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161ab) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x165ec4586)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c658c7)) (.fork (leaf 0xe21bc3582f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10f1fb)) (.fork (leaf 0x16e2d459893) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 47 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152e9e28e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5602c))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x176ee62a2)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1021842e859) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce394718c3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1626bd578)) (leaf 0x10e1b9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11518f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2b7)) (leaf 0x1a632c61883)) (.fork (leaf 0xea1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235469895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x104151) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b454831) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 50 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(start h 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14a864)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a23346284d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x15587a)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14e8ec)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625449883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043c841) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762dc598a3) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15069928c)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x85))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1736df2a0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39833) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1616bb574)) (leaf 0x1722d454839)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c6786f)) (.fork (leaf 0x14e29451883) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x18c7112ae)) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718a7)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 55 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 62 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x159eac292)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b819) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346584d)) (.fork (leaf 0xde1b43584b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x154878)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x10d197) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45588d) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x168eca592)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10615d) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea35462895)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x148860)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x6704e))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x152874)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124818))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x164ec2582)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xba16c2681d) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2bf)) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b448831) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x15deb4566)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2d853) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x185703604)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe61ac31823) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1722844c889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14f86e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437869) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 60 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc3b3875e867f2e7c5c1433b8f06073219bc7d30fb20c52167c221059d0cd65a7833383ee3062198c00917b62d345dc8bfa864f26046768984864b2a8c55281cc8647263c4c481d0864318dc4c7894c863f128c2d0431d8dfa305218aca1106290c6e1f383e903950c5e17389f7062b28540e8430f8e023052184c13d027e073a17ccc8f10190bde2e4859485eb26bc4d981cc85e71654178c3e307c2072a175c4af18450ba64c18c1e85cf30844f981a913ed0b9686890e084ab095479342e184aa3c9216fc2551e450b7612a8f2085af095478f4201840238ea16ac2011c710af61008e368577080471a42b9840238ca102c2051c590aae1028e2a8553081471442a7840a389a151c2051c4908261048e0e853b0824706428b8412382a144c2091c110a161048e068503002c6ff427f847636a213ec23b1b4d09ee11d8da484f308ec6d142778176361a10dc21b1aed09ae10d8d74843b08746b44247843a359a103cd59048e081c6a54269848e351a133cc1106a10626608818884cb2ef447e8afa84c702a4246812e84c326e44e184810895097e1ee81ca84bb1ce439d8c3084b7075434589bb0d01096679c8f3b04af23fc1a78c1e84ab3c6c0008f1c849f28d42328450843f07cc60c4033825e00cc09a42199afe360410bc695184102b635580ad1835082670181d71c0908167108e23030f30640c387851835080e71e8e3f037306e460c42019c5e078471840e78db2039c60e41279bde37b46e18c691b8904960928dd88017002c6f48dd903fe002c10a823b1bd2049c6cc8da91b76002c11d80bb1bd2049c6f58dd11ba6370c6e28db71b4e093c6cb41ff9b5a319c6d741279bb2363c62b8d9080170954093823b1b5608546ce821f1b1a086c6be820304020814104821703fe002c86f90dd1a19002e0058d1a83ff07fc6944217842e34ca104c2091a8108161028d50840308046b04203843235ba093c23b042a02ec10d821d1b7e37046d68daf1b5236646cd8d8f1b1235dc6b48127040e080c6a48d4b1a8a34e405e8d36824f35640938d5284ab08ec10a80bb1baa375c6e18dc5049236ec6d48d9b049f361c6bf8c511b0109266e28dc31b5a31846d74247848e34d40e98d36848f080c69c423b9b3e07746d042158176087c6c540bb8476091c10a82070406356c6ae8d551a92352c6a28d39017634da123c21d1ad508ee10d8d78843f087c10e82191ad9087e10d8d7a843b358c0018d64843735c40ea8d728433080410a8d5e840308141008d4e840b08241028d3e8413085c1048d30842f085c10c90dd21b6342a10cc00b1a31085e0ff8d26842b08041038d4c840308141008d3c840b08241028d2e8413082410a90db21b2342210ac00b1a2d08260ff8d24840f08041018d3a840308141008d2c840b081410390d921ae341a103c00b1a2908160ff8d22840708046958203040a43548698d02840b002c688420383fe347a100c2010406435c86a8d048407002c68942019a4207fe6088d1c801730346874009801232e400541f5801232dc00541f1801232d400541ed801232cc00541e3801232ac0054007801232540054005800a310400341e1800a30fc00341dd800a30f40034003800a30ec0034001800230e400141d7800230dc00141d5800230d400141d3800230cc00141d19826303c61641cf9822303461541cd981e304c61441cb981a304461341c98016302400441c78016301c00441c58016301400441c38016300c00441b180162ffc00441af97a2002a0d6cb5d001506ae48680068353242c00341a79212001a0d2c907000d068e480800683432364001419f91ae000a0cdc8d5000506664698002832f231c00541958f32001a0c9c797000d06463ca8006831f1e4c003418d8f22001a0c1c78f000d05f63c6800682e71e2c00341718f12001a0b6c787000d05ae3ad800282cf1d6400141658eae000a0afc755000505763a7800282b71b0400341598d7e001a0abc6bb000d055635c800682a71adc00341478d6a001a095c6b3000d04a63588006824319e4001411b8cea000a08ac6710005043e3368006821b19a4003410b8cca001a082c663000d03d6330800681e7197c00340f18cba001a070c65b000d030630f8002817f186c00140bd8c2e000a05dc615000502e60038613000902de0038611000902d6003860f000902ce003860d000902c6003860b000902be00386090009026e00186070001026600186050001023e00186030001023600186010001022600185ff0001021e00185fd0001021600485fb0015020e00485f7001502062c2800880ff0d84002407d86be001203dc35b000901e61ac800480ef0d5c0024075863e0002039c31d000101c618d800080df065c002406d83220012035c18f00090166060800480af02fc0024055817a0012029c0bb0009014605c8004809f02dc002404d816a0012025c0b3000901260588004808f02bc002404580f20012020c077000900fe0398004807b01c4002403980de0012019c06d000900b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa40138031182a00dc05681d3005a1204261835f183604dc1fa82c9022a33241cc43f5806e00a40168031182a1204167803d005600e401380ad03a6130c1af8c1b026e305c1ad8373073e22f44568c1d058e200c1fa43998732306424e448994f2292a1cccc1b0f022efc24483748593306460b82c902da06342628399060e11b2164c89f115a307418182c8898b306c5df8781031a063c412880106e912762b6846918450d7e24e8c188323307c1af83b50af6095c0c8437986f2307417f8404898730640148027007202b42408137005a00c460a8035182e00fc01b80030056127c44f88ad183a0c0c16444a58f060dd224fc435084330541678373077e108461088e503a11276185813a893727ec610449989520d9a0cdc19b169e121a24bcc1b0d522f1c1224495982e30941ca83791841091660e8c1b1046209418382450589124e25a856d0a6d067e0cc819f1291122660d8c17031e065444f88ad1052307440182c6890f11a46114157982a05640ab86f688f70b1c60e4473874211bc664882488e3307c34e86a303a20c8c479898706772bec48b833a87eb11bc60c856d07ea14da237cc1b177e1e0441088290d4606541ba446d983207f463b833286eb2efc1928aff19da2c0a0c6c18d182d05960b2837488d7306c60b816d031a20a2234c537195a14ea0f6d08903da422a0d4c89f115a06a460e846799160b1a230d05920b62c7458f81d086cb2ccc59f8b410a72159c553836488bb0c2c09c4397913e0e5a22cc1d111ca27ea223ca83186229e4221cc25089630844e18441971e10f65c28ce31715109e7d88fc687cb407c0f1902082bb42ac213412d860604ca056c027005a00fc62a8c19086a02b46128c17006a00c401c8037005600a400181d3072a057421e812d182e30941ca8c15059e0de4610412d825a0f9221ecc15059e04cc1818c1d06f2308221cca79086f0f6c2254433877e07444728c2087cb00a40158404872720ac60d419b91f2066c5804379982e227c1df835911ca1a3c344843282bb305416783bf182e0d6c05583030626314c60e8c1b113e1be437b86cf18420d6447281cd0f3a1fdc3e3839302b906ae0c7816d160102b60e980030052009c016802b006200dc01e803f007200d462a8c190356305c056830706b60de460c830706c610121bcc3cb183d0d8e60c83070666159c2b883cb03fa31dc19a8187182a0b3c60b889f07f60554387870b06da23cc0e88379182a0b3c1fd870f0f3a0d8c610437986f2060a1c1cc1b03a600441f28383074110ce0e681d10f3a060a218cc150866108660a868f18410e3e60d8bbf1042046c1c743e59836074c0088bbf10421e0c0e6838391f20e0a1bccb33167e2d041bc8365982a0fec398872f07a20f921b1cc1507f61cbc1e8868908420d640e640ad83a6000c0148027005a00ac0188037007a00fc01c803518aa06ac056812d03fa061c0548c1b06c62efc1628803104106ae60c81330156314c1818313183a10d460a81ab06ca0d8a216cc1d0dae2f8444541ab859e305c44f8c1b0ff630642168b4106a214e429d82eb0aee2efc1b187830f02209c0ab832303a223cc58281ab0862253a21acc1f0ae60ed2219c32303a223cc4c38431922e07343448c20885b0efc60d87fb177e0d8c413816d02ae07444728c2087730ee485a4427877242ca210cb3f16663054530868907f60c9439883e5874e0f92183c8bb060e307220bcbb9176230c2203c59f19121652202cc1d0592321c16243fb982a227c36586fa87eb306428284ff03f10fce5df878115f50fae418882a87cb305444f86cb07a21bec0aa872f0e62074461888f317622c5c58243d197ba2ee445c8bfa874f0f4461883a716322c0a1e8c19115f62c641e843d391e6064457d8b1707a32ee46184183982e1f240c187c6831f063c60b419195fa3404580418d832206343e2416d82da305a1b8c37118290f363638680831f064c0c787c486e30dc41cf839706e50f2e60c857306650f1682c851520b50efe4a48cf1128d0ee685781f121610d6e1ad8c1482db05b40b887c4875b201c40281cc87530c945c043a797622b641c88c3116661f545af43a59112338c44743a3931a2ccc4a543a190021ffc0e6437386e630521cfcc15113e1b2c37c439b994e11320aec15d10550d9660a8c1b182e227c45b8c1b0ff61e0c5df878106ca209a1bac15d0f8d0d6e1678375113e0d6a0fec1fd18310e6660d882b19c2208a1cbcc1d115a08bc16343959682308c2548538872705640c681d08723262c4c68c308707245c46f838312910e3e3ff8325039a23e457d43839682236c1bcc2eb0a710dd660e8c15059204cc45683738df2333437b42cf94d2295422741a9983a22b4167415b82b60c8c0e881a9128d0d465a08351196214e21b3cc25044e0d9a1b8ca6118410db660f897f19e225f21a9cc15113e0d4a1a8cb4106a2308a1b5ca6118410da61648c1c862f0c5c61043678b561672162c2c518390d961a98c15089e29a461086f90dee1b3c0ac81cd0646245c46f894e86c7306c3fd8bbf10410d8660f835f19360ed21afc3b9183d0d763fd8c2482eb05d4611435b86a63054099844f0d9629a437c4359922e0d5e46f894886a7305452a86d70df10d46250853c80df308c27784f700de14440e7434f98362f04410434183ae) (ReplayFast.packedGroup 6 0x1194527844e898b1f7c18a44c3982a18e41fd44c197c2112a24fc30b00c204ba1dac4ad0395010660f83b3076a0d1402081ce886710cc6ab427b84f6378201ac0352149127601a90a2892f09ec6f142198432360a1e9c3d31b25125660d80a906160a3a1e3cf8d078e3e3a239cec3106e3b12238cfdf142e3f82236c033039d111e78082151dfd110e7688ed31d863b1475b8c911d5d10e67c689911f1d101e5118c30879f02ac05383b79042306a1ccc44b18be11521a7c899110d0c4e2ba8b4f183d0a06191839903a109f607282d083f707ec60c4277972e2e44618424988a2327c22542438a7e328429b42419426283c618423b98361aa41a7421586263062104c2430482072a102c407184908061db8c1e8273074c312412598361e044188824824726ec4db81cc81df04cc62a813881773e341e78f8e801710e42218201040a086c70f820904fa09dc00580bb042a08ec6ff8ded1c0236b412481231b5e36b46f78ded1afe360407786e91829048e6c38d9b024a36b46f681231b1d04966d48d971b4e36f46e881251bc909de13b8db70502049c6e6427d8502049c13e8dd11bce002c70044438406392221cce5b1c950a761018e4684370a7421c827b1bce086c13e8dd2887337f413d8de11bb237ec6f78c6b1bd909ee10d8dcf1b9a092410ec2071b65086e10382771b71081e13d84390886086c10e8433040d110e10c8d8488730f4c6ca44339aa601a46aa44319e1a001c787442d9e8e00147a444219eaa10847aa83851ead108660f891d1ead105e80a849120250d9661190750aa241da01ac03521420d9484f4035806a30921fad0c103ea430a13fd0c90012432a13ec2771b7a09fc1e982151b3109de13e83f5043209da1fac3d31b2d08666bf8219182a02546c04203982e38f41018c1d0f4238fa147c28f18350ade76182b71d890f4e6c780ab1b210ebe6f68def0e921d0c0e841f79f0e3e6c7ce8f8d1f1e3e046528f7683e718ac37c406b983207cc03581f6874f07740e7439f86920dfc194439991ca25421c7ca5f14b230c21c4c83310620c8a1c1c9c10d121a021bcc9f1184101b660d806d06eb02840e743739fbe3f845158c2086e330945c08cf71711097e1ec825e85330a6460d43658b5a308a1b1c59b184901ee20a807b08350d863e48c16837306e43d08c1c86bf1cb40e84355844608940e5433581ca113a199c6ff18290c1e112808a80d301a460c40d38a22144c0e740cf819e034c0e542eb897e12f40e542cf934226ac0e842c9924e0e2460f42c7858e0b446498890854327cc6104267853e0a5a036c28f052a01b4122c2a1039d06ae16c82ef110d06a63a08c308337289c51681d0832309c46278274831f29ac53b8c3083170bac29c418985d614da0b6c74b0e9a30c20b3c6890df1046e3ee87d9186102b63ed87e1186100fe60c8c1f086a15cc1e583b303e601e403581ce807b30743ce8805110d00e648f81cc806f429c2eb90a8806b427c8508ba1184100c660e88b30ff6222a016c89f110d00ae4218c3080532c4458b8c30803300b40158191184a30642498c19005a009c240803f086a3064014802d005600c401b8035182e009c01c80ad090204dc0c88c2506e230541cb8395059e00f4001801f003a074c008800f035205b40c7811b169e0cd467681f90a6e31d40c484c11836062c57f83db00322f245e3844b06aa105448c826712c6252a08dcc17184a0e5460a839706e206a40b682cf077e063c0cd818d0872306408d8c17184a0e5460a8371059e0de4610411b9836125424b83db08961b3437d811b060e33243858333048a2f2420a83af11fe0db208dcc1b031a05b408d8c1b0306059c0b5846b03562f2412b84148237073408d8115105506a660a82cf08661a3c61041918052009c01c80ad090204dc60b80350062305401f803d006e000c015802d03a606a41ca839706e204dc60a8c1906c60d7c0c8836108da0b2418381150731064609b8363031e05b460c8191026e10841af816d098a063c60d811506e90d8e24f8c1886b70c8c4a54351876a307a19dce791d1d07f676182a51d8906a60148027007202b42408137182e00d401f803d006e00c4001802b005a074c60c83f516820d4429c853b086a0bac5a781a918362efc0fe878115f62c0c47c819508e507f6016802b006a305c1fa835103a600a40138003006200dc01e803f015a120401c81370352306c5df8c19168214ec2b98435169e14e417581fd06b604a408a847103a20c8c66088f306760ba21adc35b060e22cc202435b9836009c016803f090210d40148039015a04dc0188c15006a0b3c60b8037000600ac0e9838f0f0610c453c844b07be3084344838283fb00a4013802d005600c401b80ad090200e409b8c19182e0d6c60a82cf073e0c0c60e41a99832305c21a81fd18320c1c60a82cf182e06a41b9843506c610120fecc15059e306424e872b16662cfc1a88b410a720bac29d8b4f0ae21cbc398841706ca306447983d3160a061c58b81fd18620bfc54183d118390d960e881a90ace0e9c17f8c1d088e307460a82cf06e62d0429d857106a22d3c29c82eb167e2ccc1b283d102fa30c4582844311f20eb421643a783fa061c1d38a8307a2101224ec3fb183a0bfc20244178e5e1cc420b43f59832120401f802d004e10d401e802b0072))) (q (ReplayFast.packedGroup 6 0x15341b7853c8b3b40ec827459ba076412a16ed02f20160b722cccfe51fed165e7dd8fd48b2b3eec7e7458d9f263ea22c5cf671ef910c67b38f82884310c421045899d923b7a2c3cec91dc90ae615c8eb2894b3a7475944479d3a3ae2151c2a31d1d10b67288e6a87eb394473242d785ae169c7fc42d7854e167c7f342a7854e16747e842a7854e166c7de42a784d616647d5426b84b2111c7ca425984b210b47bf425984b209ac15382d71e61096612c8f6884d70fd413585971ded0fd61eb85951dc10f5e1b2858d1d950d9615c858b1d690ae615c85891d3d0ae615185871d210a8e10182b91cf5080e10182a31ccd080e0f682031ca50d3e0db8c1d037a0d3c60b42d5811e022425241f5915207d452f8b3f17562fd2142c5e507ad081e10382d4848f081c6ee824707ea37d20f6c207050a0d946ef403583da00d22d4c5a9006916be0f685ae8bf716a42d745f9a0ae419a2fbd05520cd17d682b90648be7415483245f1a06a411a2f7d035208917b680182e08bd73f747f945e99fb63fca2f3cfdd1fe1178e7ed8ff08bc33ec47e445df9f123e7a2eecf8b1f3d176e7c58fa08bb30af47b942559dd609522eaceed04a9173e7608ed48b973afc76a45c39d823b5a2dfce971d51002e0058e8685ab3774142420785aa081c6da42d59b62372a13fd0b904fd0aae85b827e853b42e485e4269a16e42f2066c0cd1cdd002e066800b1ce1086e1348e54819b16fc14e82d50556033410d8e1c8b7f09a472c45b984d2395a13fd0bb04fd0ee685683b8806b427401a45afa13600d224ed099093916b684b849c83db41cc0f645a9a0e207b2219d06f0865105e836843287a741ac1e942e1a0220b8216fd00f05bd0f9680683e5082e40621f2c3e52049169e7f1859f9f9a16767dc859b9f4e16667c884479ef610b612c8f64857b3cdc15e42bb9e6a0aea154cf330551108679782a684b30b5c210842d1e5a096479e442d885a3d2a210c4211eb1095677e825485133bec14442799df209e2218cef504d50b5e2cb82d708623bcc2238f02886310c478845979dba1656763858d9d62162e74d85899d1a161e73b82b99cc60a8e1018e4e850b37cc123420387ea080c15c82a31c2a37c41424203840639021facddb06cb36c46e342199a8a0862172cd43043109fe172827f07ea431a13fc27f219d0b96172836507ea43121b2c27f219907b60f6908706ca41f20f6c1ed212110ce219908506ca41ea219c1ed211d0f4e1e9908306ca41e21e9c1ed21190b86170841720390b861f2902885bf0b7c20b901a85bf0f9481342dd85ba105c80b42dd87ca408a15ec2bd05ba09647a242dd885a3d4a15ec4211ec10aee15d82bd04b23d0a15ec42d1ea10aee2108f5e85530aa415d82591e810aee2168f4e855310847ae42a7854e0aa412c8f3e855310b47a642a788423d6a12ac255054e111c78542a788623c62144c2e10512111c784428988623c5a13cc2df04f2111c783427988623c52135c2dd04d6111c782426b88623c4a134c269057a033470c82a884d3080c7224247848e0aec15382891c2d091e1018e42843309e41e9821904d6091c1348432895f12bc6114585a0fe0c4c84041a3983e0c8c0e8894f03460ba2179cc250b8a0bca183c1d501460c1a0b0c1d7036a05fc0b044079fbe3f841b984068b070754342868081170754048808a873f00041cf458183aa0314051808a870707541c1457f83aa029c045457d83aa0c1a133cc1b02f2099a0f1c1e314422a4a1e8c1d7036606040b04167982a1b3c0b343cd83aa0f32004c00907a115be20d8c9d0839096e37287ed04b5120e2b78009090617b220cc41f18aa1062187cc150df6331418742cb983a11ec63f82ca82cb059460b43a5874a3072061c1dd018515ee2ce8c248af3165461245778b3e30922bac829183515a64128c1a8acb209c60d45639046306a003c00711a115863e78c168abf000446d455d83e22f4a2adc005122915664be8c1e8aaf07d42f545558df230522a9c6f71829153e37d8c148a93222c60e4547910e3072299c1dd0d8914c64fa8c20866329dc198432980020ca2297c9f7184114b6001866e8a4f078c5494327864e307a290c987183d14764c28c1e8a3725fc60f45199302307a277c4ef1845145e0eb81608a2b0754045411f823e305208bc1171829046608c8c14823b047460a402f83a600ba0fcc1f9183113de27b8c2289e713cc61144f189e2308a27ac4f5184506760f0819c8a0b075c3af42938526306a14ac29518350a461488c1a8633001c18c4297852e306a281c7cd182d14063e38c1689ff07d45fa43bb8776307a1d9c3b3183d13f65c28c2489f72e2461244f980122fea276cb81184913ae4468c1c89d32e1c61244e797063092272c597184913861658c1c859b0b3460e44dd83aa1a0224bc88f18390a2e4448c1c84f7221460e421d801217b20ffc63f182d033614580cd1bee37bc6f681ff019a37dc0938ded1bde37e43998dd91bba372410e8dad01ce36ba0ffc1451829033624b827b1bb207fc26e8497019a08746e58db104f20f4c10c826b048e10cc1348d43188e351226ec497182a37146e480cd043907fe6e18dc903fe0872066cdad019a36ba26dc22109af0c0416844d5983a227c01e438786fe0e1c0e544d3984a2efc3fd8370899f038c06f81ca898f) (q (ReplayFast.packedGroup 6 0xb7c3cdc77320811e6634781d08f2f1b9c37281cc8f2b04bc62d81308f27307437380868f1f2f045c6402d983a18ec0164087811a021c3c78c1c8f2322cc1db478d98321e34022cc1f1832017c2b98351008a0f2a10bc89b0d26155204ac095042d1e3e44c863b0a8d04663fd8bbf1719000e0018429039d010e021811883f7000c0e841f9983207e462581fa8f1b019c01f478b82d213ba3c4c2ef04dd1e1e60e821506161d5c2a44353982a18e41a9478582660124097477d8ef200cc03d81ce8ef7307c21c8f968ef304f404f813486bf1cac1af47218282050c61743a9984a2efc1d446fd8e0e07b22e3c5ab0b8d1b6636f879f0c9618c234bc1e103a114c66108b9f0df9126e610849b0a61161661185850db119d62c286970e423e747d78f970ce919c62c286708b5316142d445ed8d2e17b216ec7210d2e0b721e9c58507a50f9634b83e48b731c6c2dc44218d2a1082154c69505510f5e38d821907ae3b9215dc6950575176634a85d884371c6c10d40cd8e36033212cc71b0d2a086412c42b98e36086415c43658e3608641b242a784321a5438d82a684d7086438d869504d63ea23bbc2190e360f5c76f42a38e36086415142038e36086410141ed8e3608640f641278e36086409345bf801616fa2fdc5850bf500d62c280348b5f16142d744338b0a10ca20bc585082d17c639085f08bdf1c842f742df8d2e0b7a170c697200a0b823bac72120611dce39090328ee31b3c36981cc8edf23b4610476b984207343ae88df054107060df81c103951da60fe8ed08ecb11f42254763969e14da3afc8f90d6114be2988ce50a5d1d764df89c103991d6e06581348eb315cc0dd853688573b0c15a8ec48847108c2158c2e8eaf1fec60d42cb983a0b6416547559bde1ccc6f647539836174c0c28290806330743fd8c1d006222cc66d88848ea3229c28044e1983a0c0406484e08787086438d8e6105450f061e083c3185d1d3e492811d94e6292a08ccc150232313c08e474d983a0a2c27586df07591cee7bc8c1f1f363e7439cc3c71f023d8c7b547379ce61f6c60b47358b0a414c36a85f90b5e105c394c3b90b5a057438a420791661fe41034727922e246c0e6472381ae0b6416546dd86ee117c1cdc39b089d002e38d8e4b0dba002a390d02b095e40b238dce1102ea384a34ac69518411c665348c148e2b42fc13f46dd8436033202dc6dd0d46137200cc05b003200ba384c47508ad1c1e6f781451bd906960d28b028dc31b7437081cc8ccb199460d47018ece140237fc72f0e6230c237ecc2111da1a4c150449b998a126a1e6c6a307991bee60e81b70df30c0c20245518aa2308a0d3c94b034e252237bca8304ba29c437ac11b0a5906960d28afa8de716dc2d185a08de31cdc39a8c308ddf0e04376c47d07311a1619186848ceb3eb47e28fd70ce91bae60d8bbf0ca11a0e34189508d57263c35543c98792073a2e3c5c70b411ba62a28c2e858b307417f82c48db3414c2fc86710dab418483183c520924132364ce73042239d2172cec310823b12123ce6107e9081e35183b6824f081c0938246822f07fc31c811684330b940ff82188d8f3dac7c046c59ce61f5c73a442f9fbe10bc7f046c3a07a4132360c0a9025d1afe42281d0867330844768c0d06711af605583b68d7709a415546b99d323a8235bc5ab0b411ad6181836882b3056441d839103c630c2359cec3108a3b120cdcfdf03363f820b9c56502e60eda358c8df0abd08de11b823903951abe115822d03951ab63558c168a33307c28c8ceb05d11aae31b8b410cd51a663b381cc8d2f401c2fe90088d2b3ca44768f2a8a1b143c28646878ec2141211dcbc10d5208ec0b985648ceb17ac2cf85ed1ffe17bc16f86748cfb20bc33e468583a20a044728683997e253a328cc1b10621942340c1d1062a23c4506467f8372305a33ec835186119ee7eb8fec8cf30e0432d4677983a0c0c162c1b70589042e280810b0a0519d62f990330ce24104339d05120c119c62fd8417077216b4134815d055514362868c2e8cdf20cc0e8466d9d423ada335c94b19ca2532334c68b09b9199e2b6865c8ccb20cc35085648cc706540be857488b3308418b83150d221162330cc1514c218e432fcc150d26229c2aa465d836e14da32dc1b70ae614da2dac5b51845196660d85d3030a125232bc0e5060204ba310c6211835195606880d50395194e1498c75052908f611f823d0bc919463c085748c9f06fc0e0825e8b4f0c8c41f85a68a9309ec66d85488c9b08d411985e48c8b18b409c464398360a7c0bc82968c83120406584568c7f0bfc168463d8926306231dc79f0f3a0732318c62f027115f61ee80d10af918a660a868f0e560c721f5cc1b0f020faa312c1b7182e22640dc84968c47153430646218d3a187e419861d872633642b2461b8b92175c276461985b2035c11082d08c2f072c1aa81608c2b1a642c14613836e305c0dc802c8c2312846114217842e305214cc21505fe152214bcc1b052e316414c460f86ee035401d460d8a7232042a043b589560ed2305c34b0651182611f823d0395181e61285ab04661392302c17f0a2d180e072848108ad15f605380910af918060c5854d184500ee01d81bb005d17fe36d84dc8bfb298c61045e587160e340e545a7872220e4191459f9fde3f4c7da8fbe86df) (ReplayFast.packedGroup 6 0x2236242844a9063113463284548cdf20c4337409d813a04c2445c4cf089509ae240843684b315e440a885504b216342b5826a8e5300dc2d78728911307f47564887984a081411982f0910b3b3c74c84a4854715e442a8e4b05451ff61568c2e8b0f161c13c448b891608723f6cc25137212e22b5cf770f823de201bc037214e2f248544037806e306a1a8cebd06a10ad619182cf183e15ac1c0834d08fa0eea158c2b50562073a3b4c22f0b9d0de661088e506f115e674482291d1508c660d8eaf1d761da2114c231183a1ff41148c1a89ef30941ed85c9184a1fb42bc44f389ee31cc279484994c2212243fc32d099d21e622f886090d317244274867876a14e2432c79b20a116262c484208f673a640fe8ea10f652186242885f8196114a42ec8551bb21c1c101485b8952188a0b0c16902c1216660f857307020eca164c9190592196c60f4857895a133a37eca5514d211520f6c85503da1bf242acdad01b636ba429c3e51f090de66108a610d260de2428c0cb08a1213e25483db0d6d1fb665783628fd71fac3f681cc8eab12a42e741ed83da049c3aa8dd890971aa450648498c5a253a423c1b503760c6a34bc45b089d157e2148a270d2d0a2613c8ecd1dc5013602681ce84f3205c13c4219902e086212ac8170b863af412a8ed10bb23b9c2ef8289084e0f942f18f8504e63e6c2f98faf0abe19c2210c817084120f640b82888bab205c2ea47b7902e095212cc81704b109ae40b826a8d9b1b343db46978d2e073a41cc343065120de1da854d0a8520d616b8585207a40e2416c0e300c200ba180c0a90601013620f804d082920ae5df8783034920a631c8c16904f305453086390aa920966128b9f136213f2411c3810ae611a20fbcf8703ed0cfe61289b9067d1f7e6128be1138e13b2045c23507c6029404547c7984605bc28984f48e2b3efc7ec85eb04e617cc2fd83b90e2a05742d6841720c241443cd87d31fda167c35dc4711f951ae6768835108e61ae22fcc5c90f06306a2ccc323050218dc33545039ce61f7c73a410b82161f1c28143c9902e41242238ecd1dc609e47b58f811f2e3eb47df8fd31fd21f3416b90510bf212942c484210b1616342ca8599207e41348318417006a0ee435d815d093a0f4c82f90390b3507ee82c905b163e07ea05dcf8d1f1e02ec1e445618ac232fc2814317862e30823ccc00503a10c5e3cc831682332f8408c48219f1a0b3c7c7481f8f06141240ec3df09d918a660a8333197618a240dc0a90902105240ccc150e8e18d42a947458e7e1d1423048179de2036477740cd819a398473448159f4a0f7c7d141fba0b207ec82d46458da61912409c10d03a1203e642826c88af115c231845b185d126624c8c2489bb1b6c36f81cc80a7307c03384850765013e34484dc808f013c02980470185202e0db82d080671204019455f9f8641847eb90511fda1f4c3cd4467983a119c1b444f9978a13e2091c8df0246157a31fc2210c7d202610a82ff0ac9201e365889090071f343fbcfe91fd611c47e58594819f307416c80cf08f51fd660e82d901ae11ea199c33318291dce06b86dc86671a3c39583328e37307407286fa8e033b0c1588ec48def307423d8c63059909ee459827a8b9f30942d5857a8b87173c2e18ec31d8a3aec7578c911d591a5652789b9149505562a781550aa917c616c822f05a117be008801704be0d2423e841487a305a41e845ed982e074c01781cd03fe1c020acc84302b111b612f848100f611b2177c6490ded0b1e163854685bb17b416e42e185c20b72154c2e10bdd09e613c82a8819b033474142dd8ee617c216bc77320850af61778fe51ff9086616e869504321c6c16b42bb85761a5415e8f748eeb0aec7b843e585763dba177c3e50ee90b7e80082de81b3305c17788ad182901163cb8c1d01b20c0c1b4403f808a00fa3f9c2d901ae06dc31f46e993621ba23c3c3030f0d1d7e48b875e847708ec60d463d837218f21bdc7ed0d1617fa01dc37b0075188e1bb862283f714ac0fd452f8a5e308211cc23901d20f742bf4207840e306a2a4c54918391cde39b8e74885b16e421640e78fce039a25ccb9f09d112de25b84b903951fc631a894e8fd30bac19447e58a9a14e23e9cfff05bd1e3e4d88c248dd32e7c3f4878e896312c425981ca81cf1a2c37440db81b6039c60a47d1826a312c09b42738bda17ba023c047009609ca3e7cfe90f9b1dd47fd83e48f97227c14540ad9ce602b473a42139ce6084c73a465388063f2a02ac6531835014e029805904e5013e027805504e513167398e750d8a13123e4c7f90fee07323e3c19303a11f166f781491bd90a2e1458cdf0a8d1f0e21c8c1e8f833e346528f8e8b33166416e47bf87f23f2a3dec48d00ce04da01cc92100711eee81c903c8af730942728ca90af51ede53c8a5114950e1660e827b199e13aa180c301026909d61c2891d183d0146137805104e91ed660d8ead08e61ece75b8ecc8ea3305c31c87508dfb30546e286fc8e77418420b41f783ee1cea122c29f04891ec660e80d705951ba64e486a709b9110e2a586e886a33b4c2218ead1d6d080660f820119320d42305c4b70c151ebe31581388f5b0b9435981d08f53305452a86390a9d037606e87a7814a14523d2c0c5018e072a0fdc529039e2c740fd47a39fda1e868308fff20a2)))) (q (q (ReplayFast.packedGroup 6 0x11cc2c44675983e3d8c21c8f6b1f36178433a41a5876e06942ba437d86fa23c22c6cc1f1eee10e42c641a5828e06924bbccd309d525d61bb88c888ef116c23b845092e31794462431792e20c5a1e3cc1f1ef20f1c2d849738ff613f24b8c8e50935219e24080cb08a1069658181a50cc607422d9c6dd06ee034406a88668aaf0e2c2558538819f1abc067429d8b66155a13fc29d04fd25be04f8136808b2a8c552804482330c9408c470988b61c22466c2750a710c1e06f83068d231a44466496d87161e9c2f244898dc612224b5cfe905bd25a647482de92cf160c0e642e585ca0eba1e4c7d3079125963ba8f848b0308fc2c044f997be29ec27c439399960e4a443cdef02da37b2167c2cf128d0aae3f1866f101909a613482aa85431a2415042f38b8a221c17947b58f6a23ea316cc1514c218b410b4963824e0fd24b0cf8512bf3e6c4524959841209f21cfc08b073d25562cb880292533a647508447125125367ec8fec928b120448fc0a90fa1228e1c785268ffb133c24f45d58862245c45584391ef2162a253ce9906ca16244448420809f1b3c02742b79d863b1415b87fc886f11f421b4123923e026c09143d1894e08ac1e842bb8baa0aea3dbc7b7057517662ea85d887731edc2ec429d87720a72134c3b904d1178645185e09153228c7e248a591463f0a066c0cd115120f6774883c911b39fc45245d79792175c60d46e192321b82124c6d707b6092213dc27b183921a606d888c8c6718cc60a47f3844e21a2062c2210fe5016e4dd805a8117031404546d992361b62474c8e91841148e29185250611250e527811c91c31c844708c2e8eb71c843ad484d8482213458c855c8f231e0c3c8426f846a024413749418b56308a41ac83520b51e4660d86a90f2124fe2d584e48eef0c2409940a3814604ba353c6a70cd110863bb8420921b243482c493d962a416a394c2731fda1ca204ec149013924ee1ed885092733b342c341a9a0b2416c58d905b08c21d1458a81a887af0014122427987ae09e210bc2171829064e0c98afc8ce717cc33949378676111a49ac14501dd22ae7cc88aa92670c243e8449d87b61272498c0ab0add24be6f7814d1bd909ee26e827a86f71a8c1bd415191ca26244a7414f829e0542496c6210ca207421d3d05920b611842958529074d0f2617083c890bf120442f492b81520c2c3ca4851890221423e0c2d720a1092606d84810491041608285548ef722ac3e0877a8b633e0448b450f984616c428784f092530dd40fe8ecc882b120420a4927984a128c3b446e194f21b8434a48858f6e17644424675983e3ddc21c86748ed31da461248b7984a171445b4923899e09aa490cee7107900de4518fc5006d247673e88a48b4b16942d043e387c6105202dc68b00b5245e7cb88aa922b091434dc1cf012609b2131c30b04c5160e34d8582922708cc11a81ca92230f6c376405b8fce016a20ac0a50829173e53085ce921f3214148490d9162416a485c481099e09223d3c4cf0f4d19c67cd85e3114609cc7e185f31fae19c2484c33b1d45241e19d84a48abf3f7c7f0842f0abd127624080e50491057624e815c920b3db47c0455f945a157a481cfd312033e5c4558fbe91ff22e400287ac910b3f2c75d86b91dce20f41f28eb71d9a17747c28ee31f3609e44518f6b0bc219d67c0867486eb3a8c1ba46718f4619c220fc005075d0dd675687b51d6e22121a2c41f08360d141ba48fb9dc609e247bc33b1d463ada394c7d30be61e6c8289061082e1ca20a8c151185d23d6054849e91e30d2419448ef81be029409746738ce619c2458c5290a56073a37ccc1d01ca1be22e7c323116112c661284b10b9d23b606586dc91d70f8430548e99f823f4c7da87f691cf027c3e8403b80c2031c01d48e389ba0734325813891c30bf409948dd83ce0c621cfc39f0395236e054879489b7032416c84da8f17308c2d5878a91b32eac5d28c3091af18c40e648d585c60c62469c1cd0d4b1a941bd48d1878e3d8a2abc4630aad233e2318c2e8b1b162c2c648cd942a14ba34bc4750d2d232e479851a8e5b05a428b46338c661cb418748c987b6117c32048c7845e151a279c4f318452316072826a8cef3074072867685ef0f6c17b48c386be0c3a027c7f9009d23060558668917f1c840774105820a0c72027c6a7009d223636b888c917b10cc39448bb885e073c214cfdf08523f82001cfdf1fc210bc001819a879b1a241e648b99d860ac476248b787b60812458c66b0c6a0a02456c1dd03a12156240825f08951d961ef89b90ec910967ef84251fc120d658a8b1b1861205e60f82e9198214821cfc2f1073d16b62d6815c902b16d4277471587b61bba19ac481066900de01b87148af300dc41a43c9806e20541e44219902a21542bc821884ab205401b82548b0b00dc2c24735806e1cd233ac815006e19d21e1c57910aa0f0a338c0370ce1163640a858c87af21542bc83d68bc320542f04427902a109a15cc8550af20ae21b2c8550af20d92153c8150af2215440b82a68eef21542bc877684072154101412790aa049a19dc579067516fe2bc85be801715e40058e971d550ee601b83b882bb00dc0ae48ab902a3eb2454c5791d2922962bc8e92914720547d7489d8b6a16ac27345a3984a168c2db8576912f30942bb8c8d09c9223e365835f0e05) (q (ReplayFast.packedGroup 6 0x15cc1238541184a26645cf857d0b6a11f426c84e304f6293c612804d02c20afa123c8db132e227c60a80370afa091a0d6c1ad0dfd0b0e3a789c300d6072c00c8914857f2ef41b8427b89c61364527857d08fa186c0b0c5730312228c133805f03b607a41958245033a1a6a039c22302c1013645182671046017c0ed81e900e201cc1958245033a0132123c2470dd904260dd825e80db0424136403f8cf2028c46d8c25007e26fc4d1899d182901460e5835502c100fe611803711b615cc0eb803f192e0cb42a18997113e09bc60a403f8146236c6128037154a0dc42eb83df136226e4611803108fa15cc13d81b705fe150c22a89a9133a1d9427184df14c6305406d80e9057e0b0c31c866100a201b402f803e84f7028c61288db132e227c4ce8c1484df15f40fbc26f039500c661284d3154a2a8c33c84dd006100de2b98345006d05ee5308639077d00de13d8dd9024e15cc60d80a311b6240c6118c2509a6392c03e87fb13322e7c74c85b515462a945df848d00ce1d3c75690930cf23b644d18c151b8a1c1c06583c306ea129447d803713861e5c3c388ef0eed00de60d8ead1bb2049c2dc80cd1d4a3aec35c86791db224843ba800b0b860aec2b98c231c9641a481c8ff51f6a05ec82480370ae60cb41b7834d10f100de7b180371ed6109c7c385da806f306c7568dd9024e16e40668ea51d761ae476c89210eea3d8c01b8f6b003a008438081f7121a16244c9403798363ab46ec81270b7203347528ebb0d723b644908f6307ca1c1c24680670e9e0c2441886bd0f7a0854567809f070a398482d81cf1b8a0a8c3648375094a25e447d8f6d0baa07dc01b434d87ba183a0bdc34d18461234033857315e21af40bd87c70a26142c2a2854b0b76173439088e10f7a0ffc23a49a3913e272a35ec48d00ce1d3c18488310f7a085435e427b8146309460d87fb11b6134c5528aa30cf209ea481c0a3184a306c3fd88db13822efc33c89a3113e240a4d1c0a3184a26e41ef86ed1829014e02989a30e4e1a0a434c86901ca151a403c89f100d236e0518c250ede15cc5f087590a6e150423e81b50aa2097c3768455182a0e745348639077e236a146c30b183509c60c88271012a209a141c28d050606422a1c1b70a85272e3b88546841b08340e749c9842a0bfc4e244ff94be13fa49eca0f062a18dc49e4903984a151c1b886d3064900fe3b783bf007d12e661287ef0971203e3e689031fd11ca636c899b075917ae7b581f71f0e22942ed8fd70bc217ac3944789901e1e2227fcbd7172a13fa4e2c89f0d960e923bbc60f0eed270e3b78071065a269e52789a692ef06dc4bb8624937b032c3e840e78dca039a4dac55d186106e60dc8468935f3054349835291a71b8c46949ab8372208a4d2c5510a81234e3f188b30c491f7617a88d28af71f8c459849681470e0461185ab0952028c2b987dd192e0cb42bd85430376244a3eec7dd1846028c5308639091a16ac25480670ede15ec11982351146248c03889a48fbb0e0461187dd1829183e0dd860e9353154429e49a787660ef448c89910d051f76045848d0952019c2b989a700761f724d3c911149e228e3b785730a82099c2a8807111450ace44c8788855f0acc15781ce8fab1f5412049a5890a019c2b983b3077e15442a0429b82f20a6a2f7c07d1c951646033830b0b2100fe2f781b5007d185e0b18616934322bc2754951a0d2105a49ec11b06c1236e2b9848500a6112c03880df04cd158e2b1856919be306a451c3b3077a24644c88950906f08a41178496808f024c02347eb8b8230ba1f6c3ed07de0eca245c5c109150e1e1198235070d0eee44c87eb0a8d091e039826680fb10b4123888c80ef01dc03e83ba8eef01ac3bb48318e9e1dda2f8c0c90be11dfe0da823303021cb23a7c07700fa0ef21a7c29f069d1a1e3bf86868bdf228c1d94591891a236a1a2c1b90a6d099e2b987590c1e14da036c26700da01fc1a241ab927a4162051c0a30952308a051c1ab182a164436b8a5113722f8444f83810ae6196c29b81b50372184c1d287fb042a306c05188371845028e2f7848500ce028c0008071075a1d3c02945ef80ce172413180a90bde133a051c1bb036a072c26780a28b230e0441880750b2212fc4454831835630541c0876f0ae614dc2a081b5108e15442428831089629a41ce84cf00e218e41df805291171214445483791661fcc60d47dd865a20dc307c1b503950d3e0b7819084df019430741ab984616ac25489a118361fec3ee8a4f17c20e043b785730a6e15043ac885b036a06e42a884e3090a019c4d281b51232291c42c834f035601c413781ca934b25444d180710116072a4d1c067090a014c4c883bc8be306dc18185f093431fcc61148a380e2072c0dd803e8fbb0e044884055848a0152087c7dd0236043408782411145267e3f78899132d26764dc83df0dd9266e551875e933313a468084e68efb032c18580a909021df24cbc54719a213aa4cacecd10790ac642087990561264e2ea80368f23306c5e3879092c30f944b046759f0a19d24c3c30311dd19d67e586748c5b3054369862c930b02ac30ec61d1835260e457857488eb116c23a8450930307bc09643c9914a3f5c7f683c892ff1abc405497d984a2f843f6485d982a371442e497b9f3617824bcc58908e6129a478c4a70572) (ReplayFast.packedGroup 6 0x2984347830f00aa1e1c242806711de15cc0f5860f0a7d01ae255806a80ab15442a6818306c204340e888e500d900f648c8942806309ec03b8031095e134c60d8055182a308c256889f008218e41878733095600f207cc1b70a7500c613d801903d601dc0188c1b00aa308c0398041182a227c31c830f0e6600f203cc689104d015603b827b00aa12bc2698c1b184615f4255860f195a15cc29d405584f601dc0188c1b003207ac2be8266807f0d3c01f40538a960bb414e404184f6308c03b8053095601ac03b8053095e09ec61184d31d5e3a642df8c1b03fa172c25684ab01b630942b986cb0dbe334437186db182a37147fa80c503da3b642dc80cd1d4a3aec76889210576019c242830b0afa09bc01e83b50c1e3d8c09e813f1f6a20b402a83e5121a392c0ff80ff1f9601f40fb84530f6623ec834807904521ca4321804080f301dc257827b184612842698c1b095a12ac1378f632092424c612837109ce22745dc903900f217ac1f78fde81b303e407e816f04d901e613d8c25172a01dc2578c230942134c60d84ad095609bc7b180c52092424c2b98859077a266c4c8863b0e9a225403c85eb1fc2101c4f389e31666251a03cd059121a132c06c4055983630944d882bf04521ca410083b300f2103c208805480a7036c196806704c609ec61280771836134c5528aa30ee230543cb801903d6014a0d0ca610c720ce446f81a086731b3c44f863b0ee2057c28041a183422522196c32d1046308a06cc09301b10cb63658c1500320ce419642bf984a0c9415f433983d615f4307432d80ee09ec0188c1a850f05a40c8427b9846208c0da81bb05e2308c13d85ab045212a427287fb0fe6306a13dcc2300ee15cc13d8287182a227c36b81b90952196c2a342e382de13bc278852508850b3e192881e85871db41554287984615cc2348c23095200640dd81b5073d0a16552850484f7308c03b89ab1222305444f83db090a21a4225427186062562123c6d70c25031e063802e843f154429f420b8452088401641f787be26e443041eb87b20df20f4c2271d5906b621385e2834f08a4463419d86220872098c8b3026106560bc81ce831306541c9866282c3228427f41318ff21522091c65508990446362850303a104063ed81f880ef01dc0808c23104612b40dd825e8213086c48e8e611cd1036606c8788820301dc1c085730eb214dc0da825e81bf278c4f3868280ef01dc6128be107020404242844b01be038c1da8c22820301dc61283810ae614dc0da8be100320df444540a3973e116203bc0770952308a03bc077146a291466983810ae60d1403a80a3182a227c080885b1845040660a88270c721ea4347818306c2069c40940a3870215cc29b80a30116099a051c84700320df204eca1312790206489893e80ef0e0400c83db086e037c07182eb06fa099a03ac5510a8101b61df81ad0869019660a86cb113e060c60a889f118500661c08018806f05e414f82908033006401b8075014601b401b8075014630945f08065184501b6611806b80ce12bc25684cf09a6098c60d4065895a208c084888a80bf30943f78be1067d006602f8c1b0032305401b8c23095a01d453084c30e6600f623e806701520c2c267813a803300dc61184d1099a12b403b847d00be306c0fe8eaf00ea12bc0519093184a1dbc2b980c50afa09bc32a8ed9076a183c7b181d300ca0064017874f1c96091410d80cd0016172c1dc809d009a3a640c88ea504523aec30d83711da22ef44908fcb07ca01b4080807d0f6623ec08886e3134e152412b821502460f2c24182c3043e01ac06c82e3189e0bb407e8287039e00f406186e10846020410041118ae611f43a78f63095a01d432a903909924164250904909a23fd42298fb506720cf483482850bd63f7c212855f11760fbc1f6898f02f206741de820b07a904060f68dc501520c2c080813a813b26e44e089bf07be18ec229899f00db04440364077806e01d40518c2517c2308c25688230376097c445405f9166028c612803700ea12bc2b984d317c2014c60a8c230372208c0db89c480a71bb41ee8c230c1e208a026cc250fde011e5cf8998807f091402381ce806f00dc23e803f0b22019c131830b11de02a40988c15113e036c0518c2511b6195c26a804d184601cc43f404d81c615cc033874f182a0c2c3b7882714c218e4344854f00a602740a68071039e185c267403f8ae60d1401f8623184500fe05188db006e00c4612803f0fde08a423e8573184601340518c25007e20144df875d09ba18bc02f80a3133a309202fcc15113e0c3c33c8711138901363948077006e028c612803f0fde01cc11488db006211f42b9857d02c2017c03281cb065609140c4804c82c301cc2b9874f076601c432a860f039614f400c84e309be058203bcc15113e1b2c4e48a610c720c3c31481f700be01dc31c855109c6137c0c181eb04e101de29e81e9052e01dc12241f78c7229843b78201134a06b20f5c3d706bd06b60c182ce8313138c26f819082c309140c8404d8a7a07ac0f48296807f15cc1a2803711b6028c612876f0ae6308c01f8999172a2e3c02681b70a8603140c48551192e30541b8889f14c218e45dc8361098606b44a3404d806e308c46d8073132e227c60a857d009a0cb40fb404d806e028c46d803f132e227c60a80d91846))) (q (ReplayFast.packedGroup 6 0x10765c78c308833107420c80ab0bae0eda35cc3ef1241177611886b91d76136c75644b790ee21ac6128b9f04c214121a6ca1506990ec605388c8869701a41d8836c852b124453c8794814315b425b834b0a15012e60d80a100960a522edc5db0bba15ac7c241e99da207a475d47db81961794135407f868620e403f84188b4f07b41fa4285820e03ba015c98d13160a1401585a68fb3175c10247d7827a027c09d467187ca177c7c284270ce11f562f283988f8f24841178ed88f7b0c4c33f42cd84521fec166430189020c0217dc2fb0eb518262288477119d0bde612860905ed16c675d8ed0883724bc47f4059983e3ddc21c85b08097012c02c841a8e33140c38c47bb85d619e23d9ca510f531a4c38147a585ee3092353c6490d4d03d607a85208f1b306c45986a902e51e263eb8c1686af29841ab47858b6a16ac27c441f8f8a1b1420f827689a3305c3ce84d0866f0cdc3ea4065982a305c44f8639067a29840bd835911ca18ec032429785f20a5a195c32b107119fe33f8536848f06dc1238c1c82ff061c0bf81cb03aa18ec0e6832506811dfe250853e852741442fa8292863f171418f41478aea051c1db4777836e208a3b4c0e504c11d6611082968eaf1abc3fa474f876a188a3a6cc150cc2229c3498ccd00811cd636e850d0ca91cae2da85ab184226e427c47298f1a307a391c6a1142a283238fcbc711fa2bf238cc6c5115a09da376c22f0e45148e29187208dc31544189853e8dbf0e2c1ec83ec8d93199419146bd80ba03ba358c5670ae230ba353c98f064d1a96257860c886f0e0421b469f8c8e04e234dc7270d610a3e487828e8b2708a42c945139832144c60e81b70df1164e2c984ec8a2724945f086e70a263082318c79f0c611a4661284a90ed119d63a2834e8cc7305460b86391232305436b8c17113e0cf431d8c1514c205540c183610646195c47289528cb7305c31d850087570eac0dd882c8933175c5e384991835195e1878155102518d600c8c1680132d34004461b94f2108225acc25096a22da004ca83001111fe23f821c8c2f16dc3f5403198461f1c64b80308c0b097c48545eb83fa1acc60d45d58d961a3c530872b0b8f18e444f87028a2b0c8c19343cf8a2a15fc60d878311660f3a2ddc4a91845161e39380390dde307a2a9c0cd0436392a04ec09d182d0b8e1718c22821f1f6408744cb81ae132a032c065182d0c5e6108a61062d150e11385c6859f0224167433f8c1e0cfa1cfc0b1073d06860d08c1681030204612453d93463072179c2f318490cb648c82750895099e5de8266850b070c1964189900a0a12086c3df021905f60be81888a77267c60e40318062308a098c131183900f64d6803c8a73271460e44bb89761dfa296c9b30d4d11263488c20887b10f4612439398360e4c2ba426f842a09ba0b0cb3f02c101ce256807285170a2c60e42b1908a0ac21a9c9bf1335013e4d9804e858b26cc3524237803e006c13b4021804a008413b40a7983211241c5838d046e0e341c58355014d08de60e8237058900ce1858032814f029c60c838b071a004c0288c22814f111422485e50afa029c28a809506a6305a292c5d70b921fb2289c9ad128500ce0548032874330941d083a88a1b12ac311450593323092249c60f0925098e1318c2487770eec60e42df8fee0b7a27fc689005913e64cc8c2489cf09d422a44e5a0ba424c45e44e3931e14b2270c381183d135e11b84d689a3305c3b38750899b1214033878489970b644bf44c98a9a12a430644958fd2072a241cc25177e25ca23ec8b3169a13e2232d09305ae1eec39a4459983619f43f1861c88ab154429c41b3844206cc0b48604870b0854181830b183a1d5c1c242e591e20b942c4432f828611e409a42858f3a0a12037cc23039e0cbc03744539fd61f3214dc29f053511360168c148877006460f44358f4a072c03080ee884b04f44b74331916a0cc2210c9190d290ffe48c85988093015c024841a87df3a841188ebd0d710c7660a869314a20c721f6c0db08950f5e00c8c1685330f7c065845f02190a4e830827b882e09ea0a9cc1b02f20a7c149829104520a62094c12902a614ba1eacf770eea19d21e8c4810bca10ec05287d08797263c3f843b3944a1bfa1cfc0b30c6a223a1bec57d00a10dd609e88e686df3abc210434f906a41621a6ca7f0d3e28321a2c4af095213f219fc1cb0bca20b219ecc1514c2059a19cc4a107a217943334051876a0142196c83b0b4d0bb6250856d0a7d0aee7b1858c853b3054347804084f716bc2d6826884f3119438c42779ce639d460c86c9041909be055871f025d09b660d81790929099e5df85d7183602a403d42638ff613b2108cc25177a1f7a100cc1d045a0b2a0fbc229059507ae1088360837309dc4da414b81a6143402e82fd029604ca086c9b90902114207ecc1d05b2088427040779b8a30546ec8707094d01b60f685b91cd224741fa833b12523a641b282791112161a035c229045e152202ac0db01ae0e9200cc38104f6309400c8077009a015413d8c25003201dc02680db0ec901564ce86608083305453086390aa500c60b7851309e100666118573037200c4020805500ee09ec612804100621e1c242806711de00642c88c1b09a612bc0f5826680ab01dc611827b00d6305444f848500ce309400c88270c72) (q (ReplayFast.packedGroup 6 0x3abc0fe8eb7132916fe489847a824f049c4468e6112c50c462df83108677111c29185c304e20cea2f0c4470a46170c118833a8bb73e7445245b99f3a22a22d2cf9d0bc116867cd88a88b271dd42ed45618eea3e1a1f2c3e50bb5154e1f28f868a973b3c41e45479d9e23ea2a1c5531d4914b62a98ea68017154c00540cd819a3a92291c0cd1d4d111e066800a87870f0c22344a587861292216c3c31d4507b60f6842c839307b42dc4127824e10b2050c015014107160de8976836307140d881c90722246434140eb81ca03aa04dc09b0d350f2e1e58c1c843b123c10e41df8a9a077a0b1c1b502c511ee3aa8c24889b128c2a142cf8ffe0b3a1a5c313069510de1ee869e879b27041e643f58d461fe42ff43b1895e164a0bec17d18350ac63f3852c8547117c1d841dd9db207b42dc80cd0bde07743db892105460ac208ec91902390fce34985c687971b4c04343c9836e1802151ce611bb21c1c1514397890224aa1b2c75d09050c462e18310867724843db43118d721eda159c1270b710ac67538ea306a109c660d8ead08e616c2104c7e3011e1e743b382ce83bb002c75385c28267006460b407d8266039460c807d026626e41ef848108960e341c582090ced04e637981dc80fb01f44dc81330272075c04589708273305c099807d13720f7c60a822f113e075c05e8827012a25b4462413380fa075c60b8b7f16f226e44e089bf183a03ac13585e50116305405e802c81d7032c06d844c81d316dc2d2407d8eba074c0748c1f182e2dfc5bc89b9138226fc1ef87270c5e04cc3ae89c101d2307c39381d3137226fc03e8271027203aa138cc150ee2120436f82090cee3062099cc1d0c76238c29e8c150196120442882610716308c326808b0b56072c0b480bd1832151c3188787056601a407d8132837f0d941884139837e26e41ef848101161f52075c75d138203a460f872700fa03b416c822f017a11ea03ecc170c5e074c0748c1f137227044df83df183206dc0758c17183206dc5bf8b79138226fc03e80d7072e08bc16c82cb0c760b1a03ec9b9093a392c10d80cd0016305c3308e991d4a170c6e181ed00fa0fbc75080e9183e39841fa8b7f14c208bc60c81b70c5e10e48348f7716e22df44dc8ff513623f2c1ef8f6302a2176461185ab063e12a43f98c1b1d5a03941cb877b104e21844eb89df06763ed47f083bf0796212449486e10d0a1eb441e878107e60f240d289571db621c432240eb982a035c075863b0dd903ae09c80690c96120442888c5025a0e2c081827081d3305c5bf8b79137227044df82b1182a10dc06d802d01d203ac3dd8c188a2f305453086568967158460b449191ea014222ccc1f072230c45a58520883312443e843c987ca176c21385e31f0a3e6c1e4440d86261b844d2838b0c1d0fde22f8377089d0dbe3b1860f18310cc6259878a862325e41b742fd8f060eda16ac8af08b10ac61ed86ee849318dc2ad81d0843b0c442e0821c843f09e451b8450817b02f461041df8aa220a41df41dd8d62110c29f418985fa0c4422140bd817a09244ba8c14817b212c42287fb0c36036c4348c1702c21d0c04585bb017a09ac13086e30dca1b9c08c8c23064a16d45c782b106a60cc448c87970c761e0c0c486870f4e05d4341876f102a13c42a8854b0a8a0ffc0ee8147042a30640ef81410286148c30b821e83bf075c21a80ef11d601740ef42b1982e307c00c8c18843f15c4247821c83bf22c416a41218ae2087205ecc1710b21d0c04580bd03ae179205ec2750e86022c1c5864d0bca0d4c3cb87431276118c22d85bb011602f40a083db128216846118c190b6e1704307821e817b1d0c1a987971276116c24083db09ba305c2dd808b02c2212c42287fb0c36036c05e8121128216846118c190b6e17040b487d10c1e145c209840d07ee061c20c8569042a03bc02e81ef03be14fc35584430562235242ccc1f0032306210fc6b1088614fa05ec48107b6137406d8c19039a1f4430780bd0156308c427872d082610341fb8187083215a410a88b5005603bc33581ef043d1d0e4348c17108a1fec06d8c150dae1b2c36786d3199e10dc135832507b6120460f82750c9a0d4c3b8863b03ae1a1c2f2896d014a025402088590e921d0c342486994c62984527893b1829218636285030d0921663e88c189097212c2d58c229097212c2548c229097089c2e483db0b41211660d87f31845117602e845c8fd70d4c0e6461b977e306c3f98c2284db0f6c3be404b983602a4185826d00960c243f581ce897f085417f854882ef1b8c5f0861a82c7058c0bb84bf0a2d21061ed831e907713ac66984968df7307406486fa81eb03d42ac477b982a18e40aa462198361f8c4598620878f0f1c3bd89168eff305437e84c28aef30941ed857683b315b43bf412f83b607640974839813e01243e842f7802e003c0098c2505d60bda2c5c917115615ac2c548358b12200611b850311fd14c661089b10a610f3640083cc90632f1c425481f94c20f2a3d3cc1b0056260c1c8469f802a004c3d346278c4e1a7a3e5cc1d0dae1f2a409cc150dae085a02fcc2500be34044be47f7890204d23fac841054a306a3f8cfdf14463f8225ccc25136212e2149c79b05250ec61ed83b110a11fae02e813a8fd31bb460e407180e2206a3efc30309951e5624083d90895) (ReplayFast.packedGroup 6 0x23d43b3817f06aa0a5a090c5d102411b06610868d182a04cc60f83530d821dc41048c168d83198460b468d8b72120461283db0d1a0fb436f8c23071a13ca346cc170cc230822dccc17135e30821f5c6c50a060faa2cfcfcb0b3e16e47eb46719f9617a47eb8fb501ed16e62d087530b71197e2e284a307c6052c285464b9bde1d246f640e194c2038408242938b2616cc21382928c57157c27d4625815212043fe4579a0923f2c7df859f1fa61f4c3cd85790ce61f3482c905b1fd22c7c29580028b673ddc60f89650b65187e1ed83df009910c6065843086f727041bd43c79eda3e041e345e19126268205dcec50fea3b0a012c025004602ea05bc0af0162208200ec0b70172208200dc01b003a02ea2d9c43912bd138672581ec87d71e6413b426f868209bc09243a5857616520f4c52303d21f1a17cc433006a05741344007912622bc417800685571a2c1618a1105550b0e34589b30a5d0a8605880b90585038640f88df0ee1030606086cb0d9e1b4c06d8c2100d20a840708c22854330945cf83250b16306c24182a1184a01a406086cb01b630842c58c1b06a61dc41048c168543138413040f1984a2ef441240e1818202f436b80db04d6120436f838d09e503066118c2107d6309417c8c1b0fc603043758a6101c203c405b83a5182d03c617c8c1b07d630943f180c10dd630842d9805f0c4a298407081d1182e23945cf8a610cc218e410480f1054205422edc7390e050a86150872687d7308c2d985e118420be40608c1b0fc6189442d84a9182e306c3f18a6101c21a4c44d85c70bb61c141f545e1984612041ed85b305f2306c3f18c2114c2038434980c110b6305c2e385e10256187a2f0cc1b0fc6298434986610b8e032c0a2832d0fa21a1405583ea8b67307c17c8c1b0fc60304312882318450be62d98c2105f21fcc61142f9984a0d4c2f0864b05f2305a2f0cc2100d20e5c3308c1685f31fbc6108a610d2603042e3870507060c940e6820905f1176e53086390baa223c34288e503be23322d9cc1f184204ca2c5c4810b650e9660d866f03a21874346812b0b8d0e4e2c58fbe8683306c5e38650832719f41c9417182e2064a17ccc1b173e1fbc349889b039a18ec3b38341074a272417c81870eb116ce18586c0889f3abc2278c1a8aff10b472544fb8d3617844908670818303043f187ef183608a427b8c22899b3adc3db44b7922e16e2258ca5d1316252a08ec6d70239028e61089b1014504765f0811c890b307c1c08484893b25942ed40f79ed603da20fc909083e10b2227c9090f75091e5f0824686d7242449b419f922612c2060c725018103de2b0876281e315342d940e3984a1d7402640c181c60304078806904ea305c10a80f7042a120406d86cf10e60fb4360826b07be0ea460d40f781ee3082071c0e310e6305c10a806901ee30820ccc5e508d103de31c8a610cc215fc065893481c7305c611821500d2120447780e30bca0e041c683b50332067c0788069042a120447780e30bca0e041c683b5033203dc06586611841067e0cf8c2081ef0f6c31c8481042a01a42288a6901ee085c610419983ae307c3b8819903ae1dc41ed80990c0d066661283531841038e034821501c6113c0cc8c21033f3094330804d01ee032c0864199984a18e410a848111de036c36986cf0d820dac60d88af116a0c941048bbf07521dc427d80010332067c5c88b970c1e1a0c5998c3113161332227c0f109020f6c1cc83ed0cc23082071cc17096e03c424e844f184601a410a83cb0c56197c24088ef0d82038c1da86228cbf306c32f87391841197e3818c20896f309442d8c22893b0ddc24e80e5096e3082227c0f100d2085424088ef10e6113c3a78c22889f0ddc240803b01c606ec017844f03fe3084534865e8e7327040264703864a134a315c85b184503c60788c208b7f060c18f43d3962e0742078ca510d26305c36b80f10e16171a078c6d7182e085403486610c7203c406580ee850b0f7c5258be107b63092078ca510dae226c39c881281c303c4070857e81ef03dc142415d82ba41a41e9445da12a02f4849401f803e007418480cb08b904764e3811c89e716fc61240d39846034c27941f38da6227c3158702811b022404681f28e8b0dc403e8b8c8e7305143d9434f8e8a11843a3834e8bb7257c39c85da84f73f5c3d1827a8f773adc3dbc1fd05110a4e7eb85e71fda09cc3e982928f5b06ec60c47a988e23f2c7e940a3814630823c5c7c504ed1ad61388e9907dd154e7b585528aff226c3d44431890224ca1adc4bb0bca124a176c55105d9026e2d5809a863f1dec1ad411d94aa0472178cf6d0861026e48982f1063d026660f8aa311f20264610807d01350896112857e8193307406486b4837b06f460c40bb81761f0a3bac719120d1d8e4af85db0ea715ac7c042a19842270415043578eee306201cc03906ae073235ec13f0d7913ce61184a109e51ca6610871b0032305a32ccc1b01521964642875283db07b44468e610b4d121624284cd983e306426687288eab162413b89068e8724dc14485470ddf07f430b46ed9c96049a35cce4b09491ac618580a9019604ea30dc61b183907ce3b8889f03e50e763b7839d0c5e0efa34dc5230461186e31d87ca87c7060428483e30395185e75689068c0318e452a894a8bff116c47045ef9836))))) (q (q (q (ReplayFast.packedGroup 6 0x177c213805b0fde305c44c8353065e308c05f87390c7613ac2fe9093003e0dd4486906902c23fd438390491db23f2c2ed85e1116a18bc48d83a3080e15fc07d41019d5e1a6c49083d5052d03ee2f1835104e624842f9807d04f502fe065848102820c2c49d83db04d616ec090846301f608f41c585810c1e04e204dc05b0fde001c10b809b18420a8c02f409b80b62f8460b8899000e085c2c88c1f01521fbc610825b00be149404d80bd02a5026e003821700b62f843f7805f0a4a09b2003c007184101f67b18c1f1eee10e44b0400780b6306c003824d182d001e10b805b017e2f847da8ed9183611cc7568dd90566111c2e588ed1ec60ee460b80191eee307c21c85df084e032c24090691fea2f5c5ee8fcb184640e472581270a4609c4490885312be3f5c2f482730136424c104835300fa06d40dd825f0faa1304127885103aa029413a83d1039a04bc09f8145020e18bc739885d074624243da8f6b00b2167c7df87d31fa61e6c2c2903d0f9a3fa41b987f10abe101c08d800680fb305c00c8c1f00fa15b4611805b017e11a413a821717c223b40ec86ab071a0e2c176809b094240e4065848106ea41a47fa8bd717ba1c1c6ec889918363b647e58bbf04120d4c09483df138204343ae824f08ea105431d862f073a0e8c0a8894906c21404335866f13aa04040ba898b072206e428781f9163607ac1078347088617342854129983e0d4c60d8209177e424c7da84731d5a0acc22385cb1ec60ee47bb84390bbe109c72581270a4609c4490885312be3f5c2f48273173e22643f784fd02521a2c150852f03363fb43e9879b0b0a40f43e68fe91fa63efc02c8f6b0f6a10b46e2863914c21dc40ad85c682532bc41a98c1b177e2e7c44c87ef064a18ec31781830cd60e2415a81290ad1026e03e821700b602fc5f080cb09020dd460b856d183617141ed821d04d624ec23a838b071a118c10483e30cbe0d1c10681b50135083600c8099113215b417681f903d607541ad41eb839a18ec31781eb041a0d8205fc07d017e18443118c22817f120410b80cb182e006460d8c1f00b6058444c807d0fde0a145df82090bb6134c39c861f0e4e1e7c043862f017e2ba45788aef15a2087c2f084eb07460ba445a898b07120e442b181b9145624c2142c481042e032c60b8019183e016c60d83db10d20cb418c407d80b6306c03e8c1718420936104837b0032307c36c87ea80fb016c60d821700fa23b45f08975050901f66118f63183611cc7568dd90566111c2e582170e0e016c82487ef1db209345f08ff520d2076c24080cb18422e7c0998c1f1eee10e460b820900fa0f7c1ed84832072424c1e582f880fb306c02d8c170412085c1268be1184204cc60f835308723ddc24087ef03b641a47fa8f6308e63ab46ec82b3088e172c38390491db20e6413a807d212640e41b389c10eba18ec1dd8dc509c2148c442857e86cf306c10b805b049a2f846108c1700fa40e48498481073209d442882090266307c1a984391eee032c3f781db20d23fd47b184731d5a376415984470b961c1c8248ed905f21dc41b343cb86a61fbc349877114c2171c0a287d101560e0c31d83250e4e0eee060864485f337142708523110a15fa03ec21700b609345f08481073209d406588511836305c1048fb51db211cc7568dd90566111c2e58f63077230840998c1f08723ddc2ef842706a61fbc0ed8ff517ae2f7438390491f9602f403e8e610dda148c138892110a6257c7eb85e906ce37142bf87b51ed601642cf87d305c217cc17c8fb51f7e3f4c61087071bb223a47f482bb06e61fc42c480ad0572392a17cc7cd05ae414483082f920ba413481e903886cf030408386310fa223040e6424d984237641598c1b182e1bb42918f6308e63ab422385cb042e1c1c824805b0fde3b6400c9069183e3ddc81c843904b63fd40ed84810196187c228844b0bfa09d418c90930bb622141e5824c86331fbc5df8b9f0e8a2a8c44c80bd00fa152404383bb064a1a2c33485830542204418c859884b71fbc5df8b9f0e8a2a8c10488991372293c3c98797064a15241dd868b04b6160c150881107fe0c663d5880c850b2efc3f787ed184109366e2857e838b293c1ff405b80b630944ba821680b7308c02d8c250b9212a41b3405b9842085c60b81c5184a006460f8c230952016c1ed847b046a181c3ed405b8db2306c45987e311321b8c41d8a4f00b629e448c879d039a0a1446f8683131e26243ec892c84971dd42c441c5984a085c61181c5019609ac1c5838d09e5076e24080cb06ea306c82c905b121a07ec294852b0d7a20cc21882151309071660b889918361f8c6118217184a12a41ed85a30902032c029847b040a116c125864d049a17040e2860d042a151445f84570e42076c18c445b984a12a41ed85a30902032c029847b040a092c326824d0b8211a430686410ace116c2ff84570e42062446e45099ed6016227bcc25047a13da283c1810a150676247819c899b085445a839109090a361468658882b06042838509082a072a149c273052615e400d8916852741247e582730af2245c05b83a70abe0a4a14bc4e10afe133210bcc17042e1d346104217982e1b0434685b91842120460a863914c204cc10b8c1f0dbe05fe60d830b182a18e43f7889b0d262e7c530862d042e0d4c19e80db039a) (q (ReplayFast.packedGroup 6 0xd681c8c2305261b5420b821f04d200d417cc5f7052e0f1482442ed8f9e105c81e86d485cf40f414942d79eee307c21c85de857b09fc83082bc85ab09cc3e982cf8be6219412d9061058709a415ec417049d0ae67f482bc856b166c82f42a385ae17d2150c2d720a50a5e3cd85f485271e6c829428f9fb23fba142cfd70bd109ee7eb8fee84df111c2e5426d888e170a005c00b0b85096e84985fa84ab424c2d7424fa12616b211ed0950bf508c684a85ae843f42542d641c397c23092070c0e11829017e0e1805e842f18ec60b420d8e06309200fc5d1003d0046008862483f31a9c60f41eb824e107a0e3c2c3184106c60e381b081c71b4c071408d811a30520eec28f1835076e1988c2282c708cc0b141c583260f0a0d9c08f059d067e24e85b2832707b4216418589021ac20bfcc1b178e09ba0adc08b033d054e21385e682833d8c2844139983e29fc1b64135984a2f0425c412998362f1c1a086c88243306c3f18192821b1b8c45985488207307c53989190a29017e16a8c1a80b719d43a0834e800f308c09081291842001c0db8c1700b609340868c1a80b7016c25684ab00be001c09480d7036e040c2408c17026a307c090805b1842001c2dd84af0272134c0e9891b11060ed43188069130d040e60d86250602097c081412998463084094874d182d04e65cf820906c904d600381b7104504a602d84ab024230842408c170032307c60a866102fe0d4c104877080bf016c09087ef1842017c2548c228243016c61284a91845043616c80d70c7d04261c5879481f7049c4848e6112c501762a285670a7d016e003805b00ba06dc17f861880b7001c07d810d182a1b2c24086df1846305c1ab8c1f00b63084084817e821b001c02e82ff036e186408641038902112c433838b0206135a086cc210cc2305a07dc0fb0dae048460a40fb800e017407d82ff036e186207dcc23000e0d5c60f80fb00b62f8460a82c9184226e436640fb81f6043402e4121800e01740db84da821b001c0db84da81f70174054805b17c2308c00382ff0fde039460a889b18420c742928481044206cc14d80fb11ea11b2080c5510ea1017602e8c2081f7120402540e38f3e1eba02ecc17000e306c086830300ba199c1c5838d099501767568c1b08e6016c003805d1846039460b810d0dba09346ec82b3088e172c7da84810e0e1fbc8348209177e3d8c00c8c1f0202424c7fa8b9f207206dc071887711061bac72581270a4617742ec812104ea1c9c3b484c70d16160c27e82e7079607446e28e610a0610b415c8eb70a9624e407d41219836017460b810d000e016c61180e50dba09347da8019183e10e47bb8ead08e6376415984470b963d8c0db8e4b024e148c2ee85d90bbe109c81c8ff502021fbc0ed80e31102412418186bd09021c1c83490931f9604846e2842d1d6e265403e8fd70bd209cc16c867310161e6c115822d0fa617947f6860d0d56157a090c209173e0f2c1dd836481c7306c104800701c601340e9826107161f7a086c019183e016c084cc15041219841a987708203001c60b85f100b602f4330405d80b61fbc02f805d0be2001a050c54d0aa2071202ecc150dae198460b405b800e1a44611404b813e052409a401f861a11fa003c01f1846128400381850ba615b410b805d036a06ec12f804b0a82016c1be405d8ada11a41c5838d06f9016e05084d90c15012e0dd8c23000e085c1c5837c803f016c10b804b003e2f84476401f9842305c02d801f0a761e7c3ce804b01c60ddc2648c228097308481c805b003e305c00c8c1f02ee3fd421c824d1eee308c8348f631db2012c365845d1b8a398427081011f6a392c2d3805c820311747fa8fb5020101760868237089d012e60b805b003e006460f800900960424725404b8242085c003805b003e305c1268019183e05dc0259093061601747da8f7708723b647b18e611fea41a40868e4a8243085c003805b003e305c1268019183e05dc02590931db23ed47fa8009184641a408081091c950436611889904360484281844f0b4e04346e24121a0923f2c1d3862a821b1a4c530839e821305845cf810903da39cc73a86c50a0637143f086930baa29842e386ff03a228941bc410180163d8c29682310b8624842ec80fa8097120406580a90b920f6c135807b047a012a07dcf771ec63dac7c08c1f0872177c2138fcb00fa19c47eb829281371bc40f1405d815204fc02e80cb090204ea00fc217013623b481c8dd9042e016c60b800701520c2c04d80cb0fee05142408c210b22307c376832f184602fc849801f06ea2434834816108723d8c7da839700d23fd47bb82b320923b647e580fb0242001c10b8591183e305c054809b003e0e5c034830b01961fdc0a28c2100b6058407d8bdd02020cbc61180bf21260d4c21c8f631f6a3fd48248ed91f9611cc104810d0152007c065848106ea24348348dd90566111c2c88f770e0e1bb42918255085a392a090cbdd020213ea086cdc514c21dc41f9410186e61fc42af8637131e1bd207dc217000e026c054830b01961fdc1978591183e12046108c23017e424c00f8375121a41a421c8ff51eee3764159870720923b6430f8867020e37140ee85df0dda04046ec82b3042e001c054830b0136032c3fb84811842187c43381071b8a1bb42918fb50b22307c21c8f7703ba) (ReplayFast.packedGroup 6 0x5fe0e48e99019a376409383ef1d420aac4ca817f040506e674c8dd9024e3a8475b8dc303720a242a38005117224bc25242ab9d3224dc11f41b9824e3a846e18c151d6e0a242a380bb037101be60b806f1832307c00c8c2080df306460f8c1d0eee308a036cdd91b86305449c81c700d900c6018806e85470334136408f811e1ffc1d442a1971e1572138cc2508f608cc4914079982a1b4403c40f3a0923ed4610903918460e9c2af8fcb1f7e167c079425d85b60f02001c003184102de74c842f0852000c3aa4035a072308c6108fb5033e3efc1428fd304e60a3c3e9803510ca1f3c2fb8fdf1fc210bc11e8a2d016e09a210ec6710439056e74c8dc30b4e241c0ad8c14800702ec3808002843b41247e59039043a308a126cc250b92089c2d583db06c508fe4ca86ef0a95025e2cb8096843b167c7df8fd302e103ee07d8fbe84133ed42d941f98bae17241b841d58ede126a079cfd301e5048e2cb828f0fa6048c23885e70f9e0752091cfcb0ce216541398453207a048a0eac27308c905c613987d310ca17dc16a825b20b2416c134852b163e093c00182ec812f025c2388170812f3f2c338859504e6114c04b41c78c96106a0dfc315062d056e17280b302b50496830812482470a84151812283730ebc252417f925e22e20b8c5e70f9e09cc04b415b9d32162420d81be826730945e08132826b30945e08824826726c42744125852e139208ccfb500f903d67bb8f6310a6050407a410b89020dd2081cdd90e0e071207dc3c7028103d67b586710b3e0b52079c96b05520b3a040c9ad178e0202073c25d03a102e672581ec813b241c3c586b8810f08c4043408191fa29cc391404d8872168201ad039006900be610802f183e0f5a017cc21000e00bc4d6804d0102305a026cc2517c20132040cc23005e308404087f3003212a40038a7518361f8c45988d31232216c52788fd0c420d0407a40819842020460f8634810300bc0038c21135a027404087f3184502766128be10099020660b802f000e29cc6108c23095226b40ad8019113204d460d811911fa2f1c39180e70fc603cc05c8651024a1e043b6821500a602ac040860d0a8a15440858c1b0fc62f1c09280ab0ca222bc45a82150196293c47e8a7317b203ec4378b4b013a04cc4c581030a4d042e01e886d02161c7c189861f090208742d1875a820705143fb408187160e34222808081e7246452788fd14e6040c19180f50d0a03cc3238683037a12cc46f869882b7216c6114135805e308409a815a8233039c4d68b9f0a2604620adc007007a02f425a4135805e2f8425a409d982e02745998240826723644268c308247096c15e40bf8bce253416a40b7843e07ec39d4087843e09a202fcfd3016e240202cc1271c9500d681e8034805f305c02f800718420b146118019183e23f401780870fde1b64192835301e2211c02c4087805e0f6c61240598db20f9c1f48a7f11320b143ee863b03ae0c6c2f2865508d20e541a585ec805f001c6108019183e017c1628059184600bc3f786d9064a1fcc078402f800e308400c8c1f11fa226402f82c500b2308c61284a910b6225c3d282f709ee08fc1cc860d0812154426f8329092a048c1b786550c1e298c09c8069005e07fc1ac863b0bd9017e065808700be016461183dd021223d40284087800e0fe402fc08700be001c6128bbd184212e406584810981027660b809d0eda0cdc2594097a07a0a8c14986d504b60b0a043c05918460e341c5837c80bf0f6c61180cb00b211dc24080bf123d016602c81331841016660b8c1f000e306c5e387e300b21e343c886a90c42308c0438c21058a025c53f84a910b60f6c30685870d561b6402f4097849a3092043c00700b2307c53f8c1b0c422f1c3f1878d0f221aa413a86d903f2308402fc2f50d01016660d800701960164610813504d6305c1c6838b00b2306c0038c21026a1f8c02f86e9017a0ac419287df010d017e0038c211846016460d8135071a0e2c0ad40598196001c60d8bc70fc6308c02c8823183e23f4610805f08d20c4c2b6817113622e7c5ee8bd7068a188c306845501f60d4c60b80971132082404e839b0892071c53183230e4e1ab4051417180be032c1358c2481f7305c44c8c1b0fc61db4328817110de12ca02fcc1704ea308461180591046307c065800718362f1c3f1889901f62e7c5ee8bd706a6082404b848100be02c43b6865102fe0aac439806911ad017e1bb89b1173e112460d87e3178e0d141048c1f06a6226413a832303aa29bc5018a0b038e0734317866b16661b8433e805f0a3230c40dc864707a507561bb8c1f064609d447e80f50a42339443486e1064203c404e81d11596156a07dcc23184a0e341c5815a81eb307c2cc86850dc203d204bc87d056218ea02cc0cb037606d442a81b71db237641598e4b024e148c13889210676305c610801905ae3ed42138007183e23f423881b503761c1c0658c1b1d5a41a47fa9039184609d41bb85e51ec601f40ea85e704e60bfc4d88b9f04120d4c22481cd01f61ed47b580591f7e025c4a687d3052e0294240825f025e11443e88e73020e3714045825b04d2093c20b9061052640f43e785970b1a39844784097983e11840fd898f0c8e025c09e84190a3903ee07d81930a06131436283171b890bfe29a838b0376308c61288470101))) (q (ReplayFast.packedGroup 6 0x177c60a863914c23094254904920d23ed4213803500de308c60c80030046308201acfcb0d22093423d8ed91d5a071c32681b90c1a05042a8803506b2198c7fa4023982a305c31c8a61184a12a438d85ab08f60f6c2bb840f0c9a18342a881df06b21dbc331832904e1000e60b8c190e36305431c8c21113e0cf40378c23004601cc1858353000601b404e8049184630640378c21004601b438d8c150c72227c19e8353000603cc7258dc3182a306438d806f18420d4c31c889f067a39842d3811d1fea11c421c80191eee3d8c0e48e99054603340f683ef0bb2177c75080030046308c036809d0bde214c4bd8eaf1d6e18ec83481fd14c2412481c877b01c620141d687270c4e218423089071272050402680bf1f6a3efa071c0eb057e246c07180690b15012624080a90022097c07a80db0da6247c1d6832503f2012408ac1dd02f211b207ac0730022097c38d8c150c72227c19e863b104e082c013809512da10dc1da860c81e71b4c1d682be813b305431c889f067a0d4c3fd820d01d6246c07180690b1501b638d8353182a18e444f833d0c7601cc25480bd104e0254013860d071a179418d8306804f3054530855103be060c1b088e50cad008e60b806f18420d4c60c871b18361fec0018c15113e298431c816701d618ec834809d090210e47b18dc303923a641518ead05a61764611806d1eee177c72581c710a625ec01183530e36306c3fd8c15113e298431c816701d618ec2408bbf095202f41ed832d034e209c0168613061e009c16386b70de6025402e8551072a0b6c2e0853f12da053c4c0872c80470834044891b0da6038c313853d1cc21dec1878069004604b47b581410ce20534079409d982e306c0378c190e363084001808d00de306438d8c2106a6305460d804f0ff6000c075889f0c72047461180bd104e0c3c016809509020f6c196827c811b0d4c60a804f0ff603ac31d8161113e18e4530820d0266246c369808d171e27bc4a78613112222bc266406d8032305a011ce4b1b86169c74c81ed1d423adc60b8dd900da08dc28183eb11fe008c04e893880db370c2d38e9903da3a8475b82aa804f305460b889f0c721554013831f0c761e040c681150ac5012e13a88cd10ae1302001cc1500062984610400380de305460b86391842012c0a88c190006076c21c8f631b86072474c82a3019a392c0f683ef0bb23b6449083e50e3600647bb885312f60d4c44f833d0c762f847fa906919c62f5c5ee8dd901ea1b4c3b883250d0e0ebc1018f6b028208247da8fbf043a01bc21c8f631b86072474c82a3019a07b41f785d912420f947bb885312f62f847fa9069209240e461184710bce02fc4a68e6120b2416c0b885290b2e1c6403640f580de305460b863902a20e8c21c8f631b86072474c82a3019a392c0f683ef0bb23b6449083e51eee214c4bd8dd9209240e42a7849700b6065c2038fb500fa02fc2f38fbf05aa050433d81b904063f2c75783af110e2ef4120883f16320a82036c4a70575012e0378c190e36305460b889f0c72308419e872703ae246c19282750006076c21c8f631b86072474c82a3019a392c0f683ef0bb23b6449083e500323ddc429897b17c23fd48348c230902012c1f686df1f6a0f7412f860f002211a460d8ead06261e0c0dc82651ed6050410e404b890201bc60c871b182a305c44f863918420cf439381d712360c9413a800303b610e47b18dc303923a6415180cd1c9607b41f785d91db224841f280191eee214c4bd83530c762f847fa906919c62f5c5ee90492072308c2a78155092e08e402d82150956133c225804b1f6a097c1f580111d5a01b40dc80f483b71c6c60b8353182a227c31c833d0c76338c5eb8bdd184612a405e8b7716da155404a8239004e1544306864d0aa2308c25485ab0e361fcc1ed896d086e05a40da81db0e5a103427a876f030e2c0c58d87a70d0508e660a8c170c7209d4393860d0d0e077c2a888e50a2e0d82001cc15000629846104027982a305c31c85be8007308c60c871b17ae2f7460a8c170c72220c44f854f00b6155404a8155004e01bc1d1830301ca1ddc7258be10902042402583eb18423ed41a9868904fa000c11c8490800701bc21c8f631b86072474c82a3019a07b41f785d91eee177c2138ea117c23fd48348bd717ba37648249039182a3ab40e38eb700fa01b47e580f5050a0b5433d800306e624e444384a480db071c03e8e991b8607b47508ead1d6e306c03784391ec6072415180cd07de17647bb85df084e2f847fa9069209240e42388e61017e169c7df890700da050213ec30301ca06dc38d826b095208bc1ed884f0de6017413e896d0b820b6c0eb814f039a03bc03480e2804f306438d8c1517c209d40138a690669009e60c871b184606dc13a8469062601bc4418881182a305c44f863919c62f842aa854f02aa246c13a80e509021e5422583dd18421a24393832503ae1a1c19f825f004e00440968c1b0e9220ac0e842d39bb2370c0e48e99019a0fbc02c425d85a60972162c28b1835080e74c8e4b03da3a8460b81c504060b12167c00305110b16144842b1d321d0c14482c38bd60faa15ec22f183a089c60d88b3106e15cc1c384a90cfd0ac67e9801b12010aae483806c838f3a646ec81271d423ab475b8c1b1b86072406683ef182a26542a581c70949) (q (ReplayFast.packedGroup 6 0x1b3c61286d3064a1fbc5de8825184102360018c2100f101ee38d8c1880f3198460b406f9842198460b4065982a3084032869314c2041202bc3050915013602680570046305c05e8661184101966108a610145015e33b8c18809b11ec611404b8fea1afa01ac42b058500a674c8e4b1d5a129460d8c17106a129a011c023184a000c60c885b1845007e2b8801e804f12843114023982a305c31c802700de008c0018c191846188c2a68377095e00a4365889f0db2308431a83530baa0c3c19e804b075a073431d80f90d0e201c189835f06461c3c38588ca80531c6c60c40278052000c60c8c230a1a12b401a8be1004d00d638d8c188053000c60c86231845008e60c8c230006305c037802310b600a40268c15113e18e4240803501ca042431184ad004d00d6610833d06a618ec1c28057006a036c36983ad041a0c9415f8c1b015200cc47a81f904be20e403d819503b900d6145803480af075c03987710589013660a8c17113e308403c86d706ee0d4c42d803509a60f2430d4035982e03d460d40298046000c60c8c2317c2188c28684ad004f0ddc267860507560e6a011c71b1831000e0378c191846000c0118027005230942518c2100ca15442b684bb0a7e06ec1794029924e3072013c06f004e008c6108029182d009e38d8c188047008c25a8002804700d46108c19182e305431c8a61113e059c6118003051a1fec011804d004600d460c8003051a1fec0378c21182e305431c8a61113e059c611855106b2198c31d80eb004e1b4c046820c809b0764123861301b61b4c046820c804701bc01a8c21009a120460c8003051a3f2c8348439182e00647bb8f631b86072474c82a3019a392c0f683ef0bb2177c7da84270ada308c25083c520722f847fa8023006a2f847fa8bdd009a3f2c834806f0872308460c8c1700323ddc7b18dc303923a6415180cd1c9607b41f785d90bbe3ed42138c150c72298444f816702c237646118003078a40e42a881df06b2239410b802703060d8406d8883075e3b6410189211ed619c40a0896504e6167c7df87d31fa60a5c046825b04d2093c20b9061052640f43e787f106e6046c0cd402383b215040db81bb036a0e2c2f28ed904be133c0528921011a1f442b7885300fa015c0118ead037202fc7b581410576167c7df8969012d008e26785d306aa008a046c5ab04d61934420404d9832000c04a808d1832000c6119069012a013425085ab0c1a1934420408d851a00d46108c19182e0234037404d982a00d4037811d1fea30844d884391832305c00c8f771ec6370c0e48e990546033472581ed07de17642ef8fb5084e18e4530889f02ce000c61184a11bb20f1481c855103be0d6432d876f11ca18ec0ba802703061b4c0d08771075e0eb444e8165038a13c4288871902fe01f404e804d1db2080c0a08e611f7e129c15d80bd024502764d88161182a227c31c8a6101e6173c5dd829d02ae04ac276856307b6113204ad0691832000c2b68c230942025401a8bdd182a01bc6108c19182e18e4530889f02ce0584001856d184612842a88359042e009c0c180db0ee2075c07982750a6e06ec12f8481013902560ec8541037606d412f80351842306460b8c1517ba18e40378a6104ea0e8c0da85e50716025461185ab1846000c3268840812b00d46108c19182e00647da8dc303923a640668e4b03da0fbc0db8ed9124201f460a806f036a133c08e8ff508e210e47bb8f63054617642ef842702c2227c6ec8c2300060f1481c828d090202943e880d31bde01041018095028208947df8ead129a02fc3e982bb012d034e4d88149029a1d2c0b680d304822e3c0ea40f39362305431c8a6107461aac25885cf037e0a7439f841c81c715b42e6819c817f12046ec860f014a04bc7398e6102b5013613a8666806b1c6c60c402980120d4c60a8a610c72227c36c85d502c2130c0b383ad064a0734398872f0c761a1c191835f11e62394014817b0ab62ccc1d94003806a30540018c190e36013460d8c2300e60c2c24083d90152097c61084cf00c2298409d87330986305a036c64909c5012e60a86cb113e1b6441383ad09fd00d6240800318321c6c6118035184a01bc6108353182a29843658c1700ca18e444f86d90ef60fec319855102ce0eb4388863b064a073403688070d0e155c025868480db06dc0de8538809b00d4612804d07be306438d8c15000601bc5df8c21079a30545308c250012305c03286390db20fec0b08b33064a110437f404d80de1204611806d095612b4267809d095e00d46128c190e361fec60a80030d96305c31c889f0db230845308353079a0ccc319863b009a073204ec2751232112a036c035184a306438d87fb182a000c365806f1846305c44f86d9184229841a983cd0c5218cc192863b039a08e4026c6870d0901262548896806b308c60c806f006a000c1ed8481182a1c6c36585ab09521a44126847b0aee306c114864d0bae22cc30686fd0aa2305c31c889f0efe0af424b815508d60d7c38687130f7a0c8c4654035984600d40018c1900de1c6c61184a90fe6308460a83cd06a629843fd88b30d96305c44f86d90c5218ec319846f064a08e434240358fe6306a011c30b0152004414d846c800701bc21c8c231832000c38d8c21182e00647bb8f631b86072474c82a3019a392c0f683ef0bb2) (ReplayFast.packedGroup 6 0x2f745eb81b700260b64067809303e2027c1c68016813f39cc0118015001e031460d8bbf0cf2307c06b887b036e004c16c81f1002e09d41c5809e812739cc73a8c170fc21cdc618838f0722024c39b83911ce639d460b87e1071e30c43c487b909ce054443080e703c5024e04d83eb0222024c4728a1f02f60efc29381ff0e7a047a077c303101608ac11685e50cba079c07740cf8046005400780c518362efc33c8c1f01ae2f745eb887b036e39cc73a8c170fc21cdc00982d914e230c40f8801704ea0e2c1c6809f8996079404f853f0aa2033a04fc69d1086202200bc023002a003c5f080d71cea39cc10782130cba15c404f400f802e003c08b4017836e008c08b80170ead045e0db800d004639cc06b85e5080a079432e40cf982e140c73a8e730f120a041f5832304f2024c08b866a8027008c3b980cf183100360118013001903b60db8c18819f008c00a85f102ca3092061c88301da101200ac0151831027e1cd8697119d008673a8e73041e084c010823704ee0c241ba848f013d00566108023019e05d400a838d07161f7a00ac1b7019e035c0628c1b02d600542578c170186307c6128bbf05b239cc29b81e503ce0b3440584050a0a08ac116816701dd05d60b58c2501ae1da4084838d0fbd03be077839b021205c607f833e827b0fac09e80ee82cf30945c78c1702c22a8c60d80890e6e1b6426e800907420e4410383f50c2a2b3c57689eb13de156c08840c382d630940628c1b177e035c00c8679070207dc257876509d9027e04983750846027c23c80c3055e30ba067c16702d6033a0b3c16b1849033e0b381b701ae033a0b3cc170e6e39cc73a87e102ce308c116822b05b206dc06b83690bca07942344167845226e41108c1b177e13a45c78b95076200641648c1f031e1a5437386e5041900566128bbf0029033e16c830305a10056276816703ed00360068015019d05b631a87e880970a940258c1a82d705542f88c1882cf30945df8262805f00bc0a7403f844200fa0b2cbe10df502ee05d85eb0d0900d674c8995006a08fa075c93901d503761c6838b0d5e179412f809101b9057e60e8be10099055e0f6866d11ee3a640ab85a682bb09bc13684731d320332075cf630bbe03aa0adcf631eee3f2c7da807d011a09cc2f9809d04d2093c06988650fa619ec16780b082af00bc72f40b78b4e258c6e285391bb1021e7e587cf08a602dc1d24023829e008a02cc1c91d32033402c831107de24842c98fcb1176021c81c8439096e19ec25a90491f6a24047e98140805f04a40178c1c82ab053c01140498b5601220a7c14f0e3630620a7c007029e30946108c231362000c5de87ef173e0d143118c18829f306400183770992308a0a4c901029103e60948c1d005e3062078c0d301f203c20a6c19f0ad6257a0a0c2a9028105261548fd3028317cc4b588650146050204bc09702ba09a20a0c0d3043e09a2058c6c71f9602c2080c9050202234448040eb8d8e307c21c81ad00fa19ec075413586ee1f92094c129183104ce327860281cf1bc407340b180be02c4095412f81520cba092cfb51842165c14787d305ba200c092412d8d522f04340412b9f963ed4610867b04f60ac42af405f9f6a03dc3638fb5184219ec13d805f033504a60db802f0df104164a687a9051d011e61289b9008d03ce25487e481830704233402585ce0414060401b816e006c40740079832008c003871a803b240400dc025003a006c12540eb8fa6240409440c1818217dc07980eb04fd04a67e987cf05c204963e085f7013a09a4127812381e240e436140eb849e03ac81c82b482430a2440081208017150c005412186d604763db86170a8d006e012801b117104367578c1b03fa09ba082d049017e0f14092410185e20e4a07dcf7701f503e61e290490d8501be21c806e81eb10e4480408f81a6087a044cc250112023a079d06304a903c6831895081d7418c21940e1a0c208c2069d06112a1030681f904c817f40f42ce40a59eda1582051d06904790276834825a812f41a42d4409592f60a12046c4270509021e2d285e280f716942f3407983260d42037c9171f8101965f0844a80930124612405b977a1262026c10d18390046007801080830c4416b4003800601041138c25011a021c03d8c1f0046000c1148c15184203c41a98079154a1dc2020c08d182a008c04380030452306c04a8c21184612a40208c19178e194460b876d0cc221b432681010c190106032806f1fea02540468c150046308c254807b183e021c83490391836308402784710d263ed42398dc303923ab4137889b00063d8c60c8e610172148c35a81e90bb20f9403e84270bce09cc60b8e4b0cc201043a685a71bb207ac04b9049013a028c45a887510e63b640fa87b500b6050402640a38046306c0468bc7000608a4332807b183e04a460a8087183203046108c170c7223f43498a6111360e8c34282e90cd6038440c8b4d167e1e0c090409d84ea1c9c306855109a1025e25a8065812a023460a8023010e226c05e806480df305401180870dae01ba04acc1b011a30540118087000608a46128c2114c21a4c09a862d009e2e7c29884af0ed605ac0af810104a60944277408d810e008c0038c18810f1c6c60c407b98321ca2026cfbf0be625343d08417010d000e60c807b011a000c003804d182a)))) (q (q (ReplayFast.packedGroup 6 0x1704824803307161794307816902c61cb402e81911842073c0c3875b117e001405581ef0ad214fc355804a80673b640178e991c96086c0668dd9024e0fbc4908041001e3f2c21c8f771ec6214c36384b70196005460b802d17c2152410a86bd184612043bc890d0e0e246402990390e1218346108fb501621544355854512020aa42af875b11c23f4c2f980ab00d225ac318886501a6025c82e86c30572165415d80291b8a18e41c184d500710086427864d04661904306804714ae30847da80b10d561a140cd89b912020aa447f85831fa6186c4b58dc5052e00a42c6859505720b9c069809720ba1b0c05f90490432124c03f8020805b308c01b8a41005e12d48248439006630940b58ed91c96086c74c80cd002a305c25480490c0e11ec1028c1b1d5a08a4326823500d6175c02682151bb2398438380cb003625d4320812712c6042c35e8f771ec6011c1f7866d008204844868c211f6a016449086c7135a26dc4dd807d120202bc007812b1f9600b47e9855f1b8a25ac01482e10b1a17cc2ca82b90f8203840478268806f24640198c250fd2005460b8c210032293c01f8229044e193460d8c23095208142eb803708fa1b6453c88b3091213245ec805f14f2175c60d8a4f0b061a740a3861d0bf205640e688df0361017e02c878102e615d4015871d064d00de81c802f0066309461184a9040a175c2d1803f044e3ab460d8233046a19341148c21182e1fa400c8037096a412448c816b1db2392c10d8e99019a376406589750c82049c38483ef0cda0104490800f008e0164359828900bd016e318862f12ba252a02cc0a10c19011e065810b0902078402380ff06120cac19f40478fa202ac0b982150d7a10d419581ce807f11ec6114037984200fc61287e9002a305c00c88fd14e600cc113864d1836020461180530952168c01b82050c1a20c42e084130816151439089bc807f11ec61140378452306c02d84a911fa29cc48c803d1426283c5ec8bdf08b2183444a88af014220dc3c0817d0c7a1ef457e403387b6309200ac015045200cc60d8c23006e1fec23d403781b6005411482cb183100ce01986e301f900ce61180fd0dce005460c801106fa1fcc00083ad1849005600a8c1b01fa005460d803701b61b8c0198c18802b00542eb8bbf184a0f6c10284a9184500de2be80db184600dc21f83d900de1b8c03d8c18806f308400a85d7148629243f98c25177e020c02c8343177a1e14023803f0dc602a460c830b006e1df201fcc1d05b200fa02ccc2101b615f403786e3090202a43f98a490106095c61280a7002a290c5238a3d0f0a011c133824500b2072c3d6806300f1020e3f98c25002a175c5de881a80f702a424f837c80f31094063813701b2073a031c06900c61564189846880df307416c80c080b3088c1434015949201646128a4309da00540378c1d1846117c257813506ee04ca021c13f008501be37286e7064901664ba8014808b03cc2a6818b09d900565218a49002a30942768c19008a307437286e70649011616c81b7008900d62cb82de802b05ac60e8c17002a307c61080191831005661083db182e291c0b58c1d01f2021402c8c2309524124041847108723d8c72586e30dae21746e28dd904363a64066870700f2040c01a8ed90406154c13683b90b2628dc024860718363ab400a8081094a306400c860d1eee1aac36380bb08c212dc03d8589057601bc082903902823ed42cb4085896a020e0b580bd183901660b58c1d017a05ac60e86e301f2022c1ed8fcb08723d8c72586d710ba305c6e28dd904363a64066870700f2040c01a8ed90406154c13683b90b26291c06d84b52092020c2578205184640e42db86070bca1c247da80f7012a3064352801900be06243558f77016a078435e86c708c20162041c0f9096a41240b58c1d0dc6022c1ed8fcb08723d8c72586d710ba305c6e28dd904363a64066870700f2040c01a8ed90406154c13683b90b261b945218a4701b61d7c3cb863b03ae1a1c2f28709184640e47da84a90b4603dc04a8c1900bf3ed47e584391ec6183400c81890d563ddc35e819b0d8e017c1d38148803705b46104017810a020c17d40158c9a1794048869e80273a6400d400f983e10e47bb8f631f96214c08c8094800f26c400380d704c1003660c800d00460054739816b01ae30945f087b1040206dc11585e5080a0794243400d80460054006822910f61ec2006c0ed0046035c739800f0f620034202822b03ca0664611400f82d6309400a802305b2035c31f8c1b177e005c610800f095e305c739873700262f5c5ee8019183e1b6404d82c103ca024c27e83df0eba075c6118469013e179204dc02305b2035c31f8c1b02d630945df8c17184205ac61280150032307c5ee8bd7002e008c06b800f095e39cc73a87e10e6e05d421e8b8f02121204618838f07221f7c538806101361f5c1f5409f81220f3a049ce731cea1f845c78c2318620e3c1c8846914e2026c13a8860802f05ac612802301ae0b6400a830301da18fc0648c1b10ee0b34181816b184a008c06b8c21001e12bc60b850305b20054739863f05a2030c60d822b045a05d42428bbf0bca308c2348339076a0c4c0f381d3034a1e0c09e835312cd003e007816b1849003e6108023002a003c5f080d705b239cc077800f002a19e460f802301ae) (q (ReplayFast.packedGroup 6 0xdc038401b983a306c60c8c210032006c00b8c1e800b306460b8005183e00646104005800a008a02dc6530f7e1f42024c0f5014a053402e401d9d320074024402d805a016a003c02d000d005e0168016803700b400d403d805a00f201dc02d007501c6016815a80df00b40924037805a00da032c02d00ca3092036c02d01110026016800880d700b421e4025805a0092010c02d0041007e016801e802300b40084069805a11bc6124067805a0d72031c02d0f1d0036016800c80bf1f042fb8123000100e63e989010072015a02ec10518410116022802f1831011674c8044806b085445986bc805b308460c802d02aa00d438a8c1e805b05ac60e8155005a10ec60b405b83861b7202cc4750286100c3e84057a072308c17382f901e2000202acc1b039a1f2417e4051811a1aec0a9404d805e3062025c02f183101167258c1703da169c022403582aa00b41ed848107320e341c5803518450116336812080733f4c00a40378f1e29fc01c4001800200dc04e40438086305201fc03f0089012608080fa808f05740864033983e29fc47e80b30c9218dc019836d00da2d2c0734033821e29bc08d401b983a22cc019863b0035011660e88990af500060008268807f04a40a74001849e000410f4007800e3092016c001005900f65df8c24807702dc6124039825a309201bc001014500d600084f280670f34612400980123092012c1b31849008614c8c24803f0584612401b8a72309200bc353184900463ae8c24801b2f74612400b86ee117c01d825f10bd001e0038023183200640028c1e800f0034611800701ca002c0008023002213e460c81b70032031460f8c1b177e134c044804508d212bc551856d08aa0e6c13c801711661b6426e81cd08de081c30a83f506462b3c57689ef13d609241df401785b20c0c405822d0456179400d401180461fec60d80c518310036011838b071a1f7c60c400b804630640db800b0626308c234838b071a1f7a005ce61183200bc74c8543001606dc0088f77183e2f847fa888110ee218c006800105b201540628ead002e3f2c36e8f6308720c0c24081091016132c7da8c23045a08ac1c6882d00c2014c19c87d508d20e6c34b8e4b01fe044c82485670ae20adc09d8dc50b620fc40ab85a70bb23f7c4ca890701d5005e60f88fd17c20314431888110ee015416c8ce30606202c116822b0bca005c00dc39b0212009200bc9b118362efc60f8139069a08ec53f86490259004600c8c188007306c45986a30ac9000600880030002305c60c86fb00323082008c011183200042b98155011600ec30782eb0485004660b8c19000212f41f0857306fe12340338349077a004400c8c20802315cc60e86fb045e06dc02b800301d2097437b400182aa0f6c60c8c23002e004460d8c1f0902000460c802f0b5612a40458011183605ac60e87fb177e0e643ea84630c9a06d40b4872d01d21adc0c881870b8201740658c1b0e42182415685690aea02ac45987d0802f30640088c1b183e000449d40158f9e11c404340118fe6308a002c02d002a305c0008c1b018a029c60e8be1000a08a400b87870c86308c008857d076a006a00bc001183600b40628c1d02ee3082002c02d0002306c0628c1d17c2305c00a84bf000a30844dc84f9184616d403980331846014c0008c1b003e031401684af006a05bc14f81790042032c24080a9025e0a4400b85bd08861d6c28f84f4806b000460d8c23005a031460e80a702ee006a019c1f9042205dc60d8011019602a40858114804305dc60e401b80e6004400d825f06560df200dc0cb06122512002c00118361fcc6114001805a00bc00a8c171846014c00080c500e6029c2be801f183a1fec5f084bf02be004406584810152097c02883b5128a04bc00b801b06560c24395816f05c60a0c038400180660014611802d177e005460b80cb02ca1c6c3c387fb00420b640db880b045608b406e8c2113720dc427483b1031624642a8854d0d561a545278001005a059400a869514ee293c5ca8b8f182e1c6c00c87fb0f0e2efc1ec825f086a0cfc030814503fe0a544a4894b0156279c4f7895d0f4e00ac4ad85330f02068a000c603008e01642c180250002016c1d040218196305c00a802d02ca1e1c35e871b0ff61c1c0028ead18462efc01a844507ba0f6440e8c210c1e062c2a6803d004100d67568c170e360054016816501961e1c35e8707000a006c01a837708be190201ac021184100ce016816514f200b400a8421184100960b8843480433b640178e991c963764093866d182e1fec2a48e6112c6048410d80cd07de24847b18553123210e47e583110b2622bc45a903918462efc4dc80190d2a293c0b084e91eee003c5358b8f0d8e30c40568391096e0e8c599860101be18dc6e280771fc23ed405888ff04b20a9c1c982190552165c01a82b90049006e00a802d02ca00f46104005805a00543f48be1000a00f46104005982e00b40b5802f0fd21fec0af8975184600545f08549042a032c24087790872006c7bb8f631db23a64725821b019a376409383ef1242214c756866d1cc2258c09086c7096e010435e890d0132022c38384a912320f6c0299039177e3f2c007802112ea00bc3f48c17005a308c00a816b17c2152410a80cb09021de435e801b011612a448c85ab07b6014c2c785c50b6e) (ReplayFast.packedGroup 5 0x1f4c15d805f10ca004c17c8fcb0002018c02780d30c7607ec4868011015e1a843478035001a06a40f98054801f30746108c1b1d32006476c80031bb20acc06680411f6a1ad449085b300a23ddc0028ff51d5a40e4139800f1ec6005c363801d00ba1f4c02b80151fa63f2c00d8063009e18ec008400980463074610800b20923a6400c8ed90006376415980cd1c96049c0208fb50d6a24842d980511eee00143838ff51b8a00a407d890500921f4c1708008801f008c60e800511d9002e72580031bb2258c093800f183a308400c8f771f6a3b64756800b003a1b1c0138f628017008c60d8c1d000630842b684a11d32006476c8dd9056603340208fb50d6a24842d980511eee001402980cb1fea3ab402e87d305c2015c4aa80e309020dd401080230ada1284002854d001606d429f40219ec60aec00b86c700263f2c0318059009e052c31d801100360e3401083fd0802141c12f402190ce041c1e887d10302104c208850a801f008c6108e99183a006476c80031bb20acc0668e4b024e01047da86b5124216cc02880050e0e3fd460d8dc5005203ec02e87d305c2003c02b401b8046001424080cb00ca0e6c083805a80233074033806d0a79003e01184a1000a032c7fa806712aa12041ba82bb08be00b4010854d00861e140184009804600140658ff500be255424083f70575000e0018c1b0f06307460d80091166019c01e8717076d002660e8c210012006460c40099836307400d8dc500061e7405c81c9007e3a640668ed90082008c00d8dc50392306c60e80030f3a00fc74c80cd1166019c0eb9039184600147fa8ed9007a1ad44908c19004a1e0c3c887350ec2051c007882104e639847258fb500fa3d8c7e58f771842006c6e28c1b183a22cc0028ff51db23ab4022803b0d8e02c401c4003983a000c36c807b183d000e03f80231846307400280030dba034406a874f1831000e756801b1b8a07240238ed91ec60ee421c8c1d1842007c0089039183622cc0028ff500ce00f40048c1d1842000c00c8c1880073074610801f0022306c4598067007a01e436d80030b0604c4351820707ea00340b9802b0066306c60e8c21003e00340158c23094200f431b8c1915ea2be4578856d102e01ac13a89ef13da01d44a3403383a223cc4728ae315e2156c4f5806a801341240348c190012005c0268019039a137474c8f770006160c10380cd0bbe00ac05c83ef0cda248401b863700e229fc01988fd035e20c2038c07120b62b5403b407f983e01ee60e8c210032306203ccc21002e073203bcc1f0c92416482d81ab16362b7c177851a806f307c81c8c21183a00147fa8ed908c2))) (q (ReplayFast.packedGroup 2 0x17ac21583eb023a000c6ec8e6112c6392a000cc23183a000460f8c2100323062000c04b183239840118c211d32307400c8ed90006376415980cd1c96049c0208fb50d6a24842d980511eee00140658ff5183600f4756896300164124004800f20720ddc1398f63003e005c53086c709020dd400e805d00de) (q (ReplayFast.packedGroup 1 0x3fc0c240038002008c00280fc800330840008c17000e1c6c60c4001982e000c6ec8ead183200bc74c80010cda1bb2000c001183200bc74c8ed90512) (ReplayFast.packedGroup 0 0xc191846000c0008023019604242be807306fa179419f80610736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000002000000040000000000004000800089000000020100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000002000000040000000000004000800089000000020100080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000002000000040000000000004000800089000000020100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 84, 87, 91, 107, 122, 174, 205, 228, 231, 234] 0x49000002000000040000000000004000800089000000020100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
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
