import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x145e84286)) (leaf 0x15629c51883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e636c698c3)) (.fork (leaf 0xea1cc31833) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xda19431845) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14c8e8)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742d855) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21e434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1546a128e)) (leaf 0x1722c454889)) (.fork (leaf 0xf21642b855) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xee1bc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1776e72a2)) (leaf 0x1722d452895)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 42 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 46 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c691520)) (leaf 0x10f1a5)) (.fork (leaf 0xae14c23817) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x16c6d129c)) (leaf 0x1762d459833)) (.fork (leaf 0xc217c2d81f) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f87d) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x15deb4294)) (leaf 0x1622b45588d)) (.fork (leaf 0x1b61742d84b) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021e43b869) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x184f022aa)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xe61ac33863) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x148e8a512)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xbe1642b817) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61ec39863) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1ca1b434865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1686c929a)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xba1542681d) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62ec4d893) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1498e2)) (leaf 0x1d62b45588b)) (.fork (leaf 0xc21642a849) (leaf 0x5a034))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17def42a6)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x10813d) (leaf 0x1d639471863)) (.fork (leaf 0x15626c45883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be27c4781f) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 58 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14fe9828c)) (leaf 0x1111a7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17a2d45683d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1508f0)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1181df)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da374688cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x122814))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023c4748b1)) (.fork (leaf 0x14227c4b81f) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x160eba296)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf616c2581b) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19a32462845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1578fe)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a472865)) (.fork (leaf 0x10e18d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b635469853)) (.fork (leaf 0x1021c436831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 50 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x144858)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1181d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1ca1d432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11318f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1656c3584)) (leaf 0x1e22c456831)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1111c7)) (.fork (leaf 0x1d61b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x156ea6290)) (leaf 0x1762b4558a3)) (.fork (leaf 0xc21642b819) (leaf 0x87))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x118a2f)) (.fork (leaf 0x1ce19c31827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ce39471863)) (.fork (leaf 0x13623445883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1e634c59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14d693524)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xee15c23817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1822f45a89d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c53867)) (.fork (leaf 0x1a626c49883) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x16f6d729e)) (leaf 0x1762dc59893)) (.fork (leaf 0xbe16c2b84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1101df)) (.fork (leaf 0x2022043e841) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c6584b)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c4778ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15eeb6294)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xe619c31843) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d2394718c5)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 49 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x149e8c516)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3a473867)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1696cb594)) (leaf 0x16e2d459833)) (.fork (leaf 0x10315d) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2744d88d) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15b6af292)) (leaf 0x3542e8570ac1562884502a)) (.fork (leaf 0x1b21642a849) (leaf 0x79072))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1816fb2a8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xd619431823) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 43 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 7 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1478de)) (leaf 0x1d22a453889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee1a433827) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x151872)) (leaf 0x1ea2d459895)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023846f8a1)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x161ebc576)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2b3)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd219431845) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239452865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x146685286)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1e61d439833) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2bf)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xea19431845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11018f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x164ec2582)) (leaf 0x1e22c456891)) (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x11f80e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1488e0)) (leaf 0x1d22e454889)) (.fork (leaf 0x1b21642b855) (leaf 0x85))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xee19c31827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e195) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x152874)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1021842c851) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1922a444809) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 42 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 51 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14ce92522)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1ae15c29817) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a625449883) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x14f86e)) (leaf 0x1e62d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0x121892))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15e6b5294)) (leaf 0x1da2b4558a5)) (.fork (leaf 0x1b61742d81b) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x185703604)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844f891) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 60 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14968b514)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xee1642b847) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1d434865) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x168eca592)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43685d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x120810))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d895) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x15a6ad292)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21842c855) (leaf 0x72064))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x154878)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xe61ac32863) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 48 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x150e9a28c)) (leaf 0x1622a453889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023fc778bf))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1736df2a0)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xbe15c2781f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023846f8d9)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2844f88f) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1616bb574)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b616c2581b) (leaf 0x19222424809))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x18c7112ae)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x103163) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2444788b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12681c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e821) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 45 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148689288)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xb215c29817) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ca19431845) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11718f) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x165ec4586)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43d85d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x157ea8290)) (leaf 0x1762b45588b)) (.fork (leaf 0xf21642b819) (leaf 0x5602c))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc33857) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x153876)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 51 7 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 47 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1468dc)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d45689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1706d929e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1141df)) (.fork (leaf 0x20220438841) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4b88f) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x14b866)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22844c889) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x188f0a2ac)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1c61cc33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1ca2d452825)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c63867)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x14e8ec)) (leaf 0x1762d459893)) (.fork (leaf 0x10815d) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14a8e4)) (leaf 0x1121ab)) (.fork (leaf 0x1b21e42c855) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x15587a)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xe619431843) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 20 1 2 (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15369f28e)) (leaf 0x1722a452889)) (.fork (leaf 0xc21642b855) (leaf 0x2023f470881))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c23827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x176ee62a2)) (leaf 0x17a2e45a895)) (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023846c8d1)) (.fork (leaf 0x15224444809) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3346284d)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2844f81f) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1626bd578)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xc21742d81d) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x10f1c5)) (.fork (leaf 0xf21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b62744d893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2b7)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ca1a432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15629451883) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 50 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x145e84506)) (leaf 0x1c62ac51883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2bd)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x164ec2298)) (leaf 0x1822c456831)) (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x148860)) (leaf 0x1d22c454889)) (.fork (leaf 0xb215c2a819) (leaf 0x5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb4561234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e23a473869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1776e75cc)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1021842e821) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 42 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 51 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14ce9228a)) (leaf 0x1111a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x109145) (leaf 0x1ee3bc73867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x16ced229c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x2022043f879) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10d1ef)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15deb4566)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b839) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1857032aa)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 60 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b288)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1ae17c2c857) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xea1a432825) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x168eca29a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfa1742a81d) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3184b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x159eac292)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xc21642a819) (leaf 0x6704e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e6f52a6)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1c619c32863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 48 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 58 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15069928c)) (leaf 0x15229c52889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023fc778df))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1d439855) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd219c31827) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x172ede2a0)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846f8dd)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43282d) (leaf 0x122894))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c4688b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1616bb296)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x15222414809))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda13425845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x18bf102ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10f18d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227448821) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 45 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 50 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 62 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1448d8)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235469855)) (.fork (leaf 0xee1cc31833) (leaf 0x12789e)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x17e2ec5583b)) (.fork (leaf 0xca18c22825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c718a7)) (.fork (leaf 0x11518f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x165ec4298)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0xc21742a84d) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0xf61b43584b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1576a7290)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xf21642b849) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17aeee2a4)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd619c32863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15623445883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe1bc35867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 51 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 57 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14685c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x110a1f))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1822f45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x16fed829e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xfe17c2d857) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1121df)) (.fork (leaf 0x2022043c871) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15eeb656a)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b616c2984b) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722844c889) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1887092ac)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619c31823) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 49 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14585a)) (leaf 0x16a2b452825)) (.fork (leaf 0xee1642b817) (leaf 0x112a23))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x14e86c)) (leaf 0x1762d4598a3)) (.fork (leaf 0x10615d) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13a2544681d) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14a864)) (leaf 0x10f1ab)) (.fork (leaf 0xf21642a819) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3b47586b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x181efc2a8)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1c61ac32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c234466851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x152e9e28e)) (leaf 0x1622a452889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d432855) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1518f2)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023846e8d9)) (.fork (leaf 0x13224444809) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17e2844f81f) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1626bd296)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21742d855) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d893) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2b5)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd219431825) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10e1a1) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 46 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 50 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x146685508)) (leaf 0x15a2a4528a3)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1111d3)) (.fork (leaf 0xf61dc39863) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x63e)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xea19431825) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11218f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1656c3298)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17627c4d893) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1566a5290)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xc21642b849) (leaf 0x7))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc2b837) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xce18c23827) (leaf 0xb5563234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23a473869)) (.fork (leaf 0x117195) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1528f4)) (leaf 0x1ea2d452895)) (.fork (leaf 0x10218428821) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ce394718a3)) (.fork (leaf 0x11e23445883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1e638c69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 42 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(finish h)⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 51 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 47 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14d69328a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de39c63867)) (.fork (leaf 0x1a625c49883) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x14f8ee)) (leaf 0x1762dc598a3)) (.fork (leaf 0xc217c2781f) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2022043f841) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1161ef)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15e6b5568)) (leaf 0x17a2b45588d)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e434859) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x15687c)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 49 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c288)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215c23817) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1696cb29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3786b) (leaf 0x120890))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744d88d) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15aeae292)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xf21642a849) (leaf 0x73066))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1548f8)) (leaf 0x17e2e45b8b3)) (.fork (leaf 0xd619431843) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 48 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14785e)) (leaf 0x1722a453889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1ea1d439865) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a25449815) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x173ee02a0)) (leaf 0x17a2d459895)) (.fork (leaf 0x1be17c2b84f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023846f8d1)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1942682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x14227c4781f) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x161ebc296)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x18ff1862e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x10c163) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d2394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439863) (leaf 0x12689c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e821) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a288)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc31833) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3a4738c7)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d86a)) (leaf 0x10e1b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021f43d83d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x149862)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1b21642b819) (leaf 0x5702e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xce19431843) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e27c4781f) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 52 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x14f69728c)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x150870)) (leaf 0x1e62dc59893)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1be2844f897) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x14b8e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b616c2981b) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15787e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 45 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14c69128a)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c53867)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x16bed029c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x10c15d) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3584b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15d6b3294)) (leaf 0x17a2c4568ab)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6989b)) (.fork (leaf 0x106a0b) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x111197) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1558fa)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xe619431823) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 44 5 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x153ea028e)) (leaf 0x1d22a452889)) (.fork (leaf 0xb215c2a849) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x176ee65ca)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x10aa13) (leaf 0x20230440841))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19a3144684d)) (.fork (leaf 0x10a16d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4d897) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14c868)) (leaf 0x1622b454831)) (.fork (leaf 0xba16c2a84d) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2b9)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1b432863) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 46 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106220ec927125e319220dcbe317ca100220ccbd318b1105e56f8ae105d510563d28c4a88271ea4625441182a60554176440f879e0f2c173440d98961244205c09502490ff61d383ad05d90fee87b910686e70dcc7ac43f986e63d5a1fbc3731ea90fd61b98f5287e70dcc7a84309861239b21f8c3091cd50fb61848e6887d70c2473343e986123992192c3251cbd0f9e1928e5c87cb0c9472d43e3864a39621f0c3251cad0cee19d8e4087bf0cec71f43dd867638f21ebc33b1c750f4e19d8e3887a3002c71843cd868a376a1e2c3451bb10ef61a28dd687730d146ea43ab864636e219ec33d1b510ea619e8da6867f0cfc6cd4347867e366218ccd8b068e0c646be4397868e35e21cacc4512f50e4e62287428723312437d438d81720e1e25a8144870b1e3c48a438187b20b9a1bfcc530b9a0df619b83988117022c173437b85ea1cd44f7872a86eb3dac7b683398672314a1b9cf4d00023d3a1b0ce43103639121afc8f511ee23e447d82f106bb27644ee8c6486b708c46274359989e01b4629434d95c62b941754327878610fc1938436869736c46d983418e82314219dce3505ee38da192ce531caa06b662781ad105a315a190ce4319423912187ce6f1ce20c360f18c4e8613398417e8e62833b388470f8df5193637da099c1331c15002e0058e1b1c160c1c0058343068a386c0ce8dcb1bb637b400583450646386c0ce8e1d1c0638146fa8df71bd237641a58dc8860f377c64b8de0833b382c6e08c8b1b85002e1a6819d068a37741a18dcf068236fc19e8daf061a0c241878321064a0c1c0059105220634fa005c00b1a990c1e1838d5a864b0c946b24321864235ca187c30f1b050c261848d92861b0cec6d0419d868a0d0c191833d067e37c46f98ddf1bc2376c6e58dcd1b8236ec6d48d9b06b20c641868d7b1afa35dc6b5819d1ad10d666c5813b1b090d361a283430646381c7048df51bee0d246f68ddb1b9a0d2e6dc8db1190a36ca1a4cdf71bea377c6498de0868f0d1c6b382f31ad10d1e1868d6a868b374417d8dd286870c8c1a08dbc86470d0c1a2832306320c346c68d8f1b0e35ec6be8d771ad6066c6b44345867e36721a1c33d1b550d061a0833f0676367a1a0c33d1b590cfe6ca80031b2d0cf66d182f51b490cee18483231b210c2618783091b010c3e190830f1ae10c8619283211ac50c96192833b2206440469e433b8016352a192c3071ab10c8e18483191afd0c2618783091add0c3e190830f1ac10c861908323220243fc69d432380163522190c3071aad0c66184830d1ad90c2618783091abd0c3e187831921fe43f469c43198016351a187c3071aa90c361848d5d061a0c3c87d90f91a690c3e0058d42861b0c1c6a8430986120c3487e90fb1a6d0c360058d448613354c183cc471a9d002e6218d4080130024676800a860b0024675800a86070024674800a86030024673800a85ff002466d800a800f002465f800a800b001463a800685fb0014639800685f70014638800680070014637800680030004636800285ef0004635800285eb0004634800285e70004633800285e331246228c6085db311c6218c5e85d731146248c5c85cf310c6238c5a85b3002c61f800885af002c61e800885a730dc00542d1986a002a167cc3100150b265d4800a858f2ae4005429d9566002a14bc999000d0a464ca8006851726440034281931e001a13dc98d000d09e64c5800684e32574001426f92b6000a136c955000509ae4a7800a84d3253400542679296002a132c843000d098e420800684c320fc0034257907a001a117c83b000d088e41b8006844320d4003421b9066001a10cc7ff0005081e3b4800684071d9c00341ff8ec2001a0e9c7290005070e390800683831c7c00341bf8e3a001a0dec71b000d06ee38b800683731c5400341b78e26001a0dac711000d06ce387800683631b3c00141af8d9a000a0d2c6cb00050676364800283371b1c0014199800e1b140024191800e1b0c002418b800e1b040024187800e1af40024185800e1aec002418380061ae4000418180061adc000417f80061ad4000417d80061acc000417b80061ac4000417980061abc000414380121a8c00541418d36002209fc695001104f63498008826f1a3c00441358cc6002208dc5f3001104662f580088217179c0044107898e0022082c4c3001103f62608008819b0d3400240cb86960012064c3490009031e1a38004818b0d0c00240c3867a0012060c309000102fe1838000817b0c0c00040b386020002053c2f5001102960e180048147070400240a1837e001204fc1bd000902760dc8004812f06dc002408d830e0002045c185000102260c18000810f0604000408382f60002040c179000101fe066800480fb032c002407b8192001203cc0c7000901de062800480eb030c002407381820012038c0bf0009016e05e800480b3022c00040578106001202ac0810009014e03f800480a301f4002404f80f60012019c079000900c603b8004805f01cc002402d80e20012015c033000100a60188000804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x83462645f186ca0dac17345ef98ae196462b81ab064917b607680e905cd17ae62781dd034e0d6a2f4ca6d1a3e29ca2f3cc4f034208fc11d45e589b20b9a2ebc0090cfe1a7a1cecc5307320e74195805505d9174e5bb8d2116dd16962d28d88877b0ef470943038606432a2e3c303219117161de8e1486970d2c6da456f8ade37122e1cc5111f2233a2e0d0a5173e429a1d7cfbf075e3f022dfcef711fa3be22decc5118ca114447d88ce89770bbc25d87d3028d16ee544826f14de268417545b993520d9c53745b39e660bbc79845b19e0a3bdc65d8ef88b5f312c0928c8f0245020e041808106b5169e1e0847f081108e611c8c4e8aaf0bbc62785db00da0d6a29bc1a9189d11465ee8bd918c90f463ab8450878b17540e685a28757268c1cfc6df138d0d26425885105d50bbe1778c4e868b0e7c629434390a62154175433b8aae315a192c5db0a6d0c8e17986d2864320a447b88ea86130524644814e8267110421e8c6282633efc1df8fc081ef29c46918a6c80170c842d38309064a0cf4728833b078a0eac005832306860d147188e1f1c66377c1a481311bc2377c7108e1f1b6236cc07b8795189504c66dc8dcd0266377c70f81311b8104ce6ed8dc91bb237bc70181331c2d0eae1d58de907a206746ff43c587a206741e28e031c32002c71945a7861e39ea190ce8f1d1a169c73e83211cfd169e19e8e4d07ce0fc41efc30f1cf10cf61ef85a7077a386419e83c51c09169e71783bd1c26382c7168e21193a387a1dec33d1c0237fc1a4833f8632379219ec319075637aa18cc3bd0b4e16bc19e833f0b4a0c622d7c34b1b6d169e2b78dc68b4b314c6278d8700de36122d0cf3f000e3d022cbcf79000a3dea2c9cf8713523e222c7d037096e40e22bdd09b171e4272181c30318a915e6873830521d10f36877800921e10f161d58def079a15bc1a18dca87570f142bc834b075515e62b78dc8869736c46d9834b0136312a2bbc1a3047e08e22bacc4f0486017c212457398b213042b8c469179515be6e080bb1b8515b670f8e210fe61fb4178423593422a2436e89c68463313c118809d046915ae17d82ec8aa32a24373899b138d15361988365061515260b682ec8a8f23446284543a0fe15ec840453f8eea1b6c369453d81620bb229dcc59179634945e9438187aa0e0229ccc5918122b5c5e54537866e154a29ac871189914ce03483988a631f6417845238f4e312a290cc550b5a135c293451f8aca159c176451d81b6037c173451b93ae278417844d398aa146c2698b6e8a372dbc56e8c568a33065424e44f398ae0cbc2b284ed8aba32942ab44e994061e4453644e38fea1fdc63244e19106222463244a7989e314c27885d509b60e6411880c308e302741764469940611c213cc99b05d509be500826e84db09b4137c99b14dd00f63bc8a7880771df45018a6e807326745718b70806f328c11b4025804e008c137805108d2313c0128027006e00f401d8039189a008c01984f304de05342708c4b094e2e34028800305e6315c62983a1073a178c19c827904c2138c56c82eb0e62314213ccc5718962a2413c8d09105614646258a8918ae2b6459a84e909da0bc228cc2eb0e5a0bc44cf89c90516271a13ccc4b04f21cc4628427998ae312c54484ed05e209e428acadb15b20baa288c39d18a514367558ec089db12842768c4a8a131f6c3ee84ea84df12d4629426d84da09bc4e344c397fa130a281c58118c513fe627823b194a1092131c5db073d086e626821b04c623ba27ed0af060242c2158ccb5056111168048445201513ee83f908116922d2c17844f99fc63fd227bd04305fe4112277d0d109dd13ce2798c5889eb0b8c0a4426184c2086c13844f38046009c02880391912313c62684f3004e3224011805109e2313a279cb8d18a611a41ce85e318ae2b5c4cf8b7889db080c27644f198a617541ce427984f213a413842218442436a277c22121b112de25b8c5289db1de43d144eb98062fe463242719662315a10cc271043113a61488297138909e613c827b1389139e626892309cd0c7e18f8c5489cf213c11744e59806251461c422f989a21c4117886e84c3098462644e3989a212c403886e84c7098c12b886c8437086c62644e189c2312a132c7730e550986132826110d9138654484a70941137e3c18a72897b313c11d842509b6178c6528c57171a267c25e44dd880a331420344db989e175421244d5a0fe15a48404303a18a18fc8634221a1aa0c0c86b421b8436088443644cd95121de455184c4898f105c5e544c5933e29c2258c9ff0961130e6038c64898322bc45682ea8943128462544bf8efa1e8225ecad716f112c64fe82ea847708ec62744a7925a3142250c7a119fa1e7a10cc21905d5127e5fd8c0518c912762958cc50a59126e625892308b1121e50188af0efa1caa23ec5591996156a23bc8ab1816239a238ca0105d511a662983a119920e721d0c3a118a5119e181866c88bb0b8c15c4457989a248c427845688b7259c4e3445998962a243c187a088af31343738b8d10dd11561ab835105cd114e62a85270a5e028c2b282ec88a33034473444f85ee228c4068804889b3164451844997c62f3221dc195085110ae17b880d10962012214c443087e0bb2213c4410c8e10ca212c235189d10865ee8b99185d107e62c8bd917f2) (ReplayFast.packedGroup 6 0x1b0635c86b501321372188c31106151afe01f80e10396181a35ec19504251aee18a830a8d7308fc12184288d6f069c305420b841632a410646b5847e090c17646b3895a11e2276c4ed18ad18fe31f8c5486df1e1c19f436d86da0dbc17346b1912e3142357c4452025108662b85630c8a1572182ca87060a24bc210412d989604b464181268d5b026409446aba0be41d2354d05f20e10fd6829902f07e91a9e806901c8d4b3fa47ff46a39fd23fea350cfc51fb51a7e7cc8fae8b433e647da45938b42164a32fcefd1e21194e77e8f168ca3192c77345b39da63b9a2cbced31dd90fa61f48ec0861f0c3c74e43f39d063a721f1c30f1d2d0ea67418e9686eb0dd42d98fc686eb0dd42cb8fb086eb0dd41d483e307e63d8a1bac3751f350ea632783a90cbe3ca2327c64f0ca63c4a327c64d0ca23bfa326c64b0c9e3ba2325c64b0c9a3b52325c3e90c963b0a1f4c3e107d23ab21f0c30f07c23a62187c3d3061e3a1201ac00f001a0bcc034845500691a2e25b8aa6811f0bd406d809504be023a132c9ff0e620bd4452875304c919a64a4870c8af72e94384457998561c1227ecc290e8905de345817686330c64334434b8632383c1a5857b1c4d0f4e18c83d30af23842181c4fd0605199627e86648cc31984332469da0fa423234dd07b21191a6683e908a8d2f41ec8454695a0b241aa349d05920d11a4681383f88d1f401c80c468da00e405a343d005202d1a167f18ff68d073eec7e8467d9f7a3f4a33dc3ed1f490dce78e83728cf33c7c1b946739dea3c22338cef31e1119be77a8f0a8cdb3b2476f400b80163ae2335c00b1d6d19a670783d2863319a418c8de68cd3378c6fe43cda1be0f321f8d0dd07990f9e86f90e287bf437487140d981b23a821cbc0d91d3d002e06c800b1d450cf61cb8e8681b319a41ef83f107ce036419e8e4e8cd30e5c7454667872e3a221e6d0e10799088686982208607430c1814665a1820c0a2e3d0bf0b8d198e85e85c689fb426427e4661a12e13f22d2d0950b49163e84985a48adf42442b743f9a06a0fe21fbd03307ed13de81884f70b1e40f227bc4f7209116ce7d6859786ea3e5a1f6cf6907d90fae7b383ea87cb3d941f245939ec20f8a1bac3f30b26165c7af83751edd165e2cb8f7c8b27164c7c543739e5e0dca1ebcf2d07ad0ee679583b88b433c9c1d443f38cbe0fcc2d08f250b663cd22d0c5a11e85197e78786539df61946772864f9da2193675f864b9d520fa674a83e1861e3a021e9ce2506950c3e2bd830f07d20f847238e2307a50c3e1878e728af738342bccde31bf10d1e6bb834687f735d41a343cd87f60f342bc90ec879b0f3487a43fb87f615ec2bc90ea8af70f3487944fd89fa42b42bd90a289fb13f485b45a58b4a42ac2bd90a08b4b13f485a456f8ade42a42bd909e8adf13f485943f987f2163c82043f989ee41321fbc3f70b1e40fa1fbc4f720950fd61fa858f20750fd627b904687db0fb41fa83751eed0fd62cb8f8487db164c7c943eb87d60fb41ba8f7487db165c7c143eb8b263e421f2c3e507d60dd47b943eb8b2e3e021f2c5931f1d0f8e1f183e506ea3dc21f2c5971efd0f8e2c98f8c86e70dcc1f185b31e790f8e2d08f4a87af0fe41eb85b31e750f5e2d08f4887730fdc1dc85b31e710ee62d08f4687530fd41d485b31e6d0ea62d08f44872f0e5c1f680d91c960f921cbc30f1ced0d2e1a583eb07c60f5c724434b861e39d21a3c3b90ade0d2c1d48347072e1692324c04d1895062617b81dd034e06222eecb770bba314a2a6c0010a99190e17b84d1031e062229fc2f30a7d190617a80b7011d146662a85670a3118e617a8095078e023a31bc2f703b606a40c44635801230e2319c2f504c9121e17a848689cb00242724631886a332c21b462f80e201f4219462d88723224219452b94de340453b40c598aa0314065852a838b0bf42b381a3047e06540e2449d893a3152067c2fb019d154e2a98c568c57233c6284629919a3142313c8d318a1189643b8c4c8c4700044af4621965a315a30fcb3518ad18765978c568c372cac62b46199666315a30bc3050d3104a60948c4a8c2b1e8462546138f3e312a308c7a318950c2e000830a8c1f02ec624875a8c1b000c39145278a4e3152305c2f70311132617f84c88c130bd404741238246312a096c12d189504960928c4a824f049c625412b8256312a303c2f3006908de11b8c4e869f00141a7452f8a5e3152292c52518a917d62958c548a5314a462a452d8a5a31522aac55518ad15762ae8c568ab7156c62b45598ab2315a180c3010be908ce1198c4e842b0854626420f841e3132042c0030109082e1058c4c8423084462642138426313217cc2f71009001e00382f887370e6c629460590da3132301c875189918064378c4c8bff0c1461743a38746314a1ccc39918a517f65e78c588bf72f4c62c45f9801230e22fbcbcb18b117ce4658c508b8b2f5462c43dd97a231621decbcd18b10cfe17a872a860f002434f404d809a1bb462640d987ba03647148e211c3e0c1c06c8e29033a387c7108e2b0fbe382c7078dfb067e377c0788de0860f056c62540d98b8a0ef470583070be6171406c833f1bfa378c1dc856f06960ea41a385a5072e35d463c8d768be717146258df71bf6036419f43079bea37ec183833e81b3377c06c8de0841b))) (q (ReplayFast.packedGroup 6 0x421c2c7866309de208239bc1d50419131e62c8c0b098d1c6e30c83d287ff0ffc66984008b832a2c25b845f14ed0fee62781a3047e08da1b0c3fb0e6e17047e78fe11f921c6a19ec3611d26313c6268e7f0ec60cf474d8eae8e2b0fec38a46918e6e1a421fac5c10e6e0fd22b7c3fb0add13de39b84f68ccf0d8433345938e76164a1f2c73b07c90fae39d83ea8cf71cec33d439786c20e5a1a3c36106790c3e1a38361061d03661b080d88ca30d841a386508c9b0d841a3864c86eb0d1c1b0873b06ea3f6a1f1c34706c20f8a327c361068e193a1f4c361068e0fa21f0c361068e0f821e9c361068e0f4a0cec361068e0672325c361068e192c776466d801619b2330c3fb0cc10c0e1fd83028ccb0fec33245a587f616922c7c3fb0b1d1a562e086948d27170434943f78e6e0fda1fcc73720520fe242fc5c120a921762e090568ef71dec3bf82ea90b72a542ff48598ef61dfc1a6404f841a013c109485783b6077c1734847863a11fc1e08400856f0adc64c82b883cf079c0f482e6908b12d40a58149016a01a41734843989a0b040eb820c825304ac63b81289083173c0d4835a907f08cc657823a907b0f0441dc42909b920e662c88ab181a17da41bc48309b920d671087df1c3d18a67f384450c5120ce0f082dd056d20c64968600905f0d1c1b08e9307d11bd65408a6e8daf1bd436b8322905b0ebc7d98f951f391a762e0873720ba31547d58c531f3e3ecc7e78fe11fe24004809902307ee415c832869d20c2415427b901f201e3ff47f68fdf10533f247e583af1f2a1a7a34ec3fb20f21e6434e86650b1e209e110866309de208240fc8e91a1a239a3b7c89918a11c7e5c6871e8e9b23e43a688ea8cd712dc1cc400b86c219ac3b78e910e2e207c005476f872e002a38bc7631cf9170682786b320a10d8662a8e431c8a17041b08c508b83065c62643fb8b82315c38b8c4e868f0d1c3b78c4b0dd60fea39bd02d20561cdc411ca971895208687283cc903f0cf406c47898f121d4419f481d81aa0b8c39e421f83be3134160821f0e790a2e36f83ab0516272240ccc5918162b5c20c45df83ae17342d1405d9896037c160803f0249009602e80250c0d0c961928c5684ab177c2e78b7280cb095403284fe902f12342498c62902b07840f18b708d7b08fc35e48119516120c295426398a60cdc131480f8eca1bbc176480b98162b5c5eb4809896e2a7c21c48078bbe173c5bc4805865e10fc316462392c2260431146199c42056c70f428185021862401c48308f1200607280e314dd1ffe19b84a908711e363c4878d05d5087e62687f7007e087c10a47fd85d61454415842a8ff701a43fb47f998b227e43fa47f7807e181a3facc59181a0f721a0c3410e7e101a3f3cc0d0cb610e2382cc4b0fb21b8c38287e599ea18420e0c74d03811f8e3ed87dd18c91c163828c4a8fc30d0439f84dc8fab173c2d147c3939a273c3758b8f041918ce3a886328f83312c49686e709411efe5b585f68f5b2e3c4e447a3862a1e8a3d4c9c90516271a3d3c6eb0dce181c0ea8c4c8f4b24d449682b30392313212bc5f304ae18aa3d1c33306151e8628f847c812302ac04842818502186a3cfc0a505d91c6e7ef8ff320021c6a3cecc0b0de51cb639689ce8f370ed4176472385ba1c8a3ccd0872112135483690728f2f41cc84147959d4a0954753477598ae068c2b3847c8ee706b4477455f8e2619142af44678e2618ec23347718c7a185a314cfed06973ff4807431998a218a4681862a833b0c640ce834a8edf0fec02683468edb3e747d9476b9d4a21fc7534769989a07243b0476782520494317803305d91d9604c844309b91d8e75282471d4d1d8662682ed0d6a011410a433b98ae0cec664855a8ebf3134409887f0c051d6e05c81448eb3196c1ee47539d9e3b5a397c3490e5d088e476822311cd1d2e5c68b708e930cd42a947478bbe313a3a2c36906c60b9a3a1c25d04be0b9a3a0c80d05d51cf616081c905651cee7ad831f1eb91cde815849520591c4e2b18712857f0b1415f8c628e5f201c17c471b8d1e1abc34890230d260fdc38d472791ea1c9a395c72b18ad1cb667989cc8de723dc379472b866a13b2394c2e302891c9e47d8c648e4b4004809409181221822391c1e1055d1afe03586be8e432e045c58c648e3f0d245b8471d835a239a38dc69720ae1c5438cd06520ee421a38bd0a50bbe429a38ac6610b1e088433183df09de0fc2389c56118c51c4647c82f08e1f0b94631470d9dae3baa385cb8d13911c264e48d171395070647c88ec837b312c37189c9037a070467a85228e0f1cc419f42b5855e32ac15a41c38dca27240e185348e0b1b8c3ec85228e0716b41e247018ea60cfa37fcc4b15221b9c625873f125a185237ec0ef05be05120dec1c1037a1842070c5f3040e151a06ec0dd01c20b9a37dc91b0dd2245237bc65b0bed1bce41488ee8de32dfc5bc4215989a083c64f82148ddf0c6c21f84088ddb1b7419146e9909a212417546e18dbe0c8a364c4d1099e0b9a359cae718b117b62f686b287271b241c946d992361b4e42789148da31d3447c86cf91e2342447646cd8c7e0f7232ec04f00a604aa127c65d0bed0926124824f0851062612e81888d97132c62a46c981361b1e1a08c4a806f313c01b84248d8b18fc1de45e589ae1792361cc0b18ad) (q (ReplayFast.packedGroup 6 0x149a03dc40100f610221dcc9b90771164e4dc859287af26e41eb4679937219e21b9c9b906e50dd64dc8374910331546268a0f05ce063c4404a11981a225c2fb45c59a1e1712507cc5505ce063c506cc550d92147c24e4a0b894a05940a84a09813a025c109460785ba0aba076c0ed00ce181a4e5ca890076272c5374a07989601140964a05887201d421749fb8cb617ea4fbc46905ee1e8a224cc5913da11224fac06d0e5127ce62c89f90bed27c63bb891d12291d4e78285b10b7e1d4a4f5c06d061127a615982b1111120ce4198c910e45279675288871d4d1aa67818ecd0b651896842905d0d51000e83f90811696000a098cfbf1f8204c43cd46038c4a33cc3014197832e31424f1c00505e1028e051852e93c306b4227414f815a053a4efc99f150214aa4eec1ad085527667df851b1f81274662985db00da0e624e5c7810699271641582f8937f267c37a49bd971e267c5b8480b912e202a4ddc3c90bed1fbe31f85fa8fd31fa43f784fa91f72ffc47d88ea93733c8c1668f2081b303647498e9a936f3f5c1e48fd4800741fc00190808bc7178c629477f8efe1bb21bdc77d06f506fe0df82f0936b0c6c29249af8c7e17ea452c48311490ca662582e701ba102a0ecc3290615034e0ec80d28f17313c0e6835a8f0f1e1c3c582ea935b314c03684af073126ae122824118c5266e5bc8d0b16dd266662b83250bb60cdc66e855485630ac415945f9982217e212bc25705e11b4e4a087770da5265e1a18941132b1ddc48a496986b20d6a29fc17d0a7d094e10189688497092c1298428932727e454f8a6c8a7f0d2429f4673896e2a7c21486308cdf19cc3378ef71df23bbc65d8ee292d72a044f68a78926b269c5b842038c22080c30a485d802200541c08331095210ba39dcc59077a344c2e246958f0e1e2c1a646939f7e277c7e046918d221a521fcc3f90d290f961fc869287730ee41f24397872e3aca06cc0d91d691a5642e869489ef217483343ed89ee403481043eb87d61cec1f68fa692630fac7d1485f87d63e8227bc4f710bd0fde81283f6914703cc4b545e38bc6313a166c8a318a224d41668c4a914731344988c5081cb233407282e30565129e45184a6916331643b788748f4717c417385e50d750f2e1b183cb0f451fee31f88b08d7b1af462640d381a61fea420c1dd10811e9648e87a49323227c62849638306258a3fbc0670fed000e2c280028a9b135c1e183150a9920fe41f8c4e931f097c07983d90c81263644d880d10920be21cac31f07290fce33383f28d5b1ab462547ff87821ffa4c5c9a7134a0baa4c4cc090b89261e0a68c95028d25261718948930b2e343d4498397c60f724bfcc0d07b925ee44f83bc92f30c2c173497780d60e624bad02307ed113662c8ae5089925ce0ef897180d6181a3fac7f518b125be5c686e7138d1fd64f38be3112e1fd24b6c6c90f460b9a4b5c0f505cd25a63d482f092cf038c09741238256324409149658daa0c8a304c0f30c11258e0bf817b11261ff24b0c0e701d60b9a0a5c14b18fa05324afc6910d251fde06981cb0fed01be0378c4e829f052c63f814e92bb403c4adc85f203e13da4acca810b71255e75284e11d4d13d603684f492ab312c20a8cef0a45254e4a0891492a338840b08e1e8d4f135427d8c5687eb1a9c1fa494f98c617241228424929b26941a1494b913209e64d08278929301b40a3493980da313a468cc4f03c22342497c85315b62dba495c15b0fda312a3aac8950eaa1c1a19fc77d0e62225419f41298252312a0b7c71302de05cc28f492981920bb2493cee30b7e3bac7804831989a1b9c418488f98ae173c2ac8ccb0ab51c6e6258df70e351c662c7885d0e310e2e2f8838b00b218c22bbc577189d1e163c2888e924b01141218216867f27ec3aa833e924314dc2ab49198f1e243a2d8cf070b623b8c775490f93f22a7c2f4490998a60d1466385108d770cc41e186ba9207312c49688e4920303ac30346f593da1bd247fc2e70a3a181a47ac6db064523966258a890dce1842471c9ed150a29ba470c0e70ad1206e1568f0c8a0741fc84085430a05096e62682c1041d096612c825b18c5065e0cb881b189915a605a860881a3034406982e6800715a42c18c5705da2d2400148b197c622c246ac85d20c9234e19b862c91a317541ad48cf998210122adcc570b9e156a466c7930f220baa465c31b116d23260a28c8f028d22f65458a810809064e628818f0326313448d85f2917710d466384329173084c0278470916f10246418402916b0c6c17648b191620c7462a48b189221022453c4b518a522965458a6e911b313c44688a398a6313c03185d50a22015c26d46c7923a1cfc30a409b81361b1a450c8ab18162f5a001c00305e1188e31182f0913b313c11b8c7d047122663c1888f951229ba446c06d094d00b60168308911706a4361488985de23ba053c0a702652216174835a8937312c373849a9103014c019821090ff31340cb821090f702e40a34879829201c40a24197832e315243bc79308d121d660585f690e7054c057814a90e3049403b812690df0f0407184a9100521b605c842e8a631f5c298486b883621a618e8c5490cf0834050820e90cb2a24538486382ae0564631419f833e182a066c0cd05d9218605b863880df01bc6294821a0de1a5c330822120ee) (ReplayFast.packedGroup 6 0x10be02c842e95e700140214af182620bec4ec492787723b5c49343cd816a18c2110c22107992bbe4cf8b7295db2474522414d815e0532575c73f189505a60b48e208ca716fc32943f7a01e0fda46ec0d511b92ac64988fb685fb0bf44ec466999f623c21f8c66915610f7e1ef83f095d3249c1dc4ae7832e2862083c10718c5237616081c911b92b860ce83a895bf3f345254abba01e2aec8434add912227c2526cf950da525e680190128fef017c28f47118fee25e2369c5a1149a3eac34f44efa10613ba33cc9230da50fae33c83ea86e70dcc1f5467b8cf219ea1f3c3730cf5088611083e687bf08841ef46858e221a1256dc7111fe5292e3888ff0872f0e5c52540d981b2292a1ebcf1b07ad29267588a4893df196c60b8c5692ab255462549b7936e312a29fc1790a7d210626581cd0b5a1f5239ac9ef0e69104e2098c4a8ddb268437643cb899e0f2a23ec47d18ad1be64208c4e872301bc62486f883ab01bc1c8403583aa00d238cd0010e3128b6516908095ab10440a449658ef606d44b241cb8396071c173457f8afe15f41764a95952a41fa056c16101592b4e448891495a33c0432946c78d8e312a449c82b112623aa567c77d0f020baa286c50d0b2d2a7e540899f14ed00f64cf8a9f00792b360ad83089597163c277434b86960fda108c21318ee0842564c2cd04290cf619e8a48949b3f2c5264a3f8822052a4bdc6b312f5074662682c103a228fa55bcf9d156d2abe2df8f0092672abc21c485b971224cc42d4ac7989a0b040e484f30ec1171e71081671c3d05ae0b58c5289df0c0c2b782210b8e0f9c27783cc82d705ac2ed8c4e958731542978c9f0a5100d6075803484b3096417648dd85c60aea35bc1c70d6d05ae62b816b15ae31620b5cc5102d6225c62c416b98a22b0a0b4ce1f02d205aa140c04311ba23641404ac58a2a174a368c6d10de60bc2561c3bd17c6316232fccf906410bf617e81308b271f8c20945838cbe164a2b5d07f210213ec2c285830ad52b0605c82e911912afe16382d30f721a2a55ec18f05cd197e2d9865e957741dc1fb88d4837706ec30a4aa39cfe31346278e930ec62a8a55cc03f18952ade7d98aaa956b23344df4a3d93560852319cc4d009628f20b8c17102dd130657184c10c660d32559cf1907ad2abe502892980ae24a244aceaf14911cd639a889495573f245264aa985d20e32553c0f1137d2a963b0841114b52a8e1d4850c953b01cc03f88ba9533013402589c6912b22543c443a7874e0d3a54aca6321012a4e2868ed88b6714342d94a8f878214f6214853c950f3efc7e0869313b6319208cc5c709dd042e085811904251cce3998a4c950713ac5eb4a7b800a15b229ec439086a0cac29e43b99e2a0ee253ac439140a03320b5c16b18c50c2e198830a94d72e3c5bc464f8c9e164a532c0e9016a0512531c5830b0a0bb252ec6e31391296e057814a90172f8c4054a598172232252bca81133e29e21d7c3af1f29295634f86a092f731645f1897a8da722ac3694829989a1b9c5c6822e8be714bc2fa863f0be506ee0dd8414904f1694413460b832e182a399cfab18a63e7c7d988288c671ccc3194965868625941754a5385f60bc24aac9550a462946375820c949f063c4214a2d96862d1c6324a27832e084a4dbc7810dba1852312d06d20e61892331c66309dd267632c824b18ad2086516882086c326dc51683608d3b28b44db869c905f289c4ce882e8e2b28b438a46a1936e1a82342c9b70d0913e64db84f8861f26741874651933a289c328464d933a289c32643e3933a0f8a327c99d144e193a1f4c99d144e0fa20cec99d03391436513850c8c97289c4ce864a8cdb289c336400b944e002c7648ee0844328b411044ef945a13ba526c9b71fbd292e5138ec69493289c7624711936e3f82306c7f30dc61832021c8f70e2100d60218034815b02b40a34a47831e182a2f9c1970be529163c1891486eb289c4db899d1f560dd2413ca2d0cca209a3a3c7470b9e2dba521c6450caa26aa329c653077128fe626804b147d29065c78b70886312dc54f8430947f31340c78a3d8b6e083251dc3c913da101a51cc94111221b62017c02f00a613fa51bc07d00aa24a2519c4b3060d28c662c89ed130528be4558c58945b28b462b90cd182e433a516d0cd0cb6433a2d8cef10b61092e62c8ad70bf50926124824b026528ae62c863f0d8a34cc1ee4413882a33c42094a29839e313a3a0c6db0e811ade0c786b6944f3aec3b78ebc93af3efc4eb8fc0944b014c1764719a0261c62511c8d520ed011e24880469443197c2c94389816e0f1c0474047808e0e2250fc437191a10e250ecc550a5e17940498402856b0b7c07782b487c32674705861907c11c6e62984b500da314c2ea835507310f4e4ce83d30e3526766ef80f11bc11aa676c8eeb0d5120d642f8fb68e3325d438c475d933a268c17544fd89fa1d721e9c3d3033a20d47054a1990a60be239bcc4d007e1cda4e6c04d00962732229cc5505da0c6c2294a0798960554503486d8cb221b2376c7810dd922d645a842914320bb250dc443015e18c250cc51f069d285e05c87c2942b0ee47808f1494270f0c17347c38f8610ba4adc5190b851f0e66984308c9327343e186488b8b17142fb46298c52256a2e1c429100a10d405782ec84af170c12b49b9831e)))) (q (q (ReplayFast.packedGroup 6 0x2262238c05708e1227662786b505da068c44e49b9989608fc35a84110ffb026409440d38be2034a354c1cd0ff9183e4dc8c54829b054c0a644fd98ae08fc12186b5065e1aa21c9c39309fa183a52fc1ad11d51896836906320e618948448aca94b7313c2ea806d1621293e62985e306b20e64516cccd07352756249877093a734c45b84297989a16b4527427b84f60a5c30e435f93aa274c1af4a25859a0b0430a49f380fa01c421a445585ce11544c3c85712e125f64cf886514e2312c04c88bc919f313c0e48b16918f233c20147539dae3bc43a94865933e219203ac075130e01f403b840280eb016c03a840280ff312c39f8a85082901e603f8079080521d6175878d0dc121ae0f081c90e3e313219ac3c3066a18b2411c443015e054c06747fd8b5a1af23e4cb8f171a084a3cac4a9066e28123b9c51f18a918c6057863100fa051a354ca7509d9194e1e986671d36225476c864b155e31422f6cc5913da0ef22dec4af01de27d21ebc6a907ad166e32686528af3054c52d4569945a41fa070c19701c108461088c4c86db043c089820c81db0b9c1b680ec8a73314c1cd8cd107410c061dd83008913122441144a798b211a41de440b94720724626424d9d4a3a9c62787950499048605d87c90289028662c88ab10e9025e04b80a11139044645585f681f30f241e0852a81cb166c0888121151216642ce80e501f2044c2058783098a12dc0a98c4f06b20b8c253440b85660b8c627428b85160bc210fc21510ce2892090c5990b360444072811501f20f045828c5281cb166c08884cb18ae167426c84d70b32162407281210816166407281110a7215a462c80e518a2225c35984490792087a2b4c99f113114e6626881d189d125629c8c588243314462686b302420854106850b0a0e316444b8449092a22dc60589ba8a7327e429c44958d72313a205c3c10bd9087e2ce85891086313c283821e81cb136426b8c4f092a314c26c84d70a3a16642cd8c59022221bc2658c57171a1acc4cf84d709b22a242058a0314020d245bd8b9d173627b43bc8c4f0dce16744b885e5012a1ac41c48c51060a107c40c87e301ca0b341608831118e1eaa072c12f0922039224ac0d1072a314a205c52b102203741e08b04807b2a244fc803c872b01b417184b502910a2662c8c0913e509a61e4843f116d049621488b6822331643588c4f09b2135c625851d0b36167408884d909ae312c28e8c59024a120c24884cb18ae16742cc85890d660bd41e38b3113da28041c48c0b0fde087c0728c50822317944b88c5281cb314c1a48b8d18b2267c24a89630ffa1b7c1d5828b13920e544be8579051203943c6811104d10a26605899f098a1b840dc81d50f9a1b42134c4b509e9087e626825b10861ae428588b6824b166c62584d909ae1664144851d189e087c2cd8c4b171a167462c84d909ae147462786b10996315c2ca86b3133e15a45b28b9b173a314c4b885e505ea02541e38125059a0b046288305083e2cc4500838918161ff440c86df083621ac3008535063e231c46189c714be29f437085bd09c201bc1348772843f313410f82c1081617923b9c773046d2cc662c8c0b0bed15a662c899f171a1ac42658c570d662dec425885108d2302c2fb42899896166c6298c4f0b3a0a2404a85e501be25c2144cc4b09b2135c28e8b310b36314c1e4859d12e204942f282890ad12cc662c84cb18ae1acc628889f181617da597c24300c600da596c8a30e86181a595cc570d9213b23b8c5b50ee10b6e28f871300be0b6c0b181488bbf16b42ef49d58e4e27541af4b258f1e2b4a4d0c0b50be1196e628865b0d662c0232dcc5918a2196c4f689a08cb72c9462b8c5918a231542ea86ff0cb631445928a388cb701b417184b513da260c32d833b01aa315c43c814902aa1044593c51f065a1572592cb250f06312a592c0f118ae3164628889f18aa28c43c7865b067613cc25a841109e92c8e254806300d60e0453a4b1f98ca1c8458f479b877e1e6a051c0a30a4d2c8620b89c481871444061839896170bbc5854b1f97362dea569c94115a52bd63c78a3895773ff455d858e87ab0f5457a4b1d815e051a58dc4f90d0d2c660d082ec962f26ac11c40d381a60b9a58ac76b13ca0bc2387c2d50e1d2c4e36f870896230ba42f54b0f9d263a6a0dfc7a9037d2c0662c889f089128ce32b8a329343316444f8be3158902b60568b008b07160c3694995924626524bfcc59115625fa2d1c1e10d12168a126c24d05d9260e62c889f13050e7e4d0839e961b1354841479785da0ff403183a483cb315c83784d50f2d07760f281dc961706b41ad4b098e2e225252cc06d05d229622adc1a30ab523a60d1823c87e30fc4345417391d23444475408582e6021256ac23115a9053e0a9814e8677315c0d185670675296625a8a58960f018c1d6890883bb07741734b05895211e2562c3dd1a660ef2354caa30d51187e78083d68aff0d0c56241699c42387c0b389510afe05a2138c61f1a1209c20b5c16b13da3162581c2e314c91f6662586e30fb21842580c16705d92bfe4318c6305b6054257ec6e30c21092e62c88ab1816092a1f0cc4b1bee0f8257dc019002e006c3b04af9944216fc6284af798a219442df8a208edb27b462c41a5834a271a1b0c76d06c12bae16682c115d626da57ac3630615) (q (ReplayFast.packedGroup 6 0x146403c86bf803e1ff2189c3130615185e0d4847c8beb312c0b08a890c2117ce0bc8279167517064468c528a93267c2a4404181be0104008455b989e08e4640823a8a93213c4e945158a920d2428a89a713a5152656c89a516f114561a4851516ed041e02a80cb0a92041a2a3c76b14a60932290c8ab12a510ee5008a0308d20d2449a427193f2262208dc27118ad041e08d8106858b0b1430b439398aa063c26885f4866b120c41e41d398aa0c6c2b285f280f314643cf406780ce1e0c625406780f2315462b84cb0b9e1dd403388411352244407881d3066a1e3c3c8879305c6086437b834d18b10cd600f801701e21e3c3c185790b821ff20e9cc5100f2315c62a8c5903a6132c2e78775122203c419a8c5910ee01e462b8c55099627bc62c8bc11a522edc2e787751222241c1c983c90886234c6294393958e26344068520866b1e3c3c9834d05c61fbc068841113d6314a10ccc570996173c3ba84f30ab61044070c05f0611019e3c18c4b0f1e0a6c03c8c5718aa132c2e780f10eea0384033876d00f2315c62a84cb09e627bc4c18c5081c310444f58c5280cf1e0c625878f0f261e4462c82a705360a3c03c8c5718aa132c2d685cf1222241c078890d18a2281c28c821910ee0f244fc82f711c2019c00f80d10aca0c6c27987150c7e12742f989ef165e03841c9421980f2315c62a84cb0b5a146414780f10f061e3c50387930f22316414d8911069a312c62b86c50f3e054c4f58c5280cf104417680670d7e0cd421d88fd13de18fc4d782190a8d2d464f786cc944f1b3419787e691bf001435a433582a6110c19a80668a43237c2a343c58be20f12227c2e70bca291a03ccc5100f216b462a407992221e4462c8793082e289c3c18c4b11ba24344898b01098e315462582c118b2075c1e48469181617ec3f780d1105601e221dcc5507860c54227843b116d113e62a83150a4101e617c844f032e230c35e87370ed223bc3a186bf062a01e2513ca270b5a3152513c9110f221e4c3c1878f054e0a6c14780f11226312c62c8417098e1db45038c5118b211a40eb8b51047e20ac5134b518852316423482f718aa0f244708c59169e034445b8411062a019a5a7c63f0831289e17c844f144d22be71080ad1c3d1e8662984b5066e274238acc5709961e82347cfed20061a3c4af8697115e1c525a6c76f0bed262660489891a1e17da5a3c1ad11a1218643087a296772134370479f98aa0bb428f879e965f06b40d588e69633313451482150d72313a552c7e90ad1180662686e90c01222e1a6874a8ffb312c20887fd05d912ae127846918b10c1e25583068f7f0f0459e86ee81cb03944488c5081cb213c62680e5189e2a941e48c590f7e0f1c1e1803f05ce222c5b589ef18a602844cc40e5989e213c6268b6d16d616b45148b0d16322a941e487bf13de039459783c11676313c5b58aa507921efc4f780e5014213ca59dc2ed0822026444c80d502552cbe1e48811114a1704078857905da02842794aa5909e313c6268a290b5a2c3458c842916d62db442a8853154a213c1608c4c954b2c8440788cb154a11a462c4aa5902222942e080f115492c8631f84a69633213c6268c4f14522bec42782c118992c366268195047e08424cbcb3b1619261e00e8017079210a445d4397872e3a9406c83471cfe39f46598ea6892f312c54b84968223316421c89ef022121d658c8c4e8e5b09e443a459b8b363142056c7df0159192639686488e5f22ac4cb465382fe1cba1f4c3e90ca50046008898683bb05ec59040ed83ba03b2134c9ed04d10ee61f483b88387070c6264aeb95022baa418c183106114a60bc8528960f2cbc6274add960e314a4eac94115b9208e62c85fb1a520ef235fc09910450b2e16589d48d57280c35546a98d523132334c66911dd0486177812086d30da435f485b97ba216a4c4c98918b12d1600d801704992d0e010801d04992d06501870689cb2a845ce84e48de32e6c3784955882a0b344aa4a838d6a0842296c6570c8e26aa109c429143d013e296804f0425022e2288a82805702fc015808a87472b5c62b4031874600c41cc4ac598b2302c2b9420b841631321fec3fd0743314c1d08c81074524de5628c588bff24dc2ff496d95ae0d3462b82f312da3152413d0832172209a59fc5e50e05139e6268b8d0dce139a418cc4d06922e344184887910e14d259ec48108f626aa3cfc31b1585013e027879e96770d9c629451380c610920b8cc4f05c615d20b7c34d0fdd033628b81950a2622dc03d80cc82db05bc0b8816d0a3d20c64068830967312bc036887894bb315426587130939273e0a986ac904b132c34483670bbd1006241809508011cbe412872e8a53268c1a1877e88a717ec31f845285230c54294427b84f60a444e7451b85e2146c52e4b37989e07842ea82dd163300dc11c80631631274e4e98b72966b2c2c599cca904652cc6221840491c302544704a2d98a6176c0368a2d13a12c9e25b84a90bd12c5e25a8146961b314c254837e8e97213c3a548afa10e41dc46a8975088a404a3c4c4b7095a29c2355c8af0f1118966258a890e09106662c8897181610622b7cc57164e0bb21dcc6530771046608c86250d562c342b7455b98ae0bb428f855a9623026c2004acb95363192068c9ed063609a2033c0d105ce019c1844aaf933e) (ReplayFast.packedGroup 6 0x1ebe05781508e83313c0d58884824b008400d8124862f3a6c44a40a589a20292063cc5705da10a41978409018e13b210fc02100360c5a093c12710e2087a310cc570c3a34c431046f58dce2612376c99f189a2e3412946bd9dde3c1235dc88d11c5094e6258a890dce20a40e182528a8b05c444e45418a8215141ad443d894610f450f463792762452307ca8b14e609bc50187fc8a8f27942a342138782084a305ca850c0b1cfc3d5460193521e822fac06f13520cdc25485db0731162648e872f0aaf1cc435545498162261a1d3c8a7149d0c5e2148317074d14de48b8ad886230cc4188451b834208fc2ad44d38092090c10744759312316207dc91d01f50cce629833313a10ff61fe8c4e88b724e45a340b381aa312c07780b280c301841cd4457989e01b4227cc4f03520ff62ed835a86f33134373860486cb296c4b0432780de06b446843238d66162452040b3933e02ca185c9050ba50aa66298fab02621a0a14cc06f0bc60d6a14bca711a4e29ba146c5e312d109ae2548a8e817b314c1a983fc809f27bc4d7402981d6013c0738c590d92315c2f286b305520a640508a0314020d0c62984b5189e01b44cf84d30bc60d6c0448961005202f41cc40bf909e2652014c0bf00520b9a11ac1ad1319019662685b700ca3132106c429118d019635e86b90852012410a404f809e11d4032413b9522116a032c06518a503ee39c841281b71ce4178406580ca013c4d480d51896226442a885308d23162032c0fb027601940278029055203c4146820d04d631440788637054a0c2c62c804f046a0d9428e806501e20c8c06d891b15a5036e1b2851d052e040406d426b98962754628420d81aa039c4d48c4b1132314462c8ad718962a2444f891d15da216c106889f18962bb448e8a8913ee1b743768611036a2afc556857b03a908364e9819f16de1bc45c785e306b22c2c13586eb0dba0834573846884d70b4c30882c704d6319420f432395ae227c1e485f70c02313a185c04f135203c437a8c58846b013c4d48c5900ca2b5c07889d317122dfc07d8a9b1542314444f8ad3122e319420f40fb809e26a40788a711512035462540db989a036c01482a9054a0a341b287a30b5a113c14b8a0901f6011441d41d3923631420cfcb8d0a91063603785ea8277013c4d480d5189602ce54480f10f0a349c538409788d22262032ca2f18a2315c027847501aa312c3c280f110ca349c1e484b71352316450d8a8904de00ec073802905520a9414c891d031a0b9c0598c4f046a06b465281a3084201940cb8457193e24440b88097064e201445a813b0caa13fc3cf81d30c7a067c3f040659896219469383c9096e02cc4368c4f1352316450d8a8900ca24440b88005064e10fc45a80bb0fce0dc44758a0d11f223dc5c7851a80cb312c48e8a8904de26a401d8343189a115c4188741171a11a419181bf0a6a0de40328a0c846b315c1a18aed0aae314a0cfc0fd135506363dc85370c16115a027c04f18b231440c680e701d60aa41528c53033e0aa46298c5918a2227c07886d90d7624844b0419f8f5e1aec173418d98ae2b5c5a740a5831a067a027c0a501de3164027823501aa312c4918c5301e22194544899f0f0a2394137803b1a4e0f241858c5112c2227c36c82f7157e11a44b28aad0a5215ec0ea423581de0354625831f063a0c544b08a890f0a2e3417b83ab08d1013e6298c59014a03bc06a8c4b05520a64078828d189a183c18f831d062a0c6c4b08a890f0a0bdc0c7826f08d21b74294823500de2e3c0278c51015e24742fa8b168c1f31346298c5901de035462580f11156258417b84b51512267c3c2826f007611a41a1852900de183c5c785ad15de274c2f1837d18ad22ae35d8c528f0b267c3c247d992a21dac53d824c8f73291c0d48c4e8f5f313452381a9189d029662c80a518a51c06572834d09621c02361c63f1045029605280d5189518de51c8c4c814b02946284635849221d2136d05d11a9029605286c3189e0a943dc8601189e0a9415487b9031e18dc62b8ad7123a03c413680e308261cc435b872f0cf2250452381ad05ee1d7439c87af113e2a2437986350fb216dc178827b13021872052c99f01491ee633c8c4c8f5f24741368b8f171a3484052863581c6313415480f1051a0f5454488a30c22063c52840a5923a1e145018a010e5d027e052809f0ab509b613686791899137e44f886515121ee426f89f084db1ebc13687dd0fb62dfc628889f13aa242c5ac88ab08a22a8431a48ab96ba17ea3dacc4f0486144a3d7c2a5189e180436180f11156314448e8ad31512137a361c3d5114518060c786370d8509b6077826c8b4f0c742d343d5862a0f522efc3c10ddd09b613682ad01e2177c3008c5689bf2154429846909be14ac3d7870712991806544899f04de00ec1a18c4f0e06274a2efc8651512267c3da826f007614a41a1834d0bbe2dc2136c679189906fe5448c4d0dce246c472849b04061cc41368a89189a1b9c48d86010dd2204c406853504f206fa598c63f0eb12b6649e838494a7269c19149a593f6170a4a9c19505d924460b8889c921b0264598425b85da1ad4022825a8e931d2462b4907835a223a446c9a90f41025e04b8575085121a631f886907fd0a261448c568f171e2c13b853c8ffb1e3413c8a708edb313c35c855a8a33))) (q (ReplayFast.packedGroup 6 0x263c054826107de1bac50f843510ce083c195864704b10c1e183836709523164079888d078229dc344827315ae09c40118025189a075c62785d505ba01ac354878b05750c1e59f8c4e80470d9c07986890782260c2548c5914ee09cc6268ad718a209c4011898f01520fbc50f832b189e1ad459b402386ce03cc3448273189a0a140eb830708f2008c0fb84da88f322344b98c4e860f2cfc62740f38d120c1c0798723189d03ce3448273189a0d9c07a80f3167e313a183c25d04be0c1c07a87a2860f097c12e8273189a1a240eb836705621e8c62785d500d625c4170c1f7006d09e6344865705c21744183427398a21f9462583c10a9a316434484a906ce29dc49685870d66136445184790912120437382610bca079c01282790ef22d4c472809b0fbe313c2ea82dd00d628cc01e8a4906b608c431a853d05da323413980ce8b0f07a41298c4e84f312a405c80690df909864c7809b0c2a29a460585c484a70d9c2ea85a283d303bc0f48609189d07a6344836703d22a2c1e08b04827709e409d82ea83d316b46268c5103d231442d68c4d0b5616a45c78c590d1212a453b85910b0e2b5c4cf8c4f05ba28cc13883c10fca18d46258a1f0ef224b437386f50e720ce419b82530e0a0bc45b2826083d31f943e0402583d200925b4c779151229c253bcc570cb221246274365896e12a453b433386ca182200ac8ed161605ca009cc53002a004c3a2833281c305540704b678d6a07cc18d80cb0a49292619583a50192287a1cec5e304620e72103c9a90e9507fe0ff820702e50f4e1e98a491d260ea25b1c0ef05c60aba042c6b5010a0bb2490c921189d221e62885bf14291b96372888696bb12bc5ae4b5f8d122cea5aecc53189e2ce42e046358c6a313a59dcb3b18a12d66627806d05c608c25aac4a900360cac1094635888610fc31a4b5389062d4a59dcb3b10a215c22c9c59318952d4e24487c0969f2a6c53e8a78969b114427585fa96772b5c56c487b85d221ea59ac5e30baa2dda599c243047e09aa58cc3c1101d1c6e62985f10f41112e62983370e35111e35a8447089626aa4a6cc4f05c62532587c337096a14ce62985f10a660b9a1c3c06d070d27263738a8913912b6e25b84ad0bd12b2e1e0883d0dde01dc17648499092315a0cec19d14923a4c57048c78d7a2aca336c66d118d0dce41789af0cde1af41b9425384a63132525cfcf149524c67e78ada8d0b3f3c342467d926219f2528c9311f71217e42f867c872f0e5c76d49cf872e3b72005c3970015036606c8eda935f036476e482f81b2002a2cbc82f0b2d0fce4178ed887a70f4c1f9466787a6199a0cec19d07e518b650f862c8bbb17744d7460f8906183a0dfc1bf1895096e0e4825a8b37213c58c437d994a314c1be81a90e890fa61f4859a937b16b44de47e586ce1f924c3c9ed101526064c08c4e91c727e4471454993f2152207dc0fb189521a65f1886886270d441894357939e312a020c357008117ce0bd85f284e309c462c46538306194a470c3c711c122b64fc898683bb22b40ee48a994a23162321c1c70c85048e0918c4a8b8b171462c45238a46312a10fc32b043d17fe5c58a8d0bfd0dbe3a888a906dd2a8e3598b4c8a5305f4294483182fe20c2547c78f113e107c54784e515952a3e6328a7b94fa1312539c33d1d260e5c53d8a8f15451a5634a852087af3a4c1cb833d1dba29cc77186bd151e0f5c1f54097933e025a57cc99f151211a42954aef895a2b02573cc5306a60df23aac9ff0ea9231e33788c686e72acc1b948c7918e0dca56ccb8d1573267c5b84aa9833a199a547c19d07a6382c4ea8df694f73b7476c85b0909306ac4cc46bd9dc616fc35e480d912205fc424880d03b929ce0058edd0cdd12c6258883894a32b5c050430f9c161864187431187860c42527c5e518a9291e4f98c5681bb0f2c06e4a4193162dea4cec9ef13391a86629832b018a0e6a321c1a90c851a7e3508af70d3d19363268af8945f2a243c182968c07180c626435986b2178c627823319520a32438cc4f05de06b459a430390e2314a08ccc5520ba41843cc858f060604641104a0d961a1042504c43f11950a461488c548c1301b455440a9812602a41e7825f0c11053e06a82df029d27ce62785db03562744174806d166518de44889170c6d279e62c834d08911c2e62586e70405052e3ae870a806702bc4f9814a805b00cc01649d1989e01b42ed8740938f176c1be49af96e226a41be4995812a20da4c4c09b06312616055843293072234582498180da136a363cc4b0f061b1a4b4cc59160234cc51847e58d1221ba291c7e50a4525965cd8b7f16f52536627806d11a124e662c89e713052486599835a875f3eac629867d0d060ebc42f49118a3a004617385f1007e00421becc5309520df2482c31f138d2256587889491cf072422e433398a612bc19948e3879210fc50f462d886e18b405d89ef11cd231e3a98ab28a37313c0e4851a90e7246c48e8ab918991fde4f785f68acf15942b38411095a0c2443987f680772a2401d45719816225c56b89630ae122ae766864c914f146c62740c18662030450f44d389a6313244ec34316dd22360148c54910b29d42ae467d8cfa3eac7db487180da17541cc486d863631521d4c3d3075120ee18f8526822b045418448298a1e145c10847b982a6) (q (ReplayFast.packedGroup 6 0x3fe4749833d139e39fc3e68e0b15c22a4c2d88eeb0c3e002c33783eb075e13e4343895f1f562a5c2488df5036a3b340ea85b30af62b445568ab1157e1a74710864e84af294418341cd80de0bbc0e68c52836b06d457e40ff95ae29bc5b7892f036211a202dcc5500de03fc0cd81b300b60d0435c863f05de247431e863b0fc2250412587f904ae315c25c88de868318fc62c81c905de109427f85e318ae24dc5008a030afe0734629405b8f06247402d83410d6a1bbc62a434198b2072407f86e703661bac0cd82ef00de109427f85e318ae0d0417781c909fe10942f1823b035a315c62c81c9123a31542d6887f080e1cc42638417143211a2203cc5704ce236c1408487082d0d064cf88a9125e11a2133c87f0c4d016e221840501360bbc037890d00b601dc20987b3162e314a0afc0af02be12940a340ff8f06247407f82670d72138420342678a0a06c40e78a8918b20d04133878305de247403784ff18ae14bc177806f039a314a297c85315ae267c42d84690de2129c2fb8a7909d6231416387aa8a0b247407f85050d72137462a450583923164177806f09fe109462b85e30a0a0bbc03781cd18a5141656b85d289bf250c1af44c998a60cdc25a8a2c88b3128c264415b95121e0c177806f08b21eac3d9815b01aa0c220e6c1cd09b50d06485834081ff2a243c182ef00de026c22c87ab01fe04243d98308897318c425c84a513550d063c182ef123a01bc0e484df18ae122427f834109c32a244368c550d821f8430a44df83921e0c177891d00de137c3598a8909c2137c62a8a890f0601bc26c84d718a600a40e482ef123a136c35c87e109ba250430a8109108913862e98c5318aa178c11884250f6a1ae41a087e10a0a203c30a44df83921e0c177891d00de137c62c8ad718a6174c62a85e3046210943da86b906821f84662880f08b1137e2708c5918aa2a243c1899f005201bc297802113aa137a297c5ad00522474297806f088610fc12d84df0f661842297c3410fc20c6c30a8a250eca1da2270c1c90f060bbc0378c53111a175426d820103ea094c62c8a89133e29c425b87cd0d42137e17787890e52048443c80b90d6a20fc6058a5e8913313c0e486b909fd0d0648e8345068218fc315447981761ca2213c6b3145216745b7440393da2f5a1f7c15b0c150e863f486a70fe215a21c6cadf105a292a144c6b309960a221a2c409116e100c625809b152e247430a43079f2a16843698a4b0d1d0b8662685ad16190aee62985cd161d0a8623d8481167a318c2e4842484f31af4767875284e7223427a4271805213d2136c91d0c09098617189ea814b029427982ec84b3312c49587390c25093e2568a3e847307843ea4235892221a2107c3c7142507ce2ed8b5883d32e742fc41d985ce103c0ec41d791da21c447541318262314a0e9cc5913fa20e20c9c0fd0d09063619b8659096a285a0c4ca4b01fb3eac7d940f384da208205bc345199e0e6a011c04105cd003e446800f0c12313a007c00f0baa313a007c00f004603cc62c82a7053632c433a867f111a03f40c680b70326075c0798c59054e008c4468cb1001e0a6c07e818d0cfe19d405b819318a229dc44f893717b21e3c2f48aa11536074c1828c4f034e062435b8239032e1384427860283af313435b8c4e83272184625899f113102de48c86b30bca02dc1e38991049e18d445d418d8792063426c85e510c2075c320418d879207a43c782f708d2064c0c685f283d31e8c430864103af026c049849b189a313c35a88748327313435b8c4e81fb313c01180f3001e314407e81d700462234079867f0cea32c41538c59001e31441958919051e0f2421e819309b2179443080b70c82312c213809b123a126c22c8c4d0dd628f20c9c023065603cc62c88e3096e0f2444682a7001e314453b889f12d210fc18d878f133e2da45388c4b151621845048a3b031218fc0c941d794ee316444f843f06360cac48c878f14562c9c50f83c70bca14bc065859f0741064e04d819281fb1634079400f98a20bcc0798c59053632c453b889f001e24dc62785d500d60d6c0d68c0b1282131c1b78751118a23ca007ca7701e6316444f896906d60bcc2a6829b051e32c433a867f111a0f245018469082e03f41798a03082e11a4007800d111a313c2ea806b00220d6c11a8c4c81fb312c48e8c4f0baa01ac4b8863506b600dc37581ad131a31342d681f308b2242404d87e101fa26ac323863b0a92100c18d88b881e722340798cb504be097453b802318a21dbc4b487a303ce17c40128c590542313c2ea806b12e22b5c118835b10e61254214827704ea22ec1e4893717ba07a40728385127a075a0f4c78f1896137c62586eb1512148a0f3c069071903ce44680f30f1e182462740f3911a03cc3048c4e81e703cc1c48c59111a0f1c320809b18a2312c48e802309be104a079c54d111a079c07985f105ce07a451c8c5083d3313462785d505ba01ac4b882e10575075e272899f12ca2a3a079c54d03ce29dc0118c5118b2227c00784d901e6246c62785d505ba06240d386b70bd6065c11c806f060a17cc4fb89370bd22f6454d8aa109c2213c30140f389b2313435b8c4e8047314401187e518960d9c07986890782260c62c8273189a29dc56b81d704f207a448e8271060e11ec240848918960f0462684a9016e) (ReplayFast.packedGroup 6 0x3f9c17184ff047e03540708c55080e054c176832f0636122428f834f11ba1354300906f0362227c82e83c3078e03fc0d78791069a26f4362874707262d9c3a088ff1d9a3b8c1b883e90b7e3e5433e8f9d0c9e13e412b40ff98ae035417180e100de101c0a982ed065e147c30085e915b629bc14e872908462b1c59582f301fd0a960928b511009075644f8be30bda11345718ab4836322a46268c5518960b2c42981b100de315c30080d505c6244c20388dd01c213fc2f48adb082e22940ac8153054a0a74394851f065e03fc0ea842309d903fe55182cf01fd0c9e1938f9e89332c241e9449793c609321a2c34502420c82247c7750822101a245c95105f9121e4f784ec818f243406342a5852a0a944dc84fe88ff22443a788f9002911ee766892688df06c40d7891488cb01bc2f1892088bf271c629444b8bea314a20bc46914dd101e17180290611101662c87dd0fb62d321f8cb0704250fbe3c18c59113e315c16b891d115224540d8885308d10e4616c8096870701bc0d6823686f714344434377895a0d021b0c2f505ce00343a2836912e2312c39886eb151218521a2cc150de50b464e182d086830ba43ad432780fe2882183c0ef08f10b6e2df861e85b3226c4298aec85af224402d42d39122016a168c9c108fe0c745888614828b153c2a5892081d312bc3a280e902890b1e2be849c828b01640a24297909e2e345b9416195561ccc4eb81608503314c1b38b5c84e3267c517426d91b20be203ec07d09b907ae1a684b0839b0cec2b74105820a3fb20e1c1f503d613fa0dbc621035a0d620dac1210e0d06ce558838c83133e7409f414795261f641f941138a96153c1ad410f8a8e2a4a084c1b7036614d2081c1030226043c084859b080901de256801d015e01dc0a340db87821bbc25685750462036c1764077802e01dc41e417798ae196442441758a3e059416d416792a204c20b0c56d15ed04f62568a65027a004c0e5415f93da202a0adc0af02c2051a09fca51031104564ca82e681f71b9c54886ff04da035c56640db95962c7202dc99f00b501fe76685b280b7250448e805b189a316403f8c5500521e0c06d884f05de01bc18480fb13a62b5c20f8b8b1702314c4cd84b5070e178c16883a7016a138c198832b127615c442b8ad518ca066c53f861081f7016c62b80db01f612d4629407f98aa250462c878300b6313406d807f05de01bc014831d0b5604fc56b841f11520f2408a8ad7109e2a3453f893b12862c7a08ac789028a02d42b8824b05e618fc5278114827f112c62b411580de0bbc1848783123a028c544880d08d2066c1a2843f085210440b3861081b73134427891d1512139c3738b8d0dea056c0e180da820b2ba455b40ff87e20e4203fc94100b63134177806f18aa00a418486e701fd016e4cf805b150a1cfc3c1806f022a01fc1e4810514de12dc237812106f6279a03fc9410392016c542878305de2474037878918b225a45188b0112d6315c4f78a350d6601fc27e84fe827b314c1be83fc822b247436e815a820b0f2453c40ff950a1e0c48e83ef0d8d01fe17780af119212ec0b0807e80b7016c1e483c1133e226207dcc53066e28b202dc91d0f06016c54b80ff090606d4232846108be045403781050f42315c4a080fa820b016c07f8483152e1204232847b08be045462c891d0f0606d40378941020a075462b40fb85de21e43ad830902421ad40028c1501f5041617788790eb60c2409086b5000a302c07dc32101f60bc207fc99f01fe316207dc92b01f503fe08a8ca900b62a5c3c182ef123a01bc14b8a71096e1f3408181b5050203fc02d8a97022a1e0c48e806f05de29c43e68103036a0a0425b8297113208fc121813d020a057c0a386b501760014021813f0b9e170c4f781d6827f315c605832111260bc416b8468827b016c54b81150f0609bc01d891d00de0bbc53887cd02060a0449d82d3096e0a5c0e68ca9047e090c42d834302ea04fc09e817705de170c50d854100f105de62b8c0b15ae25941258b4d18aa0b1c0148c530826048419388c502e505d625b82410486075424b8c5709322b5c0bb8965169a0b1c62a8c53005209c443c817481ff315401488790612048435a8105000a010c07f8c550d6a0c6c654823f0486170c0ea851f0a8204f456140ff98ae302c07f85e300290b5e36e820285031e0c53887cd096e0bbc037875b005231520e6cc5900b6123c245838306ee045454b878300de0a5c53884b70f9a075462b84f10f0629c425b80ff074e314c19586b5111a07320eac23f0486290c2e141cd815e27d208ac05b152e1e0c177891d00de07340e4899f084a13fc11d85e318ae06b4497811508be120c23281b518b2315c177806f15ae2dbc0d8846914f21f343ad812118160a044754115839a01bc17781c909fe315c0cf8c55133e016c54b8783123a219414b87cd020606d408a81d50af62ab455f86110dd60a3c10a4115923a1e0c54b806f05de21943e68103036a37d474984ff18ae067c19e89cf0ec639fc7058ae1152616c421285e3133e03fc85d82971ff20b4c25b901b001619bc82e8c5520da423c2228fe7022a0bbc03780290eb5045677185bf12763bac30f83eb1f560ebc27c83071f2a20d40ea857b155a2afc3458e2101f60b5c16c88ab0d4e2a1c56883608207040c08a4307a0ba))))) (q (q (q (ReplayFast.packedGroup 6 0xf246fb8667105e39fc1e989af0cde1d8c80d806f211e3fe44de80a51f2a267c1858ab90e8e41741648e9314e60ea433d8a932172314c7d581771dc63bac30f83af106a13e4343895f104223544ba901320022b7c7df8fc101fe06444d889db008629c426187c5002902966258afb161a10a462b8c4d0096124431987fb024e203c06689fb065e141c276408f80561e3c62b87d10c0229b2015c08f033e00ac44f80a500b6247423780d785b211a2052cc55011e00ac5008a030686314c25a8c4b00de0b8c46480af189a302c56b889f0fde174c06885e30d6a0724212408f913e0294427811100de315c04780a5109e315448d84ad0056227c6258aef01ae053439482e3017603842b380f30056315c09f80a481e72e34225874b04aa04243598bc108fa1dd40d682ed15e623aa052cc4d18aa023c256889f0056280450183430222312c03782e3119202ec06b830914ca27b41608a0715de120c62b83c91436298453380f317820d340cd81af0b6e2e3c3d682550f5206e405241af85e6004c50740f3895a227423281a3159618fc4d240a58086075a047c89f0056280450183430222315c62a802918960f2403782e3061203840a9851f03621acc1a682f301e602e432c808f0e561d0c42b80a505cd03ce44f802b1402280c1a1811101e6246c0d8834d03362f045dd86b318ae3154625802905c60384037830902a6147c0d781ff0bc62d5c247847d021208bc00281ad0086070c17841ff98ae180414b41c383fe0c620d8c89f0056280450183430222315c07986010e3d06be015813f913e180462a80291402280c1a18111189601bc171830901c2054c28f871f0d6607240e184ff04021272088c05b15d903ce62580f314b2314a079c02b0b7e406c4f690b920ba31547058aa91cfe06744d78c4d0ec60f8454985b1088a3f9c7fc8ee31dd60b6c74980339c162aa40ce89af07c22a4c2d8882f0cde0fac7758c5709aa312c30c8df7211e1944568867d09f21a1c4af882111aa25d48099001027e3e7c766864e805700ac56b80a08057227c019891b109e00ac02d8a44805700cc62b889f189600ac0798c550222312c171889f055a315c62a856717c61d644bd84ed066e314a088c3c1024a31544278c5700de18045c6874b04aa1acc24740f380560aac62b8601006603cc25b8a6d09d21e4c44540f380de00cc625802b035e315c3008c55113e213c156872905c62e343a582550d662b54092842309e500ce037889f01e6016c48e8c57189a00cc0d8846f113e03bc25681c90f0611b418382e30d0219dc5a0887909fe111c1a686b5065e04420d8c89f00b62474237839081e7315401980f318ae11cc3d0414998ae2c345c7832304aa1dd2079cc4d039203ca092c31b100a2cc409240f381e612d462940f398ae406c0a484451fce13547058aa91cfe06744d78c4b0c3237dc1f985b107c200cc417866f189a1d8c037908f1ff22b0477185bf1dd6187c1f581b110362ba4193867d14a2064c09f86872002404c4ba869101e506c603781491c162aa473f819d135e312c30c8df707e616c4417866f15823b8c77585bf0c3e0fac80d84451fce315c26a8c4d0ec6423c7fc8e930ca22b4433e84f90d0e06c40cc8565217241744af882111aa25d4809900115be06245588f95043e3ea20d8cc4b189a053462b86b505c613fa079d0b901e505266258149095a01bc06b814d189a089462b889f17c61d644bd84f3036105260a484b7153d052662681c9189601bc0a48aa70299052662b889f17c61d644bd84f3036100ce62a802b04ae12b462b80330782286c44f8c4d039201bc07782e3029213fc017823f0d6a170c11486550c8a2cf2019c89f189a072462b8be312f61d64279802b04ae313462b889f17c61d6407784ad078200cc35a806f05c613fa12bc91d113e016c23783908333008400f8130832306140c389d881ff06440cc89d8805700ac56b80a08057312c07f80d700de12b444f8c5518ae095c39480b505c6159c14e802b18ae227c5f1897b0eb213b419b8c5280570f0424188030c0208a4015848f0bc60a5a14ec0d700de0b8c0708c5518ae159c256889f029a0a7444f8c5717c625ec3ac84ed066e314a14ec4830c0208a417681a305320a5a12bcc4d0392312c03780ff18ae035c256814d113e315412b8c57189603fc06b806f095a053444f8c5517c625ec3ac81d5158d095e1e0848304ae06c2127c5e314d508a61e08256844b315c06b889f17c625ec3ac84f3049e072c3958567045208943a4424f895a035c05a8a65049e08a43ba4257887e289c2ef41d58676314a0d8cc4d0d6a01bc17184fe81ff03fc0d8878f081506c607f81b10392067c62641b181fe227c62a8c4b00de315c30081b1061a06bc56c8b8d0d66095424784f313de076c0ef86cd041e28220d8c0ff03923132045c99f0bd22ae43788a9b0f9a2e240458917070903fe07f878f0fa217a207fc8a9113e03fc62a8029109e312c0378c570c0206bc56c8b8d0d662b945718255119a123c56d831b09e61ca44f784230d9a04920d7c89f17c617b42268ae3156903fe45481d518ae312c626889f18aa01bc06a82e3080e13fc0708153047e0bb418d82a518ae3134037908f2036382c625861921723a4c6fb8667061e12644d78e7f07e616c4417866f0ec6192c16d83eb03aa) (q (ReplayFast.packedGroup 6 0x102c57d88a7024d04f6629802b1896296409c84e5020603cc3c78ad7113e2ae40668b8916fe2d3209ccc53005605dc62a410995ae120c1e08c530056227c23484ab166625a449b8c550c7e177c09f876519020b7443a410390aa214c629802b08d222a40bb8c5481f72b5c2e98b9b113e2f8c20189ed0f1e03cc52b8ab915362e2427540bf967a1f82019c6db14a500ae019819f00662bd462a803318a600ac05f84b500da315c44f87830052180423c8b4101b502fe629806d00660b8c25a8c4b119202bc05f8c570bb6213c015889f00521804070851f01f6315c19b85db084615743598ad881f72e3456c80390d662b942478125119a1b8423440db8a52222a06bc0db18ad02fe171806d18ae227c5f180d717c612d40368c57066e227c46480af111a038428f80be81af312c08180d701f5040e3c186ba81b7134430b40d798ae19e40368c55078212a419b85db10b203c4103840313f613d41d287e71332068c51b40bf8bda28c435984868067227c05f80db128200cc4f8885501ae22a206dcc5500661e0c05f8c4d18a60424019802b0b7a02ec17184a9111a01b443c8273039214a44cf8a891816057c56b889f0fde040c48580db0ba5040e44f8b411816057c56b87ef064226ec48e8aed01ae1b3c0818343114223e446281bb0c45036e2f1839d08c2036a085c7f30a45042601981091282162416c81811402252a084cc55017e00cc629888d096a01b423c8261005631340e4878318162b5c626889f10b614a44cf8a890de2025c1c88853105627144498943137a23ec0cb88c106da138c4aa408b80da0b8c0a2808a817f00cc62980bf0952315c626889f0f0607241e0810915c61624036888d05c62c0c23c84570e8a2d044b6410998aa313462b889f0782072425485db00da286c045854505c613fc32a8645009e11243df40bf98aa00cc44f878318a600ac05f8ae30b1201b425a888d08f22d04294834c817f00cc62b8c53189a00ac44f80bf128227c416c8855012d02fe44f81c9066e176c03684b50c020fec44682e302e221e424485290722226448583c9137a234c3f3854108a5022e2ed8805011500ce62a803302be312c629889f15ae302c4dd87ef141222344cf8c4d0582072403684b505c61ee435a8761084a0654047c5e30f922de2045c4b514361512019cc530066022c4a0889f078231342548c57066e176c03682e3011d022e62b8c4d00da0b8c09e403398aa312c629806d111a12d417187b918ae0cdc2ed839b189a0b040e4889f15f6147c019894101161acc21087750aba11f43cf876913de1954597863d07620ecc05d8afe8117315c019878f019a250462985db189601b444684b505c61ee462682c10392180404587a1113e02fc25a8c4b0582223419b885310aa023c2278469041e1bdc01387c3027204b205fc149164a03cc55c8769123e2dfc26189bb0fde2822019cc4b18a63134036888d096a0b8c3dc905d2172022c2228fe70b7e3b8c73f83471bee0f4c4d786bd0c32406c3b18ff91c160fcc775861f1d2600ca047c921091206b4316408b97c6315c44f89ed0eb225ec563877502d500ae045891d113e016c015877718a6223404789f103c602fc626846f07de01bc22f836302160d340848c54821700ac045891d113e016c23789f110a602fc6268c5300de0fbc04783370952176c1cd81e307f6315408584690ded042e1e08337095231343ff8933085212240288285042904261b08643052a113a047c91d113e016c23783908117022c57a802a811731340e48c550116042c047889f15ae31346058c4b09060f043b287ef141204243b08b0d137a214c42a8469115104fe62682c10782120c3b28afb024e267c62681a1047e2c341278236824f2d54176410b82be023a053cc4d0d820852047c08b0056315c047891b109e2e34225869516e1023e0478c54814b314c2ed8ae6811f022c0478c4d113e042c0158c4b0116023c24183c118ae3134037889f10a6073c42a844b021202941a680a701361aaa085c1c9189a312c160848307821d9462b806f15f6147c08586b30896052419a809518a60df42ed847c8217120c1e0876518ae2bec28f8c4d0bba2e3c5868761101e0cd4197804f012a2cac276803f0a0e082a053cafb09060f04626883d09ba08fc0ca8b0d07f6071427f810b0b6a176405340a598ae2c840524109989a0b0462540a5989a2bec3b28a09101e1ad40ca83fb0f92201a047c89f189a312c037808b0582315c5f189ed0eb225ec27981d50ed2314c22f846b0f29022e0158af518aa00ac052808b011e312c56b899f15721bc45c48c4d15ae26f41e4889f058213943c78c0b081618dc3f78afb161a034421482ed12fa2a6c5a640f3913e14da066ca9b14f5022e04780a500562b5c272878f113e022a052c08f10a6215423488a8811f31546258c57113e00ac0478a0114060d0c06a878f081625042df8c4d058227b42228fe7079237dc73f83d30ec6406c8478ff909aa02943598ae51782262c82e90b902923a4c5398c531f560ea40bb8a931dc60f5c775861f075e13e4343895f104223544ba9013200203346268c4b00960744189840d08a903367ca883515be04c4578876504461f1430740a59896227c0158c4d011e2804501834305821e3c2058c5709aa2c9448f80d50c6e16fc4f684451fce) (ReplayFast.packedGroup 6 0x176c0e4854509fe0ff40028247165e0bc416984df0c1900ae4d5855a80232a943f583a0801f312c371810a801300ac00786cb18aa315c62c8009101a003c01580291236227c35980a11406280423488770dd21bec179852105de179405a838718a5002662680110582315c62c889f12d200ac033800f0d66078420c8c0b014218fc5ee8c551376280c5008a090052337c1708afb0ec210a44078099116e123424184930a16210c1088737021a091412085e50156033c6298261115a04d46318009011500466258c5718b2003c35980a114021624015800f18aa136401482e3005607846298387096a02bc05a85f10b81003e62a802b0022003c629408b913e25a40728ad701e60572019c5a90c7a124c162401180222bd4019408198ae1d94356820f02da035a019c03318aa00ac62b802903c20b8c62987a108ae26841c3403380222bd40198c5280b73154051880e808719542eb403385c6004462c802b18aa00cc02d8c0b123600a40f085d50a9a27ac5ac84b5070e01b422d894d1302104405d80b5000a0cac23b81731216010c299839b0102021c06288dd171e1b92019c01118b2203444f808b0536016c62a8029005600cc62989a903c212d40ab85c0806700cc629408b8f221e4c43b84c6806700cc0158c590022022c153829b051e016c62a80290baa07844f5813d11c22d6425a806d129a10442e0832b0b1617c41cd80810189022e4068c0b1236227c4a08b25109a11a426383dd06de1d4446286ce80673164019801080b7312c0088c59101a31540158783133e022c0b08c5518b2227c008880d1896267c02d8a2b012e246c24d809b108e034a045c15f0116314a069cc4b0f06213c376405b8f06227c5018a0108d21bec02d884d11e9025e0158c550b5a312c0088c59101a267c629808b98b2227c0158253109e025c088877e8067227c4278571022200ca008c02b0116315462680d303c2040c62b884105822bec1708c59113e0564629894118aa00a4008829502ae315c19b836b18aa15342e784290b5a1c5450788b503520f1c1c54159989a034c01581e118aa040c62b85cf02d6267c04582c115f6019c2d6802905c605bc09e8715035206bc6294157896a01b43dc410398b205ac0158c4d133e3154045806702c20564081815682b300ac0f08c55005231342d680d305c6022c46e8c530baa06bc036808706b5034e62a80d30056316415381e101160b8462682c115f6227c014815912820044629415981a6315c01581e118aa31342d6899f054e190c62c829b01160b0457d82e100ce227c01488e102b200ac62a8c4d0116034c62b81e102d6267c1608afb02dd056609e825b043201e418d832f13de1b341e4859f0e21004662b86430b9e153400883c70c72024405d856f0e2a27bc59740d3805631640b580d318aa022c626806702c2267c0818157913e039456b824b09ca03cc4b28bdd1699034e01586750cfe0a9c14d81e118aa022c01488e118a6315462685ad0a9a27ac03680d302ae0564506818f058e253a09ec579027a0d5a045c16b005631340f08c4b0116315c2e7899f02e205be62c802b00ce31542d6889f15122abc01d826f0f120f241a18a1b12b604443bf807913de05ba045c16b0056313462c8c0b1896227c0f08ad7137606040cd808b18a5066e625819b0361060662c89410b120b640c08a01129506c617183ef18b205ac0158c4d18aa16b40148529012e0bdc62981af878a068605a838683373154015829b18b2312c48e8c4d00ce00a42cf88a91406280439781e1133e2a243c48c5309ea27d403885c082d700ac62a8c4d0b5a094c62941618056058432d8c5282c300ac626806718b2227c4b48c5713da314c4ac87a082bf16ac5c785ad037d057644f899f068603344b28b4c829b156c249848d1355052611a873a828b0bb41978884827f06a4192410f821e2ba209eca8b0f1104e65748188805700ac62c4127971a1b5c14541098ed6279424b4103953629f453840bf9ff202fa042c3b7010903de25b84a901ed03f62858501150502fe35780bf200103ee7fc84450d0d02fe07e893081532d2c2c28b490ada2bc434f40779dc61ccc555816115ee062c245405f80be13fa015c077189a00ac4278c53015222344ea8608815301dc626891b0056213c6298c4b164a296203bc1c9027e04e401580fb05d204241e08c530952040c48e889f114e04f429e81270852084c62b89ef133a191c32b833115ae14ec5ee8bd918aa01dc3bb89f10152251449e85d30bc62e6c05f859308a201ac3f082ff05ce12040d388ce827f04e401582e902120f0462984a9113e214c42a88a7027a14f462b8ad7095502fe2f18b9b173a00dc05f859280ef12a4036807710f6057415041398212314c0158019027e04e409e83a2827f00ac6298019021204f462b885510a611a44544139960e178c2e9410981f600ac6298109111a2754304410981f6214c42a80968207314c015889f03920b744538139027a315c56b810318a600ac0e4884f05ba229c09c813d18ae215442981088207040c62a413d8952176c19b83f08273314c0158a5901f6275407d8c5300562964429885515f1040e2e985e3160e040c16e88a68207120c1e0826b024e27bc29d876481f704e46258c5318aa040c015813d09060f0452c82c10f1e0ba407d819f0eca))) (q (ReplayFast.packedGroup 6 0x3fe452a89f9144208a42d981db03720ea204bc0a11f2a00147868e7d068e3b8c2df816107ce316444b8c530fca423c24183c10952267c0ee84451fce038c626814515b2266c7fc8e9310a2212c2f1813d08d21dd462b8229026206fc4d786bd1566217c27c86871f563b3404b41ed8b7e3b8c7ca8ed715d23e740c4868d0b6628845268fed12f225d41fc869702ba08840a3858f210e288c82e41e9890607745a28b4302122c6419a88f90c7e26220a2cc59181a05120efc84b0875028662c81df15ae315c0508be318a612a40068353066e176c3ba88970fea07a462c889709e627bc51841e98f2e078c3ca89ed0eb1078e62b83db07021d6409f40a198b2077c56b848503ba314c25483530141077e6268c5303be316444b844883bf0d4c254848503ba1f94050813d10a2269c5c689d28143315c19b85db0eea1e5c2b2821e812f3f9c0028f0d01b21af4559883515be315c26a906f18b2225c22285c50dee1b14606905d012e3fe418b87251dae0f9457486971f3a05747d98221155602840a341dd87821d920a2c14518b1076e07182e300da12bc56a41d585c6115a0cec9ff13fa1d7438f414984ba181a0a2c9f90b89049e62c80950291048e18e8c54817b31644fc8ad708e9019e0ef8cad03b6078c0f08c4d18b22e344cf8ad916e6274c62a85e318ae1dd46298337112e02f45f189ed15021fd43ac880106ca13cc03383990736333409389df0e6a0e043ca834d0f362c4a05ecc59189a2e340f1899f03c2274c62985ef112e2dcc2f18c550eea315c56c8ae50072077c65681db1cfa083c05e8123140627e42348bc101c21e34396814505f61d942488a8b024a183a0a2cc4d18b2078c0f08ad915ca39f45c6899f13a600e45b985e318aa1dd46298c57017a048c65681df03b6083c4fc80e114061cb45e0889700de315c19b84b50f8e1f3c1cd8b2f08fa08cc02b8772824f10444f54125824e1f143e6822281c3315c19b84210eea035425a815700da03844f5839b028a0bb40ce83b30caa18f44314123a0363eac00281df03b6083c2228fe70bde315c0f08c5918aa1354837905d15ca267c8478cad068e3c344e58df707a626bc1b986bd15660ebc27c80b503a23fe4343895f0d2e057411081470b1e421c51189750e4a03f45748ecd1dad02d662c889718ae03540ab80e1070e02d409240bd83be076c1078337079612a424188570eca025405e833500c60e6c0288055077e048a092c0e1024a0bb20e8c78d132502be34380ae839f0fdc1f2818082e705740b941cd828e08820b6ca23210e163c346895d12be41840b6907309dd072e06f836b12e5071e0df8ed68387205c22c41bf862e0934171815683773eac34183af01fe2acc2a386bd062e26ba0dcc03d1bed06ce4a38aa103d106be12485130851048e4e4812283571f143e688f0833706bc1e941558e8a21ba0a9d08f0b1d04a63bc886481e724fc4a38c6481bb0bdc0d480cf85321cb2063ca211499019e113822b0aa50016004800500cd02be4af819a81433fb455d408b81423132002c0050012022a042c2ed00c60212045cc59113e1252014c5db07f500160a98c4d18aa002462b80050f1e02bc35984cb19ba13442678c5913f2227c1de85c501162f744f781ab18a6176c2aa899f123200f45a7832d10220da401480cf05da1ad406381950a0208440e7842701e62ae4164849e815f314c2f780ae805303742078028815f00140048c5913f21e3c045c89f181a25043ab883912fe23b45718ae5118a22fc04588550e0101f623d8f9c8053026403e8128800b002400286b318b227e441c4005800a02cc004400598a6001425a815509e900160a98c4d18a6316462b800900520014138402998aa00a44cf8c59001227e405788a50f261e441a68838815f314c62c889f001227e462b8153189a31540dd80af13de1b340d981b88377007435f41b980da315c2ed83fb0f3d06ce62a8519193e07b40f783570b5e147c04a8291039506c635a88e905d9054e57a8c5902a6002444f849482231d7c088415398a6315401482e302ae0b8c62a802901c2054c0048c5918aa314c03682e3113e0a240d880ae833f1dd4407417382e608820a9c84f15b20b8c359819f18aa00a40048c5300da0e5425a815502a6232421680ae836312d421688c8835f1c5c18b419d98ae147c1cd855903460bb451b88ca82ff1a6c0bf419b8e4a066a087cadf071a03fc087411182220bc20cdc69712ea05745118221210e05ca0c0c697144605fe0ae908707be05ce2c7814682df403c1f6416d89ee1a620b5c8d50d31058641786708017002c338415f905e19ba0aed0b90cc1056685c8664828f42e433141438286119a093c851024d05160a28c56806f07f45b34015806e005209ec57118b1010e2e58042826b06740a341118dca3132086c02116a9042e0f98c4e806719d4019402586d60092082c0e50b2d01061a88310801b0034020410382fe077207ec1b318a503961e983f2819f31341b48045160e120c0e382c10651031e35986c90d860f3c20040c59dae041205ac42d015f315c2ed81cc814730541a240a1863603f204bcb451686031a045c78715a5019e62c8c0d1271005611b8425035a0bbc40f400593e612bc139800901660b8c59c85bd0176072403685db113e0024606801508fe216c47b806d05c6) (q (ReplayFast.packedGroup 6 0x3e5417a8095171a1c7c1f3905d106e20540c1817d087e3a4c0dd84f91402129c37b841b13320c7c0d18551066a04c43b380630cba05fc14184bc81430f0424181dd18a612a462b8337004e337426784d10bb61acc1a98023043e048c3cb84010346013c4cc409798b21acc6068c550b8a132c4ff89fd0e3d01f60028f0d03122b7c5748199038d019e26885db0d921d144bb402798aa31640138ad7012e019c6268c5300fa280c5008349171a267c38f8b7b00ae0b7452c838900b60bcc035846913c2234203ec02718b22b5c60585c480b7280450189f70f4605ec0d380ce80af316456b8a03189a28041a4899f171a2dec5ce8b3512ca0c1444b8c0b12c604f420f87ef0dbe0344029872d0f1a0334079841d18ca1c9c29a88ef11060e0a029cb590291011e1e484910246015c1aa85ab008e014a02bcc59140628041a48ad715b1011e1d6804680a7316456b889718161fbc02d404198b22b5c60585c4804f316404b8c5718a6176c3ba8897004e2f8c4f6875909e6277c0a4402798b2314c2f7889718ae176c3ba8097189a014c00f82fb0292009c1e48a0314021d941a484911516267c0208ae517820d343c687fd024a1cb2020c09700a6316401383c90eca12446268b8d1f2a12342498a8b13f23fe45008a0318a6315c2ed8775003e052422182fb1f563f9c2f78897203639f402089ef0caa013c45b905d063e0eac2b9842b0ca63a4c0d689d902aa11f47528ea704a21c4a020cc57066e0c9440480a0804f00146298c570bb61dd4029801f029202647d584451fce39f41a385ef0b7e3b8c0b08c59112e1354837809720363134786804115c62b9482e878d001a3e545c68305133e272c2f480cd121e0f9c29588111bee2a847fc876507a60f0c4d786bd15660ebc27c868712be1a5c013851d03520c944f7875917b2255c03e8e9302a9009e73e8df707a62a84221844518ae176c3ba83370bde009c73e8347135e1af45598835189a31641828b8d20ba225c62b84d520de27bc3ac8bd900fa2b7c39289751446421c0ac8221028e16940f2906112ba3b340628ffc804f0c940d4820f00d6009a020c00518a6315c2ed877500a6007c0a4844301323eac2228fe71cfa0d1c2f785bf1dc6058462c8897066e108426a906f012e406c6268f0d028a010437b86c51ff23e54192855d20ba267c1f381a90a56204454488bd07fe37dc1e183c7041e143c1e9851d00d626bc35e8ab3075e20d427c868712be1a5c06e8561006617c411c826306fe19fc08384a300ad0376847815d1d2608841d48147021e1c6203ecc4d1f821a4c57889b3083a03cc10d400d8132316444b8c57001a124411a87650eb204fc1074057857e1ab2013c66b0862009c038812a80a73eac7f38c5918a617bc44b8c570bb61dd404b901b00ce39f4626813100fa0f244fc8a0314023fe41a480e109923e540298ae517824174396806f1d26055408481c116161d32029ce7d012e314c03e8c59112e014c279831b009e09a2029cc59012e315c62985db0eea39f403e89f9140231345018349133e1c7c019854d171a2dec1e480e1066e108403382ed00c606e428e81a901ae037411b856105ca0b54387805300ae09240e141b998ae314c2ed8775000a316404b901b0bde39f403e89f91ff213242228fe71f5604c41a385bf1dc605847868f9507ce1a0c27c8687037239f41a38e93037d06e64d786bd156620d456f872512ea111462b84d520de0014786905d12be1a5c511908702b208840a385a503ca41844ae8ffd1fda2aac7d98f9d15d23b3476b415598ae13548378445068e16fc7718161000a3c341f3868309f21a1c4af8697062e26bc35e8ab3106a2b7c39289751446421c0ac8221028e16940f2906112ba3ff47f68aab1f663e745748ecd1dad038662b85db05c6038203ecc570bb61dd40988fab088a3f9c1a385ef0b7e3b8c0b084d520de316480d80051e1a05547ca899f07ce1a0c27c807d15c62b944e5905d1bee0f4c4d786bd156620d456f868d12be1a5c05a81d11ff21c944ba8a23210e056411081470b4a0794830895d1ffa3fb45558fb31f3a2ba47668ed680fb315c2ed877502620d1c2f785bf1dc605840028f0d07ce1a0c27c899f088a316444b84d520de406c0a286f71ff213cc82e86870292257c2958697151237dc1e989af0d7a2acc41a8adf0e4a25d4511908702b208840a385a503ca41844ae8ffd1fda2aac03e8fb2816b315c2ed87750292035405a41558992315a05ac2e309e602d421183868293035420882608083010462c889718ae1bdc09383250352008a050c9dd0ff9025e62c809701422b5c35884488143025c62987f518b2225c62b85db0eea0cdc2548be3189a02845c689ed133e1d64192855d03522c8c1be839b05ea0f644f38a750dbe0efc3844097800a038c0338c4d18b2314c04b85ef07122d7c0a48154812f00146298483014207747f38f9500ce39f41a38c591e1a3b8c2df816107ce025c56b8c5720de41742ed877502623eac15484f9006211cc0bf403198ae176c3ba83370952120c0ee803108be147c176833500d6035c18d809503b105fe74985db09aa316444b85bf1dc600143f2908f0952120c2228fe71cfa0d1c6268f0d1d9a07a406c83170d7a3b5c5598ae903123e743468fb315563fb44bc83e502fe288c1fb8ffd0d4a) (ReplayFast.packedGroup 6 0xf9c5bc8fab067a178c4d7800d00a5007e629802318b2001c56b8057133e302c2e28a011406225c4dd85fb0c7e282416081c90096124411a80a7012a011c38f8a4f05e604f200ccc59112e001c56b8c0b1376015c2fd863f1412314c01185c50582072424187e514ce1d943608a0314021c7c3b481950f922de42f18b58801b1af40058ab30d0620d427c8adf008241b40e28577165223f4444400b9f7e3f040c880ff0d26276c07986d0800f31546298c57000e1fd462c8897001626640d184490d662b8c57284f302921cd43c689e7131603dc4df82f318ae26640d186b3066e13b462c8ae50352176c1c08b23140a2b1c36f8a81016e02943cd814a8017001c62c889713de28c2003cc5518a6006400e801f0292005c62b83370bb6008c1608c59133e002c3598ae315ca10843c680210caa003484785ad006600c41e484690eca0bcc246860f135619cc03880ab00e61e8c0c78a5d05aa001a018c02318a6006400b801d01320cd44cf8c5900162b9400f814915c61e34010800d211e00cc62b86550bb60b044e5881100ba03540404021803a007c0a4844318ae0cdc62c89990352006c1e487651012183a006cc530032007400f814918b2002c571801701320cd4572878d133e074462b800d07921d9430784b71435003600c8017003a026419a8c530046001400f814918b2002c5718ae5133e074482e86b32036315c26a8fab1fce41bc2df8ee30ec63c3400689cb1f2a37dc3338ecd02c203641f386bd15660ebc27c804101fa2ba444a8ed68017314c0118019003a267c00f814918ae3164005854d0042314c62b83370bb6002c26584210066008c2d68019002e007404c8335133e007c0a4844318b2225c16081c913de195437b89fb009e26ec5018a01046a22dc45e8765063e12344d58031063e315c26580230b5a267c16081c918b22e341cf8a9908d2085c2158517120d00c641482150422035c447803f1532065c3d181ad16c20be405586730ff900864cc81a90036244405588ac8017006400e814518a6007c0a48c57066e316444b8029003200740a28c530046267c00f81490886315c19b85db058210840108c5318ae0cdc2ed84210b7e3b8c749800b211e008c00c8017003a026419a899f203613542228fe720de316444b8005058207243b18f0d13de195437b89fb009e26ec5018a01046a067c38f8f950926123473f833d07ce26ac1a389af042a1af408f8ab31bee0ebc76683a909f207b2010c99909da06a42b0801b07921d9421c862f153a124c24684b3135600843894029802e007404c8335133e110c01182c10392316426784d10a3a006c1e48a0314021d9438f8493091a00a43228655009e26ac45b85010a160842014c4390c5e2614266812d007e1b22010c70f000d006e00b801d01320cd4408852b0eca2a24067401998aa314c00d8021203600640188c5713de26640d1813109aa3eac7f3906f0b7e3b8c0028f0d0aca13cc10f84cb1f2a423c749800b07ce0aa427c8fe720ba01047668adf072e00a2018cc5718a6008c2ed81c90a8900a646388348037314c0368c530046315c19b85db039200a43598775084200c400d84f30f3e22d432a863d07620ecc4d5870f09fd00c66298c570bb6008c0e485448053314c011899f18ae0cdc2ed8c59112e0b040e485c50fde280c50080d10d6a00c40148c5680631d84176871f008a16b401984cb010a10843da85db05ca0b54387871306010086629802318ae316444b82c10392038c2418369104a0f044cf8021078212a462b83cb06d2120c19b85db13de1f9c4cc843f0352068c17382ed012a01140318031025d008601086b30d9217ec2e282f5012a106c500871f011500c602a80b68043315c2ed877500410066629802318ae316444b8c0d028a00643598ae315ca00844cf89f903a202d2010cc57066e00c4010838f00c622d2064c2e31671008662a8c5707960da424185db0582072405b8021048601141db83bb00aa259c04a82e70352063c2ac823d124a158c2da870e8043315462b851f05da1e7c2ac80c90d9a06a41e481148033176c00c802100da072417181b0819f017410740c582d6209a02fc24300bd02be1a38ecd01b1028682e804080bf0b8c02f4097971a31645b885c51096067203ec6891081019e19e8ecd1dad01067fc8445015d009e8378c5718aa417426a81808047010401180270d66316402bcbe3112e302c20140418046313402089a7027901060028c4d0046314c02b838905ba009c3598b8d102a019c2cc8595106628cc0468c5509ae00cc2f2851d0c6a072c158811d022e13741e4804080cf2b64428813c80af314c62c80270d66008c60585c5189a280c5008c550e3e21ac3f280568047315462c8023004e1acc44b84488047314c0bb80672036009c62b84d1099e1474265908f09aa314c83786b3028a3fe40118f9520ba3eac7498e7d068e3b8c2df8161000a3c341f384451fce01f476680d880fb1af455983af106a13e4343895f0d2e057411081470b1e421c51189750e4a3b3403e4023804e1acc62c8c57099e13442658c53189a008c17a812714020d2456c4067933e314c0bb8fab09063f9c002802718ae1344267851d0996314c83786b31cfa0d1c6268c591e1a3b8c2df889702c2019c62b8027189a025a033c337095207741e080a100ce)))) (q (q (ReplayFast.packedGroup 6 0x31640e4889713da2f8c2248987009e28c425a84c10d66315c4f782f315d60cdc2ed83250676078c15b8a050ade0874116821500a202da068cfe715be033203fcdf507521d8c786807f1441033e62784f500da0b8c0e485db09fe05d42a281f103f226d2066cc5720de13540204021831200840728ae8818f0f1c1e6400b8016312a062c7a9040606f4178400b8e72002a042cc4b0dce24b437a8084817f0b8c42b82af08ae258205ac48105861dc2058c8971816197c3ce40a99896313449686e71512025439f89b70151017e0e4805e815f3fe4222834a815703c43bc86088153313441886e7171a04ea053cc4d06921bb2052c94d0f961f4c38e4099989e03bc1718280812b312c39884be80ef4174222868712be1c944ba8a230d363e547ce8ee318aa3f9c6fa8c4b1f563ecc03b8fed0c523ff408c816d07ea41fc84080a90d45024662586e7125a1c2c12c80f104c1023e627806d05c61224469408b840a082441d896e810b0bc439c84a081031bd42b64073888a25e2038c4450d19019e45989ff0bed018e0638fec80c31d142ed83371359007e222868d003d01765c6851480b70ec44d54057933e2e344e440559896313449180d280a72e340ef8ad8809f1de44df4029a0fe42042a18a950b02058c014404d8656238a015cfab1f2a3e747d98e9318a637d462580770bce00aa025c08f084900ee544826f133e00ec38f404785c6039c0d040458a22030c238403f8d361e640b9403393da272a018c17b02f21e042dd40198f020062015ca4d1556059c326401b9ff23fb405f801a805305946314023866e286c3cd8061116900867108e1f12a21fb417e401fa0ba3154836897514460fe434d815d07be051c2c7879920c211144ae400da0ba315462b906d0ad6003200dcffd039d00663be84c6802f421c062400b8fae104a003cc5913f22842002cc55000e3164629800515ae05da002cc59000a27b45f1873a800b314c0038c59000a2b5c0bb400598a6001c002800b029e008c16e82c1039231641c480b100320ae406f801b079222b400b87650cae191c2468493020228f200dc00718a605dc62c8c0b0b890066003800b18a6008c0a780b1133e0b740e48c5904ba006c1e488ad0eca195c32382770299002e629800718b2002c56b81768017035400540179402280c4cf8b8d0e3e0d2402d8b7a8017314c011899f000a001c16e82c10392316444b82b904ba097c0bb80bd002e00641e48a0314021c7c4538afb0ec210a419580d111c6002c21e84330c7618f42598275005500666298023000a001c16081c905ba0ae44588176802f1534488400da0e60312005c7f7009e0342003cc5518b2001c6058ad7112e008c16080570bf617144dd863f1402267c00f800d0132110c3b288bd116e0c7c18a80210016040428e82f7031e2b141058b8f034a26f2005c00718a6008c62c8ad700ae006400f800d0132225c60589bb0bf618fc22188bd116e0c7c0108e7f17b22f740028a09003a052400581b30eca124c24682fb017a3fe44cf844520ba3f9c16081c91e1a005c8368031007e09040228029015e1af4559901b1f2a001478685bf1dc639fc1a3816107ce217c27c868712be019c5748f9d03121c944ba8a23210e03140199072808b001440e403f804616b462985d5000e316456b80570032007c0068099112e302c4dd85fb0c7e110c45e88b7063e0084504801d029206cc4cf85c51402280c5ee82c103920854108804d139a2a640cb835f16c2040c562878d0ffa294c1c181aa8063005c836801f1f2a001478685bf1dc6001c629802318b22b5c02b8019001a026444b8c0b137617ec31f8443117a22dc18f80211cfe0d1c0b083e717b22f74504801d0292002c0d987650926123417d899f017a406c82e8fe705820724847833d135e1af4559885f09f200c4120803f0052010456f8fab106900fe002881c806331640038ad700ae3f9c00f8f95000a3c342df8ee3004600640068099112e302c4dd85fb0c7e110c45e88b7063e008473f834702c20f9c19e89af0d7a2acc42f84f9211e02f480d905d039220a483f80410312019c5744029863e41fc27d85030a1e145c25981410416192421a835f06ba02ec49f88ec802f001c629802318b22b5c02b8019003e003404c8897181626ec2fd863f088622f445b831f00420c543b28493091a0014504801d029217145008a03017a2f740e485db066e00a4265801704820914018873d0cfe26ac3228a9d028500a662983370bb6007c00280070046316456b80570032003404c8897181626ec2fd863f088622f445b831f00420c545ee8a09003a05243b28493091a02f42e28a01140607240148017048209140188156806741844ae8ffd1fda2aac7d58fb280630b94387821d0abd005e19b81b30886007400b899f0582085401f89cd15320d7c3e4818f05ce02ac04889850ce6153c3fe855b10560a4c4f44021971a0e7c09e400d803e3e54629802318b2001c56b80570032267c05e901b112e302c4dd85fb0c7e282482e8bdd17b23f9c2df8ee3000a0b040e48f0d0d6a0034629802318b2001c56b80570032267c60585c51402280c44b89bb0bf618fc5048bdd17b207244b18b8d0e3e0d242ea896516f6014c5ce878d019a1cb439380f3070623ba006ce7f15f61da41a38a95032a1aa40b087c9211e) (q (ReplayFast.packedGroup 6 0x1560038cb503ce314462580b900d205443d387df0a45009662a854d000e313c2ea81e100aa1d0c65a80f5004a01ac118835b04ee09aa02acc5900ba315c56b8c51000e312c4588a01140629a403e800718b2313c2ea868918aa017462b836703c22b5c4588a69181631444cf854d09520f046258a890ede1c0c04688a300da0b8c5ac817113022d1c159842903ee03b402c8b03086e1894058874d06720bc402a861b16b609ea03ecc4d125a029a02ec05d189d019e06382ba80ab06dc08d40079896001c02a8c51007200246274039933e28bc6298c4f18b2227c48e84af00da01fc62c8c4f00fa00e4606889f1046019c0e9834305c602cc39485d30176178c49081ad04fa23ac40f88c305ae14a446b826d096101fe42c8ae515c61d5417583430a520b5c48a407d98b22754132885310aa07aa01cc89f189a20c44278b8d007202cc3bd807d0db227fc0da407d913e313441886d90eba0b5c06d405580aa313c0038c5918a2227c24a800880ab313c625800718b2314400489f9155e313c0038c510012312c62c8c5318ae1e0c54489f90b72315403e8055000d01760368996800f001c628404f934614fa006c0bd148d001e6298c55001a010c6258007009e0034625833f0f0200c2027cc4b189a24b419f8c59028a2b8c053403198b20d340a24007989e0b8c62c8c0d112e0cfc4fc81c9000e0f741a6863f006212d40778b63056e2ce409b8681017a033c62b404398b200f46254011807a3162006c00d18a5003e62580110a461b8c054400d98aa00340078c4d00fe013c62580b918b2313c05585bd002e1534021404f98962a24626892d0dce02543bc89030fbe02e425a804f0a9a0b7c6278a5b00da25840a8404f98b23134182805d10622b5c5c68b9b0876013a03fc177189d003e0068c55013e003c2a680438666313a007cc5918aa003404f8e0b017212d416f807f2036010c6258a891e1a3e546fa8667211e267c007800d189602ac627400f802e26fc537818d1cfe0cf47f38c4f1d26146c83683a9135e07243b1806d1292057c549800f07ce16c4559885f09f2013445780ad0772062405080a99896148c37586a70ad61ce41218ac90829027e021807f013b3164605889718961de4544886510321f4c3de87cb0a461b7457c882b11e622fc462841480ff31540068c4f05ba072415b82bd05860b3462c851b00862b5c62580ab09522a2444b8c0b130e20644dd863f021a0ad405c80ef00da118c3408151015a2b2c20a8b0714161f842e4844118c5013e28485c48087003462a8177189d00867f38f951dc637d433385bf02c20f9c62583d3135e1af4559885f106a13e40688021019900366298c4f001a0b8c02781e1130201fc62782e303c226044a6809d0baa01b425a8c550df2010c2a6896108ba0abc09b81af018e1c6a03fc03f18ad013e0068e931bea39f41d48c4d1e1a3e5477186670b7e05841f38c4f033626bc35e8ab310be3164625908f0152008c7f38e0b008e13e409a8ae90312013c6058ad700a61712027d05d18aa315c06683370bb6406c1e589ad08e602fa01fcc4b189a24b4544899f171a1bd4011813d012221440884023989631343bc89030fba1f6c54486e7125a025462c8305171a0144053881315c628041bc85c510fa130a006cc4f18b2225c6258a8918aa072425a82e300da008c605800d1cfe12f40fa81fb0402239c15b80f101ce03ac48180170bca267c24e8a71014a056c35a832b019614e2006cc59112e008c605804f088a3fe47868df50cce313c749819b135e1af45598f950ec60ea45498ae91fce062439281c9007e027c80d897505c601b42ea817118aa02dc77185bf02c20f9c42f8f9d14a2064c07d905d07ca12d46258a89015e0034830862900fe1b4a00bcad70075003682e906d1446312c3cc800d20e6061437180170006056c43c80f10a4502be0528128813f1a245b1403f9e1a37d43338c4f1d26066c4d786bd15661d8c1d48a9315d23e5477185bf02c20f9c42f8f9d14a2064c07d802320ba316444b8c0b009e11147fc8fe703121c941f282e303923154847899f15ae26ec378808520da02bc80d89750082288c83f9081007e027c5a5906115e218a45558fab1f6502be62c8c0b15ae171444b89bb10322f64625885b1e1a37d43338c4f1d26066c4d786bd15661d8c1d48a9315d23e5477185bf02c20f9c42f8f9d14a2064c07d905d088a3fe40c4872507ca0b8c0e48a8918aa2d8c15b8a6908c619dc340807f059a0af47668a4d1fda3ff40578a230d3600fc0ae9061044205bc0a386a30b1e421c83f854302d204cc1ba87e11c1610540d987e2810b313c03682e3096a0724085805f0226170a027cc5913da2f8c56b85fc8047315462b80b7189e01b40e482e318ae13fc08585db096a3154625804f03f6015c47382b70f0a0f24011404fa11e313c03681c905c6315c27f805f0216315432184b50ec63c347ca8ee31bea199c2df816107ce3a4c0cd89af0d7a2acc42f8c4b1cfe0ea45498ae91f3a29440c9804f1fce12240c480c701a60f2c15b8745010a0b9a069d01b019a417205bcc4f00da072417184ff0c8612d42a6848912c2031c47385f10f4602160fb8900809f267c62b85db05c6316444b89ed17c6013c22487590d66272c2b780ef1671014662587790c4a2a244cf8084809f) (ReplayFast.packedGroup 6 0x42009c4b5013a0d02008c00b0002001c14f89d118ae31645af8c4f000e0004151806d06ee312c14984af017205443ef825d04be1d1454483c1189a19dc14f828718a2315405580550a461d0c375833110ba085421e852c8017313c0368001000e31646fa86671d26066c4d7815f1f2a3c341f3829f052600948478fe718a2312c13c8ab310be13e4005901b00362a244cf80111896314401280070016006c7fc8c5920363f9c6fa8667189e3a4c0cd89af02be3e5478683e704f22acc42f84f9211e1dbc3b18013013a2b5c60588b11c16014c4dd8e7f00ce0ea45498ae9031201da009c0250002001c0058c55189e1d8c6258c510036111425a901b1fce37d43338e93033626bc0af8f951e1a0f9c13c8ab310be13e4036829f05460a4c847876f18ae41bc085805f0bb60ff419b848909aa06b4009899f151204a407c87d30c59004e43c8545116a0ed402b8e7f07523b340f64011989a39f401184bd0dea02441d48c5520ba00fc58a8a9302720332005cc4f00da00040038c59053e0a8c149802518a21dbc62586770d0212bc0058c4d10622cec62b810b0bb607541fe81ad0026005c62c8c0d04ca0f443e7875d009e004200bc0c909ea03a401780c305d9004e62785db095e06bc063806080230d3404b400b895e00040038c59053e0a8c1498c4f18a21dbc6258a89133e004401e81450ff202f419f80c909ea1acc1a6863f18ae00bc36e800a802300042368463004a001c62a899f18962a2425786810cee313c0368c59053e0a1c151829318a21dbc0088c5710322b5c6058b5f116218fc2ef801314d208ec0258215035a0654375852300d6056c01682ec8027177c11f82430d6a2b2c3d74011989e01b4085805f0bb6023c50d833709fe19142a2805b11690006000800f989600946288c4f001200e2005cc5500f2147c5c7890515850006000800b189a313c62a8c59004a312c0bb8ad7001e313c0038001196a002c6268c51189612a403680b901de16f40a880ab0fbe240a007c0ab00750006000800b18b231446258145067e2b8c01b400198962a24012800b189a3144625892d0dce39f462a8f0d211e003c0058000801f406c04a802320ba00dc705817d027a3eac0104001989a3144625892d0dce313c04a8023006e011c0be8001027a215c62b81d500c1002e628800b001a3f9c7868f951bea199c6278e93033626bc0af83e7000e002c76687531566217c27c8ed7196a41743b181c918aa00946288c4b18b2216c8478ff902ee01b44f98a8920da003c6258a89096a02e4003825f04ba32d462781c901de1d140558055165a0f5442e80c104ee1db2007d01b133e02ac00b8a711cfe0ea41bd818900ba010400f800f1ffa2a847f68e0b0055002e62781c918b23144003876f1896002c60682e300da006c25780ef0022028c47b8c570bb60ff40eb81ad024219a2008cc4b1512004c00580111895004e7058c4f0016004c7f38f0d1f2a37d43338e93033626bc0af83e704f22acc42f84f918a216fc771905d0ec6009484780070ede267c76680691dae16cc5748a211f3a062452680711fda257c0398975092a009a00dc99f0085004e17181c918b23144003876f1896406c25780ef133e05143fc833f006202f401e82b30f4a1acc31f82f30dba1e0462b85bd167213d404580c5002601645c788808017312c5448fe71e1a3e546fa8667189e3a4c0cd89af02be0f9c13c8ab310be13e482e8c5518b200948478c51000e1dbc005818703161a9c0148c4f00da0b8c78686671d26066c4d7815f07ce09e4559885f09f23fe422286870b7e3b8c3b181c918b20f04077806705663b3476b8ae91f3a294400d86d3144216cc1d48e7f03f612f2014d01b1d9a3b5c5748189008203340338ad7181626ea005cc4f1ff23f9c7868f951bea199c749819b135e057c1f382791566217c27c8c510b7e3b8c82e876318aa3164012908f000e1dbc0318c4f05c63f9c7868f951bea199c749819b135e057c1f382791566217c27c8ff9088a1a1c82e876318aa00948478c5118960f0407787a51d9a3b5c5748f9d14a2019c0148c510b7e3b8c7ca8df518961de43128051001639fc35383a90b06006a014c3c100ce3c346278df50cce3a4c0cd89af04f22acc6288ecd1dae2ba47ca8f9d14a203bc012899f18aa02d425a8fe702be0f9c42f84f91ff2111434385bf1dc641743b181c9211e382c27a80c900d216cc5108a4d00362a5401485e102e1018e80d899f1d9a3b5c5748f9d031201740668ad7181602744dd8e0b010a01a400f85b300c63ff2034cdf518960ea41f180811cfd019e836808520dd00de6288c4b106231344968acf014d0096012803718a2312c4cf804398b227e44e58144806f315401b84b50a9a312c5448007196a097412f874312c217c40348042806f31546288007189e01b44a682e303c2021c26d8067007e316462a8c4f000e25340438067181615344b081e100da0b8c26d85d5096a1dbc01b80251896316462a8007129a021c0338c0b15121dbc3bc80a5098900de02388790be21e8c35a8ad712020cac3f78037074901ae62587790a461ec43dd881e80cf153462781e100da1754171823109b612d462b833700ce14e4221892880d31de402a405d9ff21114392404383ce1e8a012c0250086313c0f08098804b31440128009189d))) (q (q (ReplayFast.packedGroup 4 0xbb2001c001189a314c25a8c59000e302c56b889718aa1fbc18e89bb130e3f9c82e8df50cce39fc1e989af002e11147fc8f0d189619b43a98ab30cfa2c6c627806705c601b40e4807500063eac558838d133e01741f2801112ea406c1a985bd001a02ec0078b790bc60d6402280148007313400085b7000e312c0018a950e7223e4024824309a60b341334017802e316400389631896155c4c5813d18961de429f86db0f6e004a00bcc4d000231542db831d000e06cc625877918a600d462c8ad7130e225c6058c4f083226ec3f781c917ba005c2f18b9b074e05c45ac840506620cac21482ed041a102404d809315162af44aa4017989a31540038c59130e312c56b8c0b112e26ec3f78c4f133e07243bc8b79001e0274003400f8002169c007806480272a24291400f859a003a008ca2302d600440e6908702a50046847815c801f0b44000400d94d20062005c78111e9001e62b80010992313a000cc5300023144003876f189631640068c511896000462a800b000d0036224899f0065002e3fa84a918b22f8c627876f089220644f686b315c62b9462b8acf0bb60cdc3ac8a570eea154c2ae8087164619ac1be846b085d00060078c4f0002314400382a3053e01b400589d118ae004c003800b00020a7c4e88c5718b22d7c6268c51001a) (ReplayFast.packedGroup 3 0x175456b8897181626ec0f08add129a2d6413f853c801b31440038c591816225c518400b9896001c62c8557112e1de456b800d027a06cc4b18851083e1b6c00587dd0fb610143908b9b148100365ee85fe8013315418e8a63043e254c292400398a2000c00380bc8007000c0048c4e8007001c00180bc8017004c6254003800e000462580170006316409e8ad7112e302c09182f3134e214400589350fde314c4cd8c4f00de2e3c2f183a705c6011c19882e710ae020c14680890a4d000e00b8e0b0b7e3c340038df5189a39fc1e98c5915ae225c60585f718a612d47668003142a041438689510b8e3b8c16f804d0a36)) (q (ReplayFast.packedGroup 2 0x3c62880070006314c25a800106aa315462c8c0b189e225c2ea85ab15ae1fbc181833900da0b8c5a387a10c3a26ec2e2800d063a2b7462580350012007417d844300ea287403d820d0ef202c45a48a8b012614c417885230daa27da005cc4d0b82002c03a400f98a2314c62c8003096a00041aa8c4f000e) (ReplayFast.packedGroup 1 0x18a200040028c4e8003001c62880bd000e316460580010006314c1aa8c4f00da12d4628889703c20b8c62a831d15ae00344dd87ef0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008100800600000804000000000000004000000a000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008100800600000804000000000000004000000a000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008100800600000804000000000000004000000a000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 85, 87, 114, 174, 183, 205, 206, 219, 228, 235, 250] 0x40008100800600000804000000000000004000000a000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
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
    exact (j8.mp hpred)
