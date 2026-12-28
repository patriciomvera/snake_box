import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16224447889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf61cc3583b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x6b056)) (.fork (leaf 0x17a2c45688d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1161bf)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1d439863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023f470881)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xea1a432825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b6334658c3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xd619c31843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0x12b826))) (.fork (.fork (leaf 0x109147) (leaf 0x640a813024043084)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x87)) (.fork (leaf 0x1762b4558a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c698c7)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c456891) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c234467891)) (.fork (leaf 0x10a177) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1be35c4f897)) (leaf 0x1ea2d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc53897)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224446889) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23a472869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ae35469893)) (.fork (leaf 0x102a03) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x79072)) (.fork (leaf 0x1da2b44682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x202304588a1)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844f821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc217c2781f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238460881)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21a432849) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x109151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44a835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c434831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635c69853)) (.fork (leaf 0x12622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11718d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e440879)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5702e)) (.fork (leaf 0x1762bc5588b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x10a169) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1962ac45883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x10e1b1) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13a2540e815)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x11518f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17e2ec4f89b)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16e2cc53897)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee19c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1d439835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x73066)) (.fork (leaf 0x1da2c45688d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045f8b9)) (.fork (leaf 0xf61bc3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023846c8a1)) (.fork (leaf 0x115195) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a23346284d)) (.fork (leaf 0xea1cc31833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e460881)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622bc48831) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45788f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce324638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x106151) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xf21642a819) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xea1941a825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1c61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1942a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842e859) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x1762b45582b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e234467851)) (.fork (leaf 0x1021e43b869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10d18f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x14227c4e89b)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xc21642a819) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021f43685d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c6388f)) (.fork (leaf 0xea1cc2a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a631461883)) (.fork (leaf 0xd618c2582b) (leaf 0x124818))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xf61cc31853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x85)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c63897)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822c456891) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x104177) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452835) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da374668cb)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1722a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635c69853)) (.fork (leaf 0x18622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe61ac31823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f636c698cb)) (.fork (leaf 0x15e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52835) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45a8a9)) (.fork (leaf 0xe619c32863) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17a2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1181dd)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2d4568a5)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc59897)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x10e1d1)) (.fork (leaf 0x1f61ec3986b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1722844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d439855) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x72064)) (.fork (leaf 0x17a2c45682d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x118a2f)) (.fork (leaf 0xde1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f195) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0xf61d439833) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e478881)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4781f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c436851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c31823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c634c61883)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c4c859)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee1cc33863)) (.fork (leaf 0x1762dc59833) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842f851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1161ef)) (.fork (leaf 0x14227c4e899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19623445883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b448831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c234467851)) (.fork (leaf 0x10c177) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1da1b42682d) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ee35c5b897)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21642a849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16228448889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c23827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b6354698c3)) (.fork (leaf 0x104a07) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe21a432829) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1622b454831) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xc21742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e635c698c3)) (.fork (leaf 0x14622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1101a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d459835) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f22e45b839)) (.fork (leaf 0xd619c32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722644b889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5b036)) (.fork (leaf 0x1762bc5582b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1161b1) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e434859) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xea1541a815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1141dd)) (.fork (leaf 0x11718f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1f636c5d89b)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16e2cc4b837)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7506a)) (.fork (leaf 0x1da2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf61bc3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544a855)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15e27c4788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x107151) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21e42c855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043f879) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xe619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d8d3)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842c851) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x1762bc558a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e43b859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba1540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746689d)) (.fork (leaf 0x11018f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec4e89b)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a631c61883)) (.fork (leaf 0xf61ac2582b) (leaf 0x124898))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1c22844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1762dc59893) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822e45b899)) (.fork (leaf 0x10815f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xe618c29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7)) (.fork (leaf 0x15e2b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3646b897)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c456831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1a233c64851)) (.fork (leaf 0x106a0b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1942682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2f45a835) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61dc3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23bc678af)) (.fork (leaf 0x13e25c4781f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e636c698c3)) (.fork (leaf 0x14624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45a899)) (.fork (leaf 0xce19431843) (leaf 0xb4561234))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1422644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x6a054)) (.fork (leaf 0x1622b45288d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xf61b43584b) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91459d438385b62ed416a437b954e0d9e0fe8b3886cb20f41b0436392ae30744ad436192ce2584102435f8d162cca1aec44f06b7158c29943598ace2cea1abc68f16650d561b781f286a72cec2b18351814a0a3a1a7c115022e07da1a5c3ed07d607ca1a2c3c9079e07da19fcfdf1fdd0af615e8e56867b0af472a4337857a394a197c2bd1ca10cb615e8e4e84ab09546b5432b84aa35a2194c2551acd0c9e12a8d64864b09546b1425d84ba3572191c25d1ab50c8612e8d58862f09746ab431584ba3552135c26b1a7d0c3e1358d3c861309ac69d430384d634e2180c26b1a6d0bfe0058d2e85f70a2c66b42f985163352179c28b19a50bc61458cd085db09b465a428385063292174c28319450a161428c96854f0a1464a4265990e0a9c1328c7885c30a9c63a42cb966217ca163cb2d0ba90566595815880c32cbc03042c58d861b145aa42bf9686236453a8a48857b392c0008e4c857707e459c428d811e0212019c3a100660ea2143c75317be1d4213fccad195e027604e8b3e84f718d45a0426b9a66089469a425d9aa2354c0bacb3902ea2cea12ccd411726350a12bcd6d1ade06be0d78b3884ab357c1148d60819b19740668b3c81fb347c68e8cf1171633ca079cd0701e63422005c00b1a32341c684810d00160a241458d1901fa331c66b8ce900160a2c1368d1901fa346c67f8d0119e233cc6728cd505763312086ccdb1712337207ecd091a0e32f45bf8cbe80170af407e828b19b20a24665828719760a0c655810d04ae096412e826b04aa002c7f68feb1875002e0058c4884ab095462b426b84f6318212ec26b18dd096612e8c7e84af095c647410d84fe327207ec28b051209b4141828519da33bc66d8cdd19ae331c6648cbd197e32dc6528c9701fa099412c8c7718f231cc633810d18c903f66438c81190603f414642bd85160a241368d031a0a33c467982ab19d2335c66482bb996a32b45bc8cae855733cc6788cdb170a3372153c2a718c6088463242a784b2319a146c69b16690a2e6668227199d0a261368287197109b6144828b04da099412c8c891916320c63b8c7918e6319c0858c6485170a1464c42898506329a143c287050a09fc64d4287850632a2142cc910006324a141cc9f0446328213fc25704da323212bc25d04ae31f212ec26b04ba31b2135c27b04d6317a13dc27b04fe3fac7f48c3884ff002c623427b84aa3152136c25704ca31ea12bc25d04ae31aa12ec26b04ba3172135c26b04da3fa47f38c3684db002c622426b84aa314a132c25704b231a212bc25d04ae316a12ec25d04ca3f9c7f28c3484cb002c621425d84aa314212cc25718b2096412e8fe31fc230c212ec00b187d096612a8c4c84af095c12c8fe51fc630ca12cc00b1881095e6278255965e312a005cb2b187900260048bdd001509460048bdb0015093e0048bd90015092e0048bd7001508ee0048bcb0015001e0048bb9001500160028b65000d08a60028b63000d089e0028b61000d000e0028b5f000d00060008b5d000508960008b5b0005088e0008b59000508860008b57000508165988b2d16a107de5978b2b169d07d65968b31169907ce5958b2f169507c60058b23001107be0058b21001107b60058b1d001107ae58c800a83d32c5c00541e7962a002a0f0cb1300150766585800a83af2c2400541d5960e002a0e9caf30015074655f800a83872af400541c19572002a0dfcab7001506f6513800a8373288400541a5943e002a0d0c905000d0676481800683372404003419991fe001a0c6c8fd000d062e47d8006831323dc0034187918e002a0c2c8c50015060e391800683031c7c003417f8e36001a0bec715000d05ee389800682f31b8400141778dbe000a0b8c6dd000505ae323800682cb191400341618c86001a0afc641000d057631f800682ab18f400341518c76001a0a7c639000d05063078006827b1834003413b8c16001a09cc609000d04de3038006826b181400341338c06001a098c601000d049e2ff8006824b17f4003411b8b6e000a08cc5b50005043e2d98002821b16c4001410b8b5e000a084c0070b5a0012082c0070b560012080c0070b52001207fc0070b4e001207dc0070b4a001207cc0070b46001207bc0030b42000207ac0030b3a0002076c0030b360002074c0030b320002073c58d001103862ba800881bf145400440dd886e002206dc435001103661b2800481af0d8c00240d586c20012069c35d000903461ad800481730d6400240b78652000205ac327000102ce19180088163063400240af83160012056c189000902ae0c3800481530614002409b83060012046c181000902260be8004810704e40004081826e000203fc135000101f605c800480f702d400240798166001203ac0b1000901ce057800480e302b4002406f81560012036c0a9000901ae041800080d30204000406780fe0002032c07d0001016603d800080ab01e4000404b80ea0012024c071000900ce0378004806301b4002402f80ce0012016c065000900ae0188000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10162028b3e8b2f08a4393451d84460212071c0e3166503ae0758b32806b088401a41ff83fe2ce2238c4711685119e2338b42892b12545a2418f8452063a125c24b0a3907ee0fd8b3880ef000c03b44d989b22d1a269c4d3168d135e26b8b4689ab13545a34595844a1b92148c29116750a4e1498b3a852b0a5459d44db89b62d1a2c9ca49168516465258b428b1b29345a1458b84a22c422c1cac9169100260048b1a8af721dc59e457994862d0a29ac53516910b6616c8b3c8aef1aac59a45758d5e2cd22b9c6a5166915c63568b348adf1a9c59a456d90f22cf22b5c6a9166915164398b3c861321bc59e428580121652086c309021a349c6948d1f1a3a03f42a2810d1a4e03f468e8d1f1a521aec59a8d091a1a33dc1428cdb019a33722a2cb33023a2cd46838d0d19ee0a14179ccdb0cda3372086c54505e63424683810d05e6341c2b685450ad60a1467c8cdf05e2146413f82e9054e150c1708c7116d631ca2b6c2f31a0e15145998cf319ee15ac142410d99e233dc08682848ad7336c0618cdc8acf0c3416e45659dfe11b4780437386e60dd40f94557967206a40b682ba8aa32ce40b382070405153e22381f28223044459a45438a863212179c2f31a210f8e1f18fb28a970f8c7d8454585e6344a13fc27f1961146628c8cc08a033aec1e88ebc81a30e8406883a289a300140fb435b9c620954717431f9c06379c6ef43119d7625a475e40e5966603945c080e285ff220c43842f9954e14045a242ed82e61252040c3a916d20e9203fc08100fe0aea155c34107fd017e02f85ef16690a2e27f82888403080459c428989b22f0c268426d86b62d22135cb430682151c234425d967a067c17182d884b3141c0cb84dc84ab095412c831f167109664598b3484ab2cf41888b3a81e7104c59f40f19686110c2708468819f08842dd400b84b2151412a825d0506353c13582f905da002c1368289051634bc68e8d3119b60aac0788cdd19b6347c68e8cad195e033c33a8b3281e332d466480f319ba336c68f8d1d197a32fc0788693166903ce66b8cc519aa33ac67f80f31a290bb61768ce505fe03f467d42f985fe03f417c8cff1a2e002c698454584ae35e212ccd8d1b1615146bd82588a8b0a0c6a5832306560c3e12b8d7685070c3c2a282f31a2e0a0c17c8d008a8b34b41798d111a0e34246958d1f171a3472179c28319fa33ec155828584ca3382141c26505da339a132c2f30a8a152c14182850a8609922a5c27f1965151628c8cc28a87150c59a8c810bde320a2a1cc8100be320a29cce3d000e38fa29bce77000a39e2298ce8512323a1a23acf2d08ea3caa25cc4b916863e3454d8f8e89733e342418f8e87c70f8c7d784b91f590f8e5a183e28a5b3f3c1288fd085f73f5c0048fd885f30bb467582fb0a320a2466342ed85f214b413f82ec8a5b146466242579ada095c59e87351add14965a08e6911ea39aa147c28f1675146e59c820b00a20d9a28cccbd014e32fa28bcd1d1a3e1b5c368820483fb3ad47638ec91d763af47578bc71d4d07e62e1868681132ce40fc808903f91456102822703ed144e48b83b28a2317243aa450992d61422285c6190fe514264b8820489f72d0c0d0818d148d13de32585c30b7513d60ba80a7051d13ce274883f075513a6420884506c113961f083d703ed132e02183e107450a5e14b8b3a8993152c263c4b9168512fe29c8b48835f06bc39a8b3c89732b3c2a78b48896f2cd4354814f096b1ad410244b3845a08bc0f944b1875200cc5a1847108d2035c05581f6895b137c2738b5289571a3459944a996f609da251c29d029a09e224ec22f0109017e02f8b388937126c24e81f68943031406381f2893f117422d81f2829f2cd4354814f0d49125e5228b4289270a7c0fb449181320392247c6d30daa2d52245ca7714e629c453a82050d9a1b3c5aa44899ee629e47ba448784e62dd413b448389ca2d1a1c1cb3d0626064c1c14481940228445aa447f8f621eb45aa44798f5e1ed45aa4477922207d21f1c3e3167d11d65078b4088df222c438446d93a62734102446b96720dec2858465972e07fa231cda91b7d11866f982a31be9117e5a3844f09fa10d2229cb47089e13fc21a43fb93da0fea169c2d3167911465338c1d14d505c60bb817088832cd41898112887f1bb43724437968e13445e784d4886b13445a344339f3a092c7cf4431967a0c2c1da442f9ee63dd45408a83040909ee0898b34814f029c13d8b34885b3b5c77444279e6e08ec79c43f99f720fe2212cbc90a7510262218534830306041de83f087f7196c57e890d13bd0f061e08fc287f30f047e043f794e629c45aa43f58c9e1a221f8ca6916890b5659e82d5175a0b420bfc74f02fe1d320c0c18303021d2a1f4c54d046214e21f3cb390a0e0d9a1f2cf73093e3dd21f1cfad0aae3eba1e2c9cf16a90f067de824f1f7d0ede1db8b34877b05ec0be874a877721cc60a8878876f1a945fa86a6876b2cf412282d082e305c43a6420384062ce21d9c64f0763284c4ef43ab92c625945aa439992aa30844a943919666222c1c842d185a22cf20abc1570df22d0a053c0a716750e4e29b8b4887232ccc4f6865b0d0d0e3e1b6836903e50e36102836111ce256a1c5cb3902e613fc15d435586e20d521c4c17309190e1e59d8167052d0b6e11582da870b) (ReplayFast.packedGroup 6 0x8dc0f946bd814602ea358c05103f51abe37385948d5b00fc0fb412b9a3e3474095812f03ed1aae77b8f08810f021c28e46a99e123c5a353ce590686396a352c1ad05a113f627e84da876b0c341da41378e9a04dc3a946a19ed63dea079c0f303ed0e0e23a833d078214dc18783f906550bae59e82eb07051a7e6e88de68d371ecc3a5454f8a9e2d1a349c57517e215aa347c5cb0d6a12aa346cb350d6618a42bb468b969208e4344c54d0a691a163428b468d0f2d1c0d684348d0b06b42acc5070869131e2ac84c68d0704f409c85a28d0325d44b98b548cfb2ccc359861906bd18ee5a186330c7519de5a186f71536164233ac2f909a90d0e1a18b3e8ce7278c4f783f68cbf0be42838952826b2d0c2c88633026a04ec3a5465d89d601141d0429185222e5c14946558a9e2ce2325c89f11620fda324c14f0ad604f4319445188a22d12323c30b05b91916399873103e9190e2e380ce8c83051c0c885988c7f1cc421f463d840a0d84474895c8c772d0c2c6859111b21bd4102419b8b22066c24b463993c227ac1fb4637945a28bc0fa40eb835a220c0d7856c809300c402480ea8c6b07cc259813e8c6729d453b82048c6306b40d7846e8c5b095418585a088cb2ce423283668a9f134c5d184da888b11142a7449196660bd4248462b866a0cc2313cb490a9a08fc25f4625967e153404883fe87d30fa45a446238b3e091459d46218a66187e124824703e513be01e84ee86730ce4198461d913e21f42d0461b82da166222cc45908ae07ca30bc207041607da309c09907fd13be1a084ef0741184618582eb03260b72307c03b036200d2306ca33146a07d2305c423167d1826270836b09ad181e76f8ef08c0b3afc76846039d2e3aaa298ce971d610d6e1ad85308bf337e470745f79bf238522e0c52d1bc516ee6e68de28b7337346f44325864a36fa12bc2571b3514966c08d9a865b095c6ca43179b023652174c52505d20c5c1968e608a4b149474c42e98b6e0ba42e08e268b6f16242dd8e108b13150c2dc8dfa8a8714b42db8de48a5b14b42a18dce8a5b0c942968dc0864b0c541928daa862b095c18a8d96851b088c009834b0519095e18082571b050bfe0d68b3d03660bfa042c223018a023c12180848a2b0f844b7897707ae14522a5ca1d0bf1146655888e289732c142fb44339606260a0adc58902b50996132854a854f099468682a70a323492180c265060212e468743e388660f8a23ac47507c518067b78f808bff3dc47bf45fd9ede3dfa2fdcf4d1ebd17ce7a68f5c8be33c6c19b45ef9dfa3c3a2f6cefb1e1d17ae77e8f0c8bcf3bec78645e59dae3baa2f0ceb71d95177675c8eca8bb73ae476645d986523a8a15ece1b0579175670e82bc8ba737bc70245d19be2381a2e6cdc71bb1002e0058db68b8b002c6da454b9a1a0c02132c54b04ca338a2a5ccdf19f10bee7e382fa86573f1417d43239f8e3f2a187cfc51f9504360868d9e85c304346ce400b821a002c6d0428385c23612086c54b061e0cac191810d050635322a5c2e11b1114e61708d8685f73f2417d43c19f760f021f1cfa907c514de7d3854a88673e2c21944759f1210ca19ecf8506790cde7948336865f3c9c19744279e4a109c23a8f30884f109c79e43299cce0ca2193ce65064d0c8673183208a63397c18b4525865a14c429b8e5d0a4a39b229bc5371cf514c62988e88857b38b415e43039c560c0a178ce2905e10d6e71282e8865b170419685391c460d6c71945398a7239022e0ce0d0b7737dc2dccde10b6f372c2a1cdbd0a5b369c192cd93062b095c6bf43019a460a9a12bc51904ae0c9418a8d451a420c0212bc2571ae1146668584b999be33d213fcc7304fd0cfe638827e85f70cfc17d852d1fa90bee17d8fdc867f0cfc25c852d1fa512e617d8fda886710cc7cd84b91f2510ce2198fa2867b0cf47cc84b91f210cf62198fa0866f0cdc23a8f34866f109c7a0432f865e11d4799432f884e3cfa194c329065e149473a432f8a6e3a0a194c5311d210c9e19383290a4a39ca194c5371d010c9e2988e8e86430c8419385251ce10c9e29b8e7e864314c47464317862e0c842928e6e864314dc73e43178a623a2a15ec2bd062e0d6c71d43178a723922181c33d06060d6c71c43038a72391a178c33705e20d6c71b42f18a723912174c32f05d20d6c71a42e98a72390a170c2e1065204346a4832085c3095c6ba42a7854e0c9c18b83031a8d0a9e12b8d7284ff0bc428c827f05d20a9c170854288ab17440238b32889311545a2844914622d0a2dacf9505f23e5a27bcb3f1e3e108c790449d8446029424e413f844a06a40b6813e8953088c05e80a50109128e14e814d0952128a247c22109ed10fe112843e891729c4539848f091516ce12a88be86bb0d745a4428985122d1a089cb35009200bc08942d7967a0b4c5d082d687770eec59e40bb844e02ea29dc53b169114ce2998b488a7b14f45a4448d891a2d12003c00711950ffe1ff8b3e8b63291c5a145af94ca2d122d6ca6d168916ae5338b44849f093c57b45a9800a24222d3ca631689163e5358b4484a309442c745a58d0e2cca2d1c6891665168643a8b3c8b3f21c459e459d93722d02198c0010661166e11d8a2888d311a45a14599844a04fa1fec3fd167d10062008b3e8807100c59f4407880e2cfa21cc23b0871))) (q (ReplayFast.packedGroup 6 0x16145a441d3892e074c2c94649966a341c17980fc8bf72cd432586488be72d0c1fb8b5515a616c219bc3370bf50c8619b85f285e30bc419042e185c236c2086c10d1b6517ee32985fa8653194c7ad4327864e1a9c1948ea48f430c9c7504763864e3a7a197cf19065d19460618651166915a62b48b3a8cdb030c3368b3485fb0bf444c8b328cd7030c3358b348deb03ec37a472d8ec62d1a309cb3f0aaa184a1c1c38316791ade275872c82df06a40b746778c9a227c35b856a8cab138433b461d8caa2d1a307c61d167918263048b4688af0dc430742ed968a158c176428d801a0a320cac05703290da622b83688a7325bc27289770a711c4e3898b388e3f1c7c5a346eb8f8a1bac3988594899316142648ac3097d1e7e1a18b2d11c11c063808da48a4b0d6c292479d8b0e2d1a3cdcb49093e14d23cccb490b0214d23cbcb4706aa1e5627084d28f273c5c19746f58dea2d0a278c05b0069094627882508f230b9c16f8b5286730ce40f946f58c661bd42d8478f8dde165227bcb4514ea23ac2d5444b889611340f940cd8192032c0f940c381860334599441989ee17ca1efc41b16a5065605f819500710f6e1ed83df16a509ee20c8b3e82232cd40888b7104f51e36036806f04e91c8e78284278e463c5421342918042006459d849301460a423c5cda308f236923c4cda3043e36923c3c291167501ee03c807d04e901ce039807b04e91e16599835f17be12aa3c1c4ff16891256010801f0032124c24a44199dfe106478041218042007c68f8d1d02560484599870b16691aa677b86a9065d0f7e75d83df1d790f6e75e83db1d751e0675d8bc71d791dfe4cc8b4088ef244c23b4767967206b43b345858b0a2c0459e46d1966a284c2b9411d823a1b44599477d81aa07da3bdc27100ea09da393cde71bf91c162e787048d7b2ccc6798726892b0d3c35e4493853a124a246c48d01721252370c993132e07d21b4c3eb066a0da43704773836e00341b8803b0ee51de601d83a08eef18cc2c74775819600d23b9c1f3094200d23b8c5c3019d1dbe30589ed0be11c6e6f9871b1be90e961d28bbb07450aae30582ab167d1db605e80bf03e51dae7848f7b1e2e3dac19787698ca63d623b3c5070575162e4438a950b151d965dd84028ec7141c30444a5894a29e45a2475d967a19c43ae4761967e101c5bb840088df2cf4322846e8ebb03d4074875d1679121e2438b428ebf08ec5a9475d910619142cf405180a22ce2243c5b117fe16320a1c143053a121a3adc0d301aa02020ffcb3903fe2dbc1004147828e0bd4138465d884219723acc14b08d11d4621087388e9f06bc26b47478c160ffa028c0510e870c6415d47418cd22cd21c8cb330b9e0e42061c0c30cda2cd239dcea71d863b141888e930c0512d635984b48e730d0427083a08e6f24344f689de815309c405482748e6b0cec1d4472f81b207da396c4e116861bdc54d874c8e572a6c1b584d488132d242a384088e532ccc328835e8c4f2d24394845d0c4e127a394cb490a9a14ec29e823d0695189e1a586268e4f03f418086631a0d1c9633287330bd2190a2f8c39f17860e9a2dac54d07fd14e61148204870715ec5fd856c867f0cfc1c144f789ee17c2213c4f7084d0d6e2da853885d31a9c1ad427f8b6a1a9c13f82e91d610c8635383208b1316d413f85891c290c9e35383268bb31a9c2ec42e18b6a0b82141c5b50505095e13f85b504ad04362da810c8b8316d413f85c08a8716d413f8542865b09fc2da832c8b6f16d413f85b68df709fc2da85891c1d0c962da827f06490c562da827f06290c062da827f060103f62da827f01f914b62da827f0a5a37a22e6c00b0b9911d619f847487c70cfc1f1433d867e0cf22fdc6fb0bf517ce37d85f2865f13dc197433789ee3c7419b47238df63d22329c6fb1e9506ae329865703e9069e0d381ab03e51c860b98294836b06d40db81f28e3f135c5d284da8e3b1184700471b908e210c1024719954e10d20b7c4ff02de0aea38bc0d303ed1c563aa8bff0e9d1c4e0fd8ba304051c4675d85151d791c3e5a38507036210d2386c3cf00820e9a16bcb3d05ca0b5a385cd1f0d763472384cb3d035a0c2c16c47078b861c1644a874c879b09fc2da83251b210f2e1e583cd16a51c0e5a384eb032e135a248cb33008a108424847019b461eba347c3c10a6e0fe434745c5968a114447983f71542169a253c90b121e07d2027ca79094e2d12005c5b50b8a1c046c786ff009e002a380c2e100151bfe35f8d7a8df72d1c7a184491e8916d66a081571a850cfe2da8b4684ff09fc22a833e8d1f3f3417d404f8506043201bc04f006e00d2333ca8d15160812175cb3d01820baa331cd1f023a34720cec6630cce07d20c4c19d0312167201cc0390069172e59986b50b961a3c37ccbeb0b451b9e35b86b916a91a3e3478b328dcb2cd410285e3096d013601b804d00691b8e59e81ad06260b52241c48316851b861a683308847108c59f46df807a00d236ec4e309a51b6e1898b348db3029404246d58142021a352cb3d06161a921f2cf7b1efa0f947b08f668da7368c10e8da4854f364418b4265841a2d4a07ec26501fa0a9a367c0950c2d1b3674d8eae8d8b368c3d58da48d873dcc5468f748d7f368c1078da484871bc43d5875284833d547b342378482090c0f94235846a) (q (ReplayFast.packedGroup 6 0x5660ab81588bf31f4459d42e98bf20ba22d7c1750b5d1a262a68688912f347c68e8897025522ce5a28a770dfa163a457c48b0b360fda1a3c5490a690cc61a38330893b024424e48ad968a163c2d68aed09e91f960c987e48df71bec17446a188323c2435048ab967608c412f829491530a3c0378294914f37f42fb47d19bbe1f421e9c3d3092522967768ef28b13001424942f18b120bc2451c547069614f2450c6330b5921f6784887c8aeb04640fa44b7966a12d42ba84b6913b179c77b84191e121e4c2ebcf61168a2d0c7a784890bad118e23185b88bf3170423085f891370d141d3483b9d8a20ea44ccd1f02463472440cd1f1a3a220409546498c920ba244bc0050d81062e5a288e9031616b20c8cb4514ea23a42d64149832205223e9c3291ed50b2e02f82ca8e773aec4b98ebc8c9321d42fc45379d763af43e9853685d7192417982eb19e1068641d87810e75062e0d0818a85b70c2c16d48919c2e0c0a447c43d093620ca446cdad106d22261e48734910f3b0c41d488184521b02162c2c50c650f4e1e987c090ff08f411f81f290fb1e4c2eb486f9d8e179c41a84191dca17f477b886e90f309cc5c7827490ef118c6e9487588c616ea302c6030a721812439ce9d1d5d21c6761883b1dc10fc631983f090df1dac19f486d800a145a333c7691f4a199a433ce1305e1214e6788b33166a341c38585c08d431e4c2fe87690ccf3dac7bd833d0d1d16de2db82e88baf17f43b486a1067d13a67b986671ee9091e02b80bf08ad083610681f50bd2033a0a4c24702910d962748364897312e42eb475995b616b22cccb430a921d622a0c599168514ee2ae85410a7521463018604855b37cc1568df4909f028c0fb484d86162cea423c5e30d062552421c2390b3d2106474896f12a90c1618282df05b120f656d8b54905708cc122859e90532cf4115870880132864004461b85360a5a0c5c18b0c350ad66f982b51be915d65f885748d8f089c102461b92b22f9c4ae453792de08121fcc51512b90f3629b83f8818720a406183cc867f20ac19f46058c36181213fc82901861b1c13f4589818620a42c445e58c361792216c61b0859095e06182568b83030c41485c08a87030c4148542865b030c19645b7818620a42db46fb818620a437d4325818620a419240fd818603f2231c82908c514b641480c30a59173641485cc801720a40058dc71bb50f0641583c087f320ac1fc483b8c363b4a41cc8291b8920de4148dc2906b186c76a483382a615242394831942a13ce2f4895286cb13cc1b283aa8a7b2d2429e8bb30a6916660a9854908d1058e0b185988dcb2cd43268a150d1a1b92347c82b07c61a3a3ecc4611bb9199e3ec82270ccd20be41480c3065a118c37f83248bef17dc178482d8f023a9a415cb4110562d147da8aed1f6d20ae7da85691f6d186e3bf8ece863f37b418f42b986be2f841ab42ad855a2cea15ac2b9056a07da0a4c1490c3520a66dc82331b75209e5a384eb0a9d1c7659d8ddf1bd61c72119c233167519e62b58679019d119e08280ff08cd20963b48f6a9047245448b81f49037041407f863315022d0c270881a8ef311541d044a388421de2078cb43068203c213cc4a304f120862fc82e888e32d0c1a0854708e1207e1a083a888cf18cc5408b43068215542334279892607dc04b8278903b2d0c53a84869037151c1a0844308e10aa66f982a91be920666e484611ba21c9a40bcb411852167240ac4ed09a9202632d88088d7b052c09f431581862cd4683870b06290c06249829685e7030c18086bc8187336c66e82f301862cd23e8cdd31bce1f42409c7631d6520462a3844308122ecc29e480f82a61a22406c7c50f8e07d2158c34505620f2a405cb470b022012180c30101fa1c2c684480991161512403c581167920160cf880389d61352400c1ad0c8d1ffe01e84550e29163e1f88c1f0b1d1ff675d84e51d791fee1788dfd1c2514e675d85391d791fe605681f685b72cf417182da81bb0374203407987fe01e420342f18d8e0bc2174c6c705d10c0e36383028bab1b1c2ea42bd8d8e0af23fbc4e1168d1b3e203840306761b3a3facb3d0b021f523f7cb47089e135a3f6cb4708761f9e27184d680d3019c034828e893305cc24c47e585c6191a3f1c507086d1f764ca8b488fb71934442887a8fb3129402781f6889311245a3435986b2158c2d747d7968e13ac0cf84d28fab2cf43848b830d491ece6d187b31b491f4e75d89771d791f462308dfc8b4f2d142d38c2f0b5d1f3e3aa8be30ea51f3643f888d16a91f2e00282048f872d0c07884e1015702ac23845738c5e15ca24ac09309291f06150829b16a5044605181108f7f05d414a478d968a14341c446c79c420bf470f410d821a36446cc45798af230bc24b46c18d821b1c102468981320bd41388bab04dd0d261a4833087132d142b183888ccb2d241a5868889fb113c27e40e59666108402280e48cc32d0c2d88c170b210836330866503e901ee106820916a501ce039807b0f1a02ea1dac3b51679191e115864685a72cf417284a105a51eee2e487ba878b271c1e247bd813209c23ddc1310e291ee659f840516f6101a3dbcb3d05a62e1c16c47b181220aaa3d2cad3049d17462e88deb1bbd1e8e5a18acd092d05762d1815d0b491a9e172865384720b72325c3bb0a8a) (ReplayFast.packedGroup 6 0xfb42544087817a021a35ec703168d111e22386bc8adf15bc59a48d191a22cf2079c0f31dfd007600e80190c35007e011801f0c3512ce59d84b313491d064968e928c5b0c643a0862c93cf0eac240836293cb08cc2638ac50a69276e2708032865f0cbc7838edd0c0d26f64de8b3e91c3238459e49d9845215924e5c027093d01ce0398b3e8ff308044dc87f88fef24643fb854e9393246441340a9967a191447040738a9a08c459f809907fe100c05480d300e515c625a8570845f0244117827093870bf441449b5820a26fa2bac1770ae926c61a183fe831f0a74103818e81e73c0413d80f28ae326c44da85709383029c2ce49bf966a12d410286290ae11ee622a83a281ab2cfc19d873501aa1ee2309cb3f0682184a4dec33507fd09ce04b827293770d0c03c434986660d22104c20904320a1a484c1f70c2e0874143429989d60e92029cb39035a141c18584650402014c484407180fa01c414c49b9840200bc15d49b38a8a304418449af856e26b65cd81fa934f05d415d44918cda196c24849a586022cea256c5610959268e5a381a908ba0a224d0cb4709c2110c2a744a9811e12a24cfc9951681207e270881e8e3f136c38f899d96022cf2157c345055e266e04b887893233be42f784190bfa11d417d83cd067a263e7bd8f6b0ed21e4c4528f0a89072a6c24144d3968e13b4269498d898e2b3429e498b84721534054411381120d9c08981f6931327244e88b54930f2ccc4f685ca930b17e44334983813a02641c8497f9e0e109a088c31902210f765a183410f850f564ca8b4085630a7414f82b107aa0f740fb47bd85ea1ef23d1c6f70f4525a603a896892fb081c4be47038a0e0dac381497d82ce0802043c09f010d12c603c84b092f728044ef494d9672065c283894c84ef0bbc13b497989fe1c0a498c931169125de57e8b490b0a2bf429e49719672141c02e89028ea3011c2e3875082532d1c2c087d6812b2ccc04a841d0252038a4b6c1f3071e069e0d384f0920f2ce40c989068ecb2cfc3b2840092d32cfc03e87650c8523c61ad8b391b223664478406d80da01c4200464380fa01d4200419d83ea067432145f985e60d6c6cc888d0bf125967bd868f867a1a3a4abc5cf15321d5a4a7ccf305d10b1659a8633058a178c2b548fb89f2135237dcddf0df5111622288fa88772d1c21d84ff09b11a3e1f1868f079a2c0418746d3801a0d2c048851c8c37368c6d28b390da6186a4a6c20b00a6119249ec8f3142a254a49bcb490b021a2a072cb3301320bd407249318ac60e4a462cb3b0afe158446240ab815611a2121c24306cd098644582609253196c31842b784aa0ada48fc0bf0069239e0b388e6922705f42d34785896a1e12487c42d0bcd210e119884285432cec118855d05420a4a46dc013002e236a157c3c9079e0aba485c87f0cc90026573800891b7117446d490982ce07da483c07b0401241636287b3040923d632288f48567220c37b8752855f0acc15749038632155a480c56108560a12364cd1f0d92347247fc87f068d23f638381f48927227c2b5814f058901ce249807303ed1af611686bc8adf15c45fc856e91f707cc25986bc91f302bc0f9805b07151a8610e861b842a07da1a8c31906a10c1e183861a825b04b40fb4213842608461088b5283fb3a6c0fe8eb51072176c77b85e50bde1a823f6c1970fd923de15283ca878f07dc1a28053078d22d60d688b501d5235e18c838a8fcf065c3f340af8362235a046c08d015e07fa15bc17505750ace15b82b303ed23d6376874c91e30a9c476c6ff111923a67c1833c91cf085438944ad8aba12b2049cb430de629dc2c94073812601ca472c7a90dcd0b165388a730589200e0cb880291c72cec2b18173051d12662b184988e432cec2b1872091c3220c406859e8e4f3744353c72710cd09662758258854f14941538836822b160406086a682232cd408a811091bf2a6c26d46af8dfa1aba46ec1af0869236e283870f086a235e0d481f28d4f06b418986a691a71f2444188d18b3e2fe42bd48cf910a098632d859e822f37f41814077822e01da129c25304c20e4a3e0c7630f8112e625c82ca8247048c0fb48cd8dce15da17cc2f9168d232e76385e491930c4474948b597f615ea239c8b51e110b4e2a482390a6908d611a82d28647138c0a9855508e50bee19182fa918f017c32f48c584661f2429948c39f4a14f42a485d685e3377c1784195832a127a45fcf05065d22f63d08eb291773c243b187c11ded12a612484a891730fdc5aa8a8f0b2522de38585b6892f07d431b86ef092d1ba6124835c86571ba42ca430f861e0caa45ac7731ded1b0668f86c11a3920d65e985348fb303f418b47c19d661dce76388388a87029428e42758a9a026413a43d99b92150c41087d90df50f4e124835285631f041ec83d2855f0ac415783ca86a72cec18c83528d9f2cfc21086ce8bab00440078772864f175419342bd857a0c9a2ecc5d50bb10f0615e85d886470f04191430f87820c3a2f2c8350bc9228e41a8ee6907320d477242e185c220e2086c10d10710c0e70c8302906f36bc41b481191462d22311c2330c4514ee29d8b48900b20445a447d1900a2d1a27ec4fd168d1bd608086f4829311340a442b985722cca2c7c58f16891c96487872482df05bc59c46778cee2cd2030c05f00c1)))) (q (q (ReplayFast.packedGroup 6 0x28342278b451092221422487b916860b3c16682c30cd607040ba8b47109211243dc8b43059e0b3416482c30cd6113c22e845b168a033459a806b0c1627b44f189ef04862cec37786fd1672009459f8b4708ba11245a182f901be269c013834a804b0b1444f88b101b60fdc25d88f30b5a15a456d828f00d20a545aa849f00de009c012871301a22a4407342c5966a28343ed868d15f622b2121c06b0c162d1c22e845b019a2cd44cb824308ba116c0668b35089e2d1416682c905862ce406d82f90a0e208c47988310dc1090e4eb87da83831e3c289886115f22bec34681c105f20b142c741c1966a28343468b45168e2d0c26a84ed080207d43e886b70b921bdc31986550ea6164c2c78ad30382235437382050ad6017c121451396861e3c5a288850fb6227c45886e108020be42c786730a2510065a384d50d6e170a087c9951691039e056890881b705d438b89cb056d01ae5a3845d08b6033459a8a0d089e2d140ba8849110a11243dc82cf059a0b0c335806b168e117422d84a1110a19ac0668b350cfa28342278b4502ea212422487b916860b3c16682c905862cec37786fd0efe265459f80df01b62cd433e8b47089e2d14224805f004e127c03485690ae216b453a8633096a168c2e440db8ece1c4c4d384bb11e6211c31982050b5a00142b4828f00d20a5425f849f00de02b4263802503ee19844db406b940a0be452784d50576017c013849f167601ac02c80690a4215842ae80db10c2277c08786e081b713b417c8b3516861f6c2b58af915f619546008ad30b261b9c1a181c108020ffc14380e701b6241a087c10f0d6d28165a3845d08b61284442866b019a2cd433e844f168a05d422487b916860b0c5028027093e01a42b485bd11e616b2502c45d08b61284442866b019a2cd433e8a0d089e2d143dc8b43058628144798b44940b281431988470ecd28162278449058616b42b48069093e088437045bd966a29dc53a8633096a168c2de86e0936f012c1d24571966a23ac2b840df96862d1c2278b4516721bbc0ba844905f2293c26a89a7040213b406f8027041216442c9849f098e0d0c02c806908020ffc2b0855d01b6039c5a948ad96722cd45a288f3058a1b942d688ad000a15a456d8577076e0a3c14a86e700be01bc38980ad1522242249ec5c108c217da466c59115a62d52349c693166921265a38849089e26545a44849968e00ac42480c9093e1f72424cb45168e130c015891908921ee45a182cd05920b0c3358b350fba283424f836b119a2cd45a3802b168a11243ee849f123219ac16182c9059a1ee4261806b06d623cc02c8067167e28345a182cf15fa218457c8afb0d1a0b144db81750576017c33b856b127a06fc034829714c21b9c2908849140a1e924dbcb450d1a0b145a384510ad2189a466c9df0c16278c4f7871702ea287c2f185e90dc21e3c42f868d0c66285c228858f15b626dc54e88cc943f2d144798b350cee24f40df85c5154220f238bc05900ce01ac10089b900d20a5c29080ad12d21d9438b83fe934f1e3c4d347b9943e28845a48443168d0e1e2d587b90b590a7614e8386944726247804a21932a2d0250fcb3f05920b3c50f89951681287e5a485470efe14d250ec6190571136617c84d894371914382ca990dee1c12436c1210d8a21b430d4217842e2d4a26ec4e10a0e13721d8c90d07611e562e7874c82c71e545a34145828a058a50cc36b1672141c46e4a1791e62b9c55085ac905f364459c8b3319e21c2c4174a1181d203b44c5c8231412254a310c56915c218845a44929835a24a459e4965814e1b420a7c14f0ad604f410247e38dee27f2156c2ad10411c6e1b587e2855b0ab438d48d79ed617fc4b243a786760e9a0dfc953037e256a3bdcb390362015c46b41fd9d2607f236fc14b002e21fc2a4877a8347068c1b886de8ff32cd43348a13029d1c6e38d8b3b00060aa40fb41a7818e00ec0d346c7967208045b982028c1b1b14363861a84db08cc3e4826c8b07159400180f282d31fe40b481f6813f027c5a4451d8132262a04fc60d159a160a045c08b013e1472282c4f90a0a2d4a507c96706c5282e7c189f90bad263e5a48547087a24c22dfc5bf0bbe033a19fcee11df217bc20c85fd131e0cfa4afc30b16751ee617c82b687a3254c4af80cf07a21ee23d1c7a316851bc637887ab0ea9213659c8175109a0aea41acb49106a12fa502c9890ec928061aa89a093ff196c57d8a110e6d27f6322874c8ca70b8c329470f968e0dd438749f9968e13fc22784d893eb11541ab44ef86e213ba026c04d03e509ce2aa8272868f0d1c5a445698ad22d145768b4093e7041408086630d822cd24f4c4611675270e2e7888b0d2105560b281550add26ce0b586328ef30dac3bc42e185c2368c08682831af62e9c6d248f9967e2ccc21089f8858f2ccc02382c6917322e45a148c391862d220cec477033917e647c8b38892f125c5a14325864a17e20d3c011034d2616192898491ff23fc5a4497d9116270a4bcc979168d235e46b8b388223044459a46d3847e1b4a481c97d16711fb627f87ec8fcf1f9c5a348db91b62d1a469c8d31679239e4818b38860f0c1c59d48cf91ce2ce2130c2611679200e4678b3c8dd3200c5a3425986d60962299c6e9169110965a484250a65160e5a48c2b0b051c0e4d98b3c8953) (q (ReplayFast.packedGroup 6 0x219670483c110990cce59d8ddf08c20cca426cddf1676002c23085d29097002c6eb85d090930b846e4800b1baa1742423c8870c061c4400f82e88d97347c3658d1c907727b432d80de8da7004c369451987562d5454e895c88572ce412a8175135d0c7647c851913f50b1616281f2828f02642a68146850b0c742158284828f08f40a3444d889a166201fc7bd05ea05340fb834f007d1346090889909a2145a417c057057520661aa854e8ddf2d0c3c786ef14a6164240ac1510c65001e449800690172d241a5868a8d632ce410e86b081732ce41858245035a02e2358cb3906321ac2403c047008a1d322eec5dd169115ee2bd8bfb0ad907f60fe89528fb7112414447d19666173c0ae47b9835e1352252cf731eea2a2c25282ce8f1b1afc59c41a18342221a3bbc777168910f65a48549087a08c449846138cda196c16843d58a9a0f542bc4603910e20ec41686028b7b16f459f450d967e108430944399672017428684388ab32d1c17f8558869b2d141a6878c8e5311b45a04031968e065c4fc402d806200b4389407b8822102c03d47179672080c46382008d031a041d583a48df30dac0d684dc8d3b2ccc30c83908d0701741f344ab8df212aa33cc4a9093d198628389a306962cfa320c0f501d22a642e389fc81732ce459d8b4509fe02e2312c0c90939161e2b48ae10849150e187858705f5047668f8d1d0242047429c42a385462cea11bc2370a8518364d682ba8bef3e0c5a38b4904623e941ae85d70886230a0accb49160208c40ac844f168d1776227815880132a844588afb0011176e3b488d68b8701e403a851f052501d603e8075080916f621082c485d70bac5a4899516810bae2de888b1af62ce417588f0807f00fc07745bd96822d1c4ca8b491116201c15382f319e203f4683888b167a03043718b388b571c7444845a393322cfc2a685788b1b2cec5a2844f017115e625f8bd5072515de5a382c117aa1af22b8c815168d15ae4ec80f28713170c38a40b996722d141768389017201ba2a9ca231dfd14ae59f83ed0c49144e2ed85dd105a3aca251ca1311de208c4a9431785e60c5a23ecb4709d627e223dc36f06e221fa228c65b14121cda21ccb3902e61d0a214c7630bc23acc216886e881b2d0c46c8a7503810fee6cc888c838307045a143f586e2128a0c1c17d030611421f9cb33096a0fd21e4c57916850e1e20d8429023e103421c43339bd6380205dc40d01750cae5a4824502b10c1e0128b40859f1ecc30642cd9b9211842db42c9804a2d02161c2c3168d0b061608b4684a312d412842c386d6202a160c50706d61ba2150c36b0fa10a1e22482f908f616b2138c44902ea11f42d542658bc6283a117c1410e29059659a86290aee05942ce4025804a0b3c0b4c22f167d01be59d817313721c84471806f02d109464428a1c845f26544cc868a83fb04cc4ae417b945e23cc4cb8637104620c20adca0907f505665a485630849036e2a9825080d30d0c049406382da1902030c3330661009e37e832a804b2d1c1f9844f16762d140128ae10ad20b3c59f877f07d10096012866b05860b343dc8b4308920f241f98b47089e116c22e84a116662cd45068b4505920b041c3867702f607f413882f915420a1c289817505820b0c16482cd0f7200945a383c907e6116c22e84a10cd62d0c2248b39089e2ccc59d838702f607f414382b7040226e40138061167e127c031854d045e036c033806902b6026c0ac841f08360a84183856104c9144e42584f708a212d44df86730b461722138cb4511e62cd45068b330cee25540c885ad029e26fc42588b10ce61a0a0fec44f168a23cc5a1845d089208a453b84510b5a05d417c82bb040226e40138061093e018c02c806902b614841388159038905ee0128dc90b9a0f2468380fd06b604346ea85d1168e0fcc22d845d09422cd459988f10e3a19ac16182cd0f722d0c2248b39089e2cec5068ddf10320c0c19384611e222d142448f611f063d3c16785070a2608a453b845102ea213441789b9004e16ec079849f0bee3b7403487a102f614ac776886b1f4a1cdc0fe451396722d1c28383c9166a0fcc22d845d141a128459983870cee19ac16182cd0f722d0c224844f16762d1416782c9050e217c42d884b11620dac26a8513167e05d415b80db004e106c24f806700d20c1c256451389ee114421f89bf0ce603e42de42878da21b94053800509ee05d44dc89a482f72d1c0bd817d06d6202c26a84ed050d143e77f840f1e010e1e16687b9168611241e483f3168e113c22d845d09422cd4287884b1162227c34e869700be2d1447985e3070e23cc59986730c661ca40af88168a1f0f2459a8b4707e6116c22e8a0d09422ccc2278b4508921ee45a182cd058619ac34688f30bc618cc2d585ad02ea090a200c05f02ea1d9a1f9c99516910f265a380cb0192127c3ee42858a1e0a1210fc20900f62d4c10f8286874f0f241d342c5967e02642a689bc851f3bfc13d856507e608a444d4025804a2d1a121c05f05f20aea0e0c58d1802164a073c60b01bf30a44ef4025804a1f245a487c70f8a219442d88690cd6117422d80cd09422cd45998a0d01be208c37085e90cf1037e41189de81a3141c3954025804a2ccc06380c5168e01ae24f810e804b265c01289930c8900965a3810f08ba116c0668b35132e) (ReplayFast.packedGroup 6 0x22cc2fa854b030e07444678433118214542d9898114ea08b24a0c5050aba14fc25f493f9326265c32286f70a0e034424087070dc1205640a89ae91572b6c23c4127824e28aa233c94b1d4e24fc75e8915128e24645a288f30dee3d3c4ca8fa51dba196c7888e93110a1914237846910460c1c5138027070a2cec42581750aca0b742ec85e1085a179c20c85d70f263c2477b87731026198443b80d51156099c167846713591a8e5a089971326196c0b4846e8c432d1447985a70c422cea21dc131024a1d2a032cb4108762d040328b01168e160440181190dc21cc221dc995169101960328b47036206a45a184e11682043c494854f15fa0dbc5a48b3f069623fa041cd090d46341a032cb43168e138421d858b1682043c3fb816309b20a245a0899516922d0459f8b4706e22d144798a0912ba2d0c08784e104d601940a5834a80cb2d0c5a0865b167e151c270826b06de0dc40328afd11fd019659f8941132a0aac204808300c9211e76e8e9b1d5e28dc19f81a1108e1b141744a3791c620da51ace9b1d5e1dae443833e8a2317f43b5433f9dba0cfa234c1310c8a144203fc4b108d2131403f835485172d1c227828a94671bdc21346dd968e110c36e47ef89fe1fba518c16f06a9285e2fe8773142d255e37b89568f833af475387c0945b11244134941927e25044ef4a2b824a0d5a514c67517aa135a203cb3f0682151c2034065898a0d5403284088f1f28bc3c74a27945e18fa329c19304aa0c1c3294a23967e0d042a383fe9417288c5054a259c160c1c70441f981da03d40fc43f18886113c1f88b428c932cec6ef84610c91288e7888792944314043b94a1f88c21c9a50bcef70ed71dac3474a0f9bce281623087fa8bb73bdc2f58f0908321e4c2ed4a019b9226624fdc89f167612a459a45b5813216d21a8c3511675043e221810e8d77048430d412f8d7604bc59948b59d3622d226ec44309b927e625481f293b3003c30f813e84a3094459949cb9d3a14c24e1cde70c3621da2a0c4e30a811ee65a3874f17aa1ee23c1c44914560a243c18b46909f2cec42789a4836706cc59c49b78fb221d24cdc29f133520e61678874906f1dcc41c882d1d5d06de0d381f2800f1b9c44f8006806f06dc01b415796861bdc56b8a97079103c60ab86f71686151c078442795321e52094c44902510bce17988371b220c5a027c04f084d18363068b3880f701ec30b49b3898e2b3425f49af8ad226b44d9859c902b20544d6c5690ac616b24d3c55d0ac20f2a46ccb4311b220724ccc4630ff6219c49ec4610e5d109e21385831e0924d659c805d06260222483cb351a0e1c2c19648f9911a1bfc07e48f190ea1bfc2dd48ef8a720ba442843ab95a60eaa46ecb4709fe268a46bc477107513ce074882309e5171e54c85c691470d0c1e441f98356222c0fc4893860e0b72432c34b07a9212e40c871c86572d242c0832a908b2d1c5158b490efe2cfc59d83d58ac608c41ea45c78b8e1f8a397cddd10e91a9e48c836b141207f2055c47101561cba330cb3b1bbe11846f3811685533a4c3b988390e223abc00f82a91d3621dc35342a796722cec4258b4710ca2d241538b01058235ec42280fd1a0e091c330836b0a0e2cfc4268e9313422d0c54c86f71106236c25481f3093e26341a688dd079224d43a640fd81fa20dc6c887d8908b212c58082a7058235ec14188d71c1220fa3c6c52510ee1e346bd45ab8b9a16aa41fc5b91032174438e8892890328bc4d34161907e05840b5884516aa12042cd42579136095a41ccec910711e8676488a28bcb3b242f245138f42144a471c7a11d691d8e3b18512916b1d8c75a43039bfe0c0a433cdff10cd0b861708dd4915b0b846eb400b85c2002a086c10d1ba920660868dd68b73043400540c3818616e22ddc0c30b7514960618dd285e70bcc292435b85e60d6a07ec0fd0a4905ee0bd8b4080df01bc59c4325864a24f23f6c1b3116908de00682368b47168c5a444a381ee128a0b2c165168113761b584dc8e3728045a342f1864a0bc205cc0b916751a0e3418b3885430a845a3429d853a2cea2c5c71b168d0db656b858a834f0db40d346df932a2d22255c4ab166515e62bc8b48804f28bc013422d942e2d12031c22d00c51a664cb8b408c77003c36f42bd8fda2d1a153c2a705c23642153c2a711ae382415e42a79672220c4258b47160221945a4884d1d260a9c4258b47109a3a4c4328b4916021a64123819708fa2d1431d8d0901fa23c2153cd7b054e03f41798d0919e61dfc2e78819168e1a64123863a90332d1422784ff13460a240d78b3b0d6e14cc40c463b96022fec34c8b4711e20bcc679877f13ae2cec59f8a13121a2d2440284a91686127c37b8a99131a0f2431d88ac8d33341c07e88f08c771c942f186991386186430a8b3f100a2d0c54c86370c75235e59c8b4710ca2d244378b3a918f0e5c1ff484b90962ce44328b4916762d1c461c2e50b020c1c400484b909633cc17988f11c12212c67982f306b6043415e484b8cb62134749873714122d0215ec84b057922b649283628fc7220c3f14865932a2d022d5c5d10b550af615e88651121224e44882bc8b5716ac15e48659bae1c72426c84d05c23642426c865167621341e08e0b11262d245a3886f1671226e07e835a912726545a0486f835a0b942c083070c8d))) (q (ReplayFast.packedGroup 6 0x7ac2d340d982ea0d6206ac197168a23cc780856b0aca26a41058a770e260dec2d7407b80f60d9a02cc6a31e9e3a4c4098edd1bbe21dc02c8de704f6087c2f38ef700ff1a8c7a78059083209ec28840599dba3a4c6ef8b3b0ffa1dcc4c88ee1110e3abc74d8a0501aa270a02ac423167e2d245a184430a8e0d04204855f0556101c351847100fe015426284cf01b2016408944db96822d1c1b58507129625445a288f3167e01943e48b491676215c42a88590f8e1f141198255110a017c06f877f084627bc4f189930dc219ac08585e90bbe1adc59a857701e2080c3aa81c3030e233c3518b4303d2169c0ba86b103ee089c05188a90c660a5c4d689690892147c26d41e983d220f2351cb3f0a8e0582335c36b11120e9c22a86b68c7b29c40e0415b9bce2812032cb4100ca056c580845088f707f431e43c99dba1dca1d5c8870f41056e0328b4102b62d245a3866b032e1b745a0806502b627fc5048b3f0cb61dfc39b8af90cd61a8c23d885d110a1bbc17c88f3141224344ae892d124a2d0c4ab86f7030e0eac1e446ef968201940ad8a09167e196c3bf87370cd611ec5a18b47032e217412a888500be0d9c10789568dbb11f45a2447b968e065c5a486dd08f61022351c065168219ac0ad8577169119ae0328b41168e265c4c9815b167e1dfc50d8b43100a2cea329c1c1098e26c22fac66b004a167a2cbc94312a21f021c2c3850ac9157e1a0854700f1156e59f8421011e288a28ac8bd1441142e77f84171e011216362851688f33a6c51b421f96763a4c4098837140a3a6a10bc87710da1492032cb41042e2d045a380651602160440181190e621b8210bc995169106166c8800b115a17441e085e1085a179c20c8b3b10960e2c4488b451ec2204c2448a1683073bfc780856b082e103c10b407b967e0d042a3840700f201ea0b0cb3f0682101c40f89db00f21df20a8c877141d01965a38185090a2cfc5a38185036206a45a0899500ca0dbc266890a80cb2d1c0c289291e22275c57c8afb168228244ca8b3f0efe3a4c6c8800b0106226c6cc88f9115a17440d68e090782065c6bd87d900ca1bdc44281b30f7606c44d0815115a60584224844f08b612f45a2848903062d1c2278b450912116c22489a11d26364400580831136366447c88ad0ba20f046bd87d9147e11e459d418385661d340c384550d022cec23c863314e20f144574161931a2cea0a8c9a1168e06144948f1113ae2be457d8b41132e264c4ca8b3f0efe3a4c6c8800b0106226c6cc88f9115a17440d68e090782065c6bd87d900ca1bdc44281b30f7606c40d48ba300be087c224844f097a2d140b08b47089e127c22d84491c1222143dd8b3b16822d1447984891ec23d3c4ca877f0dee2d1c7498eed0106226c30f85a30a9a02442b4876502a229044d6894312a23af4753842a82a31bd440e8729040a205c0a8850a82c30acc3a68203033616443778187030611541028a7114e61a040b0421f9682282437b8b47110a136c46f87070406087c5a288f30c6e289c32a8b3b0c66293c1f488150a1512165a48afd125111e65a08b4511e63d847a78edd1f4a3e0c77680831136187c26489ad1286254475e8ea710961784448842d10261dcc77b85ef0832175c3c98f0908563bfa219c87708c505860b0850a8857118476e8fa51f06377c42588910ec610b440987731dee0cfc2f7888708323abc2fb8e9b0f261fec7848de71e0209ec43b825b8826186a10fc8df168e136c27386f704aa153431386651216156c2af825b0c5626f4242841b043e07ea116cef708323c243c985f68407191447e41c98a9a14f20c2cb410b2e01945a38b4100be2cfc76e822d15f62be44308afd1c1210cc23c810f0efe27740e482c11d4e0a2c7c18e93030a1bda0e4c2c105162d145a088f3141225742248b4704aa2cec2a881c9167615a41f441c98b4e16b40ba842b14ee080c26185150391165e4ca8b488393072414c447995fa1dfc59d854d0a7911a60a48810886736440418d7b0fb2019437b8885045a21743dd8e930016226c6cc88f9115a17444308e0907822bf457c8afb1dba2d041458b3f168a3e0c5a3825500be1dfc49f8ea708661124087818508cd10ce3bf843288cf2d145a088f31e9e3a9c7d28edd1e223a4c7768b3b1bbe212c4488763102610b41f489ad14ee1594154889c830b364400580831136366447c88ad0ba20f047d28f1112863af42f0842d030a224442544339676153429e41859e9e2d147768b4104aa017c17c8a9d128625441bd82b701123af475388130ee63bdc2f784190bae1e4c78485830aa629dc3d581850b2d0e163d48552845b2d0411689971326196c329846e845b2d0432d8997132611bc1838d91010635ec3ec864500ca1dfc5a386a3021e11241458b45132a2cfc7c18eed0016226c6cc88f9115a174412a805f045a208c5138481070a05d459d84bb05ba080c23380b30836107c4a0422d85162d145a088f300be09545a38065127e30a43518449167e196c4ef822d13c627bc4c989970c8a2d1412a888505f207ac1bd82b709021b841c4818708f22b6c2e2422d92ba278c5a28b410cb6265c4c9846f060e221437b84690c8a1dfc5a3845d0892265412a805f167620ac11688f3168e1124458889f0ce626b42d1422d966a1274035835504421dd437082cb0ffe) (q (ReplayFast.packedGroup 6 0x196c02a8885168200d40358b010c96168408c87c50dc101ae5a0806b132e264c32240759e9e13ac0cb8e9300be11ac2cb820704163bdc07985ef1e121064505406b968e2cfc035807f06e22d044ca808b16863d3c7d280351c123bb432d8f1100aa22142b687c51f060dac753836f06e2187c6c881970d7e2d144798edd1d26017c3bf86e10bd2177c59a8d090632226c2a880d51b3222340c28ebb1d7a1c443fe837906ee250c53b80a300ea1e1c06c82968117110c234407f80fe04645a087310dc101fe5a08b4511e62d1c03584eb032e19d402a865b006a1c0c442856d0f8a209c1198af915f60eec59f89a1168628b44eb877f0dc2088408585e9093e2cd404584a902ea12ac1a8848b135901ae01a8b410cb60154442807f00d61cc45a081190dc101fe32581190e621b82035c77f110a196c5a380351c1201546c883bb0ada08cc035807f0f760dac7c18d7b05062cfc5a28b4111e6017c4028113167e2d1c442803500aa196c1dd88051e9e38242b6806b00fe1eec1b58ea706e20dbc7d28f831af60a0c7768b411dba3c447498b4500be0be44a189a31d7a04a4266846b0166042c2f486f1166a34242b28319024504a64858b3e822704a422484c3099a022c0ba82bb0632341c07e87d9022504a659f854d0a69048e07e818481671f14370407f97860dc459f8b43088609ac0a5881080d71dfc44280550cb600d42b687c504660eec5a08b3f168e01ac22d845d024636445a38b3f1682015432d8035110a0eec2b6823313422d0c3dd806b08921c0c57d8fa51f0638245a288f300be02cc5a18b4509123d3c6ef8d7b05062cfc76e8f111d263d844a189511d7a3a9c03f85e9166a342425480fd0fb233c4425883f042e22442f08de70b2e10b45028a348167022c0ba80b3021617a41c48b35063212a41a88713135a1ebc319867302b9048e0f982210dc1044e41f846681671f143708b408117169c2b483e880ff2d043e286e080d7153429a4035968200d439881190dc100d61858b470b0209140d68b41004a0b7459f8b4500be03c403f803509d6071c2a881a3039e072c389837b08ca05d40b6834b00d60dbc261862104d501ae2c08b4511e628243eb89a1053204a424f8b430dd6163c1118a7710460fe201acb47168216041858b3f048a06b401282dd022600d41b7837109862654035834b04ce2762035c5810d1500d65a0811305f22d1c2c0830b167e03c403f8025048a06b45a288f31412196c442805f13422d0c01a87c50f8e21a441180df0efe257421189930dc2080c110810b0bd20e2424184d3166a233c22d849f0db2029411b808b0882027427283570e6a048a01acb470b0226845a0811305f20c2c59f80f100fe06b402a877f110a196c43d8af915f62bf45a187bb168200942c08b4511e6017c0598a9109a6070c0ba871313ae277401a86fd0de2042c3704035968228245a288f312ba1124442865b10f62be457d8b4301e2009412285810316127403585d5006a11543ff815d0f5e0814284818d0be502ce57c8afb15fa2d0c0788581048a2d0401282dd168a23cc44282b30e9a115401a816f02ea1c4c05987af03d6112434541eb968609142c08b45168223cc504817d0b5a277453983f712ba08ec2a68681095a12fa0c5cb43166a1b940c584fb0ad226ca0e1c4490b022d140b783f10b1e175401a8619091627d20becb430ad2294c4d9859082df169c2b4862682270c2c5a38581035a2cfc02f855705760a240ba84490dd6044c1b8835506962cfc37085e90c4a2cd2089c58105120aec0ba84490dd62cfc07885710e0e1b82041cae7115501fe0d6850706d6100415084350ae2112438386eb0dc10196319865480b321dc330405580ca1f143e3885900aa11dc41d8b4080ab017c12a806504661f2459d8b4700b22d242b1817311521c4c39080ad071606c40cb844f02de215c42a88590f8e1f14442882300aa264c5a04055901a042c2f486b7166a0d4c5a08a3101be2cfc3bf805506962cec0b985e907122cd410e835303ee0d240f9405980ca01643e387c5094e216441d8b4080f7056c423405989b63a9c5a28b4111e63bb476e8e93168e019442d8e090f923e945a48b3b10ae215442c87c70f8a08cc0418d911136366447c8255110a017c78888231412037c3bf84230dc2088408585e90bbe1adc59a807f032e154402a80590226065c59f87c9169208cc2218409118a15f4262807a82273d3c7c180d5030a3aec75e87fd0e220ddc4a180a314ee01d414b80d9052501665a284891676065c2a88e931c12226c6c88d9911f23a9c76e8b3f1ec21a8c7a78f8300b223cc77f8f0104f615ac209861709960dec4ae4059830a047459d81970aa21afc6c8889b1b3223e441f884b11223a4c3b18edd085a2cfc02c832d19e21974254833503e6127c4ec816d038a1c4a03fc06510aa22145a387c516821f1c41188590dc2042c35b85df0bd2264c42b80df13c627bc21187c916921dfc7888e9310b63824041889b1b22366447c884b1122136c7538813168a23cc776883f0ec63b742168b3f1ec23e946ef8b3b0466095402f8d7b01e21f6410187550386061c46781e900aa12247c1807f1d26204c2cb8913055101fe77b85ef00fe044c2048a3d098a133c15b85c482273d3c20c85fd0d1e3dec7b587690f263c242b2838502fa) (ReplayFast.packedGroup 6 0x2cec1538cf31af60bcc1ad8d91062e042c03f8d0708863d3c22e89950bba3d847d28f8309123b74749805f1dda377c425804907da0d2c78883550076175470488910ec610b40478cf306b6212c4488ddf1e9e2ccc59f84211dba3a4c1d3828f0bce10642eb87931e123bdc23c8a050246379c00f812b0231023e753807b1a3e347409089f30a720354097856a8093046c59f800100ea2d1c4ca8b3b0bba3bb459982a719e635ec179835b1b220c5c08584431e9e3d842448e9302660594099811b167e000403a86f7168e265459d85dd16660a9c6798d7b05e60d6c6c883170216117422d8443089223cc210805f05f2130c25d815f02ea05f470482c9061617540b781f3011e021436a8049014e05ac2b48a5313660a542d880ad068607dc3ad840482cb3a9c10381ad1c12085c4a18ebd1e22059210bcb33054e33cc1ad8b3f168e110c22489950bba05f2103c1331d4e046c59f800100ea2d1c4ca8b3b0bba3bb459982a719e635ec179835b1b220c5c08584431e9e11242f48f611f061224749805f1e22081c4a18ebd02ca382418582bb02ea1bac3704207888611244ca8b3f0bba23cc0af846702ea382418582ba832b1dfc5998b35167e2d1c03f854d0a7901ee6bd82f31d26149403d417d9f06119c59f416b967e16b440b8a7708da153420141659dba3e947c18b3f01aa10ac77f413399e60d6c03a8d7b05e6046c59f8001168e265459d85dd1096377c7768b33054e3644085844308b6112400485e90cd23e944798a091f06122476e8e9300be14044a8815f026606b40578e09095222446838763085a3c440b287c50dc105960d68e091e9e19a47b082f311063b743f682ff113e1a5c57c8d1f0a4a379c5028e9b08f23bdc19f85ef110e106429885d705d21e4c6d283851e1104ce0ba85070dee1cac3a1813282bf26542ee85a70ad20fa2099c17d114205f410b410b8efe2cfc4ca854d0a7901d659f8b33168e13ac0cb828b00022cec0b28b410efe000408d8b471dba2cfc599842116762654085821f1c1233cc1ad86bf1b22366444681970516212c4488eed1e223e941538e930ec610b403a88f30cd204cc0af4165966a0c642548247093e209c26c8355027e2d0447985870b4e05bc0e2415f932a153429e413397ce2cfc5998133048e05941f4413397ce2cfc599849f09520594313410b88860524277881080032d145a3828b0366065c441810b168e2d1414588dd167e000459d410b8262049438a400182662cd40cb888303620d2c0d681b3089e13fc08d8b330bba09b42548afd03e60d542cf800111be19bc08587e2826706b40d98b3b0bba2bf4469410b821612e4163411b968e2d04599811b166a2cec59f84a90266091c24f4133932a1dfc2a6853c8237046c37b8883040e2cfc59d8a9908762654099877f081104ce5a28009167e1bdc4418641132623cc59981330efe2a64224840d101a2cfc4ca86f711060fa42b485210d321b8432286af040a18a440b89d3138e273c0af816b0ec21fcc1a188c315ae22e444f857a826726543bf854d0a79046e5a08b3b167e081c5a28b3300be243450488f3032a04cc2f1811b166a12a4473821d08b6127c3b68456843b065c144419596662cec59f805f043a116c22e823b043a2cec59f8b33046e130c12884a903290946103821d089217a45a2823705f22824479890d02362ccc128856511661b82128c2c11676087c70486691f0626547d28cf306b61afc6c88d99111a2d144c985e91d4e110c7a788f3141224341888f111dba2cfc2448f6116663bb40b280d50e8224ac49280df07de13244cb849684772cd4254876d08ae127a0b2c449168a15a42948521135a169c319862902ca205c12a89d30d9e05ba11bc21d1666117459f84210dd20d541be852a843f0c1c308421d96762cfc4ca877f0a9a14f210bc2b702c9082e31c836d07ed081e5a08995168e2cfc145844f035206c433241cb96762cfc02a80350396158c5a3844f046210920e5c65b0f92072a101cd7b0d8a26da0f5cb4116762cfc01a899503d608cc2ee8b4683d7196c01a805503972d1c075828a838f06cc0cb8a328387180c770418d9b3223e20c5c10504a105be02f81750e25052e7b08b450aca10bc43e411b85f2141c4ae4035968200d402a88850cb62d1c0a58b011076046c488880d0b4216043ee414b9682265c01a8b41168e22140a58b43031a1f1446b88631466065c57c8afb08ee2cec5a28995169227b432d805f0aee23cc504877f0dc2062c11085e906de2cd418c8957041e05bc2358713098605d4310418d96762d040a5818c834709140128610831b00d45a1865b1326286c2288af9168a26545a48b3f0efe282448688f313fe01544428b470fda27b42bb818b031a130c2a68976831b2d145a18995169200d45a388850cb627b402a87ed13fe23cc4868a0908a22be44c98a1b0aee062c1be8381134614ac1aa418b89d62d0c33a8a2d03fa2574496892f124a0704319848b0c321a420b7c05f041e11920a8c24500d5052e5a08b3f16762d1c4ca81298efe2012091cddf02a22cea08cc5250dfe21da089cd0701fa2cd4385831501b3226c42580590d7e35ec292866081ab212c41f8891085102ce07e82f31a0e12a46784035806a1f745a04035806a2cea045ca4f038101fe123867880d70c2c01282dc806b))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc504810f044226545a4865f134608cc0e484490cca2cfa0e4c28f01d61f1c3e28823168202144798a09021e08844ca8b490cbe268c6798f61167e2cd450488f30f8e1f144118d9112b62cec6838f830dee26547d28b4909123c441a588051e9e1084749884d1af60bcc14188190e3a22443b18ddf16763a9c76e842d00f61f842da84fb06762202087c7c50dc103ae5a08b3b132a2d2443780eb168226545a48a0911e60a3c48c865f13462cd46c8837106de19a459d808519e6220c749884d1c12072439980cf0eba15ec0f8810f10222cfa0f8cb3511e628240df8af91d2635ec1798283103219a438e88910ec6341c3ec899516922cec4ad8ddf1ec23e0c7d284891e9e08bc2fd81f10892242c59f41f1966a002444f8af916aa2b4c7a7855310321c744488f611f061bdc4ca8fa509123c442c887451b4a3bb4091817d1db907265a081c90e621b820e4c0eb168226545a48a0911e60a3c48c865f13460d547048b351b220dc40428cf3110615ec4688b3f15f22cd444f82230c6e3a4c4268d7b05e60a0c40c871d11221d8c68388f3141206fc6ef8b3b1ec23e0c4ca8fa5169212241a588051e9e08bc4c981f103ea1bf406a40eb967e2d044ca8b4913420a3c59a8b3b010a33cc7b088f314123a4c426842101d603b407480f504421ccc48b820d0cbe011c4d1834b10de28246c888f3122e06fc4ad87331e9e35ec179828310322cd4334871d1bbe2cec0048d071f061bdc44189951f4a2d242448e931c121d742bd889115f2227c3b1822f16aa17ec56982c108920722075cb41167626545a4886f01d50b062f983430caa0e82117cea71d26204c788873b0d96232c03d41f183d217120decb35037a1424314856e83a32cd444f85fb03d216b2075cb41132e2d044c986371d2635ec0428cf305e60a0c40c8b41051e2cd4334871d1c1222444418421132a2d244d08f4f1bbe2cec6838f611f061bdc7d2864511c207d42bd85950dfa095444f80eb02ea2cd444f82550dfa08945a08995169226847a7828f1af6021467982f305063d847c186f711063e942448e9307da0fac1a580af007608bc5a0899516920fac1f680af166a227c37e89a11e9e0a3c6bd8cf305e60a0c7b08f830dee220c4798a091f4a122474982f912aa07444798a0905f2255457c8b35001212ec06a81f10d010746269875303a20352117c2010ae21d4c3da80d481d703ac4798a0913ba197a075c0eb045e3e0c2448a9101a908be403822f1e9e26547d284891d2612f41d083430c7a0352117c54d0a7903ae2ca81750dfa3a9c7498813109a1d8c6c88b4913423d3c7c18fa509123c4410085710ea608543888897119601ea042cb3f16820a3c1648b35062a0d2459d8f6111e628244ca8b4901d624641b783710cbe268c1a58355045e021405383b70ade218433f83b2845f265459d8b49069620147a78b35062a0d244cb86370cb61bdc4418fa51d2638244c9864508de07d42bd85951216095416040eb96822cec4ca8b4910de2d044ca8b4911061bdc1478b3b05922cd44cb877f062a18dc4d08f4f0cb63d847d28e931c1208bc0d881af01d60bfc12a899303ea1654160854d0a7908be1478b410cb608bc3e287c710460a4c4c9880c845f0a3c1648b41132a2d244d08b3b0dee28244cb89930c8a08bc144857108921c1c32d88831682265c21081f50c8a165437e857b0ea604dc0ba8255137e153410080051036085448489bb03810d263e286e085832cd418a81f50dfa18dc6bd8d0701fa282433b8b3b05063e0c479848908b6187c06a8a7115222a744d682c081ab3bb457c8b35001223cc5048ea71e22154c1a4855302aa14dc76e80d4869327744a98edd14c203542ce86290a6d0b0632281f513fa165433d82c0862b1ccc48b848e858313d42b7422f9682265c14788f305f208bc5088636845f2cd45a08997132a0a3c50486770cb61bdc44188f305f2197c4aa84a31046191423785950dfa15ec57c82c109760c545488349045e26fa18ac807026e0c541d2422f8b9208ba1a4c96b03d2064218ac96f137d0b2659f8b3b168226545a4807f16762d044ca877f05810b1e0a0874a85832d242a6853c855711445808129167d0a162b08284854f0d041fa42a392aa308c4ac42a18c660702149c7330ee10a3e01a813084db11744ec426b90722082128cb43108a17ec0ad41eb80be0e2a0adc921124e0702056caf9015904ae0f5812a824b0fdc0e0411986b63664092832d0232056a11dc11d05d108de0fa86450ee1087632d80a90c8a245c3b8421791ee0d12085c6c50f66042a103ca0313c2277a0c5cb330c9a04040c541959a3e1b5c68e417d8a2605bc21685da82df3a9c45e812e82d711541d241659d3a3abc0d0415f9bea0a8c6f94023804600843fe413381f203ec29b401b820a042429b40198032006c3fe413180022d244ca8b40825f1dcc4648478825700045a489951681000600082311675049647682f2823710d42b8843708921032085c7cb0c3501de2b5818300ed02b64f5836c811f040407c856480930d3430f4001809204c40928001167e2ccc59d8b470bc62cd403f80ad168e01fc0cb84eb104e13640478b40815b220c37b843b0e2a13b40d9861d09b22d04047c8f30d4d01260248b4080eb007c44b4049932a2cec0ca8b3302362cfc0008075168e) (q (ReplayFast.packedGroup 6 0x940db824510c225941464077966a19a459f84210dee220c1b58b41132a2d2439887c5087e201c3a98137074e01a4368856d014e00940db8245051901a60ba836b0a0e095415b86c707860efc1dc82150be20f1c1a18227054100be03b802d1dba3a4c42681ad1c1235ec68380fd0506206459a871d11221d8c2168ddf167606c459f8b41132a2d240d481af0cd2108437b88831ec214041b58fa509123c440048f8300d236445a0899516922cec0d88b3f03520d2c01784bd0a9a25da017c085005a2d044ca8b4916020a3c57c8b3500122cec0d88b3f03520d2c0d78669141a220c7d284891e221f1401387ed04aa227c01784bd0a9a25da042cd7b1a0e1f64016836b168226545a48b0113423d3c1478af91f062cd400480771dba3a4c42681ad1c1203f414188190e3a22443b1842d1bbe2cec0d781b10cd2283437b88831ec214042838fa509123c4438f8449093e02146d186c50e02077c01740858246026c59a80090cd2283468380850cee1b244a74085967e108404283430a55026e74d84790a621daa034c59f0e0608c406f81150f8a364412a889f0b7e17a406787d9008e1d441d38f4f00d23a6c23c89911dc2221c298809b035e17a406788f3141a0dac22484bd07a21de44a28a9d0686055c04285f3059e069440d85a88137199426083a5079e15ac2f584190bfa1a3c7bd8f6b0ed21e4c7848eed1ded02164798a0d0dc2123c1e88cf3153a0ba436585f2805f35ec68387d906d626847a78f831dba3a4c42681ad1c1203f414188190e3a22443b1842d1bbe2cec0d481af03622cfc21086f71ec21404283871f1112116c30f80691dda3a6c23c833f005e221c07c8227020a27cc29889bf0c36253a03bc1ad166a06bc3348917122a277447040699676048c06a8da3003a186c0ee804b81422692017cf4f1dee17bc20c85d702961e4c09b8f091522154a016cb41132a2d24034858517aa160404282330f8a1f1c4118b3b167e00b40178845167e1bdc4798a09132a19a408a877f01be264c41885e9131e24c4528895b043a131c0dc85910b6213ec54b831d0f3d00be59a8247063212a403d402d9dda3d840838d09168226545a48069010a1f143e38b3f167612247c18233028a12a418c82470842208c2c08e0917aa15f42bf88f314123e94788817d0ce21ccc2df814f1dba3a4c44d8d911b3223e459d8319048e2cfc7538b41066a0d0419d80af03e63d3c0b6813f0e2e026c4278019005e00b4025821b00ee06120becb41010a1f143704107810a12245a089951f0601a411987c50f8e2d242c281451046160447981150efe20c417c8b3f167612a412384210b6a2cec18c8b3f066a0cec05781f302da155c4dc8107096505164118b490b0216145a088f314123e947888b351a0e19a400481150efe037c6c889930e6616fc41885e90e06083454e895b043a06e467985811c12226c6cc88f910321c744488047167e108476e8ddf16762f54749884d16823bb40a28edd1136366447c88190e3a224459f84211bbe2cec2ad81890b6905160a28341031105162f8896f07c20f5c440856b023205f47a787510abe133c1aa814503ed06267a78eed113e3a4c4268b4106860cec0ab81e90aa605f408c8d1f11021a540c441bd826615aa03dcb3b0ac601ec1ea4085968226545a480690b0a16043ae86e101ee02120a7cb3f17aa16d4293807a822b265c33480eb932602a2042cb3f168226545a48085167612a40348585048e16043ae80d5044a1b8206acb3f08420d2c1624085968226545a480690b0216143ae8b350cd2265c054407b87d62cec118834b0c6a05b4131829480d301a45a0899516920a2c0d888dd167e219459d4069968223cc504899516920a3c03d819700d21f143e388231676197c4d186e905120d54221808500fe2cfa042c7c50f8e208c37b899516922cd43348b3f0842021439980cf0e92043a042c993101901a659d807b09d601140cb86bf051e3d847c186f711062d044798a09132a3e945a484891d262cfc21080850cbe256c4a981bf13461ba41448aa106de0dc41aa8449088601fc6c8861f04463d3c59a8d07043e19a444d8d99111a01a459a86691c12341c44d888301da03dc39885950dfa23842b689fb01a901a608a8733019e1d742b6874915f227ec0758973037a01a41cf4115932607d2087c7e1114614aa075c5fb119902162758045032e0a3c5a088f3141226545a489191392268433a8a2d074a197403f895512e621044ba8343166a055c33481d10da2053c31788b3104501ee1478b4111e628244ca8b4901d6091c03d82330f8a1f1c4118b3b0cbe268c59f807f0cc901ee075828f168223cc50481c916762d044ca8b49010a33cc0758663021e3424749884d022a3b746bd828305e62064292831f1ec23a4c70488910ec610b46bd828305e62064292831f1c1222445a08995169224644d08f4f1f063a9c7d284891e22364403d8dde8393197c59d8b41132a072459f410f967e03ac0878b41132a04545a4410f851e03ac0f8810f1106277446841f1968223cc50489950cbe2cec0e4c2471692268c1a5807f0a9a14f2087c9150d321912075c28f168223cc504899516922cd433480eb04661f143e388230cbe043c11081c91c12216c0d680250da20a2459f80a7051a127a0e4c0eb0f8e1f144118b41051e) (ReplayFast.packedGroup 6 0x2d1c49689250512112422181c0808f00bc5a3819715fa2d24580847d1689000657e8b4916020002017cb4100de2d1c024802d11061bdc3208b4113262cec0388883005a1bdc3208b41005e1cc4370402f968e014459f8b3b095225c41b98049110600b437b8641168200bc4c9880d0c5a2a643e7874d008e014c24f834b03e6018403486e080e32cd43348997118602a2037c995169101a602e88cf168217d4283878f090205d40d686b111a204440fb402f968e014459f8049005a220c37b864116822d142278b3b005e2cd437080b90e621f14468405380ba06c41ba891e80a3012401688830dee19045a0899700de01245a0802d132e11445a388830dee190454c8053132618dc406864503ea27f43c78b3b00d2160446888830dee00b40248b41121a265c02989930c8a1f3c320880d168e2a64228863713fa07d43c78b3b00d216041c18187141223cc0288027015a01c4550892f12b901c6479890d141216cc460854b0596256c0df8953071a279c1b28a4f14c20f143d2406f96921f2404f4069968223cc4ca8b3f121a2824098895b12a6248c52781290381014e5a0802d167e01245a388830dee19045a2844f1676014c4ca832b0229014e59d8b45168e2cd43bd8b3f09520c64227807a80a3259c21d895a80932bf45a48b0117f62d040348a0d1326014c024885d0c8a04ac2b9404980a600b444186f70c822d0457e8b0100a22d1c59f8b3b0092264c40680690a0e2d245fd8a990e9a011c037844908ba110c0388afd16022d1c59f8b3b00922a6437b82bf110628cc09881370c822d044c9880d141a2d241ba834b07d21b842b48027040a18a40aa88f3102d01c603881b109e2016c063856d04aa12043704071968e2bf45a4844315321bdc22482bf08ba2c044418a33026204dc3208b411326203459d8a0d167e0d2c1f486e10ad2009c102862902aa23cc40b406f91061bdc5a0864100de08943704053968200b444186f70c82014c39886e080a72d1c0288b3f15fa2d2459d84a912e20dcc02e802d15321bdc441874d008e014c037cafd16022cfc5a4870f0696153429e404996922d1c5a2844f0bba1c3c02440699682264c03489970c8901a601688830dee2d1c57e8b4900a22cfc59a8b3b095225c41b9805d15321d340238053167e2bf45a48b010e1e0d2c2a6853c805f2d143bd802e80a7116c24f80af123d00be4b884a9005d01465a3802d16822cec029899300a2265c322405396762cfc57e81591689014644186f70c822d044c9880d11e62cfc4868a0915fa2d245808a9914661d34098895b12a6248c1f78805132e1b8431b808b0f1d00b60168b4680832cec0b983d2805f2d1422c834d03e500b65a0802d132a2d22016cb3b005a2d1427f844f0ac605cc24682ed005e010401781a900d10106020823106322d142b1817300e21252020c051011a07da017cb41005e26545a4402f96762cfc0168b41005e1cc439986e0805f220c59a8669168a13fc0178b45036206a4432402f851616043258231005d00060e58000805f09542c6402d805a00bc0208b3b168226545a48b3f06d212a4057843880832d044ca8b49005a15dc017802d16762cd45a080410e621ccc3704041968226545a4844f167e0cac21086f7110619a41b585070082117c3f785850c96120c3118255100e0e9c0374041968226545a4844f167e0cac2b1817306d2108437b88830cd221141b58507036206a4057861f069614cc2ad89310afe15f4260864b0a7e222412a889f116222a43908217074602040208047100e0d0c0fb8715152e2a4410a82a5016217cc125875e805f00b45a08995169215dc016802f00a601da042c6530b2101de5a0899516922cfc59d84a9063201fc02e824708420dac283843512e202241a581f3066a0cc438681f7014601e429185c280d3091c59f84a901a9014e0178247005a2cfc5a08995169206a41a581af08421bdc441836b167601fc25480af066a18ac0298b3f08420dac5a0899516922cec25480af066a1c3412381a9069601fc1988319035e017444184c10ef21c544678b3b167e10840fb82310146170a029c36b0a0e237c40383af0be100be0348b41005e00b437b836b0a0e26545a4805317aa160426b860900ee1cc439986e080ef120c59a8669167e1084441859f0efe16d43f088a280a701a45a08b3b005e1bdc016836b0a0e26545a4812b13460a242b8858b0892116c03b80530e661b82029cb3b166a19a45a08b3f0842220c1b588070ea608c41d3877f0dc2088424f8085004a014a042cb3f0842043c2cf40538daa1a840294069805a2d044ca8b49167600bc580812b0a0e268c144845b0b1611241b5857100ee01a439986e080d300b40178b3b168226545a48b010256141c4d1836b0ae2162c144844908b601dc59f808508421bdc4418e93109a201c44186f70a0e0dac58085711af6341c14484490b162d044ca8b4902562cd407e828310321c743348edd1d2638244488763085a01a442c86930ff21f8409a40699af6341c07e828310321c74704889106d62cfc1d388830a0e2c042b886f7026e1d4c6c887d91682265414484490b162be459a80091e2215ec44f8069070a026c11086e081373d3c5808f831dba2cfc7d28e9316823bb42f384190bae1e4c7848ef708f2048c31382cf0ad213da042cb350cd2))) (q (ReplayFast.packedGroup 6 0x281c2cd41c9960211420d1c1c9000a068a11bc01f0d8a134210dccf116662cd4683870b0b75085e6c88b3916662cd4385821a838f280435f8216837f00d432f40498d560124174418f82ce063a0c5c61506ad05ee32786db0c2500be0bd8b32805b2d144798b431666221459a8a15046e2ce40e38035005a0e64017891908921c620bdc619037d04960bd89ac823704cc2b2402f91e62ccc4428b350316285411b802f06c60be448c81250236081211bcb3312c20d8425a8a1c824b03fc5a18b33166a1b9432685cb113e22c44fb891d13e2246c09242338a7e15742bc413f914a04fa0c7c14d031d0806140827d0401064e171819302a1087e183880083e30b8c012856683732cd4506868c836b26545a041a188b611740da80e1967a03341da40c385fa222c3db408b96822ccc10f8b4901162ce411c8b3d111608fc11e8b431412196c5a3871b03a216140dc8843122e1cc4370408b9686087c0458b3b0efe10f2055c821043a00140e4408b96862cfc1a08edd16761184678835b1b9204341998ddf1e223d845a2821f1692152459c8f5103e22ccc5a38f83011608cc270844301861f0c2c2857d0afe2cf4704847116823bb46bd865b11220aac0dc82f3064e3a4c48c8dd10ec6379c21687fb1d3611e40558ee11b220c5c0d085310c921dfc6d18da50f1215e40b0821901c20f7a119cb49168e1604045cb4306822d245a389a109c2110c1b8836f0116039210dccf11a0e057c47841a19b92221c0d080230036086a117c3051679089659e80cd0dc5087e4ca8b40843b372459d8ddf08c20872090ccf1042e04846e48cf11af60bcc6e88999043e041408541c99af633c459982030391087e6e48cf11af60bcc6e88b33042e12144cc421d83462082025cb3b009607da026c38f0099086e1678648842f37246bd80810ff627a20dec0190379085614d827684231e744ce42078b02081a105cb3d0b021b8a103c4430df107e65a3836b134107c6086812882bf33c44838b32825f3a9c4488813025e1fec0af41eb822e24f4181416582ca3b820f4c29f04e5077e1f583ed036907465808736832b22640ca856a827b04f41ab41cb828a18042448f628393145c2dd41bf8d660ae20dccb43167e0d04270808b0886155406f877f084612c42958354836f1c8c4bf827b0c0a181a0d7c8ad0e3906ae5a384df11f506a616783fa82b7056c17941a782460a7c08541a587f61c9a0d1c8750d7623c20c4c5830d5500060008b4716762cf412287f4830f007c3fe4185968e16045a38183835a0a2a0b9c139058d055e07986a882ab102c2088b52819f03cc10d8002815704c420c8ef3027e1e4c412860102ae04447ba82fb1506041c2c18154800300044ca8b40809309ec085400180022d0c59f8b4702e6012427082a716762d24221854707ba0d04210866911062d040c28b010b021dfc4cb899302c2156c06784070c8a0dbc26784c503e602ac2a2816d030506165a48b3f1686110c27083410b3220420c1c255137101265a081730cd22d1c5a48183160216044cb89930091060e59d8b4700022d0c59f877f100905f623689c082e72cd45a4800116862d1c2218b3f02e613841a082470b320d2a0b9c0010a1a2d0a0adc6ff07f5052e08382fa8007060c001814a82b3041c187415782623bcc20c813f02ad014e07e86ff00a5055e2fe87930ccd0556391833d1eaa0f920a7cea70bc223243b1414b9dfe3c040798417081e08420a4c3290bfd05163b485fe827f3be478541319dee17b2095c5cd0ba504a62dc85d08017002c2e841158b9a1742088cfa508e9043e7d283e2820f3e941e640e98f8a1202072c90b1691035617c8a28819f157c59f40c78fde2d1a061c541168502e62da8b3e816f03a42e340b590122cf2058c0ed09e502b64ca85a2814301bc296409f8cae0a4a04dc1f9166502362bd8b3c806f0dd401b408b889a2d0a040c06f018501fe0d987da80f7264c5a04077801a069a038c51502dd01be179852480d3042c4c24061835608da029c2571119014621685ea808f15943d38384805f28541cc402d942a256a014c36304862572000cb41005e00044ca8577169100065a38051166a19a4000802d121a081c5a08997132626545a48a0d167600bc056805311e60024037802905f213fc418880d0c6e183c28c820b0eb100a60168b410002014459a802f1326265c3348b3b132a2d240378053121a081c1d8802904aa1c0c0238b41167626545a4877f07aa2cfa023c0690aea0182014c02d168200040288b35005e264c4cb8669167626545a4806f00a6243410383b100e22d0459a81970cd2243410383b1167e1dfc4ca8b49141a02b44228173089e07ac1c589b906c617ec12882bd131e00a4124804680e301a4030817500be1832037c581034501a659a800911e624343348a0d015a01842f4880d0c6e183c2e28adb0a31018659a890d141a24ac1b1405396822cfc3bf899516920f545a24051967e00bc5a0802d0002114407240498c8a1c944704047921a037c3bf860b02b6052415e854703e602dc05a849900f2126a000cafd169200b4017804700a215dc5a08001166a28345a3819715fa2d245808bfb015a243447983630cbe258c2fd804880a300bc57e8b491676011c0008b47005a2cfc03f8b47032e2d04504890d11e6197c58082888093) (q (ReplayFast.packedGroup 6 0xbcc40c88950e3a22447498cf106b635ec179881902520f043b18b4706d6141c26a825b053a10642fb879302d61aac23c8123034e368c0ee829680d32cd4683870b01b2046459d8ddf1e2211e4678835b1af60bcc40c812907821d8c5a0806908320ab42fb82e90f2636940fec0470d5504ee5998895168209042e481370e2a2a4409d87ad13120d5c25587f10fd2278c339824f08fd05ae5a3836b168209ec023834502d61d520f0cb471dda02bc1f68edd1e2211e41164199967e2d1c187821106d62ce4342845b035a141c26a82071e9e0cac0688239166605ec46d8d91065e1bdc1208489112a35ec1608b351a0e1c2c0cc8987026e1ecc749886b1676377c76e80a083332cec5a3830f168208e40cc8569015906665a38b39166622541b58211061e236c0d6850709aa1a1422d82c1166a08e40bd819913ae19f20cccb47065e2ce41858d7b1b222ccc44a836b04220c3c46d81ad0a0e1354342845b05822cd43858d070306081c7a7832b01a208e40bd86f70482122418e86330caa070476e8ad715a61fc40cc8205120a07842e78e9303fa2cd45a08b3310d6218457d82b3006a239434941fd8142377a0f0cb330e960d5c1de87a90eee078437340a199e20c5c15e84610142045c1928479116a0d6c179881902520c9c3b18b4703063d8470582e91e2207f20cccb4104820014475819904e2205c4dc80a706010b065a38b39061e0844066822510d61adc22a896d04ae2cea0efcb470886058c0ef82c0865f2b1c187432b861e08445a38b411686110c0b4431d84222d042248168861f1b7c5a0413996822ccc080813885f72d0c7a786c305f50ab6155877313960ab4182c2a5027e0c12169c071105a1dca0e1c3210385072e2bf8503120106be48689e112f5052623c86cd0d5621c43c98ef3029104be5a3828909aa0dc424f405185c2377c74981af0d3e098c097805082931c8c0a4405180a21aac18241c38bfa22fc169408f9d26070c09f8ef30f260cdc2fe8111011e05120a4c3370fa605240e5430588321e4c17dc5fd05a720940e5c1110572041c0a2c30f04220bea027c6ab0f26209402786011de6044443882fb003204cc08384e90571043e3b98871054a04fc0a2404f809e20947b981cb021d0b061698b48846708cc5a4416382c62d1a08dc6ab023609da000c001167109e645d823c836f243c239823c811f041c15c87d30e46023c0db41b59dda06d2122cb49048a1772124cb490a9a08e441a423d968e2d147b08489058102de05b86e0836b1d8c182414b90e2052c1564001800206d45a440759a0e35ec3ec820300e907c611e824880eb341c59a887500ea09e20d2cd7b05061aac13b8eff1e0209ec36689d3021606920d4cd7b050605bc3b987fb0046006c0d4869e833f08ac5a08b47033e07c418e425d85c6067c449825c860b243c23c830483fb0ab44e581fc8317172434d4173966622545a08a09048223cc2e4813702e61d2c398895b0276062c41143298bc21d8c011801b059e016218fcea702ca21cc0fec13f054a0b02093cb41141209044798b3303fa049c30a882282c7110c0b1431d967a0b8c0cf87b684d7008c00d82b504d508de6848d9119e235ec18b823716710c56185825d060e1f92182c6ab05810c0e41282b885a32ccc2e482d085ff19cc255414588321e4c0a2400b82b2002a178c2e1001505660ad88ac828b20940a2815885db143c285879085a31ad41ab42c5886628143978866856b008c00c82b4849b3bb41264277827e0b12126c277027e3bcc197413d895e0f2a09cc0f9136901b60368969052d04666ef81191675049e0938955027204f2064cb3d049a032416842cb88960e3c1a58338859333c46c8815b166602044368432834736446788d7b062e068c59c411d9d4e33c41ad82f31032053c2f08891023a01ba146cea710e60a3215ec35b00a6206414786ff00dd04d65a186f7166622541208591026a18cc2e484aa84b70a8448784791dfe3c0413d825b02450ab64e581c2846f377c59d8cf102b62ccc09182370231090e599864f0f0908ee6788165047621c20b2cea702c906de75381b684832d141218b3b168e2cfc3bf83d4809f2094300811105f6041c15c82bd1eea1b0c02782408297008c00d82ac821f0ae4087814a82b30ae40878158858f06c430f428d8756232414642c59dba21c2160c793066e17f4088827f0a850a9677682a480d30d6c0298819025201bc2ec88910ec6243c1508eff1e0209ec23c89d300d109fe41282b9020d08f64e2878a83df0bc437d8e9d04fd07b60f781ed0479036e20f82f701b5056e1ad815b1671063659c889b03190af67be88e8821f3dec08742b99ef623a2155ce9d11c504467c181108263232c09842a58bca04c2150c42d02610a4e46585e680df01bc18f428f90ee0c7a146c6030f4109de4438ee283e308ac0f841c784ee071a0d3c1a71675036602980d884f323c459c40b781ea02da136c01704d909de029878c8103014c6c8832d0f1a020459c4273864e053a131c8910b56053a040c4630dfe020212bc3ed0c49094632c8770839f3424268832c80c3208c03040ab99e235ec18b8ddf1b9202aa0aac15507f907360e781cd04f1092e6e48b3919e20d6c6c8815b1ba2341c0af81c684931e2c4e3890484872d044ca8b4880a7014c59c423d8dce) (ReplayFast.packedGroup 6 0x10659f8b3b00ba2ce405b8b47061e011c1b48971063217e40204047808e2d1c187804d16822ccc32d89970b02026c59c803500c902de08280f902022ccc32d8b410372015406c409b81da03dc054404d81362d04012805d020a089c07c81011666196c1878b4706d62ce428388db0d0a060c0d6845b006a13540d580d9126a2cec5a384e7035a0c3c2a6880105be09a412b828512da013405b40d996822ccc59a8a0d137d026e59d8b41061e2ce44ca8b3301b200d404d80f50e66275412840f59666196c5a0899716720c3c4ca80d9006a011c05480f700c9026e5a0805d1666196c4cb8619008e026c06f8915015101e63b988710609017602e830f0aee2ce2032cb3302762d0202ecb3900ba2d0439887330dc1017602e8047061e2d1c2c08b3310061f1c3e288850cb6192c02a806501ea0182032c6e11681017659f8079061e2d1c599865b06d62d0459c81f911b6141c0328b4308b62cec14280851d26055402e83ed179214a42978025035a054449a896d009a04bc14881ab05be09a417380b682ab2d1c1878b330cb62ce4032845b0a0e0dac46d8079168201740128625035a05442a6896d025e09a41ca839b07fd02de1ca839b02aa07da042cb330e0a1cc405b405d861e2d1c1b58b391666196c032844f006a2d042838885008e05ac599865b16720194224830f168e01e418c805d097a141c15d81750dd6113c5a08e091e223d844ca80850e661b820b5c7b90b3e1f143e3813b93260182042cb39061e0a145a384df09ce2d0418c805d07ce000c12081f9168612247a78cf11af6364418b8edd01e205aa03ccb330cb604ec3bf830f168e110c5a1844f16662ce401a80690cb6141c6c88b41132a3c44023836b031602740cc830f168e110c22480f109da01e4042839d1d25066626a87df0c61062e1878b4708862d0c2278b33167200d40348b350e1635ec678835b05e62064683806f0252196c08983271bbe2cec2838d91168209044ca84891ec23d3c2248f111dba011c1b5850107223a4c3b1807909aa06b43188e090f8a1f1c08c82ad0fc20ba4243890511aa018209dcb3900cb0c3c5a380f106d6236c387834b00c901e659d8241061e2d1c2218b430912113c7b08f4f089203c45a084ed097a19540e084c7068601e4704815107d20b7c13484ad0836021203ccb33166a1c2c6bd8cf106b60bcc40c8d0700de04a408983270ec6377c59d8edd061e14045a38119055a0ba46d18da50216086403c83e9026f106c2564065968e28645998885008e0c3c1b5824103f2141c2a785591686237c3e389e50e0e04dc31b806480d32d0459a8a0d166619dc32d824114ee29d431984b7096a172445882fe808f011c18785771671011e59f8b3b03322cf4108830f167207e45a1804716662bf406c8f6119e20d6c6bd82f3103204a4704869d1d260f0407c8b410202159430c8105027609042448edd1e9e1c7444887631dda3c4448784190bfa04440a28107057220943c986ab08f208dc4eb8242808f2cec09d8b4700d213b459c830f01e22ccc44a8319008e04dc0c581b30d05011e187821103322cf457e8b3901b204ec0348edd03f23d3c5a18cf11af6364418b8afb15f23c4402387310e66069a023c2411ec22d1c2768489061e03c47048b3d16662d0438282b31d26011c0b541a78dc22d020b5ccf106b635ec179881902520f045a38eed0462139c2768b330e3a22443b1890f083217f40888145020e0ae441287930d5611e40918da30216082414884ad134e0e1a05bc0b7168104ee59c8199167a2fec57e8211061e2d045998b35141a2cec06c813b006a04e209dccf11af6364418b8b3916662cd43858d07057a0d6c1798819025206647048891064e2d045a3806909da0904108830f03f22d0c2448b3d1dba3d3c28380f115f62be45fd8afd112a140406c8f61006a377c09d81190c66144c0b5885d0e6201fc34980b70caa1ae47498ad30f160ba478882ac82d72d1c0cc8b3d15fa2ccc44a8bfb061e03c403484ed1672084406c803502763bb46788d7b1b220c5c59a870b1a0e0af41ad82f3103204a47048891064e2d0408c8513048207e45a18f6109123b747a78afb15f21c141598e93008e11e412d86ab064217f40888145020e0ae44128f110f2504ee5a08b3301f603fc09b885d096d03665a3828b06d20b1c2ee406983322cf459c8b3304220c3c5a3836b09fa00d457d8af917f62bf47048b4100d2036459d8b39061e2d1c1b58507166618640fc8b430f721c1444a8b4706d62ce428384d50a9e116c05780a50632089c0d8887f1d2613f47b08cf106b635ec179881916661c7414e8891068a04ec1d286b313e904ee6788d7b1b220c5c5a08b47167206c42a6836b11b60d2c05780910eca3bb476e82f306b6206409483c10ec6096c6ef84611e2209040fc8b4309123d3c2808b331a1208dc0f082ad1e02065441089d103e2170206ccb35141a04e2034c199167a2fec57c8afb061e2d1c0788211167207e45a1850706d61ee457e84d50362189c2b4854d11b60d2c2a7845b015e02443b2813b1dda2ccc3828e9309fa3d8412084891dba3d3c6788d7b1b220c5c704850100d22cec5a3836b1672141c26a830f0a9e116c05780a50632236c78881b106963bb443f81f916862ccc3dc87051dba3d3c6788d7b1b220c5c0788e0906b6)))) (q (q (ReplayFast.packedGroup 6 0x60c76e8f4f1686382c678835b103204a40178ea710962244776899f04e6243c026823d1a0e1aac08c807080932cec0038b39008e36447888edd168226545a3882904ce09b411c86a50306382c0d6804d1dda33c41ad8d7b05e62064094884b005e22441398ddf1ec209045a184891e9e3a9c5a38b33166a341c385811902de22f4150831f009208f2026c0e10196116c4054047968e001c5a080470b021b7a023c08d168e001c59c81ad005e2d04504824111e62ccc023844309c21fdc26c8953030600d2023c0071672015459d8b391686011c5998007168e09040178183006a03c40d688951682282447985c902e6120c026891901aa0a8c09381410e621c52026cb330b9203fc07d8b47035a2d0412088f306c6197c0a0812f0e2a095c42f86e4808f00bc7538cf11af60bcc5a180851d260d6c4258d91062e206409485d906523b740038b41048226547768239004a2d1c59c81ad1666060c4af82dd04be09a417382df1e9e18cc023891903563c44026855d0ac20f6c5a982ed121e08f435587731026044c02c810b023e028c05d4055968209045a1854d132e03e411c8025168e06b44af82dd04be09a44798055122a245c0268823101a18dc2b4863f02ea1dfc14b8765014e274c40b4055968209045a18b33168e00bc0c18035141223cc4a9809f008e18dc52786eb0dc1013648b8915101a2d04120829502ea289c4cb81f4808f2d1c11c8b41004a06b45048b3304822d0c0c1803512be0b744ca854d04be09a4479865f013e0a243bf85790eca15a41388297014e265c03d88170c8a20340fa802708d9006e5a38443168228243fb806c800f001c1088b391682006c48a8917132e02a200dc211167a2d0459989970036264c32280550169006e1088b3d16822ccc4cb809f01d5001e0468b39167a001c5a08a09168e110c3fb808900da2cea003cb3b167a2d0c0428e93168209044ca84891e9e006c76e8e0919e20d6c6bd82f3103200bc7538b471666001c68482310bba3bb47b08047020203e411381050aca145c037889110260172023cb41132a08c42a680a1167a2d045a18995000e02147498f4f003638240178b47046217747b08eed1af633c41ad82f3103204a41e08d09023a09042448edd1b220c5c59c8ea716822ccc6ef884b046e224445e80710d9a096c03f83e90ad2013453b8a750a6e145c08d890510e20ba47798851008d01365a382310bba3d8459c831916820904479828704e2013405282971e220a7c29c810e81431dfc29a408d968226545a44089932a2d02036cb4713420dbc1b8861f08862d0412088f3166620442ee81bf134501766bd8cf106b60bcc40c81291d260f04684811d121e364418b8ea71bbe08dc15486cd0d56070c779823b030e21c2026c45b1672127c057882e800f3824678835b1af60bcc40c8129167a2d0c0428e9307822d04120899509123d3c76e8d91062e00bc7538b47046217747768f61000e040407c85651bbe212c194889104b6204c15486ab064217f40888145020e0ae44128f110f25001e59c8b3d16662d1c5a082411686265411885dd006a1534078802f11e6001c0448b3d168e03c45a18b3916662d044ca82310bba00d40038b4104822cf45a18995005e33c46bd82f31c122ce46c883171dba006c7a78489010a3a4c1188b470bba3d84753835b103204a41e0884b06522244409807f005e3a9c59e8b43010a3a4c7048cf106b635ec179884b1122204c40c81290782364418b8329168e11245a08241132a08c42ee8f610a9a2ce400d831909123d3c76e88f307d215a44d68271153a0134243834300da042c29c81231e220172044c535084a0fb41f580af05120be40924007848200bc5a080091666225453b8a7114ea29cc31985c905a205cc1f987e9152e278c339847f000d01fe75385291e220a440858539024601763668078809b09045a08b3d00122ccc44a8ad715a61fc43f087eb0dce0d7c1ab89e316aa227c003873d0119006e59c8b3d00362d1c22187f71682282412088f31666268459d899506e220444d188dd037d006e678835b1af60bcc40c81291a0e2ccc59a870b00de00bc704889104e62cf459c80b71dba36447538b41168e09045a18f4f091226540428e931676377c08c88b508f21b3415282310bba3bb47b0801b027e3bcc02381c304f6042c477401b805e3a9c3668d7b10e2052c011801b059e214a023c321038617f413d81110a720514126827e80832cf42c081a0805f0c3c59c8577168e010459e8b39035a0c3c11c8581166605ec5a38b390a0e0c3c0208b3d0b0206b41b5802f06261b8c06480cb093e1a1a017cedd167e2d1c59c8507061e010459e8581035a081c5a1872b0dee2ccc44a8d7b048212247a78d9106d62d0459a8d070e16283402382270c3206e401786b30cfa04e412a8e9313ea182c02f83a701120f9c484861b068a01fc3b783430f462cec6ef80a0808f2d0459a8b330e16341c76e8b471672141c1878041167a16040d6820716861cac37b8d7b048212247a78d9106d61a1422480470fe226540cd8135120a27b47498b3b1bbe0282023cb39061e2d1c0208b3d166a081c5a18b33112a0904168863316762d1c59c8507061e010459e8581035a081c5a1872b06d61a1422481c10686135459f854d047208bc5a0870904d21dfc056813707fd) (q (ReplayFast.packedGroup 6 0x8600d8b39168e2ccc01a8b4100fe090200dcb3900360c2c59d401b968e2ce40d686c50f6600d401d82110042267c59986c50036041428b8b3f000e37246c88cf102b21c745a080251c16098c448808b168e2ce40d68da51b4608643c48035007608445a4823900560fb422182d901923d3c12580651675008616a8afd169200ac0068b491682282412088f3168e2cfc1f686270ad201c200dcb3f168226545a3801b06e2042c01087b3006a09043198b41011623cc01d8211003a2d24313802b0ad2019c138808c80373b740428b41004a382c5a38b39035a00d401d82111b22006c4ca8b4080372d240ef828b00560fb47a78f111ec2032400d408d967608ac4d2408b807608440b48b40811306b410884490f060a245a4850700560034009801501ca2cfa042c6bf167100ee01d8b3880f7034c05c403b968e00ec5a0807b00d706b44ca8b490b02117422d806a80bb0b94115805d0b02020e4ca8b4880f72d0403d8995169101ee5a0858102d100ee5a0804d132a2d2411c80ad0ad22cfc3bf893708b611746148dc91b220b84678871d003a007c07986bf1af60c5c01a824116661ecc1788da51b461eac01d80cd00fe00ac479807080773bb45a0899516922cfc3bf804d126e110c7a7858100aa060c6148f11006a2ccc76e8dc91a0e0b240248327010602142808edd0ee600d40d68b41132a2d242c080d116662cd4385804d047202b42b48b3f0efe24dc22d845d00aa15344c989971852090447987371d2622d41258e0b144a222c038803b00f625b2042c6ab047a243c3b187371d25020e7888ea704e61c4439b890f1d2609e203fcb3f0efe265449b8b4908ba116c0668581044a06b435f8239018602b42b48993132e30a43d98da51b461eac06888f300e2127c4b6822100f71b8422a88f480e32cfc2a680910da605f43b2406f968209046d280831b4501b6062802a80d70b942508647167501a620e8095025a038a030c00d002a08d2020c30b167500ee11089950f3500ae01d8cf106b6001c6e4810d02522d1c59c81ad04722d04599802b0b023a9c59d8ddf0666067c230805d1af60bf4179869f022e09cc034877f132e264c0b4802f06ba2cfc76e845b08ba010424f8f4f019a0d54322822103561b8403086ed1026109c7494069932a2d0201dcb3f00d22d1c01d849f0b0205a45a040698002026401580c105ca147421080ef069e0cec3bf80b880c70b9410f87d4805700ac4ca8b4080572cfc59c8b3b168e16045a08069009a3724683889b021a364438e80631c16224411c8b470b021f540af8b3516661c2c67881c7035a10c43848263045e003c015871b03563d3c3bf806480d3127c0b440659d4e22f42c082450a9a3bb417382391e2212fc119856107b60bb4149823d0d5605bc76e40639b2201346e48d071136043438e81290a9a08e45a381ad166a284c2c08ea70cd20c1c3bf82490d1610243cd8b4508923d3c59d8801062a0b945a08b3302be0b2402488f30e160dc413980630356019459c8241006a2d1c2298b33111600c454c85cf13da03540c0815d08f5019676e8e9310260182031c1ad0b02246448681631e9e06ac2298e93060e01346e48d071136043438e81291d4e33c40408edd009209cc4098b3b00c308e42c0854d097e3c4440082330ac20b9c16f82ed1dda0f6c0db405d835a01ac384405988f21dcc15a88a680ab2d1c0d6823902f62cca029c71d04c5013600080068093045c4f4404786d605ba01ac007011500c659f8983073a231a017cb4708860d1a016c007167608c40458b41048218cc10285890091006e678835b000e37240868333022a22441938b3b08c2377c6838b33166a1c2c029869f0ff6144c7768d7b0436208415582d3054209040458489168210642fb8793027e1aac0b28eff1e0209ec28089d3021607bc03c4007967e001c0238b38800f2d0436f8b3b1682265c0038b4700362f5459c802700362d1c2c08b3304222ce459e803501360192013c063168e25e41b888648037013400d89951681006e59c8007168e006c1718239004e1c2459d401b80362cea013c0071682064c59d401b96722cf45998b470462177401a801b168600bc5a08a09048223cc4c98997015a15a401382f90cbe28444c585a713ba20340bb8802804f001c59c877f005a3c4418c8b411dba265c4c98cf11b22002c1ad815b109600bc704889104e6090459e8b33168e08c42ee80351dda006c7a78b43032e1afc2758ea7025e146c481849d01e6243c20c80310d5601c409180610c8a1f1407480270206073a016c54d0efe14f42248b47168208c405685691dba265c4c98cf11b22002c1ad815b109600bc704889104e6090459c8b3d1666177401a8f611dda006c5a18489000e1afc50488f31d4e2cd405b815f0cee0024091816f0542018432280690f8a026c01385ad15f200b429b8a9d0aa63c4474981488063090400d8b4309123d3c5a3800709d600c47b085fd0222051408382b9104a3c443c94007800e2ce4023cb330cb6193c59a865116822d1c10589951691001e003804716822d1c2c086de808f2d040238995169101365a089951691011e5a380071682011c22181688093163c4d687be808f2cec02480071672011c6788d7b1b220bcc5a381ad04721a94414826704da3c445998101020a145c5a080f90aca) (ReplayFast.packedGroup 6 0x252406f40438d32003c5998b47167e110c0068b391676111c035858109c22194000850706d61d3c05a82550cb62d0446b882301ce00ba01ecb3d040e02841f6802a805f152459f800d16722d1c223834b088601ac432800106d60d0427080610a0e08c403f857f0afa14ac0b0881f0596059c10983ad03f5003e59f809908421dfc511400d96722d1c0d8800d08861cb2006cb3b168e0dc42708b390362003c00684430f2e031c00040278efe009c1188b3a804f2d1c2718b3f0682017c01780270086223c01e8b4708861af459c403d80022cea017c027168e138c0a98b39032e110c59f8549012e0d0401e802f05ee0bbc3bf8a230eca106c1bf84150a0a135a017cb3f0046025c2a4863b0696023a013cb3b168e138c59c8197167e008c2a48231088e203c5a08b33004e00bc336865b010d00be5998b47167e28240178211008a1cdc1d2402f8efe00ba013cb3f004608c40a981e916722d1c223844309c60d04419819701ae185c0ed82f7004e008c0a982310a9208545a3844309c62cfc1a08833167209642bf808a804f009c000802f07da1c6a024cb39006a2cf411c8581009102be3b188b5006501b6776806c811704f4157407b9b922cec6ef846100f5009670580251c1102161188581061a0972037c0351532008437686e080db09dc0de86aa809301b416b4035968600d43bf850c80673bb405d40298b02018a000cf61000211842c08e09167a15f42bf8f11042237247538ddf02562cfc76e8b411dda00a45998cf1006a025459c81c900923a4c4488273006600a4678815b1b2100ce048816f0d9a013c05b80851e9e2084037800104222cfc5a08a091666160459e865b1672111c02281c90afa15fc5ea82310a9a054c10a8341064613843f384f90066106c3bf807f16a501be6bd806f062e3642037c0011b923a9c43a826b1b461e24001808a808b153448c835513be1dfc3d84033903e1ce401980d7039900a62c08bd51e2208440228b3f000202645a28b4111e62824776854d1dba37242308ddf025608c47048b3d1e2224342288cf30092224413980af091200a43bf850c805301e46bd84910d1221e44ef877f037601bc13e8281125600a2057cb430efe1432022ce93008a02bc0058b3f084213841a082a70a56111459c40af96862d1424480011b9211846ef812b1af60a0c08683330b023824448827300162cfc7768b410a9a3d8411882111e9e013c04880b301fa006c683404f9d4e204c76e816f0d9a02dc00b8419003204cc2b5804e80373d3c75380011b9235ec141810d0666224440984611bbe04ac1398edd1672364418c8247035207cc05b816d0286106400d8011015e1e4a022c001167e02645a0854d046215f42bf80450d1221e41588299099e13140e280ad040101e67a7800119e6012444883111ec2372475382f3012222f40b7813100f2106443980110f261aac77f8f0104f6104c30d86491b220c5a008cf61168a2d0c7a78489002102f61d58276817704c41e440b99d4e0a344398276816f3b7477682a081232cec6ef8a1e80f71a7c03d403f967e051c1a5803f03e5023e321826e810f0b6c59e407b8ff6229c704800510e90136196804c80c3106c06e83a8807f08fc04380bd0122153401d803e802f3b7403c40118bfa0c0c03d400b8022005c00540078026018459e40018002001a03dc07b011d02be0d28b408157001c055406980d22cca026c04d0439018e115806281530c6c0e540a780820922051c231008214ea050c23900821e62047c08f0289027e6c8804d1091026e6c8804d1b920b8204ac241091200d2047c041020d023602082fa805f0104017404f8082013a045c041029101e6020807880a30104028408980820ab2042c041011d01fe020823280f701040884071808223fa037c04104a501ae020881080cf0104332406580821e6a02fc0410811016e02083e8809701041c9404986b60ccc086804d1b9101064ca8b40807701ec201402d967225c412389f880470004003402191161e5200dc0230032213a002cb41000a2d1a005cb3f069616f2002cb39000a00ec108806b02d100165a0899500362d1c0428b39035a33c46c88d7b062e1ecc0038dc902b21c7401a84a5003a007c079800b04822ccc01d8211169208e426e8f111e9e05ec1458f610042341c1648049064e001457c81d903ae382c090802d0c661f447498edd036900b604280211a0e001c6788d911af60c5c5a4803b000a2be4705812103ae07640ea8dc902b21c7400582c900920c9c59a8b47167206b4108828b1ec2006c26e8f4f1e2200d4068824101121b14252801d003e03cc6d285910e7e0fcc46c8edd1d2606d2002cb4700360dac5a48b390076084411c8b33035a05ec010806516822cd428386871b4636943d787b50d8a1ecc01a8241003e00740168b49168e017c0f281e300b6036424f8005009500b60168633037218a40f383c500e2205a016cb4716922ce401d8211035a0194145803501121b143d9801d00ce04140168067168e006c1b58b3900760844599802100ca2d0459a85070d0e368c6d287b5048225144af876704e201bc56d89e3138a07b2016c041005901c62b480ac80cf00845a38b39035a2d2401d8211051608e4599817b0036141c5a0803501121b143d9890501b206e415b89510b1d01965a088f30481))) (q (q (ReplayFast.packedGroup 6 0x19242db8e0900c633c2012c14f002a1fec4538e0900c6085a00acea7168228247768edd001a3d3c788816f016e1064008879302361aac36685651d26243413240139a0e2cec01a848904622cfc5a38b390026112451780150f0200c4017836b11b61c3c033401596762d1c00080a3004d004e003809f0046026c1998b3b08c2377c6e48d911a0e063434f8117064e001459f8b47168200243348f61006a12245048eed04623b740068f4f1e221dfc4c9899700fe00540138781002625244a88d7b13be1f6403d8513004a00143228669167e15340068035035e27ac54c8983033a1d1c376834303a6164c24988b8804b3a4c0448479015e106400887930d563bfc780827b0aca27344e989ab02161b042b780250b6d00560118b3b046200145a38b41015a15a40038d911a0e063400486691ec223cc01a848914123bb476e800d1e9e2ce46e48f11135a169c5398a7114f200dc003803500462cec1188005168e2d04056856903221b0447989ad14e229cc2d3809f01360ccc2308ddf1b923644683818d0d3e045c19380091ec212245048eed1dba00347a78f110f02004c6bd87d900f6144c00a8e93011211e4057841900221e4c3558eff1e0209ec2b289d31356042c2f1856f004a0b3201bc00101621b840bc8177006e063c0c985831c120c24028889f0c720ec201bc09f0046026c1998b3b08c2377c6e48d91031a1a7c08b8327029e00145a08009006a1224776800d1e9e3c446bd87d900f6013c00a8e92806300145a086e10e4900be011809b06662cec2308ddf1b9236440c6869f022e027c1938b470b02382404885130afe15f47b08b3f1dda2d0476e800d1e9e2ce47888e930d7a022423c80af1af6208420c87d910ea007e0088da3003e1e4c06786aa804f027c011809b06662cec2308ddf1b9236440c6869f022e0c9c00286691ec22cfc5a38b4114123bb476e800d1e9e2ce401a8f110002053c013809f0046026c1998b3b08c2377c6e4869f022e0c9c0a78b3f000a2d045048eed046215340068f4f167200d478881931c1202440278e930e6e00bc01184510efe2ccc17a8451167e1ef404c8275083a0534201803b00d201f4356402f9666026400740279af61f6403d804f1d261cdc599807900ba3822012c6b519e500560028669035e0ec449d89390e4a1f340b886e0802715dc59c40079bbe008c6e48d911a0e063434f8b3b08c2001c0098025114d004e68380070f02027c011809b06662cec2308ddf1b9236440c6869f022e0c9c00286691ec200d42448b4716823b740068f4f1e22144c00982110b023824012882101123a4c48689930762265c499893b127219140498a2f0419004e011809b06662cec2308ddf1b9236440c6869f022e027c1938513000e1e0459c8b470a0e042407d8f61167e2d047768edd001a3d3c01a8f110026008c04d8333167611846ef8dc91b22063434f8117013e0c9c2898b39000a2d1c28380fb167e3bb45a0854d1dba02bc487803305423a4c2b582ab008e15dc4d18203002a2082009c41900221e4c009802301360ccc59d84611bbe37246c8818d0d3e045c59f8005168e153476e8b3905a611e402382ab1d261ba410188211c1206b400c84d4802701b43558eff1e0215ac209801d129a35ec10186f300262cec0028b47129a35ec00e8023168211846ef8d91006a37247498a990e4a009c59c8005168e141c4d1836b1d262cfc5a0854d0029009e013888103de33cc37087310041009e0118b3b08c2377c6c88dc9166633c438581ee8027004c0444025968e341c0118b3b1bbe2cfc6c88dc9042e080c17a8421129a1dfc03940198efe00c200ace09004a06b401b84d5069600c2003c09f0046026c1998b3b08c2377c6e48d91031a1a7c08b83271ec23b745a3800d1e9e3c44000814f000e05bc00a802301360ccc59d84611bbe37246c8818d0d3e045c76e800702de3a9c45e80fb167e00145a38b411dda2ce4013822901f6008c04d8333167611846ef8dc91b22063434f8117167e3bb45a082310a9a3b7400c83110ffa15ac749899b0d56204c1018058804f02e405e86ab0d9a143c285856b1d2600744c1800f1af6080c0094015816e1e4c20c808c802720847048063166633c445b400f804608c459f854d168e2ce40cb84eb10f2036c14d850509aa04bc1c0837d0a55001e6ef80231b9236440c6869f000a2cec5a0846116721fec4538e090326080a002cb3f167a0014705809b1b222ce40118dc9001e14045a38581035a141c1b58007166633c402a815b0e3a16ac44882c30d0a061446d84d51af6116c1128317166a341c162870b0a260f647b08095166615340068f4f16723c4476e80891d2627b41cb839d0b9e1dfc1ff809d0b4a25f459d4007801e2d1c59c8b3d035a16042a6823900ee001c3bf8064801f2d1c01a8b3d00560fb4011801500263a9c0028e0b001a3d3c04d8d91167237247888581009208940538b3319e2025459a8d0702be3d840ad8edd0e16020414782c500a607ac0b788bd0c92010418f400d967200d42a48b3f168e110c01e800d168e110c59c800f042226841b7877f00e1003e0078b330cb6009c4458b4709c22d04120800d08862cfc2a48b39006a2cec118844700d621941a585810002012c283836b0ad21d3c13080b504aa010c3768179084e00bc479860b0b4e) (ReplayFast.packedGroup 5 0x15dc05582ab01120b4c0198e930832264c54c85cf002219143c9817f0311001e0038bd503a200ba003c003166a342404f802301360ccc59d84611bbe37246c8818d0d3e045c1938b390aee068c45380168007008c59d846101360ccc6ef8b3f168e027c6c88dc9000e003c001801519e1000e0ad869f0006045c70483270b02021412b8d7b062e01ec00b4003813e008c04d833311220c9c0078781000e2cec0028b4701522ce418c86691ec200d42448eed168208c476e800d1e9e36446e48f110122144c0018007001e2d1c59d8971167e12a4009800b03e5000e5998cf10aee35ec18b80030046026c1998891013e0c9c2898f61167e00145a38b4114123bb476e800d1e9e2ce46e48f110afa0744749808908f202bc3248419003d000e0018223014a0a7400c800513261c94322806e80333a4c0448479015e192420c801d02ae004200bc5130005005659f8b47001600b2001cb39000a2d1c1b580a912e2141c18c8b3f1dda2d04118854d1dba00347a78f11002a06c40d58683025e139c001890f083200443c986ab08f200647494015967e15345a3834b00c9004e5a382471671003e0038b3b167e00145a380231dda2d04118846101360ccc6ef854d1dba00347a78d91167237247888ea700020024704800f167600145a38001000e19a45a08a091b22056c6798cf100261cdc59f8d9102b633c42548023013233cc1758005168e2d04118854d167200d44c98a990e4a1dfc2e786e100b625dc03289970dda1cc40d880bf00ae27f43ab803910f2083c261828103fd003e0298891012205bc00a80b701f6106400887930d5604fc036850f0a1615ac0b286cd003a208474988751306003c6bd831719e21dfc254824700c9004e59d8b3f095200247048b4700463bb4118854d001a2ce47888e930842002c123803f0035002659f803504ae00aa003cb3b168e008c230809b0666377c04f8d9116723724683818d0d3e045c19380070026084401280130422001c04f802301360ccc59d84611bbe37246c88d07031a1a7c08b83271ec200d42448b4716823bb476e800d1e9e2ce478887810aee35ec3ec807b0a26009c011809b06662cec2308ddf1b923644683818d0d3e045c04f8327167200d424480070f0215dc6bd87d900f6144c0028b470026002459c8005168e141c1088b3f0a9a11244bb870f13460d2a004caf9168200247b08eed1dba00347a78f11153200c43768731057e00843608b3319e600a403a8e0910420aac1698033002e10640f780111b4a1ecc0fe87928063001439286e11681009e749808908f202bc20c80110f261aac77f8f0104f627344e9810b0d82)) (q (ReplayFast.packedGroup 3 0x347a7809f1b2237247888003166a34240c6869f022e0c9c0028009029e3824048816f016e10640038b3b0006001459a8b4700022cfc118854d167212a4123877f00c9001e5998cf1000e008c04d8333167611846ef8dc91b22063434f81171dba0024704809102de2cfc7768b4116721aac09f8eff1e0206540b284130099001e3c98010800b2cec0018b35002a1e040018d09006a12240028b4716822824599865b000e2ccc3c08003166a001459d809f0046026c19984611bbe37246c88d09031a1a7c08b832716720c647b0803509122cfc7768b4104623b740068f4f1e22088c12b80a51c120a7404885131116) (ReplayFast.packedGroup 1 0x2d040418b3f168e2cec0018b3f168e2cec000877f07a9000e5a2877f07a900060118b3b08c2026c1998ddf1dba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008188000004060000000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008188000004060000000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008188000004060000000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 173, 174, 182, 207, 211, 212, 219, 234] 0x40008188000004060000000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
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
