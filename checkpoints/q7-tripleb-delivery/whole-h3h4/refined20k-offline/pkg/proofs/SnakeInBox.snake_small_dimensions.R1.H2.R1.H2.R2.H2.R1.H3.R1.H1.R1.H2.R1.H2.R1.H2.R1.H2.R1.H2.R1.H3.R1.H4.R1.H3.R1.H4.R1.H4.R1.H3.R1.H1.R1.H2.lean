import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15687c)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c61cc35863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x17e2844f88f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c48851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12581a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c4578ad) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23a473869)) (.fork (leaf 0x1722c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2644a893) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434865) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1662ac51883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235469895)) (.fork (leaf 0x19a2744680d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10ea1b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1b22844c889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x63e)) (leaf 0x118a2f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x1922a444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622b448831) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1161ab) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x16e27c4b893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822e45a899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ee3646b897)) (.fork (leaf 0x12223c46889) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x2023c470881)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbe15c27847)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(finish h)⟩,(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e639c718a3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x18628c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc48831) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a859)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1822e45b899) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1762744d88b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239452865)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x15a2744688b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1622b45288d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6985b)) (.fork (leaf 0x13225c4a889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x11b806))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1a22c448889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x5d03a)) (.fork (leaf 0x17e2dc53837) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c2e85b)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [45, 46, 109, 110] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15787e)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2844f81f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0x14622c41803) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622bc54831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x19e3346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a859)) (.fork (leaf 0x1aa2744a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x14620c11803)) (.fork (leaf 0x1722dc5a899) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b23544a855)) (.fork (leaf 0x19e27c4888f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d459895) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1d432855) (leaf 0xcd593242))) (.fork (.fork (leaf 0x109147) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1c22844e891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x15623c45883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2d459893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3344684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11f88e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c678af)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1be36c6985b)) (.fork (leaf 0x16e27c4b817) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1111b9) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2bc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee35c69857)) (.fork (leaf 0x14224446889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7)) (.fork (leaf 0x1722dc53837) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e29c4782f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2844e895) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xba16c2a853)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x2b9)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1da39471865)) (.fork (leaf 0x14227c4e891) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15224444809) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b454831) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1101d9)) (.fork (leaf 0x16e2644b893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xda1341680d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca33462845)) (.fork (leaf 0xe21b43584d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ca2b452825) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c69857)) (.fork (leaf 0x11018f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc70881)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc33857) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2c45782f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x17627c4d893) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(start h 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea394628a5)) (.fork (leaf 0x14e29451883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x19a2744888d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762dc59893) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439835) (leaf 0x120890))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1da2c45688d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec5589b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1d22a453889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1a625449883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e434839) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023846f8a1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xea1cc32863)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1887092ac)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043e841) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22e454889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1aa2644a893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15e2444788b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d432855) (leaf 0x121812))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc4d83b) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce19c31827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x13623445883) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x112a23)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1622b45582d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f22e45a899) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c69857)) (.fork (leaf 0x16224447889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0x123896))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1422744d88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b5)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ae35469893)) (.fork (leaf 0x112a23) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c4568a9) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61d439863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b8d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x129822))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc39857) (leaf 0x122894))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2c45788f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 2 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3b472865)) (.fork (leaf 0x1121a1) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e634c49853)) (.fork (leaf 0x19a2b44688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62d459893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d439835) (leaf 0xc8589310))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023c4748b1)) (.fork (leaf 0x1622b45282d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644b889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x1622a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x12e25449883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x7506a)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b859) (leaf 0x124898))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x116a2b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d45689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e639471863)) (.fork (leaf 0x13e25c4781f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233448851)) (.fork (leaf 0x14624c41803) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822c457831) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1021c437831) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e2b45588b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235464859)) (.fork (leaf 0x16a2744c895) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12222408809)) (.fork (leaf 0x1722dc5a839) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19a31461845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea35462895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d42a835) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x720dc1a833)) (.fork (leaf 0x1f62ec5583b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x202304588a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d2394628a5)) (.fork (leaf 0x1822844e821) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762d4598a3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10d197) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1942682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0x16228448889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x5602c)) (.fork (leaf 0x17e2dc53897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17a2744a88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe16c2b853)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bd)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde1a433847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ca38c62865)) (.fork (leaf 0x1c22844f89d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469853)) (.fork (leaf 0x15226444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da344668c5)) (.fork (leaf 0xe618c29833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x10f1ab) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x16e27c4c897) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xde13c1780f)) (.fork (leaf 0x1f22e45b839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c53867)) (.fork (leaf 0x1171a5) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be3646b897)) (.fork (leaf 0x11318f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x2023f470881)) (.fork (leaf 0x16a2944a835) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba15426845)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39452865)) (.fork (leaf 0x16629451883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1111d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762dc59833) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1cc32835) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1da2f45682d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1b22644a889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1a62cc49883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2402803004003004)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e2344678c9)) (.fork (leaf 0x102a03) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x202384688a1)) (.fork (leaf 0x14227c4b88f) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1568fc)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xca18c22825) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4781f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344668c9)) (.fork (leaf 0x2022043f841) (leaf 0x12589a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1622bc56891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22c454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b235c4c859)) (.fork (leaf 0x16a2644a893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c62ac51883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235469855)) (.fork (leaf 0x19a2b44680d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10f1fb)) (.fork (leaf 0x1e62dc59833) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x130830))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xea1941a825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e635469853)) (.fork (leaf 0x11e23445883) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c456831) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2c4568ab) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1541a815)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x14224447889) (leaf 0x12a824))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238460881)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2bc5582f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422744d895) (leaf 0x106605262))) (.fork (.fork (leaf 0xce19431843) (leaf 0xee19c2b847)) (.fork (leaf 0x1822f45d89d) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e639c71863)) (.fork (leaf 0x17e27c4781f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10ea1b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c457831) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394668ad)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x19222424809)) (.fork (leaf 0x1822e45b839) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722d452835) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432835) (leaf 0x122814))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x10e1a1) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x19a2744688b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c4768e9)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x10216d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15229c52889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x340580a012223846010) (leaf 0x12b826))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x72064)) (.fork (leaf 0x17e2dc4b837) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x20238440861)) (.fork (leaf 0x1822f45689d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be27c4d897) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234466891)) (.fork (leaf 0x18622c41803) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1822c457891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762bc568ab) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722d459835) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227448821) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635c698c3)) (.fork (leaf 0x19623c45883) (leaf 0x12789e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc658523e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d85b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2f45d83b) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1a224446889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x87)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1422744a81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5689d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bb)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc34867) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea394718c5)) (.fork (leaf 0x1822844f89d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x19224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822c456891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61dc39833) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x10d1ab) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1111d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722dc4c839) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11218f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x2023fc60881)) (.fork (leaf 0x1ea2d452895) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc2b837) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x20230440841)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0x15629451883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10f1d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xea1cc32855) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1da2b45282d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1722644a889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1622a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1a625c49883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x610a212422843084)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c2344678c9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xde1ac33863)) (.fork (leaf 0x17a2b44e83d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x188f0a2ac)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1b432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce39471863)) (.fork (leaf 0x17e2844f81f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233464851)) (.fork (leaf 0x12622c41803) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622bc56831) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239464869)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646a899)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1b435863) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2a4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1141fb)) (.fork (leaf 0x1e62ec59893) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d432835) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2744d88b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xde19c17827)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1822844e891) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x15623445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16e2d4598a3) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f80e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1da2b4558a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae34c63857)) (.fork (leaf 0x1a224447889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x85)) (.fork (leaf 0x1722dc53897) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39857) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x17a2744d895) (leaf 0x107607262))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb215c2a853)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2b7)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d2394718c5)) (.fork (leaf 0x14227c4e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b6354698c3)) (.fork (leaf 0x13224444809) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da374668cb)) (.fork (leaf 0xee1cc31833) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x10e195) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc54839) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21b435865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722d44a835) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1e638c69873)) (.fork (leaf 0x1de2fc588af) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1762744d81b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da39452865)) (.fork (leaf 0x1141a1) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3a43686b0d41a630849052)) (.fork (leaf 0x15a2744888d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762dc598a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1d439855) (leaf 0x120810))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1da2f4588ad) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a899)) (.fork (leaf 0x16625449883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x79072)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43a859) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846f8d9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xda1ac32863)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18624c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c457891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021c436831) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1822e45b8a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722d452895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xea1942a835) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1622bc5582f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239462865)) (.fork (leaf 0x1c22844e821) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2444688b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762d459893) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x1da2b45582d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b634c6585b)) (.fork (leaf 0x111197) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1a228448889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5702e)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee19c2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe619431843) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5683d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2bf)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ca38c52865)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x19226444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c456891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181ed)) (.fork (leaf 0x1131ab) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822e45a8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be3646b857)) (.fork (leaf 0x11518f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x2023e470881)) (.fork (leaf 0x1ea2d44a835) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45d8b5) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca31452865)) (.fork (leaf 0x15629c51883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1141d3)) (.fork (leaf 0x15a2744680d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ea1d439865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1722844c889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xda19416825)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1d22a452889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x640a813024043084)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17e2844f897) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5d8af) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fac02080270052148a2afc18b09ed157628f8559871e2fa41c94557861e0e3a2a1c73b162a1dda29fc93105c113ee19084fa849f2dc413f824e8a47147c1e282f701ea148c1cb4529849e2dc2292c51f01ea0e4c291c5c913ae17c2290c885109222b228fc9c50baa17c228ec39d1701113e1ef844e80bf103c20b805f086a0baa28dcb6f027611fc0c04519962e1dda28bc2f50e66192c322451195f62b72287c1b7049d14361bb837305d5142e34484c28a132aa4555818383062dba283cb3115e62a645a5450591ce3104475450396ee2b8c6278ade89fb283c50882e089ef23dc47882ee89eb2c4c5bb44f18a7623dc45844e987c212ba26fc9d913ca2e0a26bc97512ee0bba261c66b1422191225fd01120410e061c08e7489730e0473944b5870239c2251c3811cdd127e1c08e6c867b0cf46c6449d867a362a24bc33d1b11125619e8d8689270cf46c2433f867e35fa247c33f1af9123619f8d7a89170cfc6bc4473867e35da1acc3591ac111c61ac8d5e88df0d646ae446586b2356a22cc3591ab1114e06e8d50888f0ec467e442f876233ea211c3b119f1102e1d88cf68813042466d4387870e332a1fcc38719910eae1d58cbc87670eac65d435f995a0ecc1af8c9e87b70ecc64d43d996ce16521ebcb6b0aad0b1e5b482c6827b2da409e43d3962621ac52f43cf810e0f4407843c787460e421dfcb6f0df6303c37c43bd8bbe2cf43ee43b986220b721dbc6650df10ebe37f86510d8d0e0e743886d1d110e0673482ff1cd50d863c287870f121e2c177890912162e0a0c0c18116dd00f6078803d01ed0d6e669807919a90d666aa82f51aad0cfe6b986711ae90cf66c083151b0502ee2eb80bb16e1044e6a08d3f1772345a06cc0d91a55037606e8d3b1a560ccc06e837f076234ec0898ced19fa343c06e83b1021234ec0898d3d1a46349468b8d0b19f60edc67543339a022edc68141139a56338c5d48ce481bb0ee406e83b119fe0dfc67883af19c20e1c6688113067e0d641ad8361067a0ccc80f901d18c10cce1998c6e867b0cf463e43618702321a1adc36119290d661ad8ca4867f0cfc65a41138706330a06ec3b106fe04241c383ab1a2634546808d0319fa33b46778ce319ba332c65e80dd06be0d6464e8c9f193232340898c8a81bb32b406e8ca687730ec41bf81091a4e34a468b83b51a1e33f467783b799b6334c5d08cd4876b345c6808bb11a050ece1d98c8905e2322a1d9c35919190ec6679830b19e90dfe08483af19bd04261d883b306fe0d7c1ac8caf196232a464e8c9f193232340848c8a87670eac65f43b1870e33321d7c3af07560e0c66043af870e333a1d5ccb7061232e21c3ccc505e6331a1c1c33f06fe32ca19fc35b067e328a1adc36106b6324a1b0c38106c232121c0c3810706407480d8c5e87070ccc6364381867a31ea1bfc33f06be328219fc35b067e32421adc36106b6320a1b0c36106fe406c80c8c5c86ff0ccc6354361867a31e21afc33f06b2323a19fc35b067e32021adc35b06be406480b8c5a86bf0ccc634435b867a31da1acc33f18fe0d641ad90152026315a1adc33318c90d6619e8c72867f0cfc1ac9017202a31621acc33318cd0cfe63a833d96d231c2199cb6518c50c9e0048c0500150c960048c0300150c860048c0100150c760048bff00150c6e0048bf300150c660048bdb00150c5e0028b93000d0c560028b91000d0c2e0028b8f000d0c260028b8d000d0bfe0008b8b00050bd60008b8900050bce0008b8700050bc60008b8500050bbe5b58b6716fd0bae5b48b6516f90b865b38b6b16f50b765b28b6916f10b560058b6300110b460058b6100110b360058b5f00110aee0058b5d00110ae60058b5b00110aae5a6800a854f2d2400542a3965a002a150cb2b00150a6e594800a85332ad4005429793f6002a14ac87f000d0a4e43e8006850321ec003427d90f2001a137c877000d09b643a800684d721c4003424190de001a11dc83b000508de41a8002846720cc00142319062000a110c82d0015083e415800a83fb209c00541fb8d0a001a0fcc683000d07be340800683db19fc00341e18cfa001a0eec67b000d075e33c800683ab19dc00341d38cea001a0e8c673000d06d632180028363190400141af8c7e000a0d6c6390005069e2e08006831716fc003417f8b7a001a0bec5bb000d05ee2dc800682e316d400341638b66001a0b0c5b1000d057e2bc800282bb15dc00141598aea000a0abc571000d053e2b78006828b15b4003413f8ad6001a096c565000d04a62b180068233158400341158a52000a089c52500050426291800281df001c290800481d3001c28f800481cf001c28e800481cb001c28d800481c7001c28c800481c3001c28b800481a7000c28880008143000c2878000813f000c28680008133000c2858000812f000c28480008123000c2838000811f13d4004408d85aa0012030c2930011017e0a7800480bb0454000405b8122001202cc08d0009015e030800480a3017c002404b80ba0012020c05b000900fe02c8004807b015c002402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5ec30286010ade219c43082ef0dca16c413586050b921a3c3dd82e102be0bdc354838e8dcb1bec0ee45bd8b621b940bd85f30b9616f237dca8d15322a6c2db86b784d6187430d86ab0d6d1bbe32086430d461a8434c82ee8dd70c240148027005a00cc025804100622e9c2f585a901da062433880870a862c540f987430eed17ae5b780f501122e9413f829116e217ac191463796e2175459e87d68bd716c45ba8b6d0fd61cec5b786371536113c225844d07da121c58a85430cce1df40be84f705de218453482810bd622ca372c4f705de218447685ea8c6f1cec58a85430efa07440be84f70c6d1b8e493892f071d18fe31f8ff48dbb18fc7f946b78b721ada141c81305062dc228bc6890cd6145a36dcb3716ad1b565878b0717051b4e25d84ac8d9f12b45e884a48b370a0414a88aa841b161c2cd41ad825606b42f481b7041a133c101442596e2092c5e781f284d71fac2e485f28483090413588aa88432dbc212842103091b3658a866714bd1af63c387808d73234c46288ae8d6f1fac2e486ab0be605ec30d861d05de2e0c4308b0714fa29a2358c3df08911aae59c8b0f10222d5a2dcc6ab170616e453f8a668d571a8452f8a7f0d551ab643086a114be29f4355cb0f170507765b686c303ba1b02354c88713751a6634c8b6c8d47218414086a194c23154532429382fe0a4a34fc1ef03c21afa149c29305dd07460e88b6c8d3b17142bf469983f207b435f46858c82148442684cf06891a0e4eb89c507211a061ab855d0bb216ca2bcc4c1037a12a2149c579052622aa33fc5d5110e17cc457817b09ed19f626084a88b072c7c2c1467b868e2f7c1a4457982fe15e233cc2ef09ee221442188b08cef2dbc24281828ceb1c043828b8288630c7421844919f3610e47ce443188ae10c423a84908ce73f7c2688fe08cb32abc224465591da303c47546439176232c4574641915a3114455463f9fde0c847f8463d96de1bcc35186f08c7719bc52f41d183a2074c35f4639912e228c47346358e8e1d1417045e589fa2b6a2dccb0714aa0cc45c18a8d0e2e2ada2dacb150b0719bc3bb41eb925a07aa2b2c7d5186e1f6a2b1c8f5151a22ba14dc5e90eee0a6c5888b828abf1d0439f82e08abb1fac2e485f0872f2fb41c840eb81d62dd214bc5cf0be107964e2839681d70794014802d006601e414b80eb06462dc413f866f16dd14965b881cf03e50d5e4e2858286472db43f5855c854706b43604297805a01e45b680410066009c0148ba7041f16c42da87eb0a4907ae49582e0831306245b741e5974e021c2b28b710ac60224016807916da00c402080330612009c01485b10b6a20642f2856516e200a4013802d006601045b68079174e00c42d885b504fe158c043881901120bc400685bb089e07942af85b116e22db40f587f30ff61fe412481c50f021ddc588829b066222bc44288d1119e0b8434486f083d716c42f889ad0b79079601380890ac6021c5d38029005a00cc0208b6d00f215942d885b516e20a1413980ed03ca0c8c0148027005a00cc0208b6d00f216c42da881916e20c24178801106ae2c5c28c87790e821cfc395874305c209244958865110a1fec0f589730bde0a5c0d382a3041e18c431a85150f52266c3d380ef0dfe07844ca86bf109216e2191c029004e00b4019804116da01e401885b10b6a20645b882f10b76113c19187f30ff61fe412481c50f021ddc588829b066218de45785eb910e16f2191c03116da0bc40148027005a00cc02080790b6216d440c85bb089e014400685ef0b2a0c8c2afc5670b790c8e2dd844f0b62093c2de8887115a22bc479832305c21cfc323855f0f0117965bb85570b8617642f24575915e15d42ca45e98f0230d43bc45e5910e17bc2df45d996e21fec2ebc1c30491170e54d85c187ce112a2dfcb77115e165447883e7098a1e043bc81d916420bec25244c58316078417743398de230a4379433191e623d45c1432387be2134224844b08ea11741918411098a0cc419c83dd170116f617b838e8b772c5455487770e821cfc27e82e110ce297a2dcca9b108216de1f6844a8b6b2dc412580f50ff616ce2f88c190bdd16c64eb89c50725143e5b887fb0a1d166e5b685950c96194417082ef1116210c456459596da1b0461486be8acb158c044802d00f22db40208033004e00a43f58087078a15942924591834e13dc177827d1155104e2098bdf0829113e54d844f0b172fec225458393ae0c0c1c8457984fa0bba2b7c8e5188a238a2b1cb6f011200b403c8b6d006600a42b78ba504fe0a440758b710ac515be016807916da0104019802700520bdc1e2856f01e915de3f5851e8aeb078427b444f9536113a2b8cb6d0d7e22bc0f784f6872f275c17b83968adf0e3c1cd8bf10b9617c43f587fb0adb092c5b84529983e093e32682e1110a212c456424789fa0f4a0f9c24716e107961278b6f0cde093c5b780870a5203ac01681e503e6022401980290aca15ae1248b708acf24cc3a085cf0afd106e35586b7077d0c8e219841d08362e041b8836d06460f722b2c81900f22db42b1c7eb0a3e155c2a18b768a532db4016802903e6079429487eb0066093c5b780790a3e021c40280890a862ddc2b0c3c50aad148e11d82e0849f2db401681e503e601e40198029049e1fac29180eb0ab9148e016803316da) (ReplayFast.packedGroup 6 0xf14013804100a203e41078b751536112c1f68a99151a143c554802d006600a4013804100a20f1407c80310b620c243d38271049617ca138c61707b20bbc27b886111660a04534424b8052009c0208051078a03e42e58558841f2aa42a985b116da143c2d9848716e2109413c881f08621e82076c029004e010402883c501f22db40258033005a0c24178827115360e2c5ba844b089a0fb455580ed162a083c3338a5f14ce219c0fd8448841f2db41388b6f16ea2a6c22684851556083c01383c50052010402880f9005a2db40198309049616f42df420f8052009c016803300a20f1402080f916de2db410785b10aba09fc5b840ed96da2dd40768b6f050616c45b6850f0b66181421240ed8b622dbc2108617151a2a641c58b751536112c1f6844d1556120c30d861d07b203b45b788610d5a29a43388a7d03122e0c13c89f10d562dc2076c2ef0a1e11e429082790b7e2dc42d885b316ea2a6c226848307162aac22583ed01da075c534855910ce18d431b4521831219c42dc89f10d561092210c26b16e209e421243d98c36187436a4271809601040148027006601441788031078a1e9435c80f916da10843db8159182a1c9c37582710fd60f62210c033005200b41e285b100960104013805105e21e9435c80f916da083c2d9855d10360f663fd8b7104921d0c210427180f2039c5b785b103ba0f6434f85b116da30d429082710dde1ea419285590b96221c5988b4b15761ee2290c6370ab10f6635b873b0e7e1cac2af852107b2165c289869b0d2d1ee64f489ba8e4f199c58a87270db91ede5b78b6d0496074434f87b70bd20a0c37547b7962a199c34f86990ef61d0436e47ab858a0bb23d4cb0b16220cc445787a7910e156235cc79f16dd1aa635c86a88f4b2dbc0148027008201441e280f9005a00c45b680330f42092e3f587fb16e209fc12547a38b3a1df23d0c5b10b2215623cfc28901f91e765b8868b0fb51dbe55685788eb321ac554856e8da70f84369474b8e962dd23a8c5a7163e0762273cb6d16ee181c32088070d1e139c2d082e10df71bec3a7caab0af1139e5bb82fb0f021de439e84e70cf907665b887790ef60a0c0ec81f28e970fcc3a4c47f0ae9164644385cb115e17cc30b84f6847708cc11d88ac85270a4c2c885ee8e6b20542d087410b691c9e5b6869903f61fac3fd877f16e21d0c12447178b02159a382c18b02fa17ba224c55f0e2a30543bd444188822e02210c71516de1c145ba842108911c5658a86670eee1dfc2d081fb0db91c1623f8b748ddf186c38a882e8dd72dbc0c48bc703051b7658a84fd0db7298c6208a668d3f1a7c5b642a3835e0a8a35bcb6d03a21a7c3bf46858c9a19122ecc81d0db515e62bc8b74835b240c0d6457988922fdc226457588922dd218ecfc9063a3f2a287c7eb0ff6143c2198b70889f05840bd861488672f4c12444318dfe0744379438b889e2dd214dc3e70959093e2bc8b76843f3c8c1bc8f24841b3e6c7ce8a83150a0bba0d6c61d13fd03b65468a9915362dd4225847914261ada075c7eb0bb1014610f804b008200a4013802d0066022407580ed174e2db4018805106120bc404381ad0c0e2dd45bb844f0dd616ea0d6c0890b622db42438b71084a20642ac88870dba16c42ac8887115e23cc5b68563090e109440c8b71011206b43f987fb0ff209240e2829b0cc613dc0be867f0ef906b60448487084a20642dd8b6d16ea2dc42d886410b2a08340958559110e22bc2ba85e9035a198c27b8581049e0b8442684cf07be10c4207841108ba10cc44388af11e60a141398b8106e20f741c586848dbb2ddc2ec85750386130436e46eb902a206407a46dd96ee19bc3bc8b2105f612a233fcb0b16220cc22bac17d0ae9170e5d280f48b7f27a42ac44c595be30dc572420d8b6216341068558890f16c45b687eb0d16077433f8558843f03b40148027005a00cc0208b6d174e083c5d2881901120bc410f8b750b86113c2dd8b76843f01040148027005a00cc5d380ed043e2db41078ba510322dc404484870ff617641248b77038a16d2243c029004e00b4019804100622db45d3820f011216c4076821f174a2dc418484c5090e155c2df8b748c0f170c5ba45bb8cde16ea2f5cef91e1516fe44385ef103219bc2df45a99ec60c6c7b244c596ee121e10f8029004e00b4019804100622db45d3820f174a0c24076808916e20a1c2d885ef0b2a156444388af11e2131433785e886473fac36e421f805200b40198ba7064503b65ba8027174e2dbc2f58b7716da00c40168041009600cc014830905e2170c37787170e0a2db45bb85c30b621fac135817b0dd6221c457857109ee181c5b68b770b861fac0ee868f03a21a642d4864101da2ddc5b7818903062f1c24386fb05c2057426083030f022ddc0de821f09511c1607687048e2f16c45bb8b6d01ea022413f8291174a2dc43f586eb0baa221c2f988af02f623c417781d10ae21e0439e84c10e270c0c380470d93d2155a382c02908491c061f384a68ae322bc47884c50ae11bee433823714c91bbe5b6820f04fe2dc42bb86eb86060e3a372c69903a22992354c1d10ddd17ae17883090052009c0168033009601040188ba716de17ac5b686eb0506083c5b78283084a2dd4302cb6f0506060c23c84830cee06245e385090ce216c45b687eb04d6))) (q (q (ReplayFast.packedGroup 6 0x12962528b76895b12b45bb46f78dee2dba37cc6f916dd1b263648b6c904b0bfc420432186422cba3ebc7d716e1208e3e98b70854b0bfc15245ab81122dac2d54573861215ca40fc2f5022d1a1e18a8686903b0bc40154185830a2dba226c44d16e9206e17a86448d8b1b145b646bf8d7e2db2363c6c716d91b063608b6c90330c945a5481395be2dda408cae316ed203e1938b568fff2b6c5bb47d98fb22dc23f7cae516ed1fa65708b768fb72b745bb44a7894e2dda126c24d16e11f56179857e8f1b1f6c5b845018faa2dc2237c7d116e1108e19385008757311c45840a788de029c6a481131a7e35046a5861f1a5634bc68d83ab0667340405d8d02814f1e342118d2b06661e3405383ab1a3a341420586ad06b60fe41d9871307b6325c5cb8c988667345c68d83330755029e68080a71a051f860db827b04a11f0679180411e491ede5b887d3185a1f5a3d5cb77162a1cec2d847a9816e02cc16e426b8a7a09aa3d3cb3d071d1e9614487a1809a03c2383cdc30e0e37123cfc3eb05b914b617888890aa214b21dbcb6f0dfe0eda228c45116e91c4e3898caa8847108c69946738ce63f923ccc6731fc51e362118d3486b70d6c66b46ad8d5a339a379c6f316dd1d4605e81c10e870bcc18286808e4f38443c68e128e3f150445946cf9c9e0a1c72645e39c3e38445eb8e128b7f3b5c47c8ed889130e3c5d78398860f083c183839488a713dc2df82ee830f061c5b7442f850e20145b7848900a60602204caf315da2e0a1dac2f707290ec6159837f899e103a148c5a70a310a1e1438291101e2dba143c28716e10d663678b76867f2dbc3378448867b0bc429641098cce1e1c3bd40fb81ea2e9c07d40dd86ea0dc45c040d98e3e0356393833d067e0e1c6b88359085e102406e810906fe0ec46a88d3f1aa634041da80d51a0635042f18cd481ab336c67780d91a0234fc06a8ce281b333f46758cfb1a22348c06c8d368813102468584530226347a217c453022610bc6918d3901ba354a393cd8f1b311c7e6d58d9a88e3363c6cb438788e21c7c2118d39070e10bc692471f9a9e108c6998d2b1a9a35045dd8d3e88470e1c6908d1f076a0eae1af8d06870f0d7c2048d0c86bf108c38f8727070e0eac389835e8e4f0d6c66c471f8d5a33a2389cca700aa32a2386ce5b0632397237dce95062e3a5a377cf5907aa3d5a361cfb508963eda35cd001064a400a223d009064e402a217c4091a22111c356837f19d9102621786b906b6102235cc6ad19d51ac633788050efd08fe708823f1c251ab6671808919c91a6e69f8d410c56189417746978cde20142a1468180e201aa32cc5310be118f629e862d938a1902302c30b05d517a64e2853d111622b22f3c2bf0549176629b86c88b7f214445a45bd8f121e1c27b443d9f3610f47ce45bb8b8e14c429645b9924216242bf45b196ee2b6c6258ae287730c341dc44a989522dda2cbc6c316d9164630c82ee8aab06e40dd82dc8a7f06ec03540558aaa01545b7452187fe0ff416e450b920e2434177450989760f9c25744e78c4e18a45c1448794e629bc5368a7105de1884231c6231705113e7cd8a751f39112e2318b7488931bc45b7440188962dd2172c9db13ce2e0a164c62d0c5e2e0a163c5890be10a0e38f871b1705092638e87231705083e499853e83b3222c17041b18e6a19bc58a84fd14bd00ce5b887eb0065050627b82ef108622ca09ec47d0f5503b65b888070e761f5a028c7eb0fa501064c1897f05dd00ce5b8868b0b92202c2b240318f322e0a016ca7714fa2e0a014c7050bd205840b185ee80332db4018802d008200cc013802900a20f1407c80ed16ee181c340801916ee121c5b884c103862dd438940eb8606129a00cc0ed16ee2dbc3a58b6f005200b4019803116da009c0208051078a03e40768b7701d6181c2d8804b003e00741788011001e1e840e8869903622aac2848c41030a15d45ba8bc5027a10040a08a63061e00645908b1f071e0b241b18887058e231c45741b196da2ddc30380eb0d021e840e885b10c821a6437d81dd0d3e1c345b781b116ee0c0c272824e8363139c3a8830f071e172c2f981b105063054300818303b22c841b182e510da15ba0d8c69f03a2083c0ee81b1036a1adc3728b2110da0d8a107c2e102ba05643c040ed81da083c5ba82490cb20f7a124c027078a083c0148b6d01da2dd4020805101f2154c40a82490dfe198c379842188fe15e2124c029004e010402883c501f203b4107855300622db41c58815005a16c401987a10492179c2ac89e9110e113c2184249805a2db40148027006600c41e2804100a203e4107838b0f421fac5b887fb04921d0c2d880ed16ea0bc400684210d6219042a9881508fe11f431e866905c2221411888e30b7d10c627b88ae884317142d0857f0ace24d41c7420f81da2aa4178820f01da00a4013804100a20f1407c873509fa19bc58a881516da0c240078a5f14ce09b42dd88670b3a0b842af82ef0c8e142a107c20f01d909c64f585d8849737246ef422f9c2208bc709420f805a00cc0148027008201441e280f9006216c45b6850f0b66154c107838b090e2dc4212855904f2207c2c886ff03a21bcc5578578841f00a4013804100a20f1407c855316da2aa410786ff0cca1e7c37b86f30d16207c212420f96da00c4014802d0066) (ReplayFast.packedGroup 6 0x191e323881a85232c5c2d3829103aa1df24fbc12d0df1276e3c289da93eb0bbc229885113e7302c45949618f0e25824f5c81b05c1278613f80f093b71e2c5c149d99e363cc24e6cb7104fe07ca292c27b0a49217e27b82ef10be23b24e5c3a70721272642988b093873e4c7d14385870a0baa4dbc7130dde18fc427886f064621ca4d7c78905dd26b6344868d05c1269e4578c3911611d265ba8748933f154c3ac499d8f12167c3be414f8a7222bc09f814f182217da4cdc5870fa9266629d88af02ae165a297c52f0679265e33187870efd26560fd81d70efd26465bb81c30982129a4c7c53d152622b24c5c5a30fa9262623b8454930f274c29e85930fea17c24c2c66f0b4e2c7c3bb495f8fd6257a4c1c0b912ff09ec078413f829e04fc2f949758c2e16342fa49718fca1e724b5c7e512a61f724b4caab090a238a4b1c1450d7d2586333877e92bf1a2c3ee495d95561132268c4bb09a11e56158837306951e3e27b87950f1d256e2378c2b0fad25665b78aa9067d255e299833c92ab1a5434982e092a71a4434782e0928714d419e43e587ca0f8c16e4941862a1432485c7a9121524fe347882a927b163c30b85f48d7b199c35e493b85de13dc43088ec9273212c412493788be100249ac59d125f1e24279c781184e1df20cec4e509e61ffa0cbc197033a1432491c259015e06dc128491194e229cc17744d189a21f6a3cfc3e90f3d1b4e3698b76921f0ab4152490d8172242e1e2839a920f12ec25748fd8b6e117a47dca0914160b823c7c3310f1e13da470ca0910ca209244ec21f1e611fde5b8868b0fca1f62283c9c3064a1fdc28348759efe3e3a251cf731e9e128a426cf291e75211e77f8f18908b3bfc78948419dba3bc241fceb31d8d1bee7598ecc8d9f1b3c37d483d9c2e38b241dce171c6520de35c8e00906b37b470048339bda381a319c6331bbd20c66d08dba8e1b36846da449f8916213478a448b8916211c780448b87f2211477943f9870620fc76f438387061c34764438387060fe4245849f1cfd0e0e1c18eb487f320b41fc883d1c8920b638b883b1c5d1c5e36188371c311b0e35c88351c051ae635c88331bdd1ae631988311bc119ce17f886711da22744204633892620b46e5449388b2124c6db445988e611646d141ad939e0c6c0d645af85e6166438b45158a2a16ba289c5130c650d7e1af887487670d7c69783b30d86351a239c35f08e61ae4698431d863a19ca42ac31d10a91c4e389885491bf3e647d448db9f2e3ea246bcf991f4d23467cb8fa6919f3de47c548c79ef23e22461cf47097123067908f36916f3c7c79b48a99e423cd2450cf1f1e69227e77c8f0c91373b4c77348999daa3b9a44bced31dd1225676a8ee89127125c75f43819c720e0243fce3b070121f67078e2290f7383471148799c1e389243bcde71bf1036606c8dd690eb34bc239435f90ea0d7c68448759a0a3472223cff9088d21ce7fb844690e33fe47fe486f9fee3ff242dc0a71b7d036605380d91b810f6e1ed8da4814f216c238849d091e029c1c38d6e90b70f6c6d4485987b6369a223cffb088d18fe7f6863e8ce73f7433948559fb619ca3cccfd90f31213e7eb8798863b3ecc18e47139f620c72377cfaf0e251ab67d686ac89733d5425c44b59ea612d22d4cf510b521bbc7ae45a98b523da2426cefd108f3bbc422cedb107f3b14386c3831d61125e7428496892b3a0c24a448d9d02123237dce7d09150e0e24f870d0df639ec1c18e8a8df71bec74c470d9d463a921c0ce4b0701119672484648817391c20546cf9c860fe224fc83d093e1c3472086cf1ca11c363868e5e907b38ac41dce15106f37fc41acdeb10673774418cdc7105b36cc249c4591b3d11ce6a283b288b31b0c416849308e6359c6a18458905b363c6c846c39a5a1ae66828d1886b732641ad44bf992e0d6a223c4bf088e1ae48034447888e403a25fc4bf0d861ae480246c3888e403218ec31d1f8e1b0c7de431d863a3f42389c7131f8a1b0c7dd4713863a3f3a356c6ad1f861b0c7dc46ad863a3f3225cc4b90dde3d8225cc5a91ed912d625a86ef1ebd12d62d48f6a8947128c3778f5a894716a47b34497892e128c1c18e9289471bec75044979d463ab224ac495092e0e0c74844978df63a7a24acea31d551236246849507063a3a24ac6fb1d3912367518ea88917122c24683831d19123637d8e9a89173a8c75343818702122c3678e5889171c347334465897211943678e5688cb1c34732440b896a102c3678e5488171c3473143f989460fe43678e5287f31c3473043db87b6125c0538d6b09190f6e6c78d9487670ecc24a848b08ca35a21d9cd8f1b250d6e20586ad06b60fe41d983db0e2515c67df8aab1f8114fe0c5857081030bcc040853e822f0bd409a81168b0b0bfc4478867108115fe17985850afd0f361e6899f0729179e17f85e68bb32db438185d88b730bcc2dc429b96ee12ec14d45bb85e216ea415c2f50d09139e179808500d5121e5368a6f09ce121a163c5cd058d09c619382708d3b0bcc34e456785e6159a355c3270d550ebe1d78b6c87570a0414a83ab0b351a061b48be306d50bf605882f301060bf40e0868090530db45d38366904f17cc60985f885470a8c5b645c38b8603e228bca110a2d15962b28b70813b0c2c04e46f58dea2dba255c4ab16ed)) (q (ReplayFast.packedGroup 6 0x2014602c0b916e1300e0a282ee98032aac23e8a668a5f22342974bff87aa278c1cc4bf59e0e3e8c78d8f931e622edc5b545258a4a2dc25f9cb2109c2297a5f8c5c90fb92fbe425898e97af163c30b85f696472e8c1044b0d96e2068605c8a86833306640d0850c919f2dc42b58bb3049921f65bb84bd095521e643e88791c22384c7048bd71bf905ee2f9817b0be10afe12c81c304a1005e008801707720afc1e08362897312e4467448d89722c8a205c40b091927ee42d8dd2919f2c3446745a9961a3e1a24bc5a91e523d0224ac49513f6125c7604ba9892a3af2588c4951d7516a62d48b1096373d1458d40bd817a2ea23fdc7fb16d92d2e13f8b4a8bbb1a342ee4849910a212249bc97116e1238649588e087c70f8c161890e8a9b24dc5ba44418a9a1102504c931141114b629a852c96a711145a94bed87d22fae17c82ad0bcd07360e680bd0622139a4adc95b16e12fa6396864b0d1e206a38ec71d1b8920c642c883097cb16242d2856697c72c4c3f74be181720e525efcafb0fd12f6e58b87e897b30fd41fb82dc84b711dc240825a978f2ddc29084a6978b14e44594bc38a420a925ddc5d51773201439d895e976f3d0c58d4bb18aa6112212dc25b04a62e025d7c53d11592eb614381f2975302fc16e4ba78e061bda1f8c3ef07e20b725cdc0f7173603e2595cb2b16452e967968ba196223cfc2d44b9f8fd614020d2cdc3034a3712524c70314912e7639c873705c12e666a081051a7d14062808c331045213676b8be51db1128e42684a283b322340ec44ab96ee129c5f784aa972f2dc42378c1b0fb12e4e3be8c230ef52e4639485a513352e1e2e785870e522e1a046c08d05d52e3e6fe87271c0a386a56bcb6d0a7a2b5a5c6c303171713042574b898b4a1d0428c4929924a24a41704b87925216943ea4a4b88ba292a2f1ce210bc637f47024b8585f613942844b7f940224445334b7d8fea16ea5bdc0b510392de62a8868d067b14c419e4b739486284c177452d8d1a14b22ddc9c50a7a17ca220c68d0b7510f67cd8f9d087a11025a9c44305d62a0c5a94b6b961a3e125b4c0f1175a03ca5b2cb710bc22d6a5b1c34b173e0d12028cb7112a601425adc09901222d6c5b84b61900e1dda5afc08706d12d763f385930be12d6e3f2895310452d5604480870d2d2d4e18482ee969f022434b4b4d90d22092504ca09169906165b781851736061a5a6c88b12712d2e5b882870e76256a5a4caa907a51fde3fb8b708aef14f42bb47f7900a1fda02cc0f500b203c25a3cb150ffd262622b8988968b275c17b839896870bdc05783c1152d164630b85908e032ddc25d87009683117c1d845e596ee2c542f245db8bb61a442a7894286830d045f38342967f02e405d878c9677273c4ea8b82966b0ad455b8824965f2dc42ea8b3d0f6d291e2b88a46965b15c44db4b2b955e230a251cab1155e128a356c5710d5916a655785a890b312fc42c46cf93f61b3a246c9fb09191c5e25f835b0e2e38ca24ac9fb0929224e4fd8892965312fc1ed485b897e216a245c35b13f612fc2458f12870712fc4fd835b070520de25f835b106d1b0e25f835b0d85127e1ad89fb097e127a1fcc35b097e27ec1fc8ef0905b12fc1ad882c964b0d6c25f87171c5918ce25f835b0c65124e25f835b092511ce25f835b08e5044e25f835b02251ae625f835b0d72381a43bc0d910ed1c4e2b88712863b15c418e48558ae22152377c5710ddd233e55888ce96472ac44634b1b955e12d225ccaaf1e9212e2588cab11ee92c365588f7689d717342e882e08797275440c428d89d611ec1e5828d08452c0615983a305ee0d0a2eccb6d0bb214dc3818b00960b2aac2ba484990ce2122581cb6d0d922c0660f859695ff0bdc286867a95fb384411e8e1295f32ddc39d8b170ffd0ed61d383b495c32c54337877e95bf350430f8d3e8f473bec10f87a295bb244450086da95af1fd43604acb86b612fc249824b0c661c1c6d84ac791222b164f189ba958704ec0c3471d9b861c745b64aa38ae23e5452288df10aa1bbc31f884f06462a8a55ec779185e1dda55bc88511120b821cbc39707252ad61e082f706c52a6e1ea89e30ab1036625f8d9b15360362558cb751ede0fb47b844bf9ac604ac6b2435b86b6150425f4aaf9e9a275c7a54aa39ffe111a54dc3db10b517762ee854d1285011e023801910391b4e5bb84e10da52176421885d104929d653a8a66952f0e9c1cd4a95982217ca30ec61b0c3a2e0a34ec5a10d392a463fa853d0b652a264358a6a950f2dc413f842494fb2db454986570b2909be457826f115929de2a0881c86730ce45b74a7584da297a52ec4d5096212ba52dc54b04fe2dba4e4c4f713920bba52ccb6f0dfe198c1df49f589ee27d252acb1512c127ce4f988b4949b169c3c143af96da1bfc32883af18161b22525c4571701292637f82ee948f3e5446f89b7148b3e8c7d284911f1a3e420d1cdc303463712521ce110f2e384a3d1cf0307673c5c796435f89ee16f43d1411386be044c1d94a419b861c646e2437d9e460df47924a27810e03c2510c86f10e527de5b7833f0cde27da50dcde91be1285e5b786630efe07bc37c4a15897a12ba509ce110f36384a424c8491049072e0e581cd05b928360df81c105b9281e4738c3f11d107560ea81fb0d4127ee73b82b51cf1) (ReplayFast.packedGroup 6 0x29ec7ce4b19963e201469b480d963220326a2ce1b19692fd64688ee313f6332c5fa4c758e2e31d26a1c0b90fc10fc625e83f1094d34f60fc8a6099eb234467a4bd587e22f5269dccd5106514962928b7094431bbc3568a209a731bbc1914d378cde2af269ac5c9100e016a699c805172d34c63938e1a80af015c1b647999a82042c69f4323863a1ab431f879910e20c8c2234d2f90a223c44594d2d9a7e043e086810e9a5324d44b082ee9a4f051409486f28c0b3e6c7ce820d088a110c3024b5f878a2d7a692cb77039e1292691c08705122da2690c5a91f25347e05d8d1d878a0e3a1ebc05507ad346e7c98b1b16d5346676585989a2b32e41178e1a90fb21f45bb4ce396ee13846714d138f521582046ce3518dd016e39287e70fad015e02d8057011933466e68ccc8b333b8466843cf85120f3a2bfc5990afd34463868cd49a1f071c0e482dc9a1b33cc7ce4d0b878a0fe2684cbb71e5a3412683ccd51be534165d08c629a07335441a4d018cce2a1436d4cff8f320c8a3a8c0850ea133f6673831716e532e66f98cb899f70c5c34d4cb99bfa2e3c7028cb899f338c463a410f821e2e02416c82d18e133de059808301e133d64e189fa99e7110c22282ea94b32dbc4028a588deb1bd45b748419e0a3c5c10f8f2c8a8b028c12c87e08a5f1514297483f907e2102678cb770606325a030c1f300c215aa406c80d101d239643088e48d3b157c34e4cef823e207a368c6d1149114de29b8619104d30063378c0099db02e42b049cd96e202e44e6452581721492510c31d0f322882675c2e5137533a62c4869c99cf384411c8e1299cb244453486db10c2199c1774ce3861e0d62670c6670db5337e1e28a2699bb0c2c17743c785ee0f1a00cc0190085336e53d8a811705316627b8c588a3b0e9428e4c7391d2303447647298e521a723b3c76b0ece297a510c63f0646288243acf8d1f2221d2427c84f0645318e6588c62965b307c6588c72948f32c45234aa399622a8a565c73d06662b2a4fdccb11659210660f88408e2f0ccc39e8716913f307c44f45eb983e17aa245cc1f06661cf44fd848a906f0ccc39e88368d870ccc39e86c2893f307c39e833313f6127a416c3330e7a20b2592c3330e7a2c9266cc3330e7a18ca66bc3330925044e199811299ab1cf412546b98e7a0ccc35c48778e7a21da06cc73d01b2334e6f38dfa8c7f32c431f432399620c8a668cc1f1de9333e39e8de4999b1cf46f14ccb983e3bda258cb77096213542564cc990d629a2021c04310392f565bb84ad17aa129a663c5f10a3e331605d838e998717242c885fa99830e445da8398997f0f2405c838e997b1e1c4d743f98f520e3a1c1c73d183e0ccc1c18841109a0fe265dc22f1bf932e670e8de9106932de11a8b80996b20ec63a4cb396ee24645ef484d909a3b0a658cfe716423fa20ccce0b0bc5065e0cb819901b9134625d8b7709a6134462a87e8995f17d460485f8995b02ec11ec3c90ab108e611e823905d521f60e1887c8e7b37640e28dda81d72ddc25d80ea838b071439e4bf996ee0c0c3804adf96ee2b7c43e44a596ee2fe42524cab821603ca654c481044d1b5e2728a148da31b4436b8a74994f2dac7c9488f911e22441704ca5907a31c25bcc5d311222de2651c36b17560db2650cb7104f602e40f94c9f96ea0f9c2a6482585c224a44124c9d823e045a64dc9c513ae0e62239c473066532665888ece992f12ec1f3870117aa12b264ac3a7192702941ca424f89ca0bec1274a1587ce0c3c50a4bf997f212a2397c72d0e5e0b82648c3e710f92b7e0e1873d8e7a2dc2239c47302262b7c6954c8f8a6622344e288b28bbb22342ee4c8d8b4e25ca645c0bd19130f0462f47ad8ff61eb44674985902a26122b3c0890acd321e2a88c8698d309ec634405f85d60ac402f4c878ba6255a642c37700fa1a02641cb710fce1eda640cc7518ff386c7184c7d96e231ee0e188ce98f30a1c5704be797423e021b2c36317ce0d92633cc670ffd31de3d18ba098eb27ec2054c7393f621e470583811c3e224c71a889b08ca17ac58888a11d9e2cac77188d11dee2fd45964c7193f61b3a637c9fb08c931b64fd887e98d727ec1c0438393f60e0a1fcc9fb07f131a61e282f7010e1a0401e850c98cf30c43f74c658b9627144dd42b7856e0a92631cf8d0b523e4c52388df1f022cb47be844f1f45318605b804d1039016e1b6805b06c5317e1d182f707353176225826f18b714f45b64c598a0a296c49d4c5793a614f42f84c5196ee2bec4898812989f12142bc451196ee24642884c4996ee2cf449387fe988f049421b84149437387c2f187271435310e27b84530a76269a257c4bd09c20c3c0e184ae98830fb45ba4ba796de152c5d347219b861c846e249019dae240476c497194be314453047f78e4a2dc440287f7183a25c261fc41f1f1921d67cf8fa1089e3df443a4c199f363e745428c1898171b2460586c68e0704ac20746f58a961c0c37a4c3d862e0bba415ca0b1055089e11682271701142e76b850b1db130e632887870dfe1a1a617c66d103530a618987fe97af2f5c603893c9843021c1e283628c431884313820c93f738fc3fd8e3c90b727ec42d8bcb1b71216e42d8dd09797370c6e28db1179636ba60fceed06263baa60ccf9b16a63e72609c5d112ad304647d89ea981f)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc21f8c3f116ed36160718d849b9f373c5ba4dd38142374a6f6c887071d1e461f38b7485730ae43c841a39406068a5a6ca03169920660eb88189bc337bc5ba4d939bda2dc247fcde116e1198647f8b7087f70fec3304aa78d2a364a33ec67d16ed241631f8b74901b2a9c40646ad8d5a2412262c4c516ed360e6c1877e8c1f0a1c30747ed95321fb264ec3eb1939397e48f8848879b275c1e64385870a3c8a5f1cbe316ed397600f801b0335396e01280210335067659e820f033939665ba83e90a99395e5008be29cab2dc43f28725104538067008b7693bf24045bb472f96e2254c397497b92f6277c0d64e538256193c1034a298cd6310c5148a66971b229427b88a302f5138e2718b8c870b3c941be83849ca31cc457b88109c9f2db43258ad6981313dc15a89f2916330244584e4d84f6072c0f9418789820c0c1a1403f830e00fc0c04e4b80ea39261bb834697b72f6c5bb45d996da1fac34585d89c8f2dc459e873116ca1cba722cb77167a249c5edcbdb18a62be25e1cbc305b927965bb8b1513c934965bb830f1a49390e4ed872509e539067d18f9316d62edc44e4e3b8896100271cc8270bf217cc03c89d7068538ce6d78b6f16da366c3838d10969b212c5a64e2f9b4e36246524e2d96ee1cac58a85029c572aa44b84e259c4233e2711c07900ee15da6eec2291bb934e60bd8a488b0b13f4170820f0b09310e33589ea920b3e347c18f9110ea3e9469c4903910e310a1b0c90512060d8250dcdf11c16286a6bbcaa91aed388623988591b7233446f986b91a6232d2699c9551a6538665b6868b075d385e29e8a930d950a4640382908e932dd41fa8748978b23dc5e24e1582c613ca66dccdb1f35383e62083e7102538364e982c69bcb1e7c6f247918f221e3a703cb7507be11fc2284e039d5e368a49cc58f1bf5068e43389388337370c6e28b6d0e0e2dbc0d1819a8c1f022430780f0968f2ddc39d8b469c031cec3ff490b85ee242a624cb77162631226ffc303185107d60fa81e7119d32d623988591b7233443868cd51abe37a463ac6c318ea32ec65a490593b624141b04dfb93a614f42f74df9824a10dc208419d8c6a0672617c4fd185d2fc63288d7a8bcf201c39d8bf0861b0c342f34ded900e37b26f7c3ff1b9d20660fd8d8313291fb63f688189bdb1ce44ad4deb94821c841774c3392a630ca6f3c9db0ec11bf652486fc97d319b45f4451196ee1cc459e8510993b06e464e4de585ba155464e4de393a614f432049d18fd627425f8c7eb17e12f6e5bb873b17b5274627588228337066c175481993a22062578c6d90b2d20665998af1103137863f585c90ac9377e2c985769bbb04bc1124c338c9a1b023bcc77918661dea6edc1d9131d376626e8b808e5f1f9439788229ba713f45a642bf81460afa330c1c7026e33ba323c6610c8d373e24285749a6f34dc7cd4dcb87920fe26e4c3c107350afe13f82be9093283c42449018fd231543ed48ff8fce175441148979d86226c44b8ed71db2240476788ff16222dcc6e3ce1b18dd352658f8d489adf2c446b74dbf8a7218642f94bfd8ba22ff26dbc5a70ef91ee644387250f7136ce29c85f299672ddc59e8cb29b533b8c44f4da79aaa20dc3938ca49b4b2dbc33789f71b3f1ddc6cf877e9b473b0c2df883e9b432c545b7866f0b6a2b844fb8d9f82e2365a6ccc551048d2c76143842493cb1cec409480f93ca2c7440b880e99270f146494d9794ce29d44ca82ee8c7f0fa4200438396360e0c42044478c7e111a6cac0891735177e59e85de9b0b13dc6c24cff891a3c5c4688cfe971b06f45c64d2d9a5a35024cfc9ef133d364e2a88c128f7327a440389351b21177e2ef87b89b2313dc49d85490a09363e7968b1a9b1b0bec4c84d8b90822c6a6c4ca430d35361e5d48ece9b0b152c47449978cc61e1c4cb4d7d9afa2dba42fc4f710be152c50349eb92aa27aa6c1cc170f0136066a082c91a7d35fe5908bf310da1ddc044836a9afb25541708551100a0cfa6bdc725197a1d826bcc359164219bc4b84cc98cde29d2439cb13199121be43788729aef19bc6b04d7596e21cc43f38b2e8cfb0bec33e49978f02305c4cb4d73971e33e25fec9d30a662d72253cbfd094d35c6089870c9adf3b3c6b5cee31aa135a61818d1b8746330267fc9fb1e5a346c7d146ad9f063e447d286ef063a18fc2238cff0d5a3e7c2484d679d5e355a6b0cb1f10d625c26afcde91be220cc68a4d5d9e3a3cc26adc087173535663d487a49aaf1bec2df859886473e7c1914d559bd231c63618ca5197631c265bce111c2608fc65b45578782155a34ec0a101221a725a2c9c5168931b6636849498d731ac24a4ccb98da224a438cc6b112518fe31f887090df18fc437489f9996227a6a9cccb1e1135466658f0690b7216c6674c6f9c6e31ba656cdcf1999325e2ea830f1a3d016e02d8b70990f1754656488d992e2dda127c24f16ed1b5e4468c86895f06f436b43e187c212ba62ec45f18b9353e6278b74966b02840698b349a6b34d45b847298b0e1ca23d6c1c50f591fde3fb8b708bb722242ed493f8e6e2814336893e87c70be41f14d0991522cac7818f1d1e62211c6844d4d860632526a5c7390b4a20142c14d498cda2d8266dccdb1f392d862d38b60810301c40404c71964a31c26a3c075013934366868f9a9a6f) (ReplayFast.packedGroup 6 0x65e5b78197030926063f5879c92b73d745b8465989d61fac32c442f885e256a4bec321130225f41774a7d8fea29f27aec953173d228e45188ec90bf278c42f4f5b9bfa340a7acc53d138a22ba7abce051b8d3c6651b8a3f0c8131ae78c8cd1195a2f2c6b8487790ee31aa514c0d3145135467728d509eab3b946a94f539dca227a7a8cee31aa522565d488949da32ea47684f4f962222527a6cb111da131be70e8c6e99f3387467c4e4d9c9a37da06cce4d01b137d642d8df49e97216c6fb4f4990b60362565cacb10653d1e56588349e8b2b2c6f9483188e620c27a0c47310b13c6608988308dfb1a2c37e4ed799463b5a47ec8fd16e93c5605c8f189d23034c7484e8d8e721cdc6be43e580260f92732c5d51cc938867468b7698eb388463a4f119e822dc25ddcb3d17753a6e5088f1098b7117c62d45358a6a2dba659ccb316dd394e3278e529caf395c5bb4c4998922dda728ce5116ed131e17d8e9a845b131c1164c9199222dda742c0971d0936160708d849ba702cc78a4ce98132374a633cc6716ed2d364908ce8954f02dc00c42e995560ba2492c889154d222e445892516992b164438ac49e8317445ad4f3f9402279279ec3c51a453b4e4968b9098d721e47698c6a9e77044c42c4f379bfa1c9c7044c2f8e4a027c347864b185d1b163628b6c85531e7c1544f219e423cd605c8f2f92323cae1898d1c9e532aa46d24f2794961002790cb6d15b22b4c490891f16e23c7e64b80509e3302ec0284f15860a0202789c9d3104d302e6058b6c9e2319ac5a446f58d162db21dbcb6f15521bd41db82ee934b07bc364477d874a0e520bec9d7134a0e520b0c16102fa1df262dc44b18b61902147c3c5076909de13b828f14953c3624184229e1718ac31289f48dfb2aa440286fc9e0f290439089f4879f014c1e74dd381a607ac6e94f01817202ec2b24eff8b2e04ac225840e9dfb3c3c3d14ef9861e13a260ec7d9183a1e32291c15f0a45217e443885e9de714f40bd4ef18e4a201c49a407f84560ddc03f4eef993609aa776cb77061e12b20d1c8871262068a775c0bb0baa07ca715c66f1c553ba66528e5d0e4233f25edcb77125a2f6a674c74119d1323658f8c8c93932a4c4e44e8f89a612ec26246c59d1e1b12773c84b05c13b7e27b85051552152c49d4c2387e6308a76ec58d0aed32ce0298676973f2dc42ea8b9e98ab17545ae451196ee144462a8cb29847070c5c54ba7952a17da29ac6f518462e9a048cb6d0132024454985351cd13b6e1e480b906060e6a5c5c2fb17153b6610785e49b6f2c5c6db4ed786d620a40448b210eed3b565b78daf0e0e3b1a769ca1b01193b365b6860715ad34e669c85969c6738cc41a482590d22092298cb6d0a622c0a44ac895113221347674e9193d2219c44788e28f1f11cc38642b98b4e27bc30a40cd819a03ea018c8f511e60ae4018878e8e3f3a4438f4ec9978a23dc29c8e909d8f36e46684ec5811a070c7134c4994023122760c80913b5387e0e981f90db5177e44385de9c13382470f4ebf8f3233f261cc6631871346676185bf1a311b4e5bb82fb0da5394e0958b231ca5179e4a985e699bb1c8466e4ebd93823aee2c985fa9d6b1fc459983ca9d6716447584b8b89c22e2a6c6cd8d16ed2f8e5f18b769d631f9c74f46c18d822db2756cb7508fa15d2755c2ef197a167c3c14ea996da14f435f4a4d900e2932753c6531c2d3a965bb874518913a8e6208c48807f2dbc286803f0092120c0cb818897632ec45b74ea1941e219c59a4e9f8b1a32ba74ecb6d12a62a4c32b8ad6995701246554e9b897613a274ccb991d2f290467d819a9d2b161c2f8498b925a262a186c2ad0619393e1e08b448dcb0bdc3ca467990ce1b9433c497596da1a3c727455d8bb614f43f589750aba36fc2c3867905c11b0629e86c085530aa415b4e9385c22adc5534e91987622ba723c93112662dc44a98e469d1f30ac35f44e989c213a2746cd0f07fa0d62745c77f02e21dda744c12b0b29241e18189069d0f1e7c2a64a7d96da14f453e4e85812207644a149778b3e25dc4b94e838f72201c4b04e81963e21ac5304cdd948233740cd4e7f80f20d021c2c7c106120e1273ec9e9110e319273dc287100a15b273cc44b1cef2aac2284e75933a13da739c0bb1ce30f142ac47058e0a050237ec66f0df939067818f1d11822cac4688e4113f51c6e38d857298630bdc7254be396262f8c61887fe8a5b14b436bc6d7158e2c3236bc6d716dd14b60d08d471372278c5ba8891022a15e443588e3090a2dbc2968b6c9cdf0bdc54b41a1958e2dc45548b6f0341351e49389e3138a22442e989ba958f249c59e85e1138a2b1a4a1c691128501fe03f8d46894f2ddc25384a89cdb2ddc1f3887c9cd7188466d409d820a0272734cb6d12a61b02171c2e318c1300e402879c904f209c0bd8c0299df2dd41fb857487cb0f9467746ab954a1aaa671cb7707e6338a733c587195d1aae4f886aa95872dbc23f8ac2916322c445a4e65817610fe1e28394845b08b421f84fa9bb313546ec4e3388e638ca565cacb16d9398e1dc8d0a9cc314f43f585fa85d30f54174856e92ff01542a9897e98bf0f1462f4a29812e28a2726c85b1652366a271c3f309c538967268b709c4333647104c2f812e30ba6f7ccd91c4934ce6998b70933326645b649d193a2)) (q (ReplayFast.packedGroup 6 0xbdc2ac8c95016e331c3cf8587047710042258975156d08de06283c5046e015414389290f7e2db417b8c950fce16cc5bb8cf716ea08ec05b879f0d52122211dc3c505ee325411d45b396da24a4062830f046e1f0c71387bb0f7e1bb46d88d2b1ec639347d58b751e7218bc05b80a51a2e261c3a58d4f0b6624a411b87bf16ea18bc05283c50e961f9c1f386a88b673f54446829b0e0237f479b8ec51df616fc7618eaf193235ac06c8e4d10f221c444d85eb1f1a087c29e87e71b36156c7be8a791f363e742218a83150a337434d8def1b4e3adc70185b28c5f03142b04237846e2db211dc53d078a0a1c3f3805501f6289c307839513ae1ff44048b150be63bcc6d98563021218bc204843109ee0bbc54c89f3005a0b24760827d064108de49480c500aa0a1c11b823b09122ddc1e28cf70fce0bdc1e28b750ab2325435480b70f3d208e5bb8be31da613f2354c53d168a38ec7798db30d5210c2244cb75084108ee5bb853d078a02ec2e885cd03ca1ff440484fd185e2c542f284eb102208cc11d8aed15e627cc54688f3170508de494853d018a015414383c519ee2dd43f3830f0ac212246628ced168a02dc6d988230be23bcc290874b0c0e161c58288ad12a608dc33c4929818a213617b8d1a87af13f43d540c5910e031208ccefb1c81031640380c500aa2db41eb80b9018a2ddc02a828702320f145138b6d0ffa23243078b1502121f9c1eb853d014601541438b75078a03c40418c2f041e0bc43cf858d09ee2132464cb770a0e14f44e28b3d0baa277c57687038ac633aa1ebc7e7050e175429e89c516ee2cf41e28bcb16b6391c2f2411985ee14540628b6d16ee17547238b77167a15346208b46818b201c08c83d7193e1f9c3dd855b09762dd41f38b6d0a7a03044e280550e060314464884d92521002062c5d516da271459e87e70f762dd417d829b07ce14f414383c51356031476e884d0ca23b325b4c1dd086129e610f88a909760bec5958cf516d62edc7988d0f1e360ab4787835518cd24a62258f58909b10c473c893a8e0726640968bc50896302c15a87028ab729e45b64515874624321ebc11909762dd417d8b6d0baa1bb414387e700aa327c4e2853d078a03041eb805516da327c2ea89c5078a1f9c29e8b75050e2f2c28a81cf0172028c307858d162a042427b86071eb114565ba895b1a9e0fea1ebc29b111a2c840628db30a3e3b742c383d70172183c4e081091812319a1ebc53d138a17543308b5b0d1e0f5c2ad895b0a2a050408485ab12522132062c0c516d20d4c33d4bcb8b0e159c5b485f093830d341a980f0823327042c98b6d0baa04643008e60823317545b6828700aa261c29e8119014a03ea53cc657179504664e085d50fce32a462a40cd8252046453c40c5818a03326d9c1291b6539465498f589c4b14346334e1996ee13841f984ac818f2ddc5008e50814727142ea828700aa147c2fd86010206028c07d40c1938a1754143805500f2147c2fd80c1018e180407d45df938a083c2ef4271910a09c26a8c9271099196604b80990cb134962d88f2115cd32a60818ebc99171884106862919b52d3e6f48f648b87170c5a780f8988f2d54078405f988e017a633c34b16c60d1403c89d70fce17c25d7cb9903352d0e3f38e66958b3cdc6f48a1a94f31f9c75d479d817202ec3ce4a598bde058c5c949c78c4a16342f749838cf6275c5d74937926e2db24c0c68b14b124de3f28e188c77112c70343fb8c760fec23f843f87ce15d21fdcc9f0c760fec4338a0f06060f9c58286cd078a2a5c5b68b0d192e0c0c3f586070a7a221421889d7138a10fa218cef308610fee58a863b05fe1ea41f38a0f10ce047c1fd81c7103e19c45828a5e909b2714562405b9012016a3a8ce8b15b918ee5b78aa9110a219c6c2875116e218ec42688e196de1bd2426cb15141e2dbc55488670cde29ac5b888050e76221464b86f908de07e4569885d05de138c74547518386131c31dcb6f10ce283c287caa909b72c5431d43d996e21cc449b43cf962a38aa138c84b11c1096e4c08b7084b336a40928f52845b20c476a8d9c844f35c468141cd9ad63544092c84d1d9501fe043803c808f2db43a883d90f3e0f3c5f681cd0ea2133c0db8b4305ee09641e083eb0f3e02f402385590736143c2e589d7074a0e7429e85bb0be2187c03c807f089a120423b822704060814092825b0a1a0bac26d822c839b2d0c0e782f717da34941e087f507b231041ef83eb017a322c2ac839b13ae14f40e6879f05e20f3c2e58a910b76161c3ae853d0a0e145c3b7820f03b20b8442e85910cca09c45468a79115a08c4350475d9a9e2dba1ecc259080109c633283d914ce09c453f861c879f0f04043804f130507360e680790be226e44d98b1518cd096605c82590782021c4c1804f079e2dbc5b68d2517da15645dd8e2484b30f0412c85588b673abc7a68d6b1aae342212cc259138e0bdc6e4425996da112c1e081b704b214f417b84cf0736143c1ce85b300f2353c5b785950eba117422b844b17ee3a242ba8ca90405096612c8d429a4b2ddc2728d24839f073c5c24bcb96da2a4c3604831906233446568bcb0f1d3d9e3fc87f317053d9669d8c8119f23d6e1178f5a9ec7366c6354be383d62f8a548c3a713ae2a427b0c4090daa20427afcd9b1e8d3d762c385cd0be1) (ReplayFast.packedGroup 6 0x1cc431b851116da043672389df09a62bcc5768b3d0baa15dc4e28b7d0a7a221c03c81fd16021c0a075c0eb0fee2db2075cd4f16da03ac59e8b7505f60a6c26e8b2107ce12c4392888d110e175408189ab0a0a23dc47988f11bbe15dc76e8b7d05de01e42c383150212258404485ff050e07f42d583c50b5a32ac2898aff0c620e740868f2681d72dd46a78b6d1bbe3bec10f83e71a2e3d047a48db1125e3d2c43c8ec30baa1f9c7138f0f01d6040c4438e5516ca1f5c3478fab193e324c7578f7d1dba27145be85bf046e21c444d83fb0bd63f546788bf90da6228479b8ec51f1a34d44048c991a5635ac78d8d9b0f1e16cc6b98eb71d9616645e2820d19162a640a74c938baa15dc4e28e850b0e3b9c6ed48c994821c844644c558b92039c67a4bf19e1e22740928f1a97d33c3c10f88a0824b3d440928f5497cf35043158d3e97c3021c1e28d5897972d0c14789d70a7a10c25e2cf0f1e06227467f46798092042c33c4b43878a2f820ebc8e914d2297c0eb8b8c95af2edc5b58aa30f462f9a4e5c3df0a99270679f8b76818f2ddc58a80c6925f366c41848c9987a066a37dceaf1ace1bec7aa48a39c0621123d7c7b10f5e26ea411cfd51dfa2e8463186d281df038c0778bf08e530744177422796da366c520822682071d2c06cc0d90206325a06ccb770206036472f870589d630bc5b646bd96ee2c4c628464b910a2adc285c40112a6192c0b1c44b15ad040e081872501b214445b68129878a261c05283b48207040c06c850b18aa2dd41f38b6d0e4a274c2c987e71cc204a42fe86bc82070f14187850b0e4a03644e980cd0b26315464f8b6d1cc2040c0b1892e82071c944e98593130e398405281031bda2e6c4fa80890d7919e613f80b901f5142e06c850b0b732dd4257450b96ee397c2dc854f0a162db22dcc0d900aa3cf42aec98716d9142e39880d9035b274c2c98e610bfa16e461782e08253274c29e8cc310a2316c20040d9869a03642a782f702522ddc3988c550fce2db428581ad074e324a0d6cb6d02522ddc62a80d90a921f9c0d68f010d1e30345ba8d4f0a7a153c30180b3016e09ac5a18eb11d0e1e7c27e8ab705c22c1443388a30cf106b606c8b6d05ee06b2285c5df0d1e0ef20d6c603078a09ac5be8e8281b32db4382855d1a563cec6cd8c6b1e963cdc5b6812916ee1cc462a8a551a9e1f9c5ba82f71f5616fc7e98d1704fa142c05c80b3016e1e7471386371d0e1e7c6d8808d1e7206b406c450b98aa157413e8d171a563cec6cd8c6b1e963cdc5b687271e9237f443d812916ee1cc46a78ec3078a1f9c17b8fab0b7e3bec02a86a9022a1b846d88d710b6638146e38c6d113617ac3948b77185e2c543988a55078a0bdc2df8fd3043e09fc28a89e10f9a01647578089018e208c64c84f31efa3c3c6b5878511423c6c798848d0a163ce4443820f11911ca63d387d68e0b04a45bb8c2f0a7a0f143f38c55060f1cc417b8055074e325405289c50c6e2cf413f87dd1796045418385e48d530f143f3873105ee1e9c3ee455d8fce04a45bb8055078a33ac5b68d23016e02cc5ba82f71d0e1e7c354435787821562094c129069b175473941418e4a1f9c29e8be905c2050438289c71b2a13ca13ec725138106b61e287e716da18bc29e8a93168a10c2094ce410e4a0bec62a87e7025230342a48ef116ea0f9c1ab8b7507ce31547208725025215247788c0d05f62c844b0835f1a52353c64f8bc5035a24ec71d897516da09f411d80b90b0e364c3948a9115a60e645fc834d03d219ea1abc29b14aa2c5417784f71a9e327c5e281ad127638ec4ba8b6d047609f439480b915a61f5a13ec357139615720d6cc0d0a9e2a9455088d31a7a39e473b827d108625d462e81ad05c227542d08e42978b1c944e288871c9927063c48e151d6104a61e287e718aa1c945ba81291382353417d829b193e0f9c5b686a98c5e1aa24e0c2fb0536327c1f383c5110e18dc05c8b6d152e1aa2094cc9f16ea0f9c62a8e410e4a0f1417d87e7164225840948d4d19da1e344e083c5168927066d987e716da18bc29e8ef30be205042c38952825339043928c551642258464f8d4f16ea0f9c25d87e700aa271444389c10fae26ac5b687e71d2a04a46d98bc51cc20e9c15a8e7e9d2b1c945fa80e918ba39dc49d49c1910e27141e284bb0e4a0bec05c827f13c2270404484f30b7a2db429e89f3056a319a741c9d7072939367418c5d1ced39065ba81bd1709360e1e28cea97eb32f417784f30b1a058c730450b9f1a142c60c8bf49a7b234c73c88b09a372c7c4b040eb838a1cc40754cf581d23aca1f7c9db1b05074e0e98d3c81b335c46358efb1d863abc3938dfd01b221ec438889b0bd63df47c685b31ae63adc0e68ecb0b3204641068c190e420df41f74ceb8512289a654c86712a5315639280c49813374c6f24bd596ee13f46178be2976b275c1d3843096b714f45da80a5193610c2317cb6d0a7a1f9c44384011982112c4eb83a712ea18ba546c5d5167a354253ccb7709762f52494ca410d351cbe6838e971e89073675b81cc8b67341c74c8f4487df3e3477d8ec31d96166408c8d091f363e747018a8515061a6c6d3430d87de0c32062c6130189073676881cc846f14f474a872e818b08dc06280550b6518be74a8ab68b670f145a28b6d0a7a0a1c67b8b750fce))) (q (q (ReplayFast.packedGroup 6 0x128c24688db0d592f165db8f7d043e0c8a5dac6ef14420c747cf886f1f221d246118f8c975f37a46528ebf18e12df61e68b65850227ca5adc21f152108b67a0822c93973c3c10f89ca965b2bec3958b151a492bc67618eaf193204ec75b8be917e226624e5c8a113952b5e6c7848d13010c8e6538fa30dde22a45d28b2b1f0216a47c883229597340c5d78f5e92ef21ac4f18976952f16fc7a849cb9656272a4dfc21f1152357424689be952322a46ae899894f3236c4b5494b9f0216a442a8a450e26252a514c5cd1da5272e4ec89be93930c7446d888d09223e324e3cec30b7e226a4dfc8d1176e1c4c65389a3888e3e8c4a1499996562edc4c0c8d1194e25ae38989639f46252e43789438dde1d22491c94b129e27ca46bcf2d092d16a62d488d6920716a47ca488d96d6235a42acb6b1f29213e78e8f32904b3c6c45b47f79e9221ea3decf4910f11c4e7e987128f773f4c42a47499fa6213a397c0790fa91c164eb89a307291c0e59e8b768cf30e8c5da464b813e28a231dc82505c118e61eb8b768c5f0bdc28a461b80b62dc22ffcc0316e116ce0088be08a430a2c29045ad98d616ca077c7e501dd16ae0508e9087cb003c1f245238a461ae219ec5d10679156e4c08b6e8a8b30745b8453b9596148e4188f448573201c2e482b882773abc09d451b93de15ba285c9ef11d5141e4438cc0885f2c7c68d8e7487df1c941f7442d96da14ec4b144079d363a4a202c331140d0ae62a4861905710f1e6fe87271ead0a3e4ee88ea80ff39ac3118c8a80af2dd403f83df00ae02e4738828f16da30bc06c807f057f2dd41f38c41167a17545a38e85041d075e22b847908a101fe03f8057012302e4738407f8baa015c0eb807f04f2248a03fc05716ea075c023807f13d20244443828f0a0a2db419e81cf0d562cf4398850716fa23cc47a85df0c3628447b0409180ae09e45ba809101b101fe03f81d70a8a015a062c7271b8d01fe147807f126624c45b680c50a1501fe02b81d7051e1cc459e8279017213441e2807f16da2dd402b888703ae073c14787310a220bdc28a853d138a1012062c933167a223c06241d780ae075c1d382f71219075e15f8e7305ee18bc5b6805701720afc29e82f706ae0a3c6178b150fca0f1c31d8e7901b2250c0eb85870be20f3431c41d785c213f443381d6878f0f1c29e82f70fca015c5e5873114aa1ef40ee42bf857e0bdc1478b3d0e622db46178b7500ae221c06284d10baa14f44e28b7d0aee01e45808e7d0cf2101620087e50896316c21882b5062a3892062c5d50e6224cc498820f12d6031419ec69106790afe15f8b6d02060a3c61789871cbe13aa15fc28f0e62144420282bf00ad050622f844b028110162ea855c851f015c7368b74846f01f408280f684673abc76185bf1add015e17b8057028b0f140528a96828326fc481413b9d6e3462081c0a5051d024602a85530a35015e02b8d3516ea0bdc048847f046e0f143d3874919de1ea2075c9d7074622145f7405796da02445ba823700ae040c4e587bf0f9217342e884fd01760f1417b817d01d5040e5b68057046e17442e684fd192e02443988b75162a30bc2f28c2909d608cc73289d718b6381a075cb7507be192c29e83c50fce381c31d8c5d03ba26641778141138e356a02bc09116ea272c11b8b6d012203ac79c87e71c4e14f40818fd300ae353c31d813b0d162bc41ec413b85ee0f146428d171b3620c46958db102761e3c397413b930e087c7878efb16ea16fc7578ec31a2e3d046cd88311e9606640468c991ad63c6c7988f4910f221c444d85eb11422edc25c82f707be18bc29e8fab0e621f9c703863b08ba04ec6b98eb71a321e8c5d085a9148e3e047be86570ab6101c2028ea90f7638e40a28a5504fa272202bc1031fa603ac5b6898705ee087c77d8e271a2e3d047a48d9b10623d2c43c8eaf10e208dc7d58d2b01221cc479c87e716ea3c3c3db8e071b6211743c785b3033202347a785eb114204ec6b980c70a4608dc39887e70f6e2dd45a583c501220b142178053196604f4098842d00ad148e75b8f7d1da234645958bf115ad04ee17b83c508fe04ec1468087032e1a02081c0eb16da08dc0818c2f0b550246075884d012114862768f0c812308dc07587e716da02442e488070aca353c381409181d60bdc1e28cc5046e2db42908d4f1f5616fc76180eb078a34ac29e8c2f0b5a3f4c17b821f1df62c543938eaf1f1a1cc479c8d171e823d243f38e271e1e300c6d8892f1e9621e4438889b0bd622846cd878f0b6606640468c991ad63c6c7988bb70972318c5d087a30b323b2c75b85ff165a3df45008af71382195c5498ea90122387c6608b45176a148c663470385ee0364318c3c5198215e47778a91155618242c38ca90add17fe68b8f9b1f3a2a0c54284430d3633746f745ad846e03ac5b68c2f192e03642d5c3c50a7a2dd41f382f70fce2d142d585f107f6161c317894305c1016e59c805a8a4308dc72f855d0e0908de39280eb16ee35a407583c516ee0c3c6628b6d046e03ac5ba8b770ac202dc0598521061e0f1429e8b450fce331c2c38a7905362c84200844b0c962d6c4b087bb03b916ae187830d0a2737846e5423781d60f145bb830f198a2db478880eb078a2dd45bb87e717f2071c2b08b450f520bfc11b40eb8baa1f9c0758b77167a) (ReplayFast.packedGroup 6 0x35e44368ed706520a92253cbb516ee070c3d68b6f094e1f1c3e687c3049e363433e8c2318822c8479444a7976a2ddc0e184c10f5a073c5b784a71ad2175433e82fd05f6308c5908bc7100a38ac1788867173a257c5b644a796ee070c260892505f6264425484a718822c84554824f19da271444388050cde38ac7648867173a367a5dac7ad176a30165b78bcb97762db2108ca01168d067649281a30c6a28045548a8d138a221c7648805079e19bc58a886d078a2d545bf8d9f06ca16bc0db819d042225547298c10978b1fac345853d15263bcc218826f14923a9a5dac7ad0e762dbc4028b6d16fb1a2c567c7eb078a2cfc2ac49c9974a228e690844f14f12196119813b1e062d6a3d6c1cf16de1eb443288a30ff61ab442748a396e22ddc63d486596e233b45bb47ad8f5a1ab2427cb6d16f214f45498887138a165432985290b9e10c2407c2f716851fe634d8f468f5b073c5b88b6f16da2a4c29e82a116f22714443863d1eb22fbc78c8a1d147616543fd87f30ff231ec2af867f0a050a865b88090839f2dd40e781c505422fe23a0c4cf1c462c02150c1cf0e760a84356c62f16e1127e3a0831d0abd0a861508b74863b219c4c242a196e202e415083fb039e2dbc1508b6d16e2157c5bc8cec85431ab45b78b6d063a3ce45bc88871f563bec6f48d17045a37c46d78d9b0f1e38a43838f6502763c0c7578eb71e8237d450d808d1d86326443b89c70bd62dc40e78f7d1bfa157c68182a11e1e2fa45f8821f1e2e1234554854510ce363c3dd8d851a56235c5d788a2863b3eac77d8de91a2e08b46f88daf1b361e3c7148b6f16da1c1c7b2813b1e063d046fa8a1b011a3b0c7578c9910ee271c2f588190d5a127a150cb6f16f21cfc107855f0e8230d429e8887138a158c26789e310ca26141ef82a1159e2aa418e8ea10ce610e420887ad1d110a86432888713c619544798b790a7a133c1ef8aa909fa0c747508673101e1fbc21c82a1109e10424c2c4fd0a1d213e7b38e88893f073c5b78d171bfa127c56789851b5e366c3c78b6f16da1c1c6f48d031c5215143418d2b175e380c42749858cde2d22427cefb1e8237a46fa822d143638a404682331be236bc6cd878f16de2db43838f6502763c0c423884f10ee271c2f58b7d16e1206675b8f7d1e1e2fa45f8821f1e2e2cac5db8ba50f75127e5b68de9045a37c477d8f411bea38a443b8a1b011a271c2f58b7116de1c1c6d78d9b0f1e37f42a28d2b0cde2aa46818f6502763c0c1198683175e380c423884f16fa3e3424f8e80839f2db40e78819017202ec5b7888d8fd617fa42accdb00fe273c2f94819839e30123ddcf7d1f02240c52286ef0e92272443741cf98be073a2a2cb6f0cde2aa42a9881506710c7658b8aa910d619bc27e8a6a839f2dbc5b68b75039e2ddc1f3831d05f61fac3458805132215142b0431d96ea073c7368b70839f073c7c68efb063a08bc68b8f411bd237d41168a1b1b5e366c3c78df116de2db43838d3b1b8e08cc5ba85bf1d863abc3de8ccb113617ac7be86ad0fd61eec18e86ad07151eee787821f104a276424688191c4e2cbc6408f39027612bc5db8f03194e3c5c46d8ba51f021eea40ccb6f100a2dbc5b6868b12b20f14043897e8f7729143dd886f0e923eac37741cf96da20643f58b6f1df616fc7618eaf1a2e3d046f48df50f7a08b450d8ccb113617ac5ba831d1b5e366c3c78df10e0e34ec1178dc7039e2cbc73846838a962a6c3ac41cf9df608cc5b68b6f039e0e2e5468e70839f3c3c10f88a113b220147d581cf0d161fac24883df0a7a133c7be82f7071615e43418e890c820ad46fc841118d230fc1de8f391331206618e86ad96e209ec212431d863a2dc45b78b6d0fd62eec73985fe863b0c7435682f70f830f143d346ad96de2db45dd8e7317710c765ba86ad1d5e3b0c68b8f411bd237d41168a1b1c52023464c8dfd1df616fc3de8ccb113617ac7be8df11b5e2dbc5b68d9b0e0e1e3c6818f6502763adc781885516da2dbc2128287176a2dbc5ba8425050e3bec2df8ec31d5e345c7a08de91bea1ef41168a1b1996226c2f58e29011a08cc6fe8daf1b361e3c5b687071a0637c47b2813b1e063eac58b8f7d09222aa4337898517123a2c19c8d2b14b615445d784fd1c062a244238819109e1f0442f88a91b1e3ce4595888d174a3e044818a450dde0c744378c230e912ed6554866f1712366419c48559e1e2fa45f8821f1e2e12346c788551f1a329c7d58425162a2dbc3378aa91f1a0a1c745833914b6367c1068ad114f121567578ec3193204ec75b8bf11df63c0c7878f17043e363c7be8be9091a38a45b78491184622347d5871310de1d243778fa310aa3e045d288d71e7221144da89ab1c0632945218a131dbd2df62488f7d176e087c611894b91522e94595894a8d5b1ab44438e708d5b3bec6f48d17045a37c47148b6f16da1c1c6d78d9b0f1e3d9409d8f031d5e3adc6fe8d031f563b0c7a08df51436023464c8b750b7e1ef4665889b0bd63df42128287155219bc58a83391d16296c2a98551041a34ac3568b15050e3a2c5c484fd1bfe2a2440c8c5909ee2df417746ad9e1e2fa45f8821f1e2e12346c7888d175e380c42288d71f02240c5228bb4893f16fc7578f7d1df63b0c6f48bb7194e2f147cd8605041a1114542879914260e1424f88a911ae)) (q (ReplayFast.packedGroup 6 0x191c62d844b10a23c4c2cb445791ba389c0148b0d167a2ccc59c8efb09523abc68b8f411bd211046fa8d9b1062286c665808d1e9e17ac2678029161a2db43f5853d1e723eac7c68f7d078a087c17b8e73198e0e642ac85f3073a0e9405b80b300fe1e7c2008c5b07560dd413b894f06ea100422b8eaf1e8237a42208df51b3620c450d8ccb011a3d3c2f58fab1a560d547868d2d1b9e14ec432494f9e1e22844cc89d91b9e08ca254c029161a2ccc59c8b6d0a7a1fac64b85f300fe05ec1f388dd1b3630dc59e840118b60ad41f38eaf1a2e3d046f484411bea20c450d8ccb1c4e02347a78efb0bd600a458687eb1e723eac6958f8d1efa087c25785dd1bfa23242ff84a91b623adc0e681411152355c5958f0311a235745db8ca71f4628847cf8f911f022e944238dcf1c05144e1818bed0a2524e65b6853d16d123761e28029161a02e459e85588a7737a46cd88311be22db429d8cd7112b320457e88779bd23d946408a1311911d9e3028d0d0a8e36fa372c2f7099e392c37282ea8e6b2dd421fc485087d1bee15a89828bbb133c03a837705ee0d122a3c9d313ae30c2245cd03091515166f48d2b18d637c46fe8e051a2e3d046fa8a1b1b8e31bc24f8f46895337a46958c6b1be2381468b84a9190233e418b8ce70f323d1a1f8cb77016602dc68783f087c337a469d83e0895331ac6f88d171c0a320467c8a430ff1122e6958d171a8a127c65a44419bea1ef2014cb750052017c21ec3df1d590eae15a8079129e0d121c1c5d30b9e08c412cc3ab05c108c62e9887683633bfc605402992722dd4014811f96ee070c5fc402980be2dbc5ba893900520fa41f580bd06ae2db4023cbbb188219bc17e879f0a8a1dbc143833911ba136a014c05f16ea24e402389c716da2dbc014873517da096444380bd08820bd408f876f05c22d040d882311c7617a212ccb6f102a1cd43378b1500be32242ee84fd0ede38ec19c81b10a8e367c2af82310bd109064dc85d3091500a60238dfd1a5612a468b8f411bd237d41168a1b0f7a31b44e38b6f00be2dd449c80b916da2eec7148df11c0a38cc67c88951b5e1c1c6cd81411d723b4412c8fab0a7a27143378b1517da18bc10f82f71b923abc6b386fb074a0e744c4876f0aea38ec21288a9048212041438273196e2e0419c843d07062e24014866f171207145068ae10b6a0bc44b784fd0ecd0e0e7148dfd1b363e347be8de91a2e3c3c5f8848d11ba29844f68dfd1bd2345c0e281c3132a0e0c4c049ed919e29743fd89810d320e0a014c8cf0ff600a452486f90d1a26b427e83aa87071a6c1c149c780be24e44c8c0b90479011e49c8b75008e017a4bbc39d073524e65ba805f16e2321c5b7893916ee0f9c5b687eb15be17fa4a0c7a90ab124e65b88b6f00be321c5b6868b0fd623864028564813b0bac286809c90ef173c27e4869935a25741d5c86909b5090612083ab0d411eb67878f0317e21eb2411c8d9119a26ea359cf7d1f1a2edc65384b911b61c4c43787490dde29147c085c3843e2e920a0cde91a2e1e3c681814080bf093c02f8b7716e2070c2adcc9116e912a66f48d17045a37c47028f411bea286c6378e32849f017c5ba8b7707ce39b45b78805192e2b7c127440796ee13940de84bd061e12a21f0cdc71eb631ba0e7c925063a101a02fc1cf00be156c41185c311c22dd41e2830f017237b40e18f2113a62dbc492873b100a0f842578a1510ee2c845548c9713ee15fc50b89f516d9156e02f8b6d039e208c2e187eb13a614f4163855b16de1a2c492873b100a19bc72f863909fa0efc4f587cf104e1acc428864090ef1cec5b78805155225645aa84fd12fe36822e1c05f16de20145b6868b0fd6073c4118f0113a614f4163873b0ab6249401983c5155219bc4ac89f71cbe13f41df805513d6170c359864110a20bbc312893890472db402f8b6f0d161fac402873b167e317a406c9ed10191f1e7618d87152e213409d47ad9e2e2b5a321cb6f0a962c745b78aa90cde0ce22a2cb71017e109224fcbe71d7d017e5ba805f0d59122e2e785e480bf017c20dcb71036e328202fc1cf00be0a845b683b796e202e458e888713a614f46978b6f16f2127c3378b151cbe2aa419c8ae11d16152c4fa83b703aa26b432185cf0b12106c62b405f80be1ab20a0ce2f01ca2eba02fc1cf0cfa366c5b6805f0a8a34aa02fcd171e8237a46fa822d143638a40468ec31d5e326443b89c70b7e36a410f8df116de2dc405c842504f62db43838daf0f1e3d9409d8a9711523df46fe8d03039e0a8444389d30a7a34bc02f8ca51c063c146ae848d050e3eac5bc83c505ee308c0a08f0f1e2e362c5548e5f162a19bc3dd855f1d160ce446b85b50a96122c04489f50f3225043404141839e221c4e9853d1a5e2f943d6405f94260f7c2678a4315fa2dcc0a0805e8f5b2c5c48c8b6f1cbe25dc4d683b68cfb12ac5b645d98172156202fc30900bd12ae42b8a931bc5073e0e78b74894f3ce441141cf894e2ed45bb87ad16de1f1c6b485d5039e0714402824f84b62db20e7cb6f13222aa43d68bb516ee13040e7824f095619f46208b21100a19bc5f988671d1a367c2ec4991976a2ddc26082fb1c311f1e5da8b770f5a073c5b782fb100a1f1c2ea89c5110e257e5e28b6c8f8f2ddc67183c51aee2aa43378701038a071c6898cc107fa) (ReplayFast.packedGroup 6 0x233a13bc05f16de2db4014827716da2a4c29e85951462287c5ba8579162a300213bc7fb0fd631f2014c02916ee00cc64f42278d66124411342538e8e24b43ff40298066094c0148277109a00ca13bcb6d0e82327c47e87aa8053094c019802904d72cf42a68e5916ea0fac3d48e6305c60e5a129cb0d0051010668b8040846f1bec1a242279efa252a019c03316e907861868dca808314ec5cc8040806700cc0148420808337a468b8d9b106237c45b68f65008203a44644023804603a45098d451b36345c11387f8808337a468b8d9b106237c45b6853b12523d92019c2f716ea00ca01fcefb1e062ddc0c38a91167a3ce2019c3c500660fa41f58bf700822ddc014803f16da353c0ebc7a9161a3bbc1c7895d0c0616ac0f0403380822ddc0148b0d0e7600fc2e48b6d0fd6176c01989d31cbe2d345eb853709fa254c17084a9046d00ce014803f00822ddc5b68d4f161a0f140198c9d1dde2c1430186090ade21b4433890f03c20fe2019c029007e01045bb83c516da353c0198b0d10d63bbc3018b050a3500ce2df8ec31d5e345c7a08de9088237d46cd88311436332c44d8efb0bd6133c58685db0fd63eac39d88070b922c5438a825300662c140eb42378c8e27d20ebcc73188a3bbc301860911ca1642019cde91a2e20c46f88dfd1c0a00fc2e4804116ee2c54403873b0a7a1fac2ed8715046e3d046fa8a1b1f1a3df4430886703ae16440f08e27006609ac79c808d1b62151c578878f10ed094e47884f70b22058465741d790c2219c2c881e104d6275c5a140418052010401f830f078a2c342e484bd16ea0f9c2038c911dda071459088070802326c2258b6d0a7a1fac777873502f61adc2c886030c122c1427b88e4808300fc0148b0d16ea0f9c2578041169a397c4e98b750e76201c2e48b6d0fd6176c5eb89530a6e1c5427e84a913e901065ba83e700823c3c0148b0d061e0f1401f8b6d1a9e0fec0f082771c4e02e413f81c304a22d0c0eb877d142a094c1ce8dd884ef00fc25e85c9162a201c39d8b75095e2db429e87eb0bb61c5411b80291a9e0fec0f08f39043e3bec7578d171e8237a42208df51b3620c450d8ccb1bfa37c470288970bd622847d58f8d1efa023411989d9091a2edc65388db1f4628847cf8f911f0231dc09d8c81112a284c3c78db1177219bc554855315a229d437e42379f363e743b38a8306120bbc2c881610bf107862ed8b3d0bbe027c2f34041805200fc586873b057221ac4f78b75095e0a440208f2103c10106586873b16ea12bc6a4829107ce2a3418784bd0a260fec0208b6c83c3135c64640418e760ae42d3886b13de172429e87eb0bb607ac1708c8d0e5e01041a389d71c760a4a01fcb75007e00a45868b6d0fd614f45bb83e7060610041e28b4503c2331a0fec3bb12ed07865bb83e7060612c41e2835917f207240e384bd18b60ad41d58353069e0dc44878bc304ee0fc43d0419b8fd614f41e28b4506aa331c1d58640807f2dd45b68029161a00fc0cd81fd03c214f43f58e0d1cbe1cec31c8f1511120cf402a8d8283c32c3472f853d0fd638344a983e7192e10044e9844b18b607742cb8851104d066e5b6803f1cbe00a4586873b03fa1fac4e9853d058e254c3f68b150336397c586873b0fd6274c29e82c71e2a0f1458a8c97061e37b43038178833718e444485d10cb205e42b187dd10121ff40f040239b36345c3c78de9106237c47028b6d1a56066c72e8721119233f40118acb1a89066e68b878f1bd220c46f88e05091500fe01f8029161a0d3201fcd9b1a2e07f40148b0d16da2ee46d8878f05ee0f147578f411bd211046fa88311436332c6f88fab0fd614f42678efb1f1a16fc7be8d4f1d86226c2f5803f193a12bc2d98dd30a4230243cf8b45198e241415682a5056e075c2f98ef300f211742ee8345033630641a1837506a20f8408782331ab6272c1c68f38830f3bec78188a908ae1eb20bccb6d0fd614f42f889390862254c333869f02b21de201fcefb0b7e3abc68b8f411bd211046fa8d9b1062286c665802903fa2c345b68d4f1d86226c2f5821f0a8a08cc4548c991be237f47028bb91b621e3c5a58b1505ee0f147d587eb0a7a3e347be8579168a331c23c84830be63bcc11b82f70a7a00a458683c5168a1fac66380791de617cc2bc848308f23bec2a282331bfa16fc7578d171e8237a42208df51062286c6658ec3113617ac6d8821f1f56133c6958f8d1efa0f9c30384010c82117415a83ab030e17741b8837506e6066c60c8cb7021e34b44168c751d72355c7018f03108e35746c783231e72221c1c6867901f60c540bc803e846f08dc10f88a905ee00a45868fab1b36133c77d81fd1a563e347578f7d1bd2345c62d845d056a0eac2ee837106ea0dcc0cd8c19196e34b44168c751d72355c3d68f0308ad08de48284010b6e0fac70087a9121608dc371839d074a30644648cb71a06351475b813b0f59115e5468f39137d07f60148b0d167a07f44eb82f7198107f65b6853d08ae219401488dd161a397c3f58e0d12a62cf461b8b33167239cc5b6853d0ac617c42f9878d127207f40f0cb6d0a7a248c4a8894911e62e3419886d514fe0c840f089a490cb00a45868b3d1ce60f140148b0d16da1fac29e84571c1a2adc17a888909fa397c4a98b3d186e12a41f4894089532db429e8ab70802))))) (q (q (q (ReplayFast.packedGroup 6 0x1041e28b6f07c604dc4a040419f1a0a6463b813b169e010472e8e5b1a5617240d289d70dc904de09b83e483cb0f140f987eb00c22ddc0f2829314022c541a78e4f152614f432085f31de610c442988d5119a0bbc5348a2d08590a4e15b8b6e83cb1fac29e80bb0b9a17440f2829289bb01845bb81f3095f0244138893f09d612bc5998b3914020f145b787eb0a7a131c2bc8aab10e6121c5a285f2898f11fc1e284b18ab202cc05b8bd90ae90506275853d0bb60eaa011cdfd1b3636c468b878f1a5616b470284ab1df63d044978f4b0f7a3abc4388ec30b7e226c2f58ac5011a08cc1cb802302763c0c1dd8bb7097205044e443ab93de2ddc17081eb0b46262c397881312e6134c1bc83ab068e275c32044af96ee1cec5ed8050856f0f242ac80b3016e2f646e74291945212c2011cde91a5636c401141f3856e2db40f9802907f20a4442743f9961a2dba1f0ca93109617a21b0cc530fd10ade0f982ab96e202e415b42999a4229e2140cb6d0a2e19bc29e87f516ea2c5c395848b170e249c14c828116da2c5c395848b18822fdc70788690eaa1d6c57086d10d910a062ba8aab04b21a3429783af05de218c53082950502323a12cc4fd04b10a665ba843c83e732840308b7705420f845b682990a7a1fd439589c516e226e42f880b90eae31e40f94299854227145b687f50a7a0a5c1f0806116ee1cac5bc851703373b645bb414f8e4a1e1c3338a4c827f09bc0a74061833604fc0308b7505320fe41b082ab07f63b4c26381cf16de115e06c84d716d90d8664b813e855701841fc813f167a066c3f38d4f16de1bd44028f0106ad0a6602b8c9116722b4456484af16de1c944028299061e12f427442998646325c358866f155214e42a5878b0f0a1b6c69386f305322cec5d342a7936a26ac76f413f8a4a04fa0fac42d05dd04fe0cd813f16ea01842ad8ac915a22dc41f38b6d0fea14f43288c231c3e34041a786bf089607d4209413f96e204fc4438cec829f05ec0a7413f827e2db429e819b0fea2dd4030855b15922b545b883fb139a02e41e2830f16de1c14047856309ee22bc55482a716de1fd45648ad115aa2b0426e82ef149214d42a585730d4e26b447386290b0e0aac6f3413f83362db429e87f516ea01842ad8ac915aa2dc47278457139a2dbc337808f00c22cdc598819b0fea0f9c5648ad50802112c62e8f5905de0d8409f877f050e3baa0a7c14f05dd13762638cc888af02e42ab40618ab6115c5b68061192e2ee2030c55b00c2115c0cd8b6f00ae2db426380d916ea325c1fd84d79da630bc4a982e1156e304a258c2711d39115e29283e10ab6066c395845714aa0a1c60781f288af156c22b8b1500c2066c4e6872b07c22dc41878b6d0fea14f405c83c51bda12c4254808e89632dc405c866f155213dc76f83cd13e61a8c32182ee8953275c4e2880e8917167c3c48b9288af2dd41f98b8a887f2db407380e315ba2a4c0e8440791e213dc2c88e9e87c327345b74383963e19bc4028eaa80c301840cd8b6d130e156c1c1823116590e0e4c380bb0aad09de02b8b6e846f317469c406196ea2e145ba830303360fe439583c919360f842038d7501723b6c11b8b750606066c1fc83e10e560f242038d75017207f464d8b8716da1fd429e827707ce15d4555847d0902145c0ec83830be201e403042378cde2db43fa853d17760a5c28483e70a2e076411b8079065a17c41188b05175a35fa11bc3030a12137405c81fd00c1023e2c6878914b1018625d83e70606142403086070802292c0478236880f32fc6628c8287f32dd45fc43f194fa2db21f0cb6f189d0a5e2c382968777087c6ae4397843e22a21a9c5410e3d0d3e5398ce0867b14f43f5898f075617c2191c8050cde2aa46cf430d8dfe194c3458e1685c72db43f589c5152614f46198dda856f2dc44c88a8700bd066e5ba819b17f10a4e5b68a930c8214a44258e68834b2db4549853d1de636fc320891110a61ca436d4141908e380c0a08e99034905e64e2888702f109de5468cbe83bb2c346d741a59bd2366c6fe8f4716da3ba46aa419b96ea12bc1f38b6d005209dc0cd8b0d1a9e241c59083fb100e0adc2e487eb097a2a4c77c83c5061a03b447f8a0115a6254c34e8581168a2c146df8ce483370f9c13b802916da2a4c29e8b0d0fd60b8c0cd8303120e138c6608b2113ae280464b85f31e3219047798ea9085a214c70f82ee833f1cec5b687eb152614f40ee86c1147a28fc518864d1e3213ac4e889d713aa1e3459c85070ffa22c4278803112fa0cc20cdcb6d005212f413b829305c610fc2558efb1a56366c68b8db10f1e0c8c713804102763c0c2a2823307ce241c1818eaf1d8632647a08de9088237d44188a1b19963d3c2df8da91bfa3ce42278ef9043e297426e8f8d115235745db8fab097223440cf84bd07ce2db4014890706062c34549819a833f3c3c63b8d211f4628847cf8f911f06128c4228e030282370c6e28e5d1cb606940cf851d0dc90c8e014827707ce2db458682e3087e241c59083fb15260c3605c8303078a203c6f689d7192e05e2171c27700522c3425782b796da1fac2ea85bb0aee27141f38a930a7a1cec6a783fb110e24e42188ec90a7e254c0e8890702b22c843bd429384ee00a45b6853d161a1fac3458b030db22db43458bbb0e762b3a148c7fb0fd6) (q (ReplayFast.packedGroup 6 0xfe41f8870701720f142548ded1f5605046b9813b1e06206479c8b7700461fd429e80330032071414b8b790a2e2c54554819b09fa0b84107808f13560a9c3398699187105064188d0703ba1e3a09ecb77046238b2019cb7500662db45b88c87003207143ae888d16e100ce01981c30031017e5b88d7504ed00ce3ae8023006600640e28b710fce321c2ff8b6c80672644019805f004600640e28ea316ee2cf4493875d0dea277c2008b6d02c61d6c2bb405f96e200640db8b770066249c4e28023003207143ae8b6d0a7a1fd412082810be100ce5bb80230066015c60240338eba10f44e28b7700462db429e87f50a2e0a5c0ec80331882283c11885b71c7626b411b403396e219bc5bb83c105ee00640e285790ede120423b84db10da02e448683a5084a0a1c13980dd1dad008e5ba8141110e008c5bb82fb0032070c5b885d5037a2f444e2802916da2a4c1f0833d00be05e418a8b210a1a2a9c710402396ea050401985d50052221c4e2895f0066008a02fc1410baa221c4e280290a7a1fac54984308047008c02f8141167a00a415b85d5110e27147648b6d0a7a1fac2bb8a9307c239445a585bb127210c434c853f12a60744329893302b21b144dd82210e3222fc45c86a1158619fc3bc40338066008e0a081f5167a1754014875d138a008c00c8017838a221c76482f7002e221c1e88b75138a09145e781c1033a04f200bc7b70fc6005c59e85d5038a1edc3f18925110e0adc5ba89c5058a11f44028b97033e1a4c10783610f5e208c5908b0b0cfe0b945048ab5151634cc45785ed0acd005e50082ab155207145aa8925110e0adc4e281bd0372093c5908b0f160e308400b833105ce1ea42aa835310390aae58a8322849f280459e850306c2192c10741f596e200a40a0875d017200640db8bcf138a07144438ec903c205044438b7100522dd405c801903930f444e282c508fa0b8c0e48a0c83c32c543378e7b0ea107260278b7b14ee0bb447c871e833f12842ba4141805219f4014814116ea008c00c81c505ee0f140fa8b77038e07242b08d13198202dc1fe819f1b622aa4607866f1af221b41278bc2833f008c10f8f0f1df616fc68b8f411bd21104757801905561424713887103ea2ddc0f08ec3113617ac4508f391bea24bc6f88a1b1d8a08cc4ec8bb709723eac253813b033d093e1948ed683c32ddc17b81c703c107d6155814105ee2c540fa419f85ee2db46cd878f112a2d3c7028e5d1cb637f4286821b16bd05065ba819f0556093c2634023803200a40e2802307ca31240de888b163e17545b68a9302f1008e01180291aee05020cfc1a516e9008e0cf8023163e0f9418181f59982275c0148b6d0a7a1fac549893f01d6190427588531de617cc50e8f19069e07d20cfcb6f0e96008e1f280290a36093c01181379aee04da011c51b0a26389c1f2824f16ee00a41388b171e7200640e28b6d0a7a1fac5498b7509563eac011814187ca146c1278137898e2dd2011cf8d087e050449f84eb043e0bdc1e28023026e06ec05b84cf0f3e067c6f2869112a60ab448781eb0b4a1cbc1a88344833f2ddc1388b6d15261fac58b86c1033e28f418989c08a3700a4151c75d16ea06946bb414190d62ddc5898a0104e22db429e87eb15260bdc0a0868f054620aa289c01907ca14261228e7087cb0f94019436196ee0d843ff43e5803200a45b882ab03e707040f983f885c72dd423e83f50ae907ce6bb8b75110e0f245b880b9138a04f67568bd9009e2dec53b871f11f204f2030c99116e100ce586805e80332dd403081f3006600645bb8bca808308445bb403396de07cc00c806116ee2cf45468057005228040d1873b162a2d1c281893316da0b8c29e87eb152628e47344019803207cc0308b77008200cc5b683c50e621f9c40283e4870724945b6851703d624dc39887e7100a1e7434183830a163b4c27e85091d25142e2e684eb09fa142655b885c885b397c7068e9287df3c2c69f435594a627741f740c596ee2c4c29e84d71256221442e84c5140e14141778aed1542277414185730c4e2e0a04ccb771da62f5404c84d6803339cc0308b7703e610b45b684dd1f5601040198c2f16de015c43580d91f1a2c5c3938db11a2e366c3c78f41125e3d2c3de85bf1d861f9c7be8f391d5e3b4c4c384d7156e3bec04c892b19d2283c4218bd513ca2ce45998aed096213a40cc8ccb113617ac2788509080e34ac29180c50466142c5b680410066261c5b7828903e6137406c806116ee015c26b892b162e283c7478ea105fe14f404382f718ce0d5464e8c091bba1ea400c450b96b637f478188371a8a04ea203c86b0fce053c203850a8a13370c6e2871d1bd61c8c59d8ef289e3360434d8aa10d9913a668b85ad1a0e34ac62a8dea8033006428644e3824a087c01f44dd96de1082258c53d0fce3e6c7ce807f10aa2a145418eb109ee1c6c177442d80c22ddc0f9804100660f243ae88050e621f9c5b683e58f3a156215bcaef151e3ad2020cb6d1ce60bdc1e281f300821a2c3f5830d152601840f2cb77026e02e447041a5879211f425841378a7a0e546f68678808313747878d171e822dbc6d8892f1e961ef475780911c4e21c40f980571bd2286c0468f4f09563bec2f5821f114237c43f58f3900c22ddc6cd878f03ca08cc4ec8bb709723eac2278a01162a) (ReplayFast.packedGroup 6 0x15f4001414f8af6000a0a6c569000d052e29580028293149c001414789f20022002c2d90009050e16b8004827f0b4c0024111859e0012077c2cb0009000614f800081b30a74000409d82a6001204dc151000902560a680048127052c002408f82920012046c1470009022e0a1800480d30444000406781360012032c0950009018e049800480bf022c002405d80d2000202bc067000100ce03280008053018c0004015800200540014019825a0064426803316de2c3402f81bb005100ce0198b71011d00ce00c83a305ee00cc0d88cc0806700a40bc805f011a0174406809d01de175406c813f0336223c02b8b6d029e05f401987eb0d1628cc33a819e811b023427a40d9811a036202bc08d00ad0176046805c827f023409f41bb811a39120cdc08d033505f6046817c81df02340774179811a05e20a7c08d029d06c6381808d811a0c0c0a2419f8d8e14c451c863a80670b341688032827f04fc752419b8a5a2dda0bec58516ed05e65008b76829f2bbc5bb413f94222dda096c0a5078a39ba06ccb77167a03645bb40ef924e2dda06cc9271cad00a60148019109a023c5b8808d00be0064011cb770e62008a02fc08f16e202345bb809d167a017c0148041126624c44ad8b6c813b213400c408f8c5e0062046c019193d00ce15d82d5006501761298b7680af2ddc5748b090fdd00ce26f89bd1375008e751854c8033006407781bd00ba008c047893716da14f40198b7700ae008c04787e7003207145fe86bd1c1a13f2019cefb006616fc7618eaf1a2e3d045b78db1125e3d2c3de805d16da29046cd878f1a0e0664665889b01de00640db8e27011a32646d481bb00ae023c5bb8b750372008c0f481df0fce05e4589853d087e3df47c68fab01c6039c1068a8d1e720c541198b5b1e0604ec10c814f1a5637bc6a0879905ee16cc04e82a90aa9017600c80ef037a00cc02e808f00ae008c1c18b7680bb01745bb8019037a03ba02ecb75011e008c5b784dd01b2015c5468019027e01745b6808f0a7a008c11d812d13ae0bdc283413f811e015c5468019027e017602e83e902c71ea4738413f96da015c43582f7027d04b6011808f0fce3d72077cb75011e015c077812d100a008c3f38019038a058c44388851a96255459f856082c7023c0198057025a20140118019038a2c64435842f12da1952096c08f004603bc1f382fb0fce2db429e812d110a2224200844b12ea0b84275858702fa17c2096cb6d0a7a04b407783e700ae2c7c435808f0046066c32881628337023c0118b6f025a03645b680ef05f60f9c02b886b027d05f64eb850682c738ec58281d30d8904fe29e80570046023c3f385751c7625a4174813f17fe331433c412d825a1b4a09fc023011e1f9c4e285d5027d04b65b780ef00ae008c0478033192e0fec3a5845681df2ddc047803300ae03bc011838281df2db401985bf1d863abc01187271a2e3d046fe87f716de36c44978f4b158a332c44d805716ee2c5c0478019038a2dd46cd82911efa058c713808d193236a40be85cd03362ce459987c90f7e26740968f8d01b221ac617842f01de2adc7ce8d37140e0d54475417d806616fc7618eaf00461c9c68b8f411bfa1fdc5b78db1125e3d2c5628ccb1136058c713808d193236a40478b7700ae0a447be8d9b0f1e2a3479c8ed30aba186c7d58efb0466066c599819f1ae604ec78181791f1a03642588b5a825b008c02b8b77162e00640e2899d011e17442e68033052214f43f383df10d630bc27e8d1b085e13ac55b81eb13ca3a3c59a885d15da06c4177812d051e0a0a077c0330046345c3c7808f0b9234ac2d68d7302763abc75b812500ae3eac05d8b77151a3ce46fe87e716b63c1417b83c509c6380c0be8ded0b2637ec57d8f071b4e03bc1f7419f80ae023c0118019038a345c68385ad09d2370c6e28d2b12f60924403878b1b6d066e02b808f004600640e28f1117a9058e04780570046058c2e685d10f9e2f520b1cb6f00ae2ddc58b808f0066008c00c81c502c605e65b7848882c7036426b8099141e1f0c59c8b331a362674062c42f0189015e0b18019037a008c047805716de058c25d803305f600640e28b6d0fce20143ce868b126e05e4011808f00ae00645b78b6d02c607143f388050f3a1a2c64b813d04860f620bcc6d3155219bc1e289f71bda1e442568b210d623a2c2de8cbd1dbe21841e68b6514c1058e0b18b770046023c02b8b6f16da1a2c3f38019100a3c040bc41638046023c02b8b7716da2dbc5dd8f39003200cc1f88fab0b7e3b0c7578d171e8208b47a587bd0e0e36bc6cd878f1a0e0664665889b078e32646d4853d1e1e1f9c10f88a103363adc09d87c717e2058c78b8f030a2e10b477d419b96de2db4383822d1b5e366c3c78d071ae614247134179842604f65b7866f100a2aa45d883c508920154623408f80322dc40e1808f00462db44c380bb16ee2bec09e8e70811f00cc0118b6d0fea14f45b880b9011e00641fc899f02f22f4c54d875900aa337a0bccb6d16ee145c5548b13038a122c0cd8997075e04243288c391006205c36f85a50b2a29fc55b817883372dc405c885f1ce105e654c8404811f023c5b64163976e089a047cb71003206dc17b8efb1c522dc401985bf1d86008c7578d171e8237f439387f710e2226c2f58d9b10623d2c562808d1932))) (q (q (ReplayFast.packedGroup 6 0x16ec177402f805e010a299c5d30a6617c22f4c54f12ad0fc65b8825507e1179e2698af5081d15de2c989870bae0592199c73d0aed092e39e833304950f6e60f8cb107b50d4e199835286a30ccc1a8400b8e7a002c66945e184c2063c0b545d793a617162a085f08b77218449d8c0d11d116b63368a5e8b5713dc50345a389d62e422cec62b0bdd047608e881e805700dc05b802a8b2f02ec05c87d68b2b00dc6304361824e12f420741cb83960d822c2c8350b0320ec205409d800a02741754531824e14c208bc11d022d157662084008523274c2ae4209852208222bec83d0a7d082611482eb00ea08222bdc86111d115de19981ab1732092a2b8c12302d115b61f587a887f711841fd408585ba02141b1456996ea158e1f3816c8abb14cc459455b88d211321d4cb7104ae2dc42eb439f873e0ea201ac03502c90aae27782aa8aaf21b4474454796e21cc43db4545881631fa292c1b70499102e292840a8a7f149436744658a4a119225bc52510fd0e062928380896712cc25b85068a7719a4192427984ae09e229bcb150cda29d229ac12704ae28340388200836715b421981b28a63133c100452f889628642078c4083df07bc60b8a168a5b2dd423484008a57025c04f86890c9a19a460845298ce23042293c4d309762042292ce3f04ce38f2291c2571a8514762698af5068d0fde158840c827306e41fb81388a372f340ff4513850e201c21245078326063c5c044ff8b121f5201ec3c5007910ce5b884330ad913e65b88257141a15aa24ecb150e5625844d7877e89272dbc2a9849284f306dc13c43a987522e02249cb6f102a0cfa23ec20716450d2e12b829c86930d245d1834a814f029c6e8445785ba1e7c5f54077899e01da21bc48b16e90dbe21b8b7681b312745bb400180020364194836c815702ac22b42f985f20dba05ac3c9073502c605880b505b9092e2498633049611f227ac5f5180e17da274cb710d1620143ec427796e21ff43f187d680cb08040328206845308a413b43f596de199455486f3185a1bda1e3c3f5078d138e5ee834689bf0ac45b144c390da20a225fca69184a298a25ac73b162a2b9a1bdc30906f60baa256c263040106ce143877e8357370c6e281ab03660baa155c08706c504065bb8b15055503fe07f810117010fb601b816487b715c45578ab11dca3bdc77083ec86b712fc6d88b6f1b3a10b41ed8db91b99029e25f80a686a70d6c25f835286a30d6c25f8350827304e440f43d185ba0ee4161836280970594025816a809f0f4407b80f50106013c16e44a7923e2484170449d962a10de57a8436891f2dc439d8b7101da201c61587d0891711a4193c40117f61132005c4bf064e002c23ecdaf0859002e053800a88ab11f422a44898e0e3672238c03508c211660938164875f06341d742bd857a0dcc41442c5858a0f041b64457806a20721f2c6190a720f9454a444180f2164c33d4045805e011440e44358cce10d4533407b806e2072036c07b00d90fb677a8f091e360fb221fc4f705de214c45a44379402204a21ac1fb0efd10be26482fa885b370c0ca8dc482cf0bac1c1803902cd10566e187111b8907be5b786630df207bc3c0440582e20bba127cf23049e3c921fdc12708290fc6139856c87df370c3848dc487db230444e88c31e86231c25a83ec858302241b1406d80da01aa152c2c105490fb64688f77136e3e144e143e58a7218642fb416d96ea03562308400815b118406a40a9815202b416e416782ce2efc0b643e1955611f447143dd8b3a185c30a43d984ce095c3eb427984f209421e6ca03140a0b821b0c0af06c100ee0c8803b06310f1e16182a4875f048c0b54387831a06442864383831a0644175407780ee0d0a1b0c27904ba09421aacb710d2a1784237435388b236ea1a8c4591b6900ae178804f00550b4e38481ab05a507d63498a0505ea19ac32781f4844f027c04b822684430bd4505874504410cf6410865c8017002c6eb432780163752053c0a71b79002e053800b1b810c96505864f0e66206a14fc257024e081a148c22902420a7c1484249886e092210cc327043107a61ef81e883630c5c0d8431b85ea130a18cc167177a05a2181c319105d0bee19284fe83b3279c0ec42ed863627fa173c31b07b901ae179806a82ab0c540aa423b96e21fac11d42e38fce164c2fa412f96de04bc0c6818885b33c8c4bc8f2485af38443c98e1285a71c440d982ef059f0c5c17542cb8172094206ac48508a9002e06a8dad1b560b2c0058d9c85970e1c6b6848f093a11c2024cb6f032201240c142bb96ee157c1078ada85572ddc5718ae51262157a154c58d0ec10a9e2e285c705c1055e0ab82ee853f2e8c103429d824206340b5429184520484104428f88c20fa42074283886a10dc175428188b6119c5c0427784560baa127c98d13260bba124c123082508ee5b8868f0e8a1f4a11bc6d514d108c62678342805b2184350802c844f19b436e42218d1e1a1210ccb3916ad084e5378a6d170507d6396864483d30f9c1f683d316ed077e5b7866b0de107661938b37154a2c3c5ab41d196ee2bb4583850283830c1418082dc83772d9c32d41b190a629c4441400b9ac62f046b2400980162d64004419f96a2002a0cdcb27001505f6559800a82f327f4005415393f2002a003c881000d000e41c800282a3) (ReplayFast.packedGroup 6 0x312c4248b7508c218fc57d812709a61f3c12b81650a82175c7068079129a080450682f107da0b84320817d044d00a65ba84610c7e1ea4093855b0b2a0e3c1c9847909060b7402e802905b60e7c0a382028b17318416e458196ea15c6230855187d6100222cc26708b112b61b483d511c511c6131847088d714341c3857088bb2dd424184558f3e1142217c46b085d10262308b7486431024190440b88e621646dc8cd10e1a33546af8de90d86102c65d8580875b118422a426988ba09a41d64391824e12b21bdc9e106f506061438180815302a41c844a599ce15f2213c67112e10e865bb873115f624021bfcb770e622f7a1bdc65101e10c861908b82830319c4373818085cf10b4668423f96ee28043d541439c36119207fc797187a08e2033ce11047e339c65b806701fe050c1734113822634d4695436f94d2309c53242959e1e0a521b0c7fd0efd000e001856882c73b3c14a400396ea2ddc00184610c7e03541f584f881eb05cc07a400396ee2c54001873b08c2162c59e863f024e058c5bb8b1500061cec1b785ba86b3049c1bf41639026179c1f58162863f007400d801f02cd000e586800285ff3abc6ab8da31aa6210478d8ba1118222747c08b2b176e2dac52342c18a7e20dc393857c852b3abc2df8eb71dc6227c14a41519e1e3abc0a88d57074222da09cc461027105467578d571b46354c4208f1b113a182209cc2570cfd000e5ba82ff084e1cec5bb84a506b20b04213813905fe1cec5bb831f0e6e2dd40a88b7716de2ab46be800286b32dbc556842705fe04e439b8151122e35f219fcb7104ae233a17fcb7506b2118409c82ff12422ddc1b042ff85822dbc5568427100a0bfc1ac833f16ee2dd4252433f867e2dbc6d0855109f90d665b7813905822ab4213880505fe1a145bb831f06f619bc341814f0eee2c845bb835916e91a0e5b7813905822ab4213880505fe1a145bb831f06f62dbc55688050d0a2ddc19f8b750aa20f346d286828d0b28046d042ff86f62dd45b784270d2a04e434984a716ee0b042528b7516de1a5434984a716ee0c7c402866f05fe053c3bb868396420d661ac83fd0d050bfe5ba8b6f0d2a1a4c2538b77063e2ab44aa800385fe000c6bc868387fe344a252c46106c30f9c1b0437b85822dbc09c891b084e245c4aa88050d062dbc556891b122e2554402866f13ee24645bb891d03860dec620887c86f70dec59084a48d0726cc4d8846e8cd70fbc20a866a8cff049c0b5467d94262bf400a42c1858204e433e831f09c20d645fd8b74858304e4160467d82722ddc160c913084e1cec1898b6f100a0f1416044f98f523cba213c24d02722ddc5b88f3483f7098c22c417189d6320a09ccb750ad204e421384f915562dbc3378b77162a201439d86b10a8605c406c84610b16274c0fd8d970b77049c230837f98820dfa0fdcb6f100a19bc29c8d2713ee1f243d885f282732dd42308b710ad22ddc09c81b3817213fa09ccb75084e2dc42b48aab04ae049c0b580b916e2095c5bb8b1516de19bc21281b3050e16d42db817114ce29d409c81fb0de6152c17744f9814a2dd42b48b7709f211842c5826308e205b43cf83110f81162e5bb873b162a1eac3f48c410b7513e65ba8b71015e118431f8b7104ba11c427c442796ea11845ba858a858310a42da84270581042e695810a89972dcc1848ce6875b132c1d646798e221bca33ac7250eae13ca339c86d10d63082335c4f7008519360f381e30aed0cce52b86f2821737f46f48daf1b3a345c239870d16de0ccc41a810a849b2dc41d48bb3049917a62bf81388b8f2dc439288050f1902c60e1825701621932169cb8f0bd9042e2be8a4315fa0b4c6a08d3f0d36042c18b8ce68743354c78d42e787420b9a29fcde90a6b1b0c2be8cbb0a7d0df62e6837c85a736742be853f142600561698dc2801b005400685348a5722242e385e8896f034c39f852a892b12dc24a438187021252334c4b7112519761c08892814f029c66744659c6e1192231c4631f3506ee2ea8d1e813b04ac0dd406780ce02720a3c1470819196e48482ec867b0cf454f453f964a14fa32cc7f10fc6084a32ac8050e4a1f72310cf9b1f3a2a04231cf9d041a188453d846288171c5c205452596e2095c292424d96e2095c0e1824c8c132edc30443b387662c6a329c16b172a05a21adc35b1999194614387d8864b19b41924411882e2efc208464d84fe0942323ccbd0eca1d8c53a4645982a0422136c86104da29a21dcca7110c229a212ac25504a10cce68b8d9d0772335418b8332829b05342f84643950a2d4a31dcd9d16de36c42168d1087b7283412842959d8616fc1ed426d852a09b2319ce3508c90ee668b8d9d19aa092c1f7869a810b0ee404242d385a6371230acf031e2d174e4e985d2840b16541dc420384062ef4102460989723412303c1b7053d17e66e18dc503560c2c09c43db9d960f6a1bdc37b16dd17b6718840a8aef1f9c2bb42cb84ae070c16545d389ee174a2d2c539115d0eb61d682fa89d32dc439d84e88ad70c5c2c8437d8e720df20a6c14d0be913fe0e2873b080b15ac12b8b7086fb169427f42cb84fe0b2a1bdca170d6229d42028776849f3c8c792837d06f6093a136c26d18e504e6384871105dd046e08d81388ba7269c29c84528b77049c2f344f589ea17dc2a081648087)) (q (ReplayFast.packedGroup 6 0x4540bf81df0af105fe0d08115124e278c4488ac7138a351c4dc8b71078a02e443588ef11e223dc0a48b1305de05fc2cf897283bf21ac471848507c22dbc3328b49034f31040b6417f834e05fc2fb8e6e80f70bac14182048023150416f88b2801f004400780550f5201ea09fcb6f0aa62aa40ef4005827e001420643ad90da21ac651439f8786108a091c123031a194a1c9c88912ad0a7e25e81c3053d0bb617689da814f029c6e1885b165236745e48dc48723112c54e437d812e310a049ccd90125009e48c802682e305c45b843678fd6116218dc46916e90bfe5bb8811189a1f6a061c69301850b962808b7081ff1e6c07f4075922a0df200fc0750195006e00f801b03550b8e012802103550abe157837306910b6e499899a85b317d413384f48593143465142ab86620b94282403d810e00f214acb77162a0aea147c12708da0ec2144cb770abe1792134c2b30461098e32f864913d5033e26782ad019d02b63cf80ac84570e941ce8506840b0ac4208420399e60fdc1754201824e133c28d853082eb08ac0ba41fb8ee237f20ecc3df075905d603a81fe82e71cc457b881282c72dc42e48c82811b022c0ff809b011a06220a8c2c11b1215f20a3c9c507c904c6436886b06cd030e3a2831a8127030c2f6408b8116024c0c4404996de11fc15e8049020b2dbc1c182eb02620612081c73105c223ec32789ea81fb2dc43ef87fd0fad03d640481d881c3201c55e40d18ce21dea067c127051d032e271834480fb008400d807d0a1a0da2064c461075d030e23988591b7233446f986b91a62102a057c2c3055501be46f8d0d1f4627ea035cb7508c218fa02ecb7508f200e622d844c804f0c4c660401396ea11840098fd30b81004e5ba84610802004c7be8c370c7e0f9c1f584f901b1004e59e810300263674594885b16de10b46d88db919a237dc68b84730c7637cc70585e300ba3c3c5ba8b3d1a9e16fc2308e071f1a3b0c31f8f391f56002c43c8027017617243e78e27078a030c3198eaf092a2c4444d8ecf007216fc7618b2910b636e46688df71c16178c00588790c66125444d8eaf16223b3c771889f1a56274c68b8f9b1f3a08345418a850c8614e434d8afd00fa1ae470d8b9b0bda041475b85ef05fe164c29f4039852a17b465c80870f4a15543a18de4804f3674594885b16de10b46d88db919a237dc68b84730c7637cc70585e313a601745ba8b3d1a9e16fc2308e071f1a3b0c79c8fab16722ccc0058879004e038c07285391b7e1a6c5ae85f31a56357c20586290c4e11945d484951d9e22640618cdb0529009e009805d041a02bc6ce8b2910b62dbc2168db11b7233446fb8d1708e618ec6f98e0b0bc6274c0938f0f16ea2cf46a785bf08c2381c7c6863f1e723eac0058879078a009c01c806f1abe32e42bb864d05c607dc14480870c3e03f4026806a81872dd4230863f0a9a15b401c40af9b3a2ca442d8b6f085a36c46dc8cd11bee345c239863b1be6382c2f181271e1e2dd459e8d4f0b7e11847038f8d0c7e3ce47d5800b10f20f14013803900de357c65c85770c9a07dc04387a500d73794188806a80df3abc2df8ec308ca125444d8b111d9e0a542f68e2704ae1f8402585771bfa37a467e858480732cf41e28b750a9a0e3c1f58204804f3b0c59e8f391f562dd43d480b9016602dc1f58e271bca15343198cb91d5e12542f68b111136058a009cd9d1652216c5b7842d1b6236e46688df71a2e11cc31d8df31c16178c4e9812700ba2dd459e8d4f0b7e11847038f8d1d8618fc0138f391f56002c43c80e701c203a42c7869b00de039c074869b1652216c6dc8cd11bee37cc70585e3167a353c7618b750c7e30dc0058879017617243e78d2b1c4e1ae43198d15092a17b444d8ba91d9e3b8c44f8039078a021c3d28de500260c4468540399c0e353c79c8fab1bfa2c5450988370afa3ae40a88f2b007101be2fa85d7127a062c312816502d234ac709825703220f1435c8e1b1c4e181423285ed092a2ea444d8ecf052a15342ad83eb0f5205d407a40678192032c0b2405d986e009c5ba8461122616dc58988130b8100e65ba8c9f0b6e204a013cb6f16ea2cf459c8b3309a62bec57a8ac1157e2ae47e9812708c2178401383d516ea2cf4014c4610c7e16044a0402780522dd4230863f1c0e2bec0938aeb09a62ce459987cf04ae059403781470bae274c2a080790be6080430e82c9141a090c122802701f500a67138039078a00a201cc3c516de2dd457a84610c7e381c6a7842d1b3a2ca46d88db919a22bec6f48df1024e134c7d580af0bda357c31d84731a2e02940fd826304d211c406780d1007205ac10083950326155402e8dfd0f3e117470283fb00ce386a057c0af13a62bac4a882db0ab202ec2fa85f10a72118a057c5bf1d863abc6ce8b2910b62dbc2168db11b7233446fb8afb1bd237c470585e30c662c447678ee31d6e3b2c2cc8d53001621e4334889b113e3e3457a8f7d18962bac79c829505b221ac4548b2b11a227ec7d18f9316d62edc7988f1d1e0a368c4a3897308c2080c0618d1680df2dd409c825708c218fc23880af141a0e44128806f02e6115216dc461018707ec06183b4840721ac5b7842d1b6236741be85a71a5614fc6a08d3f059223d455082030cda0f4a101cab711d900a659e8b750a9a0fac014414793a6) (ReplayFast.packedGroup 6 0x11617b87e70baa017c4eb83a71b660e341c4804500aa022c40380848117017c1d389d7071a0e240228055011e1f9c2ea8db300aa201c045408f8c260e1c1c4818f03260e941ce8b771bb20db41c6828700b20e0c0778111011e2dd2042c28700b2289c07d860f07060c5c58f8084811f2ddc1ce8f0d045612cc27d81f10689022e1438059144e03ec3078383062e2c54042c10905de01de3128eb080d324cc58a820f09fa16b2022cb7500aa0a1c376818308f2120c0c4805f0baa0e241d3838d074a011459e8068808b17541d383a5071a0e2402a82870dda060c23c8483031201a43f385d513ae0e9c6d9838d0712015437682870dd6060c55581890ce209cc03b846104e60e341d3838900aa0a1c3768677110e060c55581890ce21bac4eb85d50fce04bc04581350baa35441c6838910da0eb4164832d008a241416e8085042a139a045c6a114be066c0cf8a27100218043088c6518e617cc55d8331114a0f2a03bcb150c8e01da034c80719ee03ec0788b7705361c041f384d506ba01a4487810f091e162a03bc60f0ef1017e02f8b3d00e72dd4031cb770ac5017e26785d50fce017c03183830f29018e5ba80770a7a150418c846080bf0ddc1a38079050e0154039805f00c632bc30083c501e501de3f380c10226023c02a82870dda022c0c18aab0dd604540b78b7701a201dc2c38755020d01de44389c50baa1f9c28f85fb0316075445982b500ed022e3f3808f018227140b780d10cc2028c2c687550226277c5ba86ed050e01540c18aab0dd62ddc23c8483110e075445988af056a112c61d808b0681075627b88bb03a9023e3f380c1011e044e1c3867a811f05bc5bb835f011e04544ef8933020f13f4716408f96ea05bc5bb86ed050e0154330818306360d7c4ef848308f2023c0458112811f0d0c159408b96ee24cc02a81890cf602e426480dd1c5a310427e854f01f6041c286808b011e104a0b7c0d102de13043f380c1138a0d0c15a88870b7a22ca0b7c7e701820dea068cb750fce03040688387068e133a068c7e702de030406886ed050e01540c18887138a118433d837506e2133c0938343056a22b4357816b0bc20994102416f96ea05bc1fb81f796ee280457b8e2c82df11a41598349070e0a3c093826900e207dc3cf803702dd03461ff8b770cc21bb43f38055017203421ffc16d0cc22dd4058c3ff07fa02c21bdc2b309760d0a068c4cf0f2a144c14383c506f6183c02c80870706062458a80d080072804001823e879b36bc5b7846d06a211ea117c22f0a89088e6f4847682471184091421d843a088c0784097813e025c1e680d2899b28d451d88b4897f1184193408381061d0a25ec2c11c0512d6230804a807711a401d449996e22dbc21187371a651256787884088db36bc2364493875215f21dac2570769045e3cf8116891f15044e28ba684a3095c128447b9a0e122408244738d2614ea0aec46106cd05660ae815908e511de69d854507da3d6a23acd030859000e57a8003096911ce402877688e338140a1446d9e7636e46568ed51b3a35c2232c00b1e9621e479b846c86a73cec1a944639c3a11921f6ce1d0bd9002e42d800a8497092c41943a9849620d2082c24b1be5032e065810486fb0ccc5ba430f89ca0c3a069c0d306f90e061f68b7484ab172c12a403980722dd21afcafb06bd05ce0b98b76801318a4004401d803a2dba131ca0b04c50d6e05b802e8227280471640a79b62029c1ad83a91c4e0e04319811308c511b6319838088c737dc6f981988753002c6fb8878873307ac57c41f9823607e2001c91907520f14189846309ca12641cc8575066e000a231c46d038e118a236c9190ac21ea4035446396ea285209fcb6f0d262dbc405813e88bb191402143a987522b6456989191242247c6768f1e87532dc405c83a888b72aac23f8246800b0ac4002834488b32aac1f642cf97321e64167869a88ab0dcc26f443f8f6a004a211cb6f155235f2157c2f7055d102e5ba83f787ce14b2181c7f306050f861f08b6e87db118422843dd96e21724247436196760f9217dcb1302e508c65db8f0f097231dc631407180e208c2082c347068a275c15a88b2804b00c41b083308043133413283a505f500760128021003a11fc08243338f3e05b216ac5410c590b465288332859b0f1407b400985a20b3400482d51676196a01cc477007109ce2db846084ab20542a989e907b908de1398254840f11d423d8b8080230ad4008409582420254103401f8a1a007c1754213842608da1f0caa90925079e27b85a5087d078e0f181e702c9098e04b809f01a61d14131430f861e19ca164c2f705910f6e6df82ee87ab24441b743d1964212fa0efca730cca1a8204dc54903bd025604a809b02d50ee650083b88787195c36543b5824e012a1d8c56b05d50ebe2eb8c5702c901ce0398e4886bf134c15983408227044c31d42ff88d2063418c41f989de0f420abc1f91156166c0ab40b583820e8c05a4043926a25841af8042849309245bb41ef96de160c2cf8b1f0cde07bc4fb82ef1222218c53542df89fa3682124c8fb15ee0bfa03dc24900f50b2e12b83da85071184703420588f2120c5c041df91ee14120d0c2cb16ee06845088a0f09d506863e287cf16ee2c5461481ba823b0b743cf811c816b02e405a417f8dae06844f18b751122)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c0398731180636c46dc82e71e9621e432e889b0bd6228402d8fab0ad23f4c0248f39018e0b9407e8f7d16560212049c2f7000e18c2042c5bf1efa087c75780071f1a2dd478786a50d5e03cc04288d113f63e8c7c98b6b176e3cc478d8d6b193218cc79b8c9d1ba6033c5f08de4810b14f40428cdb11ee18a42b9406f80e61f9c03785c901da2dd4045c06b08c2020617b83c500f901be02482f7078a3314037407d8f4e15b4200406f9f5634ac7138eaf1a2e3d040058d9d10623d2c43c865d16ea10b42b48fd30092009c17b821f1df63ce47878d4f00d63b0c2df889b0bd622840378b7500d60f1417b80730fce151c0b683eb0f521e9a037cdb10f1e341c0cc8633193235ac78d8f31176e12e46318ba10f4616647658eb705a6024c0b78d3f009a035c0408de4804f01cc5fe856901162bec58a87e716ea397c03785cd09d613f461783c513ca004c189802715522d5426d886d065e0daa037cafb0b261cc43f389870bae004c23085c712aa0c6449081771c1e0e02024c5d50fce15a45bb8b3d0e6218dc288810d00922dd42b48b77167a031c037807d05e2045203ecb770b0e13f43af8e2c80df15a45bb87310a22087c7878efb1a9e3b0c59e8d75014e16fc44d85eb114217543f380ed138a01245ba80c708c234ac7be80fd0c6e20247138d171e8236c46dc82e71e9610b46ce878f1a0e066431980290cc23f4c6fe82d301f23c6c798848d00fa05245d380e902123eac10f8f0f1df63d046dc82e71e9610b46ce878f1a0e066431980f91e363cc47618eaf1d6e3b2c2cc87a316362dac5518f81092e21147038e031f1a0b047c98b990f3201ba03ec5d50fce2ddc59e88870e62161c07e8637101201f208ac0cf1811042659e82f7110e01e458a873107462c0422084d10a4e0de44d4856f11ce293c0bc85bd11ea229c079832081d32ddc3988aa10212310422c404996ea15a45bb8b3d08c217543f380ed0e6203f431b88091aea00a41438d4f138a221c299851f195e0bdc1e28541022a012407484ef17561dcc65582db08d601a42f240e98baa2dd45bb87310fce18dc0148809167a03f4230811501da221c1e282f7162a0a1c07482db0ace24cc3b68cab13be11ac5798aed06d600942ab40e98baa2ddc39887e70c6e00a44048b3d01fa221c03ec5e509fa042447a89a90a0901261438b7700fa01240988567025203a2034c3ad00d104c65bb85e500d2130c094c387063104565bb873115562a840848c4108a104264438b7703a238b457982aa820313dc2bd82ee810702cc04140f99d8603366c380cc81d304c425640e18c562e9a068cb7714020bea066c5bf1ad502ae5ba828280cf340c03340a5892a2e82033c57d1c0501163f28a930785001e0038067192d001e5bb805500ce172405d80070e6217342e884fd1b062c541eb80291cbe13ac6178045087d019e00387e70ad22ddc72f80670a9e154c5a680d100260f5a033c0070ad22ddc1e280ab0e4a00a452a8afb16ea274c06685930fce015407080e904fa1e245fa8d7b014a13cc095808908c2019c07c40e1815615a45bb8b150e4a00a452a800715f614445ba89d3019a1f9c1778461120a04a40708b150296234c20085b71c1e14dc25340e181c2114c71d8c4102021eaa045c08b07ad0406022801281c32dd42a683eb021102ae00380290fce16e45bb87311cbe02ac2a7855301a2004c07087d68157001c5bb873100521f9c02a8d831e7a165c59f89870155038605c827881a31cc400381ac81571b840094007800e0d32022c6e91552152c6cf400781c20e9c068856916ee00a45ba82f700aa353c230806b000e1cc45ba84610fce01ac1d382f701560112003c007008902ae31b80ab039503863f3802901a20454301860d0cea32ba003cef116ee1cc452a84f70a920bbc58a86ab181a153c3f389c5167a177c1de87b9036a06bc1138aa1020203843bf800715e617f41764115822a04d2097c0b7025d045608a8e7082e700dc3cf411580521f9c2b48b770e6209e431b410f96ee28040f582fa81a30bdc0a281831a563cec0c48d9d18d63d2c79b842d0ad22ddc39880291bfa353c76187e70b7e087c77d8d17021e02e459f8e270c6e045437084650c663ce46d8889b1ae217ac68382d31b0e35ac45480b91c4e02dc059842d16ee2c547618fab16ea3f4c77d806b1d0e1ea475782f51d6e3b2c06885991efa3c0c50081731e3a07ac7988230821f00a40c1827d0ad22ddc3988a55078a1f9c2ac8055138a18dc6d9827f13c20bbc02c8089062e043c2a141898ad22ddc0148b75030606240c5818f816e02cc199418b8e62295413e84f70a7a0f143f386a90d5e156417b89c5110e18dc28a88ae831315a45bb8c2f0a7a0f143f38029060d060e02a816f878a33ac09ac0b701660df2097c79f0801010e58a8042821f0e0c08741199a7608ba089ca23145a22c2087c0550ce21ba40c441098b2a398a07dccbd01f500a63928028820f380c78240fb85520bba079c7e716662bcc1e540ef9a0e0b4a068cf8d1df63b0c7658599023234247cd8f9d0183380c5428a830d360b02054c20d0c423ac2051c14d0c8d023e45d8212808b2dd4054855080532dd402283c5005102167cd8f9d1a6e02145408b3a811724841d0408599b608342c686231cc1017e3ba877112e1011602285110ad1) (ReplayFast.packedGroup 6 0x2aa412b8461036604e473d85b70061018e2308127144a05942a086408063064c6cf400d82a203940bc400196ea018c5ba800d00022cf42ea803116de201439d83d901be025c24540df879e35dc0858a010cde2c541e280de82172dbc1e78867162a2804554873b167a084428189330c96108a04bc00d00022cf42ea8a8d16de025c1e28031124a201439d81110062000400680970e762cf45b78925100a2e5c3498a8d078a057c1f984e10aea2d54085415f9402068c14a4111972e0f641e786931402068c3378b1501be0a52085c42906c9025e5b78031001a000412b819d000200346118b3d16de00c44438925100a1cec2918a01034619bc58a8b4705763a2c4d482631dbd00065b78031001a00046bb809102162ce45998c37012d042e6bb810a812f2dbc4928a01100a0f3c3378b1510ce1b6c2438097078a325c4338b6f15520c3c06f8da504ce25540ac8cae812f28ac518812708c2131404b89eb02be13ac65782d9139e1962085ca01100a1cec1e7866f162a2e5c43386db0d2613ac1e283d900ce037e43682f715522d541878ed706ca2b846cf837309360c242868239024211f2033ca2b10210006426806701be0fcc5c581c709c20bdc1e28d13198200041e340df823236bc68b8031001a037c39d8b6f100a2df206fcd9d0f1e019c17b83c5190a00845b7821f1e1e3bec7a08de91bea08b450d81091d5e19a476185bf113617ac4508fab1e7237c46fe8e050122389c319823313b22edc25c816f02763c0c78b8ba50222128c4228e030216156405b80b301be2f64340837106ea0dcc0d58d030afa38447098235040e15d208cc11b023104c66818a130af904467c18903089e16a44b5406785ee0f1403384ef02360442033cb6f0062003413889250c6a2014033411989de0bdc1e28111810e156466087a905860f1c19482f880cf352c4aa8066801b00345bb824c801b003435640ed920616a409840b182ee05bc08c848901d9019e5b78aa9140207ba006cb7516e2049c12b8067096a00345b88b6f15520a844438031138a3b2412b8461119e071405c855d1cf603cc05840bf8d360ea2058cb150cde367a033c2a116e2133c0188b6f138a221c4c78a3b143a28bc29e8f19152609bc5f78b7904ae049c2af84b700ce083c17080b11492173c33186870f2e0a7c0ff85030ed61cba006cb7108c2133c0068257024e06dc30385250866082c10480bf05621e7c08e84190602044448741758c2e32ba033c4b700cd00c65ba8031038a2fe4018873b16e202e401881c5080900c65ba8031019e1ea42b84071860a01c2018cc5f006105ce5b78aa91882117c58a88050cde136c6d28d9f10ce1a2c4aa819305e605cc18c40678b5e0b82018c07316de00c45ba806701f2148c1c582f700ce049c23084cf010e0f147388b2f04ce1fac2db839b040205d40258335065a10341d6836919e60f42033cb71036e1012018cb751df616fc7618eaf1a2e3d046f48df5021208b450d8669113617ac2678df11b5e2dbc0c18b711c4e24943198461024e067c55481ad1b3a1e3c0bb821f1f1a3abc7618c9902763adc5b78b71124a062c5f88f7d17d212347818f0f1e2e363c65388db155206b458a88050cde3a2c5708fab1c4e37f40338f39165e221c4e280f504ce1fc41b3816b006215040c98011115e14bc6cf40679f1a3df46f48ba51f0229147c88a2110ea3e7c251820d1832211420a8afd00cd062e3378aa9031506b65b78b71100a1fac2ff868b0b9a0b7a0cfc4cf07be0fec230841f08a1066e23b854506a206263cc8ce683072dd45b78183100a066c3e68aa9097e19bc58a89f70311066e1a68b6f177204e44028aa9097e19bc58a818903272dbc2a586788317352c123418396ea2dbc23082571552109473d84bf0cde2c540c18b1516de19bc554833914b606260d38d9e830704e42db8d9f14ce143c52d871105a105e66f4857d1d7e14d20bbcdfd1c0a05be2a2867d08ed059e5bb8b1718a104d6653813481df03bc09d413591b629e43898f9b1f3a21bc22281350e91052e78b8d5d15ad04a638981288293026c22e8d90826b0e1408641318e26268a094c943088d048e2168ec681af10b406b4115914218cc595823311a227643898bb7194e258a086cba50dde3e04522400b801621ea084c00b10f1041e174855880df254c037410587322dda07ecbe316ed024e276809281f312fc5ba40d3813e034a079c32716e903b6074824a8043119c01040e990620412070c535020d035e1a98cd0816327140f340a796ee1cc4124406d9bfa1c9c23840358a720382013cb7502da0f7c01380b91ce201cc01a8c2f000e05b415f4035806a0bdc01380b91a3900d601380b104ba01cc39880a70a222cf45ba816d188238b458a84d31bfe0fa422a80b917ee048c18f81670a1a2d8c20180350f3e283403640b1804e02e413c8027034205b462080a71c5a01cc3988b3d162a221c07a8af3168e001c0e88d4f1352141419880250ffa199c13e84f6814f2dd4013816d0161024e145839e810b218447881b080df1ec44aa8012804f0bdc013814480b71abc31e40498926380a013c0ab0092213403980490fce01bc01385c9100e15946a78092804f012417b83c5198a01cc1e282f716ea1184035807d004e087c7878efb00de353c2df8ec31c4e3abc68b8f410016)) (q (ReplayFast.packedGroup 6 0x201c2e48b1504fe1764165844d138a2cf44f489bb05e22aac04d8139041d00fe7138633193208cc02c8aa91b621e3c23b8eb7027600fc7cd8f9d1a022a0c0244059900e09b421a804880970f1429087a9161a2ddc58a8021181201f41c7805d12ba0bc470080dd00d1012626781270b921644024826701da0d9c064804b070e150437289d705b201e40b080ca809316443eb8caf0e0a05841ed4047878a075a007c09506a100160398b75000a00c4586873b02a22c542b482730b61001601880cf001e3bec68b8f411bd2047c7578031161a00140d08e270cba37f406686331e9e17ac2ea8f39192e306c0a8842d1a56321c76182331932011c0188b0d000a054464b85d10b9a13f420481050cda25741e940479e1e087c0238e271bd23d042748fab1b62048c6f88e050285011e6ce8046800b033c0188005001f32742d98c08800b3bec2df80971d863abc68b8f411bd2047c0188dfd019a19a444d85eb000a367409f8233001e3c3c10f83c5193205445868d2b0ad2012458a80cf0812049c2678b0d017209fc16585d906960ed4178804d04e6016406b8e008093389c023c0bf1d6e04ec7d58f7d1f1a276477d8f031e2e363c6538825091a37a468b8187008e3e6c7ce8f81150a2a0c22188d70d36132c0248844801f00c45868a8d1e723bec04b80051b3a04fc1198dfd02a215a40078031161a016e5468090801f389c7d58efb017e04ec78185bf1d863abc68b8f411bd2047c01880cd0cd2226c2f58d2b1f1a3df44df8f9b1f3a087c5428a8311521a6c5958cd70752003a002c16905ee0f142b48dfd1bd200c468b8f4102a22c345dc8db1024637c47028fab16961fac77d85bf012e3b0c757811f019a19a444d85eb081210b402d80cf024e133c58680b904ae0b2c2ec804d06b6388c02c808d000a0baa02dce2704760b9431986910466050c79c805b041e0ad45a3835882873c3c10f89d91a563e347be8de91396050c7cd8f9d1e2e110c0a68f0282d300c45868a8d0ad21fac0a88409078a176411d82e50d2204142ae40978062353a007cf9d1f36110c7618f8d1d5e02fc09d8f03001e025a04ec1ed02fa1aec04e833d072105460188b0d011505360cd813a8287087c45486b2801f380c00784a4819713dc065405b80b62e7a06bc20f0406089a066cd2b1a2e3d046f48df5143638240a180d7012b290c67d401b819a006a007c309001d0196032809500960ec416c41439e8237a46fa8a1b1c12062406b413f9bd234ac6358df11bfa381468b8f411bea286c0a18463093e0ea205fcde91a5631ac6f88e051a2e02fc2a283ed062e339c3cc83a8827319b46cf40df9bd234ec06f40bf98d637c468b8e050a8a0fb452180be82632cf411e407185660e8c14780710f3d04a639d8b6f100a368208fcdf5021104464e9858f0c2e0b62076c2670fd605aa007c5bf001d039677d8f7d137e3e745428445070a22a459580979efa35744238bb7174a329c7c0804791b62914094401b9d6e27647658bb70b32185400d403196ea00c4000843c8063025c5ba811f00022dbc5ba809702da0fa41f580bd06ae011c5ba816d07d2025c1f580bd18822dbc072866f162a095c27f876f027239ec01840e58a46025e03980970ad103861e48940812f2dd4067800116e2321c5b783c902da31041f587a90ab201d65b88b3d0e7620145a3835508de1a4c107401b91522e9459580ec801f20fc6f48605041a006c098400d9bd2345c3c78d03001900060398001012e003c5b7807501f2073a06fc1431eb6118a007c00f0ad102c65b78aa90d09003e000809716ea1184007812704ae2dbc49280b10d261f2c3e687b3094e0ebc2c480f901bd02c604b800f16ea148c2308b6f15521cec40280f91b42157201bcb6f063a00da007c0b116de025c492873b0002003c34984a701b1003e0078b6f000202c44e98097124a1cec402885716de2aa458a866f01b228044ac8e5f1242304451b8a3114d622ec46588b481632dbc04b800101622d340708e5f12a903861f080b18002274c5b78097124a1cec40280b10fd61a2c29e82c70cde397c27e83bf0d6a27aa058c001012e003c2df8ec31a2e3d046f48df5045a286c0848eaf0cd2226c7138633193236a45b78df11b5e36743c780b102763adc5f48bf116ea11847be89d316de249439d8fab01c21a4c2db80f30a1e129c7c6886702a225542758b3d0f6216242bf8f39029a0392070cb7508c22dbc5548d2b1c4e1cec4028fab1b5e2e5c59e8b3916663ce44fb80e101e63e32072c20d133103867be8f0f1a2e26640728f9b1f3a34dc3028f171502360400d80e0806f04fc211400f8816003c5ba80970e7605b421b8172801f148c21b8001012e049c5ba845f16de1cec402800f16de19bc5548b75100a17442e681bb063a0c444aa852d02221122007c25b02a22cf401b8b7508be14b4482800f07d6398a01bcb7508be2dbc3378b1515521cec40289590de61a4c34a852d0b6e241425383eb0a1e33247318867006e0b842f48168816334ac23b80b102bf350469f8b990c4a00520a8c5b70f550446007879e821b19bc085c4870db503b67c080ec81cb2cac5db8ca711b626643898f9b1f3a21bc2228a850e92093c086403d84f602e401e409796ea1ab404b40df863a0a2204bc41b000212fc15083b716e202e45b7866f162a) (ReplayFast.packedGroup 6 0xc74699403785ee19bc4028b1516aa0f1455489250e620d3413d897f1bda01dc01e83e5006e04042d087870f0500f61e280b904f601dc17b80f7007a00d458a8101062a0fd428683ad03a501de62a807701ed021e230892516ee021c1ef8451083e104c09580c301fa07ac50785a309f9021e5bb89251d3603f40d34083878a2ddc39887e7010e13bc402859708c20f7c17b836508a21a041ca841d0139020619f8065124a15a45bb802f000a009c58982831d3603f404184fc80cb15a419f806500d72ddc0454065867e01942e885cd005e00142b48b6f16ee009c27e81050cda116c2bc406588c20cfc2b48b7700ca01ac0404085908e34ac25e40658ad20cfc017800516de009c5bb80651626025c77d80530b7e3b0c7578d171e8236c40918f4b021210b400380991b3a1e3c68381990cd2226c2f5872701ae08cc7d58f8d1efa3ce40428dfd1c0a02445b780ea8123389c69a85451a5604ec78189bf1f363e7406080e4810b0cfc017800516de009c032800710d6374c0358085016e045c3d44085820e15e2041cb7704a6069a032cb6f0155014e2308581120a0382017c56916ee0cfc15b80ad005e280458a80530fce009c0638b6f167211cc33783cf124a0434433810309d6399a029c56916ee00bc58a8a01067e1cec029866f0db6019a029c0ad1e1e087c04185bf1d863abc68b8f4100a636744188f4b021237a450d866911360cfc00080911c4e18cc64c8da9114210b4017856916ee2c54500834f1be20f1439d8f391b621e3c23b8eb702762fc45db84b9014a380c07d8c7713a608fc06c8945087e004c065826708c2049c2678dfd00ca021207dc569089e3e347d580c880cf0f1417b8b7700ce037e230807d920a01f2042cd2b0019020e2b4802f0eba2ddc0418a0106ae02dc094402f867e0f1405682f701a215a40d2802f16ee009c5b78473124a201457b87e70e762d5452a8aa913821a5c5708681029e1d4c1bc82e1156e02144338d8501f502be6ce8d171b5e1e3c5b7883100de341c6958c55002900be0418021078a0bdc64284ef0236021c14680af03f20af45af87a9005e0bac11481330242089413a80dd035210ec0aa40d1834a04c2065cc9d00d62502052c44f1f1a02947d58298815b032c6bb833f01962dbc05680070eba15a419f80d112ce25942b7874e815b3abc68b8f4100a636744188f4b021236c43c78b6f085a341c0cc86690ad20cfc06580bb043e3bec5bb8a011f561cec17b8f8d162e3ce46f480df01d63d3c71385eb044607341cb80ff16de0d5c05980b7015903fe09d886b1e060eec5db8461024e12e44e485e1108e380c0258dfd1a0600342be8d2b1c22384c50982b916c203fc1ea867103222aac0c2404b80d6118464e804a81970cfc2b48b77034a032c03d8131898e000202fc58108ad017602e805e825316043cf80e103822c1415682a509b504460fa810e81db3b4c58b8a01069e3584439866d090e2adc75885aa81d702e413f8250812f2ddc489809706fd035e319806d0a46389a05dcb771626280457a89130989014e73982f7078a0cfc029868b0fd60c34549856903c9014e68b8f4116de36c40918f4b02123abc0488e270cba0cfc06b80271bd2286c3198f4f1e1e3ce42b484ab1df6087c2f588a100a608cc4ec8bb7097202ec065c4c716dd02ee7c6844f1f560a6463b813b16ee1cec21683c505ee345c7a08123004e37a46f887eb08c201ac739807d16ee2c545008e2707ba019c3eb800f0db607ec702405396de024419f87eb0ad22ddc39d80530526280458a834f16de1214549853d1c9e1134218815b11aa2334213818480a7014c24282f7017617342e88e65026203ac17089530195035e2b48b77067e12ba02fc3bb072e2edc25c88a280a32ddc1298050808b21ac500853d10e6358402f8a6d14de121c3b485650be61a941818b3a8053195c39d827116de1fac29e8ed312a601142b28195005206141c98528819b2ddc39d8bdb1e220922065cb9703020882064cbb709720a6205fcb77162a19bc2e58147102a12740ec81a70ede29d2021c72b15c21e2c3c28a55126a13dc58a85b50aa6010c0a485390c3215cc4f8860b0e1e0d8204ec32b0652105a04acf39012a2d6c10683090c320f9465789d700f22bfa04dcb7505ee0b141ba8371050203ca04bc7e7130e004a04ac58d02e9024e1d2825f085d0236398880514a901ee138892508e607ac2d18e9280e33c3c10f83b280df345c11683cd1a0e057a034c02716dd017642385c280b31964657404d92aa04a2007cd2b1bd2345c0cd8477001e1512018c03116ee001464f40498906024a018cb75006200142ca8059188201c4024804d07ce1eaa02cc52d000901360188005009209aa023c2fd008e1e7a024cb0d0061011e0268b7a800b00145ba403f899e0ed403d4005800a00c4210400585ee2dd42b48b770062001406a8c4117ee0fa41f581271a9e011c2f0804b0062049c1e280d507d20fac3d48ded17ee31042b48b77161a1cec00288070b9200fc72f8b4d0f5604440378b330a561c5417085d3044e19b404e881a807f16fc0188d4f1d863abc68b8f411bd2047c6fa80050ad22ddc06a8c4117ee0fa41f580471b3a20c450d8669113637c421683c50f5237b47d58b0d0e76201c58a8f8d1efa3bec10f85eb007e1ea41e28b0d0e76))) (q (q (ReplayFast.packedGroup 6 0x2428b87f50a7a0a5c5bc831d05c100365ba800d0ad1003e5b88d7500d10036029800d001e00140e28ea302d9003e5b88005036e00343ae8b77162e249c4e28005038a0764230816d0af216dc7078aab0482136c4b7866f162e002400281c50a322e4c3aa874d014500365bb8009001a175459e87e7004e2dbc032400d800a2dc40db875d17da2dc421e866f16ee2c541e082f7138a002400281c50072024c2c081a7017e15e43b780bd1c5a120426d83f110da037476b836b050e39ec0448033009e099c5c9805f01b61d543238a770b3900260398b75001e002400281c5167a00c415b85d5110e2714009800d0002003c002803114022c540048b3d038a070c408816d147628d416a8046802709dc0178568801f00f4006c009001e2cf42ea80310eba27140068005002d003e5b8803100121d7405c8005036e2f3c4e281c5110e3b240f08009110e2dc40188b75017200140e4400980e600c4004885713a6017400d800d000a071415b8a01001e000c58a866f100a2ce436d810b14de004c0de84a106463a2c0128e3b0a72152c0ab857280270f3c436866f14022c5436d81c505ee249472f885713a6036449089eb14460f145aa864106c614e410d8322801f006c01880090956017400281c50006004c21f85690fc6099c00187b11672280415b84ab10ae274c5ba80d9124205740318541044e19042538ab715160a441c988f3118a023a004c00516ea00245bb81c71a260ff406a4009800a003402e803100362dd41e282f7038a28040048b55162a0f3c337886d0db60d8c24d8066801315a4006821f1e1e002477d800500ba00c400d8b750a12389c68b8f411bd237d40008db10246286c319823313b2280458a8df10b7e3b0c08f8eaf0cba226c2f588a1078a0bdc2278f8d1e723eac0648c77027610b4111878f1b3a003c5ba802105ee071410d82170092019c3398b5f06de2aac0cb400f9bfa381400783dd01bd002600d80311402017415b800d078a0bdc00281c5162a1d744928b5515520f3c337880510da219c46688bd11b21b6c10c836306d6121c089821b06f2030c4f5832309d60564004805880372dd4068400d800a00c40e2800d00c231242b4400d8ad200c403a8001026e2dd403a85bf1d86345c7a08de9023e3abc0378e270cba226c6fa8061000236c40918a1b0c6632646d4803100ee02ec77d823316ee28047d58f8d085a37c479c8005001a01bc7138d171e8237a46fa806100ea00046d88123143618cc018807701763bec1198b77162e28041a78fab1f1a10b42df8ec3023e3abc32e889b193236a46f88271056e3ce400281c50a7a1fac549893f09d6014459c801b0a7a21ac5bb8b170bb60bdc016401b9a56006c0308b77000a0714018827100de2c5c03b8a01127e13ac0288b390fd60adc10b8045155625740ad8184803737f4702800f02763c0c00d8e030af22aac1dc88730d3629b4537848706a211d42f9857d05ae2cea006cd9d0f1e088c09d8f030036380c09384610bc2003423081270bc22ddc500842d05720bdc0258dfd1a0615f47088cfd03b612d2006cd2b001a0bdc0258dfc80ef04c403ac031054501be002850900c300f4002803116e207cc02ec061007b2c34000402d854e0eaa002c00516e9006e77d805c800b15a419f803d000a00b400d8b77167a17543f380658caa1a54349820f08c215745a3403d867e006c2b48b77167a031c016856916ee0cfc00d8b3d0e76201401e8001124a03ac5cb8693041e010201ec02d00360cfc2b48b770e762cf42ea88051c8a28045a38075126224cc29180eb007a2554058403d85ee008405c81fd046e094401c82851702136404d40379142052a016cb6f067e006c2ea856916ee2cf44e28887151a009c01882b714021cec58a80f50a062ba40758277005900be5bb8a01162a1cec2818ae901ea00b619884cc803701940298aa90ad22ddc19f801b16662ce4492802f000a1cc43f38077004e0f1417b8b15100a19bc03f818f0e0a37b4040802d003601dc1e282f70ad22ddc19f802f000a014c032880500fe063c3828027124a00dc01e85c90b9a1f244c289590ce6015410e403d80a616fc7618d171e8200bc002833f00ee009c1168f4b02123abc713865d11360f1417b856916ee019400d87e700fe063c1ca8ded1f1a2c5410f8f0f1f562ccc59c89250e623df479c85ff0b8e00f4349806f08c21cc457d8127066e0cec2538e0f081d01be77d806f0bd6066408a402d9b3e02343588e8b093a2b3450884fd0f0a3b7c016850b0b0e054c657406f9b5e345c6ce878f045a2aa403780af1a0e34ac185866a810314e44fb8d270f922e9a03fc3c507c615641ef8461016602dc08e842b08a101de0328aa9067e24942b48b77005e001407c8e9b03d609642e68b90807b1f9c03f80a90a72152c47b85730e16215200dc569067e00bc002805300ca021c7878d171e8202041168f4b021236bc49285bf1d862ddc39887e71efa3ce4757821f1f5600f456286691136006c02980810ad20cfc017800500ca00f45bb8731162a1ac41e287e7100a165c17b839513ae11841a68bb9024e095c3ab85c502c9006e7138163190613a43198d2b0b9a367464c8d330c721e3c6d4831d1df601bc24882d3003500f604383c516ee1cc43f388050b2e0bdc1ca89d7124a020c01b8c830b9a) (ReplayFast.packedGroup 5 0x2b14334889b002a36743c7842d1a0e01b464c8da9002e389c169813b1d6e04941cb801300222ddc5468f39162e1f9c04b8fab1df63c0c1dd8bb709720a0c7c6802500260044006800916de005c141800708c22ddc30d82b712ba03b2012cf7d13323e6c7ce8445150a0b3c04a80850269005e5ba8013002200245b78025000e21ac2308b77151a1764174844c802b2dd40048013002200542e685d100d62f5200ac00d0b7e3b0c75780090e4e345c7a08dfd00162dbc6d881231e962b14334889b002e389c3198c991b5200547be842d002600445bb8a8d1e722c5c76980970c363eac1418efb1f1a001c119886b185e135c04c8ab71256283c599840710ba27942588d2b15da2d6c2788f0306a203ba00bcb6f0022068429e8b77002600243f3800d000a071400b802596de0a0a00bc00709ae02642548a0f0f862ce4599817b1a36031200ac00900222dbc5bb800d16ea0adc009801516ee016a00ac0cd167200545bb8a8d1ce500560148aab08fe001c07640138ad20024008802716de2ddc009808d16ea001400a8d7505ee0f1400b8b77001200440138b6f002a35d45ba80130232023200bc017003706e40678940802f199455480e701c6077c5bf8b210ce500560048011004e2dbc5bb8013011a06dc002401396ee004c00b801b001200440138b6f16ea118417b801480370024008802716de35d408c8b74802f2ddc0048011004e2dbc00982f716ea249400281c508c203e400b809f014205c41e2807c802f2dbc55484fd063a0132009c0090022009c5b78b75000a09145bb846105ee03e40098015800a16dc0124013802600440068009004e00141228243027a1f2c58a8b6f0cde201455481c50b6a010c74583c501120b3407884a9006a01540804013878a37b2008c00516e2070c5b8801116ea2ddc58a800915f600140e2816d1e6a383a008c01116ea0fe4554866f03d205b2008cb71000a06dc1508b750026006c23083f916e202e400682f7078a37b42548d171b3a3bec7148009000a00445ba846116e20f1417b8c8507be00fa008c0171e0604ec1698141002a0fbc18585dd0022078a00bcf8d043e3c3c77d800d0b7e3b0c7148eaf1a2e3d040098d9d10623d2c084865d113617ac4508ac50c6608cc4ec801b1efa12341fc8aa91bfa3eac0388f17006e1eec7cd8f9d11ae11142218a851506211416785f91c06050400b8d2b03ba0b02012c21b0ce6143a008c4f70021006e15081f70011005668b814105c60fbc00a82cf04aa34ac0744017801a3bec7578ec319322ddc714800905a6205409d8f0310323ce4443804280270a841fc8b7116ee2dd4254846101e6)) (q (ReplayFast.packedGroup 4 0x4001800900162ddc624800502fe18d2002c0091116000a000c007000200145b88257119e00ac0df80b4801300c4003c005109a00345b8800b00060014011400396ea00140068b7100162ddc0088b3d001e00c402089331262256c234873b093200ec6998a01162a204457784d3000630a407a85d5074600844d08c3100120abc003829d031a0bfc13382610a8217cc2f8810b00f219c428e818506e20dd41024011909a0012006c62f0009002e0028c9e80130abc00f400796de007401d82ea800b2dd4002800b037a0014009800b000e2ddc0088a8d0012249408883c50035001e5ba801100122dbc26e8007001a004c435800508c225742b78a9b00ae04ba005c56916ea2ddc0088013001624940c5800900f60f7c58b8005038a2aa43378d4b09fa2a242308439082604ac06989eb03d63a84747841080172dd400685bf1d863abc00487271a2e3d046fe800b16de36c40918f4b158a19a444d80151b3a1e3c2168d0700da32646d480171c4e0b4c09d8eb7024a0e5c009801116ee2a3479c8b17000a071401285c90b9a17447d58d2b09fa059c77d8f0307762edc25c802716ee029c08787c90649009e7be82831f1a2d6c7cd8f9d088a34041678135097a211a012c00d0b7e3b0c75780090e4e345c7a08dfd00162dbc6d881231e96) (ReplayFast.packedGroup 0 0x1825a004417b814500162ddc0018a8d161a))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 12, ReplayFast.get4 done.1 0] = [0x4800000a00000800000200000000400002008a004000020140080000000, 0x4800000a00000800000200000000400002008a004000020240080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4800000a00000800000200000000400002008a004000020140080000000, 0x4800000a00000800000200000000400002008a004000020240080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 12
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000800000200000000400002008a004000020140080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4800000a00000800000200000000400002008a004000020140080000000 (by simp)
  refine peel_all [31, 42, 44, 53, 74, 85, 87, 91, 101, 122, 157, 183, 205, 207, 231, 234] 0x4800000a00000800000200000000400002008a004000020140080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000a00000800000200000000400002008a004000020240080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4800000a00000800000200000000400002008a004000020240080000000 (by simp)
  refine peel_all [31, 42, 45, 53, 74, 85, 87, 91, 101, 122, 157, 183, 205, 207, 231, 234] 0x4800000a00000800000200000000400002008a004000020240080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
