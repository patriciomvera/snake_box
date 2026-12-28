import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d21a433865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4e891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x101153) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc33827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394628a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109159) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619431843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1762744d81b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1021842f851) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1568fc)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459835) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd219422825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc598a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1021e42c839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2c45788f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3346584d)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3184b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12222408809)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439853) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10aa13) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639471863)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2b45588d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x108153) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39462865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842c851) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21a432829) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15787e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c234467891)) (.fork (leaf 0x1021e434859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43584d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a472869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x18620c21803)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc558a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45282d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4781f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc52835) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da334658c5)) (.fork (leaf 0xf61cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c658c7)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434851) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xd619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e234467891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0x1f61ec3986b) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc1c2827287f340cc82142eb85d63a7a1fbc2eb1d390fc61758e9a87d30bac74c43e785d63a5a15cc2b91b6d0f7615c8db487a70ae46d943c9857236c21e2c2b91b5d0afe15f8da887870afc6d343bd857e36921ddc2bf1b450ee615f8da085830b046c543b7858236221d7c2c11b0d0eb61608d8487530b046c14389801635ea1bac2ef1a490d361778d22868f0bbc690434585de347a1a1c2d51a050b961728cf2865f0b9467842e985d23392179c2e919c50b1666a82f3058a331a196c2f319850c365c8830c86170c2c46c8ba08657279c63b89ea8653281450c89ea864f2d144768a90864b0ccc25a432394322792190c79918721e5a18fc70d0f2d0c763ce86fb0eb90c6e36786d117650c4e14a860d0c010bc607b8b9885d73a4c0008e9485c7020c03c42e186ae00ec1af42c797361d74617875a858733ec67e808f8c2e023c5cf42c19afe0a746c042bf9b3a367c38d42b99b560aac6d640e79ad635a45ef8d3e81bb354c06e8d548017002c6b28d531aaa04ec00582ed05de35940738d151a4a34dc00582ef05aa35940738d671a96353469f8d331a460c4c689413b9a522f7469540e79aaa354c6858bd51a19002e18d80e705de349c1768d1905d634241728cf902760afc16082c3058e0ae40059041207e3222005c00b192d0ae615c8ca4858f0b8465742c3858e32f2160c2c319990afe15f8cdc82770b8c67540e785de0bb416a82e505d234ec69e8d291a56349468a8d171a1634346828cf319ca039c16282c1198a331c6608cb5027632ca073ccd5199e334407382f086370bbc17682d51a9e354469f82f91a6e349468b83139a0633ec5e78cfc85f334fc6948bd91a550bce1798cb1051632ca179c2c119690bc63548b9885df346c1528d1c85db0b541758d0685ab0bb417782d5058a0b0466b8cd919a233146638cc1196a04e465942ef85d2339a176c2e519e90bae17582e905c633a2175c2e519ed0ba666f800319c10b96676829519dd0b8e15f82d519b50afe16182bf19950b0e16382c319750b1e17082c719590b8617082e3207e40f464342e380163252170c2b919450b5615f82c519910afe16182bf19710b0e16382c319550b1e16382d5207a40ec64242d58016324a163c2b919410b1615f82c1196d0afe16182bf19510b0e16182c5207640e464142c580163242161c2b9193d0b0615f8ca705820b0c81b903518fd0b0e0058c8c85830ae464d42bf857e0b0481c903719010b060058c8e857f327415ccb951931002e5c88c8a80130024616800a856f0024615800a856b0024614800a85670024613800a855f002460d800a800f0024603800a800b00145e18006855700145e08006854b00145df8006800700145de8006800300045dd8002853b00045dc8002852b00045db8002851700045da800285072e5c5c98bae84e72e545c88bac84e32e4c5cb8baa84a72e445ca8ba88497002c5c780088493002c5c68008848b002c5c580088487002c5c0800884832df4005423f96ea002a119cb6f001508865ac800a842f2d5c005421595e2002a109caeb001507fe573800a83d328cc00541e79462002a0f2ca2f0015078e516800a83c328ac00541df9206001a0eec901000d076647f800683af23f400341d591f6001a0e9c8f9000d073e47b8006839b23d400341c591e6001a0e0c8f1000d06fe4608002837722fc00141b99176000a0dbc8b7001506d645a800a83671cb400341b18e56001a0d7c729000d06b6393800683571c9400341a98e46001a0d3c721000d069638f800683471c7400341a18dd6000a0cfc6e700050676372800283371b8c00141998c86001a0cbc641000d065631f800682fb18ec003417b8c72001a0bcc637000d05de31a800682eb18cc00341738c62001a0b8c5ff000505be2fe800282db17e4001416b8bea001a0b4c5f3000d059e2f8800682cb17bc00341638bda001a0b0c5eb000d057e2f4800682bb179c003415b8bca001a0acc5e3000d055e2da800282ab16cc00141538b62000a0a3c5ad000504ee2d58002827316a40014135800e169c0024133800e1694002412f800e168c002412d800e16840024129800e167c0024125800e167400241238006166c000412180061664000411f8006165c000411d80061654000411b8006164c00040f18006164400040eb8b120022072c56b0011038e2b3800881c313dc00440df88160022069c32f00090326196800481870cac00240c18652001205fc327000902ae192800481530c8400240a7863e0012052c31d0009028e178800081430bb4000409f85ca002204ec2e30011026e0b3800480ff0584002407b82be001203bc159000901d60aa800480e70494000407182460002037c0ab000901b6054800480d3029c002406781460012032c0a10009018e04f800480c30274002405f8136001202ec0750001016e038800080b301bc000404d80da0002022c069000901060338004807f0194002403b80c6001201cc05f000900d602e8004805f016c002402d80b20012015c02f000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb9616283431a690b161a388d911e20b9417488d3058923c61618d0091b3220468848d3999e178466848c99d0a001c74348c19d7e001476048bf9d9a244c76748bd9eea287c7b948bb973622ec5d08fd715a23f6245dcfd7098a3f622cbc5972006151480045979742165c80185412001165e2cb8ba6916f408c15b902486eb40ac004902c869b0d0c69c837511020bb468a4343869a22dc1618342916f220468948b5973636e439d8dba91673ac44778eb29163098c11c808b13f62e7a445c25117392226138890f13c9221e5ce87171146206a440cd0b0132343243fcd691ad61b7c36c828290bf3bf47878f111e063c1477b8c171ddd2176141885b854a09ca42cc5c30ebd212638687949083282c5038bb29073259441c483d8c1e1fca246cfbb091a3ef241cc96b050520be5d081dd03a629aa324c6490b7a16da351c6a30d2d20b638d8099101e0942415c793034a05ac141481d974229b46358a6e834b1e3c0d2879290030e641c7827284b7096c5ce4325974a137c19245418a821ffe2a28ba08a5314a45d347f99732198c3fac8a70d611d663ac8b9a8a8b2c942a28ba68fdb2e6435a87630fd71b04141477b84be0984132827307161dec5d847e783e207cc12947df86be0b845d084490882032403f82728f83221c5cd40a7814e09ca3ddc4bb098e2ec23dacbb1059a097c12b47af91da26ba3d6c88317351e362278273007a03623bfc14f04a11dee25d838d06bd08fe0f9807883cb11f423f8272836f07940db823f17651de605b80b904a51dde218842f04a51da65cf899318d626523b1cb990d6a05d4358476188060d623a9c98f173d1d465348ba08a2b26bc28a89a48e9f098412c474d84a2095c03b874b84c609ca3a3c6db0dba2eca396caa515422a7c55182830daa1cae36b8bb28e533eec5538fbc8e4f27444ea82828e4b27b462689ee8e4708dc5e6823a898b13145d24721974a12cc60a84ac88131024256471f96ca199c4f2471d8c161a4a38cc7bf0f7a2eca382c7370fc221a22bfc8830afd1c0e48582708ddb1c4c13846eb9216279a372c8830dc9165e80090030b2e2ca45cf46e9910621a2373c9cb138a0a0a372c7330c96229c2b646e38aa20f32369caa9155e2eca368cdf31c111b3e71e82671c7d1b3639884a48d5330dc35d46a7935e31044d440fb81f62e62345c73310e11a265d386f70b9a2e82342cba50846137c31c4677932e2e7a33ac627094119ce20b85028a1723b456e850a8cdf2e9421184e10c7119b64d78c431359191e32889ec8c87180c27d45e9940217a2320c6c30f6e22e22a7ca9518de2a620cfc19f0a9d18fe39b863d8dee1bba31dcba50956307c257463989562e9231bcfeb05663fb207ecb9905a603f228ac1790a2918d64758a908c6724244f646319f763ef45598ab5050518be4768b45134918b65cc82d901f9185e07e8b988bff0a0c46889968bfb287425045fb88222e8207bcb9917a603da2fccb0d18ce2c4a04cc0990c5a2e622facf1f1e6117ce7bf82af1f01179e80685e68be3306429545ef903a2e722f6c4170a4917ae32b8b6510d917a632b8b65121227a22bfc57d0afe192c39984f48b17162c80b45e78b1640522f2caa1153e2eca2f1c64d0d2912fe3988713097d173620885a48b8b14b45fd85228b6b16d435b45bb9106192c34a45b5986a1ae22d9cb9b0eb206ac3ab45b1952631f454b457b8af62e6a2c8cb450b2116be32386008b5b1bf414145ab8a8607d429445a991c226b22d3c7cb0ddd16965d3855f0a0515be5a8856e8b47195c5b289ea8b431ccc44d859f8f3e1e5a2cec79f0f462eca2cdcfbb09023ef22cccb9b0eda1dfc3ac4597a002154c801459595ca12aa2c9c957187225522c8c8ed1349163e4e38bb28b17404415a90128b131c5c548456b8ad62e622bdc1a3034a1d522bac7e30fc209c22b7c717102515b64358c6710e115ae3588c450d6515a6441864b0d25159e32886928acb242427b4561943226b22a7c19b0ead15363268a2113d1152e3c78c590f2114e60cb82828a4f2e6c3ab8c590ea9148659e8b431765146e473894c8a33111460684468a072e9c0fa85028a2b077c141451382a213840e8450b929e31cc4a644e39106138a237c46f173d140e29f852a89fb124419344fb8fbe194430044f7943227ba27ac8a710d513ce15a856e827b04f43818ba0813302643178b9c89e3105c20e8327174d13ae2938ba689c7280432b869289ab103c25844d3866a0cc412944d18506122c470895489972e84220844900fe11f4139446b867211aa264cb9b0b8e1e843af44c3934a07344d544bf853a1f4437a86ee897b2c9c58544a9973a051412d44a78e2a09c2252c7130f1d128e47589a4894326b463889aa893f25446378954893b2c345d34491948a291c138448b92c2256c1414489968a2e9a243c423090b157c29144839426286c5d944758ac62d545ce446d936a11b2239c9f913e62eca238cb3f11ca2abc549446f880e264c236c9b9050511ae19b825288d32e742af8465812e0942230c713148e1bba22cc79918aa1e4a219c55f0ac22062212c41708662e8459c8424889f04040818272887f30043f9442996762c9c295442591aa2a8c535440b973a096c5f58256881310745218ba0880f2e7c4c781d5132510161ce839b04a5100620089ea8807)) (q (ReplayFast.packedGroup 6 0x162e807858a8b2f3ffc2cb4a2f9ffa165a48ecff9123918de7ea8636945b3f4c31b48819fa2220245ecfcf11010fde7b883f687e33dbc1f845f39eda17cc45e8f788be717cc7c248ff9de223064598edc87a73abc1e943c99d5a0f221deceab077922fe75383ba91670f9c45f88c11d4a22cc75a48c191823b0a45fc8bf1da10bae73a82ea875b39cc1d643459ce20d12464ce6d065d0f9e51583e7119239ac47f8e7a919323247444a2b9caa287e7208a179c56285670a8a0b9c0e234e6f888b59bba0f161d48dca877335bc17943a9917622d41e283b91b2235b41d448b5916a36f245dcd57116f34b46a042c399820b0a1fcccbf05850dd61fc8375116e40a21bac37520610fe61fc88bb116e409a45dc375205d18de31b8fe911763f7a31bc6371fe522064408fe711763f72440c6371fe10fde1fb88bd1ef90fde2f98f8887e30fc445e8f7a87e317cc7c343e987d222f47bb43e98be63e0a1e9c3d307d222cc75e43e991823b2a1e9c8bf1db10f261e483d311663aea1e9c8c11d910f2645f8ed6877b0ef41e488b31d710f264608ec6877b22fc76a43bb87760ef44598eb6877b230476243bb917e3b4a175c2eb077623fc74143bb91923a421d6c3f7075a23fc74043ad91923a3a1a2c3f1068a23fc73f434591923a32197c3e9065e23fc73e432f91923a2a196c32d07a602d46ca83bc865b22d46e042f385e60f241dd83ad1b250bce45a8dbe85870d1444082c3065e0bcc19688d2883b107451e8ba0940f3f8456f8fe285eb3da47b382f51ece0fd47b442f593fa2e7a053c00106be0b8405382f4918700e4081804102220d644fe86968ac7158c3d7474d8e9a2e7211fc295012e08fa093c29d0302052c09346078002243c47488c28c030a54303860090931e744244a05852a020403c48f1914e23da224cb2317422cac59388f1089121665cd87a110b11d3e14a80af012e01e2324c28b0c9118f614e863c8e8f2e740a2874e8e5b2a7c55087470e591c76327871c93ff0a542d744f1881e13c227dc29509f50c7618e8b9a84a32e74231846704a10cee19d832288c30a742304487890e2e9a255c4ab1749277633387cd0625276e34a8c3d0d35067e0cf8b9a81ef03dc07d45198a322e8225fca47097d02b615280ac8a5714ac5d345238a462e9a296c52d174d206e40d8b9c902f205c5ce481990322e7240ac815173922e600388b893ab1d7c5cd43cd879a2e7a4e9c00111850ace1598af2920b29ac5d042b5856a2d722c3c00512090ade15b85868c8b0a943224995932a2e7a4c8c991173d274600082f49327264c5cf45f7800617da4e7c2af146911062208ba0939b0a7409343cb87962e7a1e7c3cf173d0f461e88b9e87ab0f545cf440d855e1032397c2ab0e5d268e14a8078933b0a2c018499788922e82222c4451741110e2218ba0888f111c5d044f9856613e2035c00300d512ce2598ba4895b12b45d244b189622e92257c4af17491bbe14e86ee84ab09545ce425784ae2e72173c00705cd096612c8b9c896b12d45d2498f94da2e824c4ca6f17411d6e3ad8b9a8eab1d545cd475d8eba2e6a3abc757173525d65388ba092df0adc5bb4963961a2e9a004c00916fd25865848ba6922b299c5d046bb96262e9a35ccb0f174d1ade5858ba681eb03d45cc40f381e62e62292c525174d1ad635b8b988d670a5430046b18d762e62332c6b11731163635c8b98875f1acc5cc43478d6a2e62174c0090b1902d61d780b51ae6039c6b48d6b1aea1b1c6aa8d591a860ba469486591a5504ee69486651a5502d648a83471aaa354c09d83471aa6245405a82e91a8a34b41a2888105860cbc17988d3065a32fc5e38cc0827734fc6a1813b05d102d669480b51a55257e0f7895d85a60a824adcf450dce3d1a4a3c86918ba21b2382c8830e0924f64fd8657065524e619e833f04a524de43e86150d2d24be4f28c7513d5249e6f687a51bdd144e20d8252808b011401a851281f303e45cc431f8f3a0c7a492c459034a1e841414921939e274c5d948d391a6334a1a3c3471ab9165e2cb9006923b165c8024915868e357a161c2c319fd22064408d0e8ef7098c130827306061dec1af423d84722f9c11e49079e060e1c78248299c7a20a471f49039e8a26ec7a34901800a09ca47fce79115639da47ece4b1c9a38f471f8e31180638a247dcf0312c63c12409c813173923e6453886691ef198c43348f590f621a2479c35f178a0d6a478c307173d23665d284270d3f1384255466b963e2c645d944ab8966304c25545c588e627aa2dbcba1060e15442204485936e26cc5d9447d890a2e9a1c4cba1060611f4222434d97420c1c29e844086872e7412f825885f30844107825285df18ac35842ed8b8a2e9a16ac7170f1d0b0606e8722857f0f7c4dd8b9e85732e8420b84c1088104f614585b681bb04f45cd400b91b223c415c82bf05ca366c160834d0686002c16a82ed05de35ec6b48d7d1a520be406e8d2b1ad619ac67e40dd9a06345c06e8d2b1a5235ac6b48d0b1a1a036c34f8b9881bb34946898d231a72352c06e8d6086870d0c699838901ce351a1a6c38901ce0d346a58d63001635f2478c8b51b8923666eb8dc6876f22d46e142e5876e23641a38d6305ca0d346a648d99af20d1c6ae8d531aaa35dc6b58be11ad10d1e1728d491a8e0be4174c2c51a5d) (ReplayFast.packedGroup 6 0x23b454e4acf959e1312508cb9b159a1c0429344c5898a2e8218bc31713a10fd61fa8a11173d325e06983e504e532560b481650d21324e5cc862b0ad532463ce870d0f21073e0e78a908d9714c429746c98d961b245d94c8f8f3a1c2c1904c8d97361e7437d831d18662752645c79d050532264d28bed135e05e41414c878f3e1e4a642c62b1349320e7da8ae517aa0bce7e18fc50b363ea47d742c59c7a20c471f40e7858a039c1794c819dc63bda63fcfbb158a3ef263ac5d70505306660c8b9c98e711b435384a111ca18841414c6f8c4e09c262dc1af0eb931664dc8621135531167ce8fae980b0b5438b8c049877384c70d4c2d973a1c2c3cb81af0bdd30ae5ce870b103606bc3cb4c298a7e14ba41ace3d106a38fa393cf450e4e3d1a0ccc17902e6264a0bec19902fa264a103c819034e204a102c319134907ee102820704a507e60fc81fb04a5309e04a80ac983f25446368952983b3c947944c1b8002094a60cc6231356066440c447988f611e260ac9af02f22692378c6f10ddd30160ae8796904320846024c118bbe2e625bccb9d10462de2607c6ef04e1301e6038b98981b1cec5cd4c0785ae03ca602c827176530067968bff9e7a3d3a3ccc16b02be1e625fcc12d024a057c4154bf59d420c247514bef89be12d218cc31913a12fb647089af03b2255a5f4cbe308da26aa5f2c48b050623844ab4be39886188c5de4be18eae058c3ae4bdf9f422f767d98fc297b30afc1394bd5945a22f42c5891d065a179c1e1447988f22ec25e8c82505052f3e398873504e12f2670d8e30960f2c1c5d24bc7974a13845c94bc582f2188c2b18b9c97872e6431589ab098614e435a4bc18c2626625dfc8250c4620625ddcb99144a2eea5dec46d050623844d74bbb973218ac2ef8664977318243594bb7973a1c2c411881a976b06cc0d4881a975f1ac462083468bff2e7c237846d0c2617fa5d6cb990d7e188435a4bab974e07f45d4c5430a492e8e5cf88d716721d4a5c8cb9117492e5e31386b2972b1854449869297272e940c28638972306145c7c4e90c7112e626c84b909692e365ce87170c562d444094b8b91062dd23ffc2fd04a515562aa87fe92e325c44b68bb297131afc3078696970f2e845cd870115a2262258fcb1f17392e1643d868a97072b7c257430986160c245cf4b8193ea280c2f24b7f95be13a44a648cf919e181a5bec25517d2095a5bdc27116de04f25bcc70f10352dde43d8b758e6621ca586c53d16192dce46a89148d47182c35189fe8a832c845d3854103ea14a25b8c86718b621b22dfc5bf02792dbe39f873d04e12db63a084ac96d71cb458985c313b5236e46388db13a52d8656b87a30f252d7616882a096b725344a881c51055105639c873704e1104e20a841304a52d660a689cc96af0d64605835c96ab0b845688b9a96971cdc31e4b438c221afc34b4b3b8cc627ec30886bf11061a5a595c98903ae1d42594ca39147609c2592c185173621ec39d8870963f187c41285ef18ae206258eca39161515162a2853d0d712c6612987e7024d2c4e5518aa505052c460c28b9b0e761ba2587c8ab05a221b2586c5450d6d2c2e4668606960f12b45f884b48a27106428942db85960b6c5d84b0185f6274257fcba70a86080c2944afd973e150c04283cc8b5716ac5d34af98a46082e106820b04a50bfe17f89d095e7052c4e64553811a0f322a2c5450aa62e82204ca37081213045d04af1806e061c4ce4aef8cb61aca520ca3f148209c2576ca3f11ce274a575c9fd07ea2e7a574c1bb037e2a42573c73310f621ba515c4c1174a103c1924a1f89820ccc2584a179f363ec250acf9b1f590fa67c78f6b07d1282e7a48f5891ff3c9c79d48f59e4e3cda469cf071e31232676f8ef291833b7c77c48bf919222fa45dce431cad22de7218e5c916b18fc71648b39c2e38b2448ce171c6516be2d78e0890bb37346f243a98752377a1f3cdcd1bbd0eee19788ff1e110cbe19788c11de90cbe42e832f07760f9c754485d91663b82197c7b5065e28ac73747b58c86287c72c46438c82285c72246418c7e2854717463f8c7e282c70c463f8b5e234c705463797f614ec5ce85350f6916be1e288b51be90f161d483c51bc10b8e14a8013080a0b8a1d4c3b90752373a05bc185031223d45cd4031801e0034145805309a600c2003c891000e190203cc295016e020c10380788b4f0e644b48973071e21722c2c73d14760a7438986f90b4d160e30482950fa6189c2d744ef852a186c32143dd853a29043f0863e862313bc18841ed8b0a07b2187c583061d0b1616283dc85e70b146ac82f3117635c21dcc2c5077222dc6ad45978c6e165a517c637145d28b65168a2e95cb3ee47e44ae39f6e3f22570cfb91f8d2b267db8fc6957f3e547d34aaf9f2a3e92554cf6307ed29de7a18f5494e33d047aa4a6f9e863d4a536cf411ea529ae78f8f3294d33c847984a679dfe3c4a532cf011e2529867808f1494af0f4c77542eb9cc60baa524ce6505d5290e71d8e4e947b38e47274a359c763942519ce111c45002e0058e0087bb35641dc42c587ba0b1469843dd9a5a35121bad01b06e90f0e80c8374876f406c80f432da032407a05ac0b51bd1002e05a800b1bd50b961968dd0816b28cc1db83dd078602d41728d9894670cb46ea4a31865a374a1bad01d06e9))) (q (q (ReplayFast.packedGroup 6 0x2545be4abb95763ef26d0c10d0d8e2e626cfcb7d173901b6034806f0471019e033806d0471367600f8019173a0b4c3a64d9b8d2e30bc34c4c8b8f42322a6cccaeb13f62e7c18383ca9b2f1f5c3ea82709b2b06c41414c27803e007400c874b184d35d604c862b1ae9364e7a283e51e8d32f66b58d69021a33245cc4ca997423e5c7ce8fb515ca28b42c58ca90bce247465e88bc9b232864497496f966625ba6c7c7c11b1b21ac6328868872f3c0c1cb8f04982f2ca446389d287273c141c98f0294173c0c60b8f0487d3282c1f44d8b8e66228c4374d89923e3b6a6c3c86b10d222ac63282568e0724343814d85973228843324d8393f627c2623c867188e21ba6c0c81918a6205a5dcc7c70c522ee26bfc6510c121f1c1984d7d818609ca6bdcb9d1c4e20a46bcce311c8d2f7e6768bde98933f0c45e44f78646312427b4d7793de31244f24c3d987a2e7a613c44f184d1d2e130874a9a9332cc6a44d75815a098c5ce47918e1a2b743c88c5d0f2935ce3ce870b0f2d15be2b78b9c866318a4359431787360bec19883169ae306340068339006e35926b7c03706ad23f672688fd1c4e38c23ccc799050516d62da8b989adb289c4974d67817a26726b2c2530ef226726b1c5dd1ac31cd46afc5bd0279357616288350505356e5758a0106a90af615e82a709e9222644489e498130d6c6048358962b124458a4d5989821d823bdc4c10ef5355e05780b104a5349624a8273156634926a8c3ef1761353e57589ea9a9b3d3c7e18f5f1f660fc46a5cced1f411bae37589e7121a15d26a4c4bb0f7633fc1f783fd0819351e60483d09a8b18441414a1f89d2287a6a1c6690cce09c26a0cca50b252f5e0798bd701e934f604c89a496b306045ac4d2f8cd234ba69dca19134934e630588cd04e134de4878c828dd310543744d2f823a03c46974d35914a204a627cc4f1741315654d8c55152934ce201835a9a6321f430a86928ef72d5c01e877a855f0abc5d84d2f90f610544344c4f920a313c4ba476186661d82696c12b04c21c8a693c1310469349600182829a47069c3ca4d2197420c1c3ef4d1f91d6274a68ec32314322226488888897a72e7412c8bd304a9346e09884409a330fcc6824d178e7612c268ac7cf10f6251a193cadd064d1ebe50c87ae9a271ccc27a4d118e661d72687c6631731138e2e484e29a1b28dc58acb451629342e4518ae680c30bc403080f29a133bbc7858f0d11f63b6c4644b9783b20a0a32ec65d172d341e5d38b450d71321e5a389609143228464347eb8d7e1faa682c30709820d5a61fcb99068e30fc2c649e9921228044f4407b846a01ec11c4d0386020d7a680c5df068d33fe08281071761050e0958143139933f65cd84c117421c04568875699f7229c5bb4cf995a20ccc25745ed974e14f42f64cf7974213042db4cf5974e33dc2188cf50eed33de5d385430a5614b4100840499eb101457f4cf39156228c12c435586aa304c1ae4cab8a860f32641ca210cc627925eacaeb144e27ba27ac66309e92aa615582828cef2e7c33b89909463195c5b28946940f28c45038c8294632e845038fb515ca32f45ea48bf940e2f5217ac2f515510fa665582f507d117ce17a85f287f30fe4518464397ea22fa1decbf507790b0e1fc82c30c8639721e4cbf50791295e5fa8a5685cb0fe417240b587f202d2197c3f917ea0b0c19748b587f20b0c45a464187f20b0c32043bb85860fe45fa83bb1e310ea616183f907511ed61fc82c30f6933c616183f90c86395a2d7c3f9058616ba1e2c3f905860f121dcc3f905860ee2073c3f90586039a31fc3f9058618fc7194a33801628ca516ca071459165e5038596945f281c5174881940e220245eca0711792afe6558abe955f32ac55743f185ea0fc21fbc2f51eca0fda677ccab1f2133b66558f928307193c329827082ff05fc0c1825299d7054412c4ce98e762e6a673c18b031a094a5f9c4b117e612d2672c6cf1c951fb65cc812d0ba61fb266ecb9b10b2170c3d08cdc99c70a0c58988e3152d2ba63ea87d711461c5c574827116de055416a4ce195be18e2634c99118d2264a66fcb9b13aa3376627875899b73c0c2d38f0499b32e9427481870c7130f64fd8c3c99af00dc5ab4cd58bbe2b744a64cd39156228c5ce81f50815334671e827f1c7d333e1c2803d06b933365cf808d0aa20f2a665c623135133266b586c71ad1331e5898a370a9d331608c81170f75330e51b8b13131133062c089ea997f26e40ba89aa997b3f0c3944cbb973616f4449875695873eec5618fbc99730b0c1fc83c5124e1b42610c4ad184212ba65bcaeb13d932d61ac8cb387020e0c5d84cb1943227c2657c9f713cd173e2e785b9027932b65038fb505e62b9451788bd18bf162c48e85e719512b1640a8c5f1025002e1fc8dc7158a002a655cba51f1610747c643f99b1a03746c742c397360b0c2e583f8995340841ba4ac585ca02d2025c04b006626720eac1d5038226b2561cac515860a0a084cd6b021235a20e7c1cf1531198632e866104e12efe5df8b9c994f07540e089ae994b07640e289ae99472bac4f64ca18d6a056c3324c9f8d861b145d9430b973e0c2c61ec6150ea519de61e8676993b07640e9899099372e6414185d50fd9187e5cc86bf0c3e1ad2024c033009226724ffc4e1096d189631289fe9933) (ReplayFast.packedGroup 6 0x164a54cca9718e22a62763cb130dfa20725c6cb9d115e2e32762c10f07221032761c03900820d6a760c035005a0d6a1c4cba106060e245f389968b7f19542df4ebf90fa251a75ec7cf128d3aee78188011e093ae61a28e471cb52aa67818aa91e092fd61b7836b06b501a61e6806907a90d165fa83448c872fd432143ad97ea0eb2524cbf514910bae5fa82ea865f2fd419743bb97ea0eea75bcba10a7a10444cb4eb5973e2c9c3a946bb8aaa1aea759c4c117493ac61f98b9e95cb3ea42f98fb3140e2b947ce88bf1f321ca47e14b5b94422d6a5efcba5084612c223bc15108ed29a650685c90d2518ee274863a90bf3b8c77e885f14c23c745348f2d14da3cf46d88f4f159237545ef88be897b12f45d34eaf974e2d944b04ead974204dc23f84469877392c47e882918753aae2a88234883b10745d24dbd8bae36f2754c4750abe2a4a753cb510c52269274dc70d0f4e1e5a74bc4cd09822072616ce9b18f23a5a615cb9d185a310c6154ea591c226d43364ea38bbe229c0d249739e0625cc7824ea18d9e391a74fc73317353a7626684c1122936565f08d950eb905ce4dc817313592eee5dd88af173114ee29d82b69d37260c4bf89149d3324442ee894c9d2f260c4bf875095232a4463c8a929d2b27dc48487249d271f0c4518d0b189a2e12748c5d712e6253a747c8af0e2e207a5accfbb1f7a2ad45ac4c3393aa30cc3ae4e8d87362e7c50c89fb0b453a2e4fb8e669d1331645de488590ee22145d94e878bae1e843c94e85926620aa741cb65023603c43348d1c9a8b35145cf4e818f3e1e8c2414e7f8b7a09c273ec005050539ee5b287cf19f516e65cd87a10b72337a03bcb9d05a6095c03b888a9cf312144e74e7788da382431184a09ceb2e8415c84c11ce508ee130823a9ce701fc4cb4e718c4e1992737cb650aea3432736cb9f08de18447044d459a8a11ba722c7d91c89309e0438c269c172e7c4da8e0a9cd7239454d4a418236047c39886f70e222902734c71b07b9367604a8d9c9ccf28643194e6584ca097c5d8488d81ba22343cf875e9cc702545e54e5d8e360962300c61d0c0105265ce826102922f4a43ac875113621ba3e8c7d10fa609c26fdc6fb104635463ce872e985f0fec6a84b438e2a1bba34cc699185e2d0a36dc6d50db618c25face69112e399a05acbf5016a2fdc6f140b5816a37ea5fbcded1bde2fdc6ed4b599f762d647de4a419482303a72cc9151caf31e43a84e55954a2e7c589861108dd39460b382829c9f2b7c31c4e4d8c563282722c8a30e82219a721c4c105fa0d5a5d4cba7080a2ea25f7c42317dd39066ab82e28ce719cc5d3465b8cb6197c1384e3b8c161aca71cc2730e96022c719c06700da017c0564e2f9e7a3ecc7a78dd51a9538b65cf89fd132538ae2ef8c9296bb07bc5ae4e238c9621ca70cc9031e95163e4df858e9c2f2e6c3ce86fd0eb9385604682349c17235433b4e0988da0a0c47289ae992722bc16a46998c221afc34c4c03973228946494a43943a279251aca43146a38f471f8e351c52300c7134dfd8d2a05ec3494ced854e07f41504cb596d221aa10bc751042e263a366cadd0d9904ee5cc8d530276039a5b9c16902be163255ecba10f461e7c3a2879d08e60a0c55e8b72957f1eec65a4aaf974217945d98b2f12090bd617a8abe87ef0fdc55f43bd87ee2aba1a2c34507792fd605a8dfc957f33b455f45f399da3e8a1e9c5f31e923d721e4c3c917ea0f4c7764dc387923ba2677c3c91dcd17ce2f98cee87e33d841f8475f8b961d7a44bc8971735305e0948dc291bf237c60b46eb98ce1baa661ccc317413496306865c943f287c5d24553973e15442a94d078abe341a3f6c1290fd92e1e325889d0d860d1a467ca39119d2bc62608b8695df1f343068aee88570ce457842e3801a0b8a18bc42b062d2aa64b4880112e62aa25acc4971a49109e2138b5898d331a45cf4bf397e62e9230dc7c70c0a186c3594a2b94562e92186c309061921761fc885c89f7182c31484fa9c0f27ec32689ea9c031ae42c08ba481f32e6404a80f89b6f1f1c6db4dbb9b762e72562cac5173937fe38d871704b637d61698b9c9be72d1435d4bdb973203ec5ed80f4959f2e6c2e48527159a2b3c5d085130e4137c659386b89bd713642728dce9bd32e9c3bb85249bcf1ddc4e84de58cae378645187d91715377e5a2849c9bbb2e942358dd9898212b26ebcb6513e137567af83f09ba7177c3c74dc39b862e826e8c6270941015602a899c9b9f0aa41518bb09b9b19646da42ff85fe094a6e5c8a316b537162e485cb06ad370e58986ff1209370637c86ee9b7f2a8c4728a949b7b1e843ca4dbb85a6102a6dcc2a70471107e20f842104a536de30683309b6b27ec4f54db3817602f41294db185ea2aba6d6cedb1dc5364e1c9839717611f065cd87c10afa2e926c3cd9312062e7a5e5cb9901f22f2c30b405f80be018c11c47c18e662da46d688670a2e14243e08d87173a28644f28daf921e24446cb4dad96d2145c28487330f82361c4518b9c9b573d2c6d4ccef1eb617ca6d3c01f003221ac43488ab18ca1d3404a8b9c9b47220c6c64d87803e00643a580951106361a3e0cb9916d21ccc641890f1222368c3e04da5965220726d1c8a51b2e219a3e0cb690a2e13fc399832b173a22c43e084f496fb007c00c8b9d0e96)) (q (ReplayFast.packedGroup 6 0x3e364748cd4987f175461f4d099f1a1a4a447c6150d86223c7ac4a0b9e36282c68442c9859207e415050219a9a1b3c723501f855609ca80ecb9d05960d0a80dce5f075940663e1887d10d9266646a89989bef37dc7064d0386fe340a22bc457089a1112785cf0b1e35405e5508a9f1732229c2ef83470ec6405618d8b1286df0dac1b788f2a0270e2c732501187ce1b42807c2010406094a806ccef068a217a312c7d70c49402e791885ea0133f9c7de50078e1e2a9437f88230e5d22fe7878a6d1e3a36c47968ac91e7a22fa773cd3f1dce3a82802c6d11c39400e04c8d9e94bf298c52f8752a0033fbc42f4fff914e374a7fec6d1116506d654f81b51625234e4648aa911a53d067728ef684ab3d0412a4ffb91663c4a7fccf0b1e363ca27f9cb13152d3d0e13d80051ab9353670e8f42917f353445f4c5f9a963fdc62f4f439c4e35ec7188f429fe33ce46d54fef9cb60d127f6c6d11c3a38c203ec07d1345317e7d98fc3117a317a7f5c11517611ed63da86429fd32b246a58bdd97ba22fa7f3c495092e09ca0dac6110ed2065c49081b50d2d3f964518c8e9fc73eec5538fbc9fc31e7437e875a88570144058842a9a3700dc018453b85760fec29d495f81660a9c4af4b37974214fc68d4b31966e2cc45d94fdf84e22bbe3138aee91f3229c47c8c6110d53f762ac85358a6a14aa3e3c8c911a51f163e287c704e13f6e092846d0c4217f27eccb3f0b393f5e4dc8c6897af2f5c5cc4ab391ca2aca7eac8a900113f4e3ec8d8a9fa316cc3f54fcf812a09ca7e6c71b04b53f262ef86cc9f8f04c44e641cf839e322a7dccf0312e23c127dbc5c30d82276a7d8c1fd10d13eb62de8dfc9f571c443774445888a2e82744ca251d113e9e04c89a4924b0c7c14185d312492ace5598a929f4b23943534fa39da63afa37dcb9b0f3a1bec4ea4ccb9372332a7c3c7d71f0d3e8659f8bb29f371c3455a8a989f2b15543d94f9397361e842e1875887830eac1e08bfc9f232acc2c34f8f944227b27c6c1610d2d3e2e4fd86929f1305a40ad894e9f0f18a471d4f8588da3e0e3088768974718545d14f818296094a514ca290011326e0968c9a9eff097c12d46258c16189278acba111aa3c523d9ce0b1a891eae3d587b30505348e0d78d229efb2e6445383ba8fdb1764138427b9c7a09ec71f46b18fd61fb42e98c410d613dee3f586969ef3056c0b387928a9f1c3c2a74f5993b6172c13fc27f1eb21a5a0bec40702fa0a0a365c5590d953d960198f648d23056c3484f77955a2ac45d94c3792a630dc4ab4f75919a30f27b9cab3050525a64b482829ee330141414f6f943227b2793c8ed1e4d3db66b48cbd1d8609ca793ca25123b18ac5a889a48bcf24742f34f1793f634a2298cba70a6215642954e258a6214dc5d84e118aaa2ce42204d298c9a28744f64ce5943a381a42fcf171e4e217a572cf2715c932a67938ca8940f3c9c5034cad9e4e32b265ccce51a5232e245fcf27117d234e78b88d2858734a467282c294d73c5c53545f59e2e17d245acd2919ca22d2320cd2919ca19021d4cd2907511ed66948ce50f6933c66948ce519e116be6948ce50b5d0f1669483c481cf34a407346d199ca1b4231fcce51a5218fa519cce51465002e672800b1c2238922c5cf270b15179e79385e69e373c5c78d4e0f99ca383a706cce51c193c7678b8f1c974728345d146a98d521ad264acc95129d3dae5128f698bb62532296c997089a14b27b3c8ed15353d96023899c97fb2e9c2968bfd0a493d8e5a989a49ec3192c3f5869c9ebf268471d4f5d8e1a2a9454c4f5b83ee08244a34bd190462f427acc3f506ad0eee5cc864b144a2eb464d41a7834e06cc54b432f99ca3c5c694832f11a63cc41dd4c5f9e4e28bc62f4f558d9e389a7a9ced317093d260028c8a9e87392470988b2916f22dc1a24f418e361e3a755c1311d553cee35c8c7b12c13cde5cc8a211a013cce3b18b5a9be337c45d34f3194163bba793d00916a6402a702ce3711f930c65b788a710e52c3629e8ba70aaa2c3463e86b884ff1a5c618869a84f709fc13d82729c072e7c4fd899299cb380c0fb8e048fb72e747148e3519c907de3ed81f717392f9e20e8b6c888b265c5f38444839f1d943b781ce9e43352c7d94f1f921e24441384ef1826604b45898ab3174213047784f198b960d5a6b7c3f31add3c565d08aa312e93be61f98ef885732e8418382b89e2722ec32146d383be239462a89af14261b4a6acc273007a3562784c03318113c065d083071e01172e2e58b9a9e0f27b40a386929e0314f44cb4eff860e0d7a77cc03d06c1358e32a89111ac53bd62898ce709593bce47a83e883bb2e845518c4e838b07140ee8c549de314f41838417132d09be71e826f1c7d3bb670986cf1c3635e20efc1cd03be3152775c8e518aa077c3534ee9899a12ba767c6571d9d274e4e982709dcf34a407480db1aaa35a41e24ee1813203ca76fc131024d3a866948b991aa633241e24d2b8e96096a1dcc3b91a5334a432c8d2a83af38747188ea0838307040eb8c549dbb33bc77d4ed991522eca76bc53d082e17b45fe852c9dab33fc07b4ed38f961f341384ed1826e08da1dcc3b901ce33246aa4ecf910621aa766c62b13613b2e5d284c1082e2fca764c18516b9266e236899b1342328269ccb9f0cee34e43b445a78b4e) (q (ReplayFast.packedGroup 6 0x19de14a8ba10a5615544fd8f170cee1d4c78f86f7185943861e383b10a49437e29582ed0e9a0f1c050805b061a0e7c18783a0a1bb2e742af8151111525e65d0897908da245637e891488ef157c23b4ceb973a157c67550db90f63b4c43450d9826e09ca869c9f70e0627b26bcce1b1af23fba0e4c4e921a6072431c453b898e14ea86bcb2920ad435642e89271bed434e5b48ce4a1a3229417750c18afa02cc860414d830208040a68fc681570294055837c9cc72e640808e62a19f2d9449e50cd95a212d2861c26121851bc638486f0a1971cec31c4d7589d233648628638955b2ab47dd4cc5998a35d2864c65711062cec7db8b12a18f2e8409781350dfa365448a50c58302094a861c1370e4543060c282d719d9210620b84b48f7f1efc38c816702d6121442046b78d7231f435b50bf90d2312c43750bd8cae21a2723ce470759315e54d8c57152d42ee09486ff211942c61dc90b09be32e9c5b28df0a173375417a50b79e1e29aa30fc61f17313e1e78988291f0d42ce7c388b5216542d647d8edaa16720a478950b190ba37da857c4171bb942b63118816a157313443750a9824a1c9a83ed07d1e9d31b629f81fd0a49304631489b08f6311b43d88484876f30446c24375876e0dd24d5c9ab18da26a2853cff715c92f5e04c8bd6a10321f432b9080a14b27ec32b8f6ea14727ec7c750a183ee1f3c291484d909e21341954823973a228c3e188228c3f289430f509f9fee2ff429f90409fd73fac6b5509d91da289466a509b8bbe1d8a81fc8a70e7a2dbc32d8e709faf184c7eb46b182521ac281ccf4b07e10b16162887e90f321e434b4f339732229c5108f329887229c81c4c1f9b863bea600cf0f18012ede7a683f08e9f0fbc732420d841a1d3a411cb9d0e16208c5db4bc193722f025f2c48b17ca175c60f45ef988617ba3a8c611207d1be61388b290df21d427c7c64d1f1d42667418e6ea12b2dbc84a8270a12f083424350958bba228c16a50938cd2199c6a18b292123233468f508f96522a6a846c7c317a21fca845c5d712991bce37986ee9baf28646eb50898aaa2c842924f6793f6195c7b743c3968a3d9a196c32d0785421e38b9048a10b1f3c43e8a30a1071c3454950818f86228c438507f91ca2a4283ed0771e7925766d9895c94ab33bc5368efb1b623c3c600904094a72ca45298a550c161d4a7bccb991eba287454c86b1175a2c4a6bdcf7905052ede2f78c43176d1ea66bd8fee8f4f1e9c3d48bb29847308c292507b81ce0f9a83cc6210d7941de7878e0ca0eb3cd447a5073801a3fdc42f8e6115fe3c8a838cb13193141be2a1808d047114d62ab8534a0271614809506d9eca094a835ca191d2941265a888ed1521408e027806aa043384c70d88912041404e58e8d42a0173cfc7a748419082273a7c3ce130c823c4c7aa8cf09e5f26e44d643919cca0e448094f2d803e02543a64def973a0b642344ded825e04946a2464f8c9e3e1a3d5cded0f5637ba78ec6ff0e5d3986202900a9c83174c3c94abd9b6633945cc4749890a34e20b1c74902c62af26b8c013002a3902520c1230fba290246fc11d0242237a524c011001e35c21e4ca4907910bae17583c894af292452b458b85d6295a1dbc58b076d0cb62c5832c94d73c745354e0f9e3a3cba706cf1d1e5902d605a8e0e875b39841d64df99bf2383272fce5f173935262638d489deb3bd45d24fe1a0922e9a7eecfe117353cee7ee8ba69daf3cec5d34e7b9dae2e9a616cc2d17412fbe5f78ba49a37198c73d4c17825e305a5d1c0b11a3524365d18b9e8b7f24342df475f81ba1d7a5c3cb87173135363ea8a3b0e2a2d2a45dd0231a99075e0eb8d4c8c8722ec3215069883e4122806cb9d0fae18a4451856e9cbf38a43ed81d71cb7397c72d83ad2019419e42b8e529d37226c74d50658ba60d1a831c08104694186040874ea0bf3bb48004f779eee3ef2088c04f02220bc269acb9d0c5634d20cdca990336207282ecaa50e122a6282dc53f0a4908fe7a78f351e790246042823e80fb024403e4a0f941e25ba82cc46d0ac5415e54c8a9b16a620b2678ccf10c8503ae075888aa01340247dd4aad955a3ef2805cf35201541565ce81f5043e09627d3c4751f4d2b165ce8b5111462b12829c8a320a31f0c43940639116018c12c4fd5969a3f524b4c96920692ac672388b68e573eec7de8ab11f7a18c436d8aad0e55408e81181d69d833b0476180f6a027404c3a5504f9e6a3ce281ac46d162640d4141504d82721e3a358cb99025a1ac2825c283118b00143a54345918a2652161c2c30689412629e840517f9411e5898a9a8c3f2e643158b510c3e1ad46508b1315322a6c38788e50fd54116328865504e1410e31189b0a0833ea45d08f970e523fa25eecac917b940fe4dc8994a07b1b44448503b94323a627edc12f1fb522ee45a86cf117540e62ec878e8ddb1bb454850378c4e16d281ac8e511aa161a819cb9d16a218ac4578ac58e2e2b12600cf1d1802375278dc8c11e153c367868f1aa047408c72350319aaa039a817cd6b022235a2816c40311e53fae6b481131fd540ae71d8270a04720a4714485ba046190a24acfbb1f7a18c424b849510b540a655188e31535409e24a8996995b37546a58cac91ef229447b4fb38be63eca812c5cb0d25408e7fe88ba92e73c0c782897312d1) (ReplayFast.packedGroup 6 0x195c2008a2716c62d7c392830907621d441ff80a11742015c2158d570eee0a5402d8217102e2e7455d8b7d1b3e18b401080bf04ca097c06580cf1a921d8204ec4e9014a2e644fd865708022da423e8a2716c62d7c39283fd07fe220c1d880a11742015c8678309219a35d425584b5052a080c02e805b0e760d441a5834f098e205c78f8b9d0dee28ec79d862d058e2f844c78abf020a06d202cc4e9014a2e644fd865708022da423e83fd07fe220c1d880a11742433c18484230e662fbc5f190cd1aea0d2c1a784c70406016402e805b0a6a2afc1678bcb020a027c0b3809d0aaa2452616c6f70ead2f8e1a88bee8a6b108c29a4abb97322e746cf862d02061d2a54bcb9d05b2437223ec47d16d224f204ec113013a24dc11c499b9f9622f240bcb1d0cae27ec7b78911133511f623e865713f6220c211841d17420c2440b8b1d11da24f47b78b5f16c624444a0899b173a1cb46278a9b08ea15024cdcd4d0c9e09c20b3c5c313b6059c66f472d96d61cb43088d9a902f02945cc847d0cae27ec5d0842b0eee0a541019061173a353478f8f6e88fb0ccc2748ba1219a433c1768f97014a355407383f9016a002c7fb83091e6a240c23a8dc721aa388451a89fb0cae3d5c31c84b517221cec1a88e5314323b6c2c589ed13d62d7c5b1893b135e269423e890f1222195c441864f1b2e3c7c43886f711320b1c5f084850f722f8a23ecb9d1c521f6c0fa847d203643848448fa919de3c8c61e872905ed205640a881718ca2e724c6cabb1f751efe2ac87ba8ad3080c50240a5814a2da467240a5814a105c2748f171226302c25a40a5814a2da467240a5a19e02942b487bf173a07d47148309174227ec32588831f6e2cec56183b1014234fc1dc84e91e6a28746728f1716be2d8c7e5898d083a14348648c4f1672266c67c86f9126a40d24c6cba1066613a48668d750c720a5439d89150aaa14ac23a8c73131a1be24cdc6cf07f202d47098e1f1c6a392c2118fa908621074481800b147a3d5c7cb8187030a1ddc7298dc7052a406c86a83c91dda085c7f78edb1b8641ca4c6c5b30b7a2ca248acba11c16431c6a247bf8c4a22943258883174227ec1848a1d1e2e18ac3df841d219235345a885fd0946313c13889831e0d1efe199888309d218e45c8873b1b5e21c237ccba10dfa2a944c74569866615a45b48ce48ad315a471480a51a7e0ee41fc80b500162e743678a3d03ea2e8427490cf0f7e43247d48f570c96220c7db8b3b158627ec7cb8ff706123cd44818a1d19ca1be45af8b631f9610746278b39165a150470984751c3e382471a86fd1c96263c5668cf9158e3b6c0c28c9f14ae394c6e38d9b203643544c68cef1dda23de79190008ad302942748568908718ac23688e516a226c23dfc42305da157c2b48b9c8f7b263479146f997420c2486682ed21c2422423a89151cd915a650e89fb1742192c4418fb7061218ac31290c9094235345a8846d09461bf413885bd0ad2260c6168c4f083a433223bc1f703fa21c21e3c0871c650bde7e5885f08ee3fba0e4c6271349029679386f90846105c20e80a511562e7416c82f71c522e7436780a505b2354c07383f9016a002c51e82d11ca607d450e86f9082e2e842118729184a3e5c7d488ab0cc6433c4978b711db6162c50e8663125e3b6c4f289eb07f202d47148b9d12063cd47ab8ff71a6e23b44888fcb03923b4c6e38f23078d0bde7ed83091e2e2e8458e8b6316be28743318911128224d44a18d85068e189c0608f1f05ee313c82e8ac7165a0c6c81a46f98df2029427481c709551be65b48ce488ef3bb46e390d4878f384c86a8e1f0fb63bb472d40a58666029420b8ba1184a107418484e91fb6287467283c71e4e27ec5ce8203052a02946728b6316be28742118fdb082e2e8420e866306121c944768941126a250c78f905d206a11dc06086f910ee22743de83471172025c83082670a1a367a37cca9f1cf2179223bcb9d15362a5c23b84750e36119223bcba10336313c82b8ac7165a0c6c2c643c78eee0a2c0c3842b19f212bc4768477143a2e843318dd10c4e03bc4d28ca113362c4c1e34677894609c223bcb6316be2e843318b1d05ed0f1e37e8e9685ef2e8420a82710dee263c5518b13018236542ea8843068d085e5d08acd21a6247c39b86f7042e20743ab875b162621dc3df41c9878e0ec44be852908ea1a9a077c9b316c62d7c5d0889d109e179432e8983189d030654f8aa1202902961998733143a02940608b91114a198c44188711b5e3d9a060c66316d215f44f28daf11ed029650e81c90cc6433c18484e9173a07d40608b6916c612d426680a501de000c7ed8c0b17422c4c47682f708ea31cc4d286a70dfa189c4db89b312f2263c59489ed028e16cc3ad87b911090bde27484b5099a438418482ed014219dc6ba40ef973a07d479d874b1816437c2ae847511da26943538099137612a413980871989030650e8e06814b2e743678e2909d2371c17280b5001628f40fa8f35096a13345c88e5321c23c8c7e58f3b1fee0c2405f80c1014a02ac7dd8e8b1db614ec1a58c0b069e12ec17b858b1aea0a5404084771f5219dc2ae86f91aa633fc07790e31a911be65d08b1d1f2e240c17280b51c522e747ab80e721aa38843ed901b19de217c78b8fef12221be477650e38562036237ccb390df1))))) (q (q (q (ReplayFast.packedGroup 6 0x40d423682831c260e1c2fe80051166026445b8d9f10be39843a58f230066045a0dec9411535045e1d5835481272e740fa80931b3e15742ac8bb105b60ac41658117037a0b9a1ddc18507750b060fa8ba1083a15042d68b130a0a31ac59c881d0df2412c16040ef97323f6c50e8ba1189a2d8c5af88d7159a085c37c80ee87771de41688cec81df3744313846d01de328218acb5108da410c81a425f9d8e40d2102c0a316ca2e9c20b879a828f184c84640cb93ee286439240a38666028c5b484e9098212d2051c33314322da427486391b8e0b9405a800b014634fc1dc90d51c4228d45af888316c631345d089fb0e5a432c0b38cd9040a2d945d38181080a3c8c5c98e53096a2aec3948f9712063cd47e58ff71eae032c4fd888316a2193c0a340cb973a1f6c0fa8f3b20360f2426384bb019627ec39288831db6362438e856881970c546e38d3f0772435417280b51c421f6c0058a351726394c80d83c9173a220c8658f351fee2cec0658fa904bd0c565cc8d5505b20c545ce82d9174e07d45d0855f21ba14ac04c85551c1637b447685ad1506269218acfa91cbe32e47f582f78aba0ffc17440cb97422e9c2af852b0aaa16b45418a850195028e50c84e916d23d5c5b28abb19b208145d38639030210144418817173a38a43678dc705ca02d40058a3d1726394c8658ba10e523e5c7fb8c4d01463ea417b88a709d22da45b28abb19b208145d3863903021014441881701462e7478b8c4d03ea432c5d083bb08ea14ac2aa8e0b062a19ec7e8431597422c74488894112861af431389a11e3e2ca437b8be106290eee5d08f931c2e31ca17bcd5501ce435471087db20360f2417b8e8b1db50bde5c98e531b8e0b9405a8d5501ce435471087db203638a45ce8f2312063cd467782f71672247212fcb931ca6371c17280b521aa38843ed901b1c522e748658ba10e523e5c4818cef05ee1c0412f875d11aa322a051c4e916d22d941028ba7102e2e740fa8f3b096a157c0a8901d01462d7c5b184e916d22aec5b28ba7102e2e740fa855f0a5615545d08c4d17323f6c1dd88ab113a437404c84a1136e26cc24285e511da2b4c4d28a830b5a2dcc56143bb96be2d8c2748b6921962aec5b28ba71106205c5ce81f50abe14ac2aa8b991fb62e8462683bb150629f42d6881d189e328434488cd0c4e09c478f85ce87772e6447686a7019626d409483ba95871c641594817902e2e823cdc8171741028e02b82d9029237bc5be90dd080635d404c80a309420df44dd83ff1a911d26645879a8b6731fc7c28ac28ad3434c2e48c2c840b0ccc5af888316c608146268ba113f613a45b490cb02ce2aec5b28ba70ad22e745fe85550a861ecc09786fd0b6616b43ae85bd14761ee43db87488ad3205c5d04319947242420a3cba11cee1c9437e85b3028e3692102c88316d213a455d90cb17422d945d38c6514322e846a6888316d213a455d90cb040a2e645b28059174e0bb423a84e90c7206042b480010632332c4d78ea7136a09c42de8c4a8ad335d46ab88ed0ad131965ce8bfd0aaa150c48e4bd797ae26a2625cc8b0eb1247670b8f93108f27ec3d9420596ca2e9c5b482ed08ea01645b48b65174228741998cd9123a3f6c2748abb219608146328847198a312c5944cc59f2616b2632cc4d16d213a41998b932196220c45388709897385c2dc8914923b2e9c2aa908917fa403c48e8b9c842f2e844fb88d721a61c9451d8216840b0a5431382051ae9247618c891c8bff2c9c2ff488f911e2ce430a84851c5916ee4418dc506be16ec66f83870d86327c81a8485165a2cfc0d782b4980f2e6465085fd113a12125f1c88513a915a61768fa70ad12afe807905a81971a9c63989b30dfa1d743db80ca9577133425a454197422c4c2d6881d0a821bf423a891588da3e9414148fd973a365c69a4315974212846e8862104e22c4c0cd414382860c5413947618c562e722d6cba11626262478a85ac897b32cc3dd835e88fb2e9c3e78b65097911965d387cf08032c9c35b43c78e960f1c13943af83e23b7a1d1c58d18960eba1d0c2530fce3b7a1a8c88306a10e7e4418e2280b3016449e4351830621a202cc05916ca2e9a1a5c2d908c90c4613082631ab10b2e1658f7e861f289c2d1430d976239941588238859f395c74e427d84d232ca13cc18521562c9212fcba1219a2ce43808e58836b199c6db41b19e3e0c8a067ca1d0cc624ba065cbe10eba38240d881af0f72121415a8bb2814b198c05240ab899a12d2052c7c3114a2c9204fc18721890166199805916d224f204ec27d04f209ca02cc059082e13a460584b480b30ccc23e80a1076213a40528b9900ae0164055830d061e0e8432b8883076202840528b9900ae1ccc1cf805d00b603cc60388ab05b221c45ce8daf1ecd0166441847d07622e841848a2713f6195c3a8872500b2027420e809f01960a5458e8941126a3c7c20a905d02ce40d2065c0a51aaa039c1fc80b509d22e644fd865708022da423e8dc721aa38845d0809d083a0c2444183b10ea22d8c02c8b5f013e2dac6278b391c26386c71b88fd1a7e1ca47d4800b146a3f2c7ab89031e6a3c8c0508f9700ae433c7fb839f0eee0e8c0c3831119f212bc18686f906a20d3c002887f1db6359c40b8cb914ae394c72f409f88fa0274286851d086210740528b9913f6) (ReplayFast.packedGroup 6 0x244c76f46e3973e0c1c3714eb392263acc583501d882a436a80acf451b55404604281f3046940060998fb09fa30c241e64bd99e8e361c5ec4fb197321fac14186210b191fd65cc85d90cbe1fd27d3cb9b110637143ab4fa58b960d622a9cb9f060e154a036c06d0f19097617d83cc80df2e740fa901c80cb01bc032825c9f1f198c51089e498c321ac63088669eff2e6c441873319b93dde5cd87331c2d34ae6958b9c92c71f3c59189628f7f15743df4f67974a060421884aa9ec72e942608417160d379e6f38252841b020c1064f59883a12aa7aacb6512791f663ec8b9c9e2b28645a288ed18292d565668b549dff130477f41cd839a07644a74f0996d212d2783c9131f1d2b468278f50898b2b442624edf974a13342564ec78aaa2c8c5fe4ea7944e35da74ecdf7124e2e6a745cddb1736371c49390109c2b0a9c2a181fd1c2927260fe854300f527064e089c9176539e644986fa9ce7232c68f4e6d95be3b2a162d0b3058a3c4a3e4c4bf04e112765d387c9168e127203acb9d0e9609cc391807517a539862be8b9b0e662da43168b690cae1f8c3f08d1c9cbf2b7454844618fc21182265cba104e60c0c2654e5b943219b22c8ca190b21395e047808d09c538de69e86168a37286428d4e339e9a36a2711cf1f1905381e575832a9bdf2e841838e748f770f8c3dd40f5807200b407a4db788d63c241294539879e0f3405f8273003201943a644a3943a128a1cacd090a710e46130826307220e341ca82729b4b1d042584d8980d21f7a6c2cb231a19352644d88a90909223e4478ba69a8f2da45b28bfc82ff094c269805582fe01521e7cb9f1a8e0f3a6a2ce1b0fb638dc61d4d358e361c5c4454cf195ba421a667c61513f61a5a45dc30707ad18fe1dc83f91bc637dc70e863f11760b0a665cb9b0e663232662c7cd0d65321e2a18b6916ca14aa635c4db095d31967148cf0985b3ddc7dd4c07944a18844d841099732355408483a88743144c1d04be38c3a1aca5e1cb9b0e6616745f149a3801a101404289a2976b249c5cd46af81321abc079414f973a094c3f3814f04b12dce4418b9a96872e740fa850f04ad1f665d387d9190d2cee5d38b451d5d2c464768f62958742bc5d24a0f9402195c733498b974e15f45d5496f865627bc48ec90f1a8523de4fc896e8da307d45ce81f703fa362a161c3b907f2378c6fb83e70da24084709864105863d5445b48d799ce257a447c55f09d511fe09b847f0885205e86183c68f7b229c5c5479b82621c8a37cc7c3173a15dc2ae90a08dc339cc220407d80fa094a352c1f517391a262488b4280fb403c6ab807c8c5b220c85e45bb8cae2c422b4c0b1133915064529050819728740654033806627ec32b832a83bb2e8446a81dc8a7717d4536450594323c7c4f844759596283a1ddc2670e5d0b2e3058d9a858307dc7d842178ae214ea102cb9d03ea15641328256837b2b5444240a38026005c05141b3a01e2ea207fcb4d1451032e6508bc2814710c46ba40938afa32d202cc1b30bde2ed2019c333040a2e7401986cf1c522d945d380a30846105c5d087291f2e3ea420e8fcb1fee31345b18b5f1eae2da402c84e91e6a371c17280b5001628f40658edb01fe34fc44189fb07721cb486a8e210fb6295c04984cd158e33e40c381850e76394c80d8cef037a2e8444181671b8e34fc1dc90d513f61cb476d89031e6a1ca47cb8fdb0b76085c59c8b2d1dda327c7f78f590f7a217a10bcc4f0582262c4c08d9b0d4a17f20decd55042e33d423a88ed037a3dba10bc2e5016a0ee486a8e210fb6406c67789031c522e747918e5f10be32e47f78d6b1ad23bb437086150595024e0498b65174e028c20b8ba101fe27ec626841d01de11b410b9035143224d439242cb890a1da2160c9031e46223c82f421793f618446cd81751432128207fc0cb040a2e745b4803305b2015c5b28ba703ea028c20b8431085e107402c853b0856355c3bb8097010208342868b7d0e8e367c201826511e6133425d80ef0582333c08183ef042e03fa160c74d012600141418fdb01e618b41ff8cfe8127220c049421787fe3992065cb65174e028c20b8c4d16c62d7c06589f7040a2e740198b65174e07d40518417174231345b18b5f08561ddc14a80971ae2286447682c1042d032e27186110c16085c4ef80ca858305cc4dc8768822f21ec380875c81df2e8437e8aa51039024e3998f92806708146a980e707f202d42748b691b8e435471087db173a1b3c714800b147a2e645b28ba70146108c20b8ba10e523e5c7d48431085e10747e58ff7189a3d5c02c8f35120603bc76d8a57006608146a980e707f202d42748b691b8e435471087db173a1b3c714800b147a028c20e8b65174e105c21180ef1db6295c5cc8fdb143a07d45d08431085e3f2c7fb8c4d16c62d7c7ab80590a760eec729901b19de045c2668ac719f223cc04f838307020e141c3837f0e96024c20182ab206a301c04c8d9f0952156416d41179aa6039c6e390d517323ea408b8129025a3df208bcedb12063cd45d087291f2e10742a085ad05822ce46678eed075623da019cd3f2192220c78b8cc919723edc0eb83ad19de00cc67c8185013e394c7f7907308ea23b40de40339db6108c7ed89031e6a2e740fa86cf1c52105c5d087291f2e3ea4218841d103a150437e87010a1a)) (q (ReplayFast.packedGroup 6 0xa7c2769091173e008c5d0829b214a40845d741a397422a940978129168a28dc66383c303462e948698cc29a7334e4476802317422a94276829f052e2e9c56e870d1eba3aa451d85231e3e42945cf4d3991da008c5d081212132286469c8f5ea21b220c5cd4f5f8e1a397a69cc0f1023e13b40118ba1053e0a5c32c8b530a462e7c4fd8db51a7221847af4c1d92063072848cba70abe148a379c7090de52ebe8488b9a8c3f231c13844ed851e0a5c0118ba509da2ebc32c8ba1083a108c5cc88a70c3d3f1e13887031ce531467a283db1e8d2ebe5d38b65174e13b45cc8e831a6e2e6c2ba87bc89db2e9420e8659017a02ec3bb8ba716ca270459d87e31a390ba627682e8957b2e7c046854304b929565c58b9a93832e9c3f08b3a8c3f1ac45cc8a1d175a2c4c56e861f13822e724bac97518a2263a4e0cadd076e23b482b46e389d233e2289c41d167512a645386b088373e5c71481d71e6a0eb452a4419916a1b3c45b40cf975e2e62011cfc700462e9c20b8ba480bb0984254404d93823d1a011c6590046017402680bb17322d9450e8ce513d62bac37140239f8e10645b28fc70cb2287452180cf13d6244c5758023174910665cc80bd0a262e92011c4190836144c55e80231a0a2e7a11dc13704753f1e14f829b052e1964886891322322e6405d911b16ca21844318857174a0ccc609911f09562b7c6ee8ba7060e148c29e8b5314322fb47e38b5309562b7c6ee88d90abe11346158c19132e3dfc1414fc791da2cdc548871b1f8d447e5cf89fb1edd4476841870d1cbe265a88dd10d1226196450c89e4a233443488c4f338bbe3cca88cd11906662e9288cc9132139445e56f84b293ff13044ff4547898213a425b43e1973e151c1f083caa22b0d7c1fa911284ff123c13f511386b6172c4798694a223100c77f510f8922318a886c29f05363762885c6090cb944265a98b490a5537666ec8ba4954f14f41a68307154e112a883c8ed169a2b6454d4d7b9d4635ea882cb99114e198c1db427781e2046c13acf1f143225320d5c1ab035e1fca04ec09d04ee027413a8fa484ef3e9413b8272981b303431c502797420c1481351038ec60d1c0b482829f572f3c7d551018e02425a31dc3330c7543fe4898c8289ab130426a50fd9aa610ac69f50fb95d625ba87cc57d16d2198c5b850f78cb2279287ac90f0a3543ce06e8526a1e32e842088479088d21065d284c110810b3e26282cea1df2e6c2e48a109cfb155429f86b680ff265c220807f0fbe2bac1398dfd1cf917463d085d10f2926f647289bd135d43b62e987a108b1420e55a9082a1d72e9449c8b90a1d307dc1048b8ca1cf2e9c5a98b510a5608245ce50e58c4626e44d84723974a24e431c40b996a223b45494055817200dc02a46b583ea1c8a251c62b16a2128a2bccba70aba2e9c2bc82090a550ade5cc862b143a229433186b4855b0ab415b50e184e2239c4e950df973a1c444518bd10bdd43564ad800317b1434e2668adf0965434623688e11cb5433e5a98b490a45432e1418bd1106207f4837456f973a15bc3118b510e2e30ac60282831626239454e50c989222cea4e4c08d139117b65d382f90bd93e9626d84e71761343e0ec87ea8cd32d943344761973222ac16887610cc919a6334811b01e2347209ec94d12b204f41c38fa498c72d146878c6312c141d61bd837901e53d3683a8f4ca18f2e646038621032e1632862c41d146e12445d08eb30e3d308e5d38c230a51031e0638d3ea17711ac7b1509f8db630b284bcb9b082a1d5a830c8a30d15416e5a98b510ce62e72728c9db1bfa394266ccba5067e336281fcba500662e6a252c5df15ba12923f3c2d900ae0742279c55f0fcd123e2e5869a84cb099424784f28c33181430c86b29e330ee47454cb999722e6a23fcba11d5a302c23f4ed9a0b62e9a716c733063e3a6c76c4c4b9c5a0c241ab48358d9e20d45ce49799732193450e85b482f3065c0bc83a292330ccc78c45918132164248bc0b505ca371a0f5cb9b0f4a07aa0c8cb9b0e76064225ec3330979234648b88d11232312a4bbd09f174d1f9e3f38ba682cf059c5cd463f92ee25e2164c2a3059116be2d7863e80ab004402a468982361a222d9c5b3173d2afe55f8ba69aeb35d45d24fd7826a42ea7ead03f17313a164988e849cf339e45cd4caf96ca32ba4d1c203134539ce51c8e7280b306a402c40a381462e9223fc47f17411ef632587bc8a6b14d45d3442da1a22e620a6c42d029937b684b8ba68ea31d445cf4d819fae2e7a44acadb1fa917c60998dec8a472e9c2f88522903736045ce45f98bf22e9a106c39d0419118639e84608bdf2e742f7881a8d5f22ac35743af88360eba1d1c3a3173111d644a847483e707cc8304bd997b23d126f9d0d51735343e6f98ba696132e9c5a28b0890f322ac452888a8d871b0c43c4b0f85b2343c5874be396260a0c4728c548c07180c5f150bd83ee155457d8524a167189c59450af89820b82855c4c117e50fc61f88f4b1e9a240c79288f4a123220c7bb508d9916116264fcadb193d097612e8b9e8f770f6c3dd508991063422843c09f0cdd329e6538282990b2d4464250738556256a82fc6fd058d341e64583208fcf2d146838c7b12c11f6680787e70fb141766508282a0a3339c31c504b81ba149a35bc6b7174d410e5a289aea043) (q (ReplayFast.packedGroup 6 0xa0c20d90291972331c6aa45219fee2e9c7e58ba51742244c8108911095a131c2d18b530a42148c0b38b9e8b4725cc7778d3f07720fe405a800b1b8e37cc7108a350fb6295c53384db09ce2b7c5ce8ba1152226943d7882d033e11b42ac895b05063c947f590290bea331c20d8d551971057e56f8b7f12ae057c2908c88833f2e6c2e1819f04e205b47c4869a80132e945b28e830b46279419d910d140627d42559021121e2f1c56f8575173634345a28b1718f629746098b131b2a170c429875500121c62341c297053e13b402c802317423c540928521182917be48785748a432d4c87385230aaa211c5cf41658cb2008c5d080591732287414d829f09da12ac56f8ba503ae13a429088ed0bde05944888683218a2d1428a83c28d0719640118ba100b22e6450e829b053e13b42558adf174a075c274828f052e068c5ce852111da17bc0b2890f122240843418b9b11da2e6450e852316a6330c0e48a9b04e2105437b86d317c2211435946d38a462d4c5cc8a1d0a291a0e5cf846d0d0505965cc85d50d66253c429884502ca05ac66f46b3973204b42ea9103129d17be5cc86590d662e940eb829b053e13b425584e917322874147829703462e7429088ed16fe175456f8f6b00b2008c5d085ef0a462e7c23686828d672d945214683943a3f6c6e885fd1626435a2f7cb9911da28745a98c888a432e9427084aa850f2e6450e88a7213a0edc2ef8911121e189c7ea84a504e1075e2908ddb122e068c7148b9d00b213b40118ba1053e0a6c14b82870bde02cc05e80bb1a7e0ee41fc8de31d3a38843ed81d7174e42442af8b9f0a5627ec2aa87b31efd075e5d383b91bb60fe46f18e9d122e002c7108a350d66148c79a855d0ab22d4c5d087291f523d5c7fb8fcb1f2e075c2918b531efe11b43d741d79e4a1a0c5cd8ba109562b7c39987010da62e8438089270e6621f42558adf1e6a1ca47d48ddb122e002c1dc83f91bc63a747108a351f962e947cb872109b22b3c26684c71b8e3dfc7458cbb1db63fac4ad81d714ae0eb4677885f0832355450e88ed0a2a072484746d3943223b472f87af182a1b4c8108f7f058e0a0c3b381cc8d07384c77686cf0a860eb41e48b9b1efe3a2c441895b116622dc6e1885f1db62b3458d45ef8a422e9c0d18b9d00b213b40118ba1053e0a5c2f790910abe14ac2aa8e0b1ef917be14d829f09da12ac56f86591732229c3588521174e2e940d18b9d00b2008c5d082970d06148c5a98a1d175a0a0c58988e50bde31540e4871b14722ca4145903b0e4213345cd88830b7a425c06e89cd17511a0e0118ba100b219645cc88a70d621484276829f0d052c6e2e48e57209608d2369d08b19111ace5d08b9f13f62e6c7bf873308da1ecc3b4855516722cb4599808f0c22439c11a8283206a382406e81c51d02292c1634683973228745d6828311ca2e7c705846d0aaa439c4d74599924e2e6a290cb650cb22e6c369829f09da2e9432c833b1736068c02c802317423dfc441829b1d3e3b7c2558adf173a0a5c14784df06463a0c50c890f13d615d44fa8a0309e62e2c44d8521173620b43b282c719be1bdc34186b31e3d14861ee8f1f0c060a0c290809904a114864708b9b0d661a0c2cc8cdf039a1e8c29046d38da62e2c3f187e10cb23472369cb4500462e8451b80591efe214444d88a91a1a2c6c3698f150505148629089b09857318c5d34c199b3a2e720d1ca1903462e7c60c80b313f60164276802317420a7c14b86591b9a218c42581670f6615548848be8983319645dd41a3974a19640d18d39052e0a7c27690cf00b20a6c6158ba70a46032c05e8db3080a0cdc255845f16011c1e5008e668347286414b829f09da433c0d180590536196474f8c190c52180c38389131dbe2e6c4418f9309860a0a383ce9f0e0d306614e8f1f1d3e1c1e14d829f09da34e47b88a190e0e0a5c86781a300b212ac46c8adf114630645f68c751b953dc65d28d3909be0a7c276829b09553d7e60a82829bc32b7c2748a9311ca2dbc7b84d39804633c45d042b7973218ac45282b698b7057c4ab470798561c1a065cb99114a18ac0654c2b8cb22d946f08b9a982728dc814480f8c5628742614707852e0a7c2769091219e008c5d0829b0e0e2b7c255470791da2864548880f134919e61418bd10c46207a338c721174a304c5c842b7856e28740ca905c8bdf2a8c4728d391d5106b633c86710ed1068e3ea87d710c219640d840598cb2068c5ce8a1900b221846d789e480b30a7c276802317420a6c32c8707052e068c5ce829f09da17bc5cf90cf174a0a6c431885710962d941038ba70c562e6405e80591756101425588d91ebd01665ce80590e1e06b486980b88e0f28644f29021175d17be50c8ba503462e74276802317420a7c14d865909562b7c2f78dcd10c6215c32789fb18563dbc2708f1f0e0e41222f7c8611b5e27920d6cb9d0e1e17bc0d68c5a9ebf2b7c6154d3995be12aa663cadf09d2330e51d90988347008c5d084ed053e068c2aa8f5f198619646638d391749331e276802317420a7c14d8cc6a133286447681c916523c7c7b54c7b98f60f0a7afc8ed154a1c3456e8f5f0b62439a69ccb650675068e276802317420a7c14d86590346330c5b28ba50676331a0d1c4ed00460a7c14d81a31a71331e76f8bae8bd328642f44cc3852e) (ReplayFast.packedGroup 6 0x21945d2413b973a44c452b87191c4204ec5b2912c82772e9c09d8ba49be7387c51a858b14ae351438c913f1ca62e946f98d5322720b946e3513f974e2d946f24df381ce37cc6e3413b96ba04ea89ec0e707f144b689680e71aaa1f3c3de512d9be6371a432d13d10ca43045d38b65225921968968865177544f67b882e51b8d44b643d87330cae414a5aec185054e15f40048b5c9d171ccc7458b651bc93a2e5d38dcb1732355489e80e71c423a2c896413b9ee244f409d83f8a25b38747024e35a276384c71a912d054e2a545d38ba50afa44f46a980e700120fe47648f70a27b43047b88dc705c92a563e1887b16ca195c54a513b9ca6162c8988e931c251c665ce8e290d9e1c6289cd0c11ee22e6a89bcb9f03aa26d44ca513590f61f0c32b8a94a2670c0c47951319c522e7400586cf147938d60058e21146930ee7108e35187544be22780d8a25b389c5ce800b147a28d44148e131c3d44ae4769042a2533f6c48a4c6580662e6a020c04104e502767818f0507260e3c04e44a58e7a229c25246418c823192506ca0d1ca130ce6198b9aa24f2e842078f0908a21112240c481088936f656e8dbc9347004c4d151258e260c9a348c1590d2134ce2608e751a65448e66f815908b144863998b9a87bb1c4c1ee4f8783ea430a71bca630ead090e44d82429913316c64443ff95ba3a1c18f828285e32af412942e985e2289c71b42df85be0ffc174442188422cda632cf8718c935be1838d6e920332f4817890110fd386647f8e18a23f2b7484a511b8a8614fc5cf88cd174144667308b6908c9021e00f8019054e1d2c04381ef047944365cc80b305a6398a86bcba7213310145d5508f922627b209fcb07096a2db456f8c04825704ac09f84311399422e50e87248b8f2e6c645873310f6323414185c7099241fe3ac80dd099a110280fc66310bd1d5e021875690e3407c5d3486f90de31344384f4d9e4a23fc7a65073890a20dc2364c5b98b62532828c41d095540c62e48dfc963f2e743e188a5163d282e5058f0a808300d402080f6a0332e9c29f841103ea223a07ecb990166113c07e4fab84e21bd47d54f0d974a15f48284ecd8a8613ac73084230a5d3ac62be88d691933c2c7868f3111910f661ec82729953023403d4b8fa0322e7a2a9cb9f07e6154a45ccb9f2032403a12eceb104b902de5d280b7171d092e5cc8a1d05dd0926311858f13522d04241866c848b40c46f942438496092412282430f3e221445c4a0796a23b324b1cb4512c525467cb8f9d19522da4503491b9236248c4a84547866606142a350378c1e138a6d1c6571b4534c681b8b9898fb195c698447d974e11f463e8df0873f1f84453839e98a73a1c6298dbca0cb08343bb505d89d200cc7b38405173d02ee5cd811d01e22b342e09096812302ec048504196a62d142914581865a16041ba49779ad635a465e86d9155120c641882671739121e7e58ba5174e07d47fb84872082105c4bb504b974e2da40fa909108462e9222ec45d1115407e211909081ff2b644568b6301fd28a64538b63169a2b6c514477f973a157c3bf501987e62af27fdc5df115e36727c4c1f914091af62ef86bc9ee3376c49389749e87351480d4f1b8cae3e2a78cc4c50649301e4dc8c069df72da44f544eb8a52309427544dd8132158226bc4d709ba2ec2776c019003e38e2774c5750f793b5e38d8b5315213afe7748ba49d3b23ac4e94e59a0e62f6272bcb9b0b7a337a725c8ed15ba3a62026c04d1e8934ee4768d3a95fb2e7c1ce8afc94cb14fc208852a94c329845328f311df534066808b989c571c4447e4e1196a241fc33c4dfb944223a478f894c9b972b7471543e787720f9a663ccc71329367631586bd944a1af269cc3091329343643e861516723f5a663c3091c21326e5a982ec98f7195c80c4c758cae3afa5bac657143227a245fccef14ce3bec2fa88be966732f4817901f10fd25d66f18df68597406c0fe8e52846725d45d0422193f6194416541e1846607841108bb293a30cdc4e84b1b883a108c62a46bb811a08e483786ba959f28dc59d4a9591462dd252ec3391add290e5a985111dad09566cf825491bb2d4c704879d08b1178e3f585e2916f39645d0485f914e1a2a42ac3890e95214e42a885713c914867a28f471b0e3ca44e58520908f286447389a4908b3c6c794475591ba231c4e9474993f63dba2fbc7a10bed1c6671a8e4a8def40bc7a146d38e1637ea34ecf191ff51a0e5d3820921210bbe5cc88af05dd19f639987488ce319f461845a39a9a2e6a290caa91e1513b670986cf0f69075e09281d689b7185434e441b92260ccc66a434793f227cc2ce429b95d627aa14bcb131539075e0948c9a8347107438d845d1529067e5cc83470b1a026443c4165954a1c342d840c197322c4c060906482bf02643fa40598a463a545cf400991da286414d829f09da075c5d284ab09c20a5c14f84ed0346075c0b286590536008c5d080b30ce21a0c0048f57174a01641478707221a3b6c0af890f0a42218c32c816501660a5c14d829f09da068c5ce81d70ce21c1c76d8ba5221a136c2738adf00462e843418009174e3fdc02c89731dde34fc1dc83f9016a002c7ab8fcb13ca3734489902112222e7c79284ad1b8e148c2638df316a6156471087db152226947f58a3514ae299c2fa819f12b6)))) (q (q (ReplayFast.packedGroup 6 0x3d5c88780991f9628dc7fb8ba7083a376c48b8a35143218a480686271c521c642af90910d9e140c6aa901b0a5601645cf8f231f2e378c1e48edb1206386c76e8cef1c6217d475c8ee31dee38345378db11e6a3cf47a78dd51a9625446d48f4b1e723ca47858f031e0a0e4c1cb8399071e18dc16e874c888f04e45d28a37174e2a1453f81fd20762a1c5418c791652111c5d3857d084642445cf8d3b0afa286414a84230132189c314861d17320b4c6dd8a970efe09442358c0d173636f46058bbc8ba302645d38629173a07d454b416f8d16443c2e8816d02de05c404c8a37174e2e6c5c2870110f61fdc88785d102de1a2c74f80f114722e6c86d8a370f1e412c5ce47f7973e2ce421f8cd28f1f443c31485d08d171a2c88786290ba11a2e51b8ba7174a15f48878157013210745ce855f05a6082412b82270a55174609c8a8514fe40ec5944437974a13847b3418f80ae1e3a09cc139173e10dc5ce8ba5221e28ec51c8b9b006618a488f413990f228dc0c7841d221e10dc5ce8ba70c522ca41458ba509be2a1c53f8a39175204e45258a5117362e941998f67181a220c451904d212d04e651b818f174e10748878437173a18a4594828b17522e945cd80170026188c26f8a87150628ec53f8a3918f20ccc7b38f19181a3c342e881391106228c1418d430b423634345879716c62d7c3fb87a3224a120c4de859c90f3443c21b8b9d146e2e9c3148b2905160c5c8074437831e2e9451b8ba7086e07d44384437946e2e9c0fa818f174a137c20e8879181a2e7c5cd8a87188236f48878c5d16521874314841d031e28dc5cd8b9f174a137c43c8c41096a2e9c2af852b086e15548668c0d01322a1c53f8c79188622dc46a828319160c7c39788ab04ce095a62ec41d031e2e6c5cf8ba509be21e462090cd181a2a1c5418a7f0ba204e423687ae98872e6c5cf8a830dfa11b43d74c4198ca2e925e3c16d0e0521e61998ba48f63220c345418f831e28e451d8d4316d206c20c7ca37174e2e94887857d02e22da40c7862d17351ab64db87a70f61063e62e910f02e228e451d8a37174e2e942be8d4316d22dc45cd4157950a2a0c5cc815703922ca20abcb99150a28ec53f887914fe2a1c5cc8157146e063c51c8a3b221e1ab243cca210b9d1e5639f8c428d5b2e945d3828b01e2198404c8b9b082a310c0198b9f062e18ac5ce855f0416054443c88831969063e5cc910f188229fc5428ba517323a6451b8ba7150e28ec20e85cf031e0ccc3ca418f94fe28ec5428b990b9e2e9474c910f150e28dc20e86ad031d1e5600b8013174a421c6068c428d5b2e94199828b174a2e9c6068b9b188641746f6862b1739173e0788f1f1ed1063e53f8a85174a3a641458a37174e2a1c541841d04a60cdc6068c43198640fc18b8b9e82af28e451d8661221e28dc5428a87150629fc63c841d02ae2a1454181c882af2ca40c78ba7174a15f4489815702aa2f1c3c7879519262e6c35687a1173a1e743418fdd173d063e5d28e99174e15f450e8f6b0c562e743418b9f0d4e27b425583331456063c5cd8abb0b9e18fa7eecc151c1117065cd8acd0b8104e65cd8fdd0272212274cc4df14423a62409c85710c2204a89cc4051d99045e08b8b9a92432484645513188da26a2896ce1d0fb509ae166826b012a095a893cba70afa1a0a892c2b5138e270c1414ecd8abe07d4766510f950634ea877c89321dd44061f38ffc9be72da44f245c18b8237ca87dca1913c9439e418872e9c77194471d50e19c4e3ff2858cb9d1146204a6a8c0990c4e18a45cc8b9d05a608244454c0b84ce1bf46a84447973a18a469d4443888e302c2214fef973a38a43678f119c62391a739cb990cc639ca073c0e71bee37e45fb907a9bc744f46f18df91ee2372483d4f0f9736371c49390b090cb28cc43242eb9972387451a87db05d5378626f8de09c1b3c447064e0f9e22383a535cf1114d5370e7878e0e94c3370c5304efd9b863bf2677ccef14c139266778efc875b39241d64e1f9c923fba48bc9171c3d388648b8e208017245c00540b5816a387a70ec0b51c4132e605a800a912332e444848b3997222ca42eccb91c390ee61dc885c87f30ee41fc40e781ce2172468c4cd15be12d23aad127174916be3aa8270883316bc20c42cf859e2e8213cc8d1173506260c482789f57443c5d347c58f8a3eaa6fdc1231bf51ace09486b2a19343245d349ff881e27fa84ac7d70faa425285dd0bb1749437e5b490faa1a33c7c8704f658f96437a6f2cb651bc921de399889b10ee21ca7a1ca47224904ae0c0812a9ddb2da449e4acf803a3bb2532cacf174d18ee5328ba680bb01745ce45498c762e92132c54904c9318e09a90d08ec32d14873433585ae1d8202ac33500a91f766318ba68d131f7434446a98d522e62799c0bd067206347b244eb89d62e9a379ca3b0de5072650e81c89c6b38d409d8edb189a28644848a0113d93a2e04c8d3a9af71d8c6bd4e739e662e6271ac65702763b6c50c89e89217242c7394cb1921232c26f9cb9b10f6440224eca37093930ee6f18bb51bed2a5620e8b0690cb28d443241fb866e07ea175d01b05d521967a182ea82772e6c09d8916873f1ef4399839f0fc6388a09dc00b1be6384c89d813b2276384c71a8a5710ca384c89d8e35174a295c7458b5d152a2e9a432ce271876) (ReplayFast.packedGroup 6 0x283c76d8cef174200a420b8f99004a00ac29f81bb04922e740fa84f5114e355483d83991dc63bf462c875516d22d945af8fcb1fee0f042d2852b1e463cd47d48b53150e240c5368f3d1e9e0ef47ab8dd51a962f745568d490f5d1d5649e81ba8083018402044f580522e8420b81bb04922e740fa853f031a2e6c0c3802b0e822e842608ecf16d22d94784852b15be2d4c27a43c18782341227ac31f1d0e0e9623687ae849306ec0c68b9b030e00a4015874111463b3c5cd88a3174214fc260841716d22d946268f09027e2b7c6b982491736228c0fb87b0849314ac5a9846d0f5d06ee5d080290982105c0c68187173600ac1458741173e220c1838f010cae06ec4518da30e2e1ec423b8b5f16c63c243aa8c871b2e2b7c5a987970b422acc47587a30492322a0ddc18d1736061c6e382e51ee2376c0158a0f004a2e845cf8d191a7e0f9c1cc8e531c3a296c80d8edb1dc63bf42608029082e14fc6f7830718123c040648f6d0cae34145758f57001628d41e48cef1e4a17d47cc892705162e747148f3509ea384c8428ff7074a13d47098029173e2e840c6802b141e009432b8d0515d60c1c20b84c1030e2e6c1458741114e39342bf8f531e121d5456f81bb21150e966aa8643118238345058f3d1e5229dc5688f391b62375442d8b691a8e1d541d2485b93ce243c7d144f580522e7c5ce8ba11e6a06345cd81871b8e0b947b88ddb0056283c0128d191a7e0f9c1cc8e531c3a296c80d8edb1dc63bf420b84c11eae002c51a83c919de3c942fa83071106341429f8f99124e1d0440b88c11c1a282c79e8f2914ee2b4479c8db11baa216c27a86e50afe351c3aa8ff70749216e0148ba1082e283c260802b1eae3c940c68e53030e2e6c4938dc71bb600945cf8d191a7e0f9c40b8edb05ca3dc41cc8ee31182282c7948b9d1e6a387452d901b1dfa383479e8ad11baa3e640058a35079233bc2fa8a771b621b3c714853f1bde0c1c6048f0101923db46aa832f1a1636a442d8b6916ca1d547e590a690b735540c68b9b05161d04316885b168e15d242dc0251742283c0158b9f0052105c2608b9d031a34647cc8f571736061c6e382e51ee2376c69f83e70732394c70e8a5b20363b6c7718efd1e4a249c40b88c11c1a002c51a83c919de17d479a8f3d14ee36c45058f290d9e14fc6f7830718123c040648f6d1c520cbc7fb8fcb19590e967e583a5202a2b9240bcb9d1c521b3c42d46dd8a7e205a36dc6db0c621b746164a5b8fb635147498e12947f241c83b49f18d9e35e21ccc927200a0e624e1cb530a050936513824c91d32b543cb47a9938616721ccc9271ca60e6474987a91c52232e71886af8d9e3ae21ccce13073115b66858da8805306345cd8ba716ca1d043168b9b031a2e9c5b287411da213d47e98029004e009414581f70aea1f8c3f0856d147e232c30388e913e228fc35749f1968a296c2fc46af921e2e645b286571d9e3a9c45586af00c2211c50c90d116a627c418481490806356a52dca5b18a9232e5d3828b0ada15d448788cb031a2e9c5b287411da213d45cd828b0fc615b42ba87e10052009c012802b121e2e9c51f8b650cae3b3c454889b1ada289c5ea89f11406239c868859306120d744b88b3d162d35b645580f30b212c5e58b85f88adb2e9c1458575004a00ac2b68dd717422e9c5b28b9f1a0a2bac32b832a8adb195c7688ba70e8206342b688ab16ca13d401480271ada03cc2c84ed191062e6a656cf991742342c47f8da91ea23e746564b3b883a2cea492c11d024234141ab8ba106122ca468f41bf91d2316a0ddc8a71da21d040dd8a1d037e41047758c15124a2e6a768c1f721d22e6c441901e9d3343b448a4e4d8cc623e2655c08d19550d2e1a58b9c8bff17fc5cf4e499156228c12b44db9dc63922127c87d09b5063e2f0818e849b093412780f29c332da44f24ccb99962e6a6fcc7331fc9332e43d8cca9bef08446734dd7921e27ec32b8dd69bc70f9c7fe8f131dde1f1c4bb832e9b1b003c1058126990b28946424cb1940232c26bdcee5118127fe19c818713fd2d1e32b812102462d9468e4589968e1622685ce191e99330e5b489e499272bac4f64aed914a3932465c8cb15d931e65ce8fcf1a552ade55b828298bb2e642ef8d7b1a012b067dd8ac11f79316685b8a8514d5310e1dc8f711b91104e5d08253082604c42db4c41924e41ec7fe4c0d84c23b42605cddb1bc52fde5da8ffc950f41dc7068a859e623bda02ac05504a52a0e2608eff18122bac812435b89820d6a53fc37f2265294656f8bf286b70dfc181835a9497229c39989248097063402549bd881e137c19990aa916f2e843808b35159622da40cc8190f0a20524d3c0dd0e022e8429e82b892a323844d348d5807a09ca3bdc11f02421f8c1a8439187221dea42ac26303ca215243ccba1081e11123fbca9321063dca1dcc3b91bee37e45fb83e68d532e6406c864b0d8e1aa2294c555164614a23c7c7c31a151dfe50c8c888d172d4c2af8a9a8c6f316449245d18cae3af2223c5590aba32ca1ccd03d1d72387c1c7c6cf21c1055e3108f2e80b32e9451b8ba700b22da42be8a391476350c09c910f150a29fc81d8b2902e2251c4418b9a80b304e45428a7f00b240ec594405982ae443c51b8ba70ba201640fa900c80b3111c729816f1c2628cc09c8eef02ae)) (q (ReplayFast.packedGroup 6 0x1ba4377870910de2d7c4558d0f1dbe1d745f0821512ca3ec20cfc4ab1d7e14742868f6b1bf6243c69b8ad312aa34a45af868103c62e040678f73033d3dae20a8271212e21bc377867b11563daa7c7c681019d1ce620a8271212e1bbc33d8f6a8c931ce448886489ee709040d14f6b905a0e8a687c71b17321474286829f1a1e067a7b4c3f3163a233c655496592ca09048144f5980ca328c5ce86571b8e0b947d48fcb10f62864777883f1fee2e9c3948edb1eae3d645cf8f23167218544fd8903163a1d242f88993211e24444dd8f631da63e5c61390c11552394c79a817701ce217c6aa4f59973a0b64215883f174e24941068f59013e0e6c2a18bfc9eb32e744768a19107e2e9c7ac839b080a082c0a589cd2082269404c822504b53d665d3854317f9328e32b88ed143220fc5d38d7f085a353478f842b16fe1d246af8f67173e09c42028ca3119e32aa7a7c6570e0d375e2ea86c11b3931f67778d551bae378a36dc9fb18f90b7e2ae82de8daf427c36b86da9e9b0c1c52e4953929e31dc4a94d5f8e72357a3dacf0b0f6a282a6c6c4311b193cbe052869e884f403c21382529e5b105443747fb8e021f0c697887b16722c746a68d43203a2dc430687fb13b93c463e18f1097ef2fdc7894f11914a43e2768cb6912123e3a756c70d0cf938f64bb8642989f09c420a8d5e952b313c1678a94962f07d458b4dd78f8e20c41378cda84fb09f42014a859b862a147074ac19ad61b7c6b4498d931a2b045d94da1974214fc6d084ca8f6b35543da4dc99dde307c55b4dc18b9630223dac9770f6936a67728ef7141536865d0853f1d5920c671f88311c790086010801f1d75330e092812912e52ae6099813512e5006e00c801b1d75258e5d38a3712c52ade83b90b5150d0ace1598ab9156d22e65cf8201080a22e263dcbdd217518762ec8fde8c0b18743028cc4977f37547fb8fe8977304bc092895a96f3350c6304b178c1a277421f900295db401c14147fb8ff61fca0aecaed173105660ae815919bd20665ce87c30c46209440c4ae596a218a469d49ff8cce43ea4abc9570f9a1f2c46686571e3e1d224abc0650cae1e244ab48cd8cae01943c48ae5173e01944668ba1107e27fc0fb887117492b965ce87c312ad27fe32b80650f12255e5d28945964a1a7a466c06508222e7c7598ba51ec62b944ff8337041621c2465c61b04e122fe4648f288bd72e745a88b788baf2b7c274895680cb019432b870688fb0824436434b9c52232c5ce429f8942158c4164177a25a0bac80d88be82ab2e8459c88cd189d054e07383b91aa6083469f406582aa21f43c48ba70f9e195c5b2887302a601945d387cf0cae2ee4864406582aa2e9c3e7834b173a1e240aa8ba70bc22e943e7887d0bd6195c5b2887302a605dc148829f174e1f3c23e8b9f060e13045b2865710fa23b48648a650a262d1419d910b06522c343048d2105d201946d0827e869729945d0417790fa1e240aa8ba70f9e195c5b2887302a62e9c5b28a19218a1f720aac34b02aa2da449e4155974a0d2c32b8a190e9205544878ed30f021e2443e81890cae27ec8478f6317422c5c20e817717350d2e5d2878906962e742eb8b690afa31ea2ebc5d710fa1e241a58b9d0f862d445bc8bbf174a06245cf82831de225146618cf11741330e476841709823acc88b877e9387039c87e83b8924b10ac832486d85a20024150483f8f9e2d946c2434b869623b450c8b9f174a195c3c4887d1736269c41f87870eea17743c090851a2227547a984c50b96243c649892506720ccc4368add11da105c29e830713864474644486d9742397c5a98cf4907f28645b48cb510da1cdc3e68f1f198517b641f912486972e7c5d282090bbe2e6456e87810eea1e1c004857d030a23b450c887d0bc22e6c4d38d1113aa13142e5834b12260cdc19c833315ca17b41ce87772082397c5498c89156a3c021a5c8ed1ec612bc583899d1742072c3bb8cf10696397a2f6c57d0bda2e845488b5319e935f65898af086972d4c1a54d1197361dd46884d79a00a3fba120c2411f4135b62e58cfc9ab73c9483b4d0b9e16383a680c65716ca32c2656c2330aaa3f4264dc8b515611ee63dc895a97bb2e7c1f9808309e928fe60f8a3e87c73d141f18f46950f3b8c4a5485b973a3b6c76e8a870d5e3b8a034cb9f060e216c77f90af00d235f2465d005119516ee5b285ba97ab401481e4b839e7a36c47a78dd5090d2d2e53985148f731ee40264b3d982a411a49fce1b1e211a6e0ad869a849f26245528c9b0a2905de32b89fb049e2ce430a887d0e021fcc4768749127e24cc0d38176962f195c4fd824f1672185443e88ed0e9224cc8108b9b022e1c040d587f302ef40d423681770ac12b965b284f692973bf45434945974a252c4a284e91eb2315a34fcba508461a7a127c15b02b2093a568c4e117bd29de45280628d37056434d44b788d612da43ccb83184a12c242dcb9f060e14f41ea47559476370230bca3b169513d65cf83070a7a0f3204ac0091ca501de104807680cb2e6404a81010c2d00fe0328c2680732e7400c8f2c805f00bc01f80f6805b00b401c80f68783229c68040d181a2035411e41e59742079443c42499b920ee20ddc41708463fcc5d0402b88da1372014c18d1736061c6e382e51ee2387452d8ddb001628d4729901b0792) (q (ReplayFast.packedGroup 6 0xd5a02ac07900aa026c5cd8127173a0ccc41f8ba702722e6c0938b9d030a3a4a09cc68516d215f43c74127907e2e9c5cd8033173e0c5c2119127041a027c749816e8137015403c8b9b0066026c5cc8a1d107e2e9c0be8f111199026e5ce8b9b17321ccc41f8ba708462e6c0198b9f224e0ccc04d868516d2393204dc83f174e108c5cd8033173e449c2af8151062e0fcc380887b0cc604e419984e9030e0604052809f041610146f68bdd111e15dc2b8849b196a14cc68188ab113a22b40318ceb04fa0d64479803d00861d5c184827319be2b2c56381db04d2026c55784f9055d01565cd807900aa049c0b787c310f620fc5d3817716d215f46c54177973601e40b78b51085600cc5cf83f30e0221ec19984e9107e2e9c2558ebf0a92417420e89250eee206414a808302ee2a8c6ca8415173e0fcc4678caa82f33c4c4224177995a26220b7cb9b0e6620fc5d384e9173600cc5cf8b9d124a0ccc31c857d16d212c4262820d08561c0443d875d0b0a1dc43d28c610fce350c0a58c1a824f049c0c28e931735049e02a842b00f22e6c0198b9f107e2e9c0c084050e760fcc380887b06662e74492820d013e0bec5808127173600cc5cf83f3107e2e9c5ce820d013e0bec00081850e7621ec5b4849b1232337c2c2877116f1049e1998b9b09d243343ab836506a901565cd883f174e2e6450e80551e22255c0be4055973a2e643318079173600cc5cf887b066613a441f8ba7024e344c8828f5b0afa2e4400480991ece10bc1718054824f2e6c476812717322874380887b00f20ccc274883f174e2da44ab84ab1d7e107439987f915ba1d745f086210ed606ea093c16f1732320c5cc80ff11da02945ce818517361cec3318a1d10f601e419984e916d22d7c03281c70ff2217c56e81c3202e02640fb888b20ae2d4c20e81270ed6397a0b7cb9b030a2e64331887b1222243c769885e824f2aec08b407997362864725883f174e01e45b481270f961f340b78b9f0f862e740bb820d05b210ac1f98ed3119e067a0bbcf1f16d2320c5cc416f9e3e424c0d8412782f220fc5d380790afa05dc7888b69143234bc6a68127173e0fcc0c48b9913fe09c40b788ed13a60c2487b8b510cda269404c8215049d0bc66618e58849f10ac000825306122e7c1f987d9223602340958427079608ac1f283df0f1908565cf80831ae20e7428083cc83132d4478f86291a7505de0bc8127107e2e9c03c8189184a2e7c43d8b69173a2c3c215820d02ed062641f8ba710f615f480f8b9882ef2e742af81771d9905e6093883f174e01e42be8b691a5e2c743fd8b9d0abe05e45ce8b390e0221ec58b417984e2049c0b787010e6e1c4c377412799e220fc5d3807916d215f4697817919062e642158189173e0fcc4ff887b173a2c3c10682150312048c093421584e2233c0cfcb9f184a32ac2848176831301e40bc8a19202637ca0bcc17900f22da449e417982f22d446a68f1f0c5234ea0bcc90f024f2e7c41f8ba702f22e74106887b00f22da4587842b184a07d40c4814b024e08945e9825b16a63a2a0c4cb9f07e610141784179907e2e9c03c857d16d234bc5cc8663221640720bbc39b173a07d42028b190296089412c4079907e01e40bb81f70f961f343e18f1f173a21c45cf90930e9105de41f8ba700f21a7c39d81870846138421b816f10f623b450c818902ee067c0bc819f143227ec3924179973e0fcc2028c7b0f1225544a6817915b229e45ce8899042a0cdc0d942158e0243343ab898904662cbc59a830912e20d720cfc83f174e1a7c39d81870846138421b88ed1432244c75990cd033e21ec3808be102de23b450c8b390b5a207453e8c14833f2e7c89c8b9d16a2353478f8629134905de43d883f174e1a7c0c2873b17323cbc85f8b9d033e20fc5d3869f10f63cbc5ce873b030e108c270843702de1c044768a191226244475990cd02ee2f845cf84051d8e093a0cfc19f1e2e2e620cfd04b173d05f65cc8663085905de6928b29163a244c7598177160d05e62158ba71ece1014492854317f905de262870110f623b459c8d251fbe3a5c0ee84150dde29ec6038d9480f30194380887b1eb22e64324817922162ca40be80651eb22e64324817919462e747d488ed143220fc5d3819f12260cdc19c8b7f1ece1014235817700f202642b583a310ae1a042a64177907e2e745d384051cf63e5c5cc864902f2442c59486570e0221ec7fb8edb1ca63da420a86e904e221bc37781b3115605da0cfc06519462e7441f8ba716ba20fc5d3887b0e0201946518b9d1eb22e64885819f00ca20fc5d38657042a1f2c3e68f1f1abe3da476942159eb22e6432b887b10bd05f65cf8b390c2a27ec58e8fdf080e1fcc20a86ef0e123d842e1817c82f32e6432b87cb0f9a3b4c78f8d371a52213c7c741779732192413887091652371c6a980e714322e1c5ce82e51f9623b4394842f041605dc54f8ac715a61a2c39c41779e6a2d7c5cc80ff173a28647778f57053e01340bc848512e63c940bb419f97321924594865714320e741cd809f033e0b44104821517321924594865711da286456f8b7f129e37ec78f84150dde1c2414f8d0f03b23b7c5f08fb0842b12ac75f850d0e72243c69488531f1d067e5cc80ff14322e1c32b88ed1652067c50c8b871732195c4768adf16fe253c6fd8f1f082a) (ReplayFast.packedGroup 6 0x2b1c7bb4b2596ca195c1914b1f9bca2e6a1d4cddb1a7e36ac448864107512c5e31086bf0d7922467778e131b5638cc7a28f471b0e23d44e589c515521eac44845999dde384c6d48599102d2c3e7cf884494f33d141d38a7895c3256c5ff4ad1885e339a448c8170f8d116e6ea83f7173a0b4c7e58ba51b561ca42c885f308b609443ae8bf30b02130444885e695473fec64787ea8c8340bc5608e58858b376c69f8dc707ce2e6c4938e131ffa190409682c51aaa19344578dd694f32e6c4ad8e5916aa385a42dc8190e51165e5d28d3f07f2384c05a8a3d1a8a1e3c5cf8a7903ee2a8c5cd8a0f1db6295c4938e1b1bb6371c1f3903d0e662e9c7cc8f251dde3d5c566857d16d215fc7298da30732406c5ce8e29102e216c60f885d1b5231f44068f351e5223fc47a87d90fce2edc7198db11f3a3f2c2cb4acd97420c1c5d384c10842105c5d48339005212b2551ca790fc61f8478f8c6709ed29e65cf8a79174a2e9c5cd873315462da42be862c95472e845d38b9b11060c1c26084210cae2a7c5d08ba7082e41845ce8e7b1fc20e740148ac2953f2e9c20b898b21ae0e740c68ac294f32e945cd8ba114f22e7c183855116d21ccc6f28b9d0c5a0a641448acf0cae2e8426085e90b820cec19487de951f195c2f4833b065242ba53cca7917492a36645875e91a736ac7198d8711a623d253ccb9f173629e44418a3103de2d9432b8ba109820c1c2a885e90b820ca419d8eff215e1b844cb8dd901920a1471c4a7d9e3e1dfa53ccb9b1bca2e7253bc71715ba177c457854a94eb211c13844fd95ba1c5c27e4a7196922b74476871709222a72320cf130c8235744078d548c83384c78986f70c8128fe79a87d91e721f9c42a4a3d87f2310a3e2cd630f89117671087da88b7116c22e4a35870a3be2519c5e70b01062647081888a6f147413842ad8a6e0ab2517cba5097631aa21cc43d0871210e50e884291332d4444c4a2d86360a0a13ecdc7077106be0d78c7284db09b413e4a15a25a30ea232c70908c92496440892494233ff45da48919f2e2242492c6ef13a51eee7a287bb1e8d10e621c88f292472e942be8ba511f7061434f48cd8a7a101461148bb936a16a244cc8ed14324392405cdc310162a12406d0b718b2202e47d8dac8c6742b414145d78dd2160205dcb9f060e0fcc05d446586ea3ecc49240699f32233202ac06900aa2e9c5b2846480ab01a402a8b691279165e7cc8597174101560348a1900aa2e845d284171d6627ec3924449901620344d240a58a7a22ea044c7d91b623ce43f38dd51e422b8c4de87091f7a0dd455a86e921aa2262034cb9b00d201540528b9f16ca2e843e78b0d060e0fcc50c8ba50b82130432b89970dc20cec8578d2101120f2c64b912a849f130422440a59a0201a602a8ba1173e2e9450885d709823d340528ba707e618cc5b48b9f1742105c29e8def0982287433190ff1c3234dc0348d2112223b4c28b8509080a43e40a5824e8c672e9c5cf8ba1082e13041838b371fc1029650e8ba7082e2e743e180a5114a3c4450f84ab1bb22b7c48988ed186e316c58f85eb172e281a2ebca1100aa2e845cf8ba70a7a2e9420b8909124628543318a1d0c660e741cd809f1c3223b42eb4a159a8e320a491cb9d121723b464247fb9f861c2448545978ff60bcc45e86e90b2e0dd2485cb691f96242a2ebc9230bae12aa508cb99174e01545d08ba5082e2e7c50884c1060e10ac59b8404942301542a98ba093a71ba419649bd8fb23ce46d887e712ad25c679c8cc31ff125960738dc692af2b246ea8c5e92ab195c65848cd9f3a233249cca6d17fe36c45df490b92160cb2317ca2518de18ba448c8911179249662486e8921722f437448cd9f322e843fd82f3117a1ba419685978b2e22b657188190b363ea244ccdab117a3e7417948919f8621e67ce87fa90bb3bbc53390b519dd21566d88dd515923c843ae8fc3065a22f42f343d39e960f4a427ca151f8117ce2f98ae0908b17cc7da48199a962b823fdcd4b1f691f9e79f8f508fb33cf453847b99e7a3d423dbca3314791e3e65c8a348017002c51a476b946628d23aecff514591ce67fa8a2e8bcf3fd42f347099fee28b2377cff7145d1ba67fb85e68d5b2d945d341bb883a06ea353ce9d04e11a2642a8ba0828f04940a3465994ea2d2a0d9c1b3174d194e56f88788c9326cc356409d80360272167c4c1059d01de03b8b9c8b9f2b445d245c1882e2cea1e0c3c1173115366558b9e8a9303c42e0451d8236173a280c1211bf50cfe3298d5e80970cfc025442188422e82135c26b1739110e2218ba089f330845d244f3937a2e92095c201025510b61d18890884f1d0482843e1825a318a1efc11f0d110f3651f8dc887470ee442e4365951a2a3c35342af8306313a134c0810f19093e4558a76842b17d453741db92b61edc3dc419f96ca13ca0c4ca2512a9051e099814682ef198c32c8e628273198c4528b708177100c659808907c1015602a8b9b10f61c0409c873318661dc45cd887b0e0202ec2c2890b1da605be6a18b7682732e9402a8b9b10f61c0405d8acd189a2d945b48ba714221ccc688804318661e943b881390b0a242c1388ed31ea60a548068b25024e2e9427480570fce052c8758939085e359209cca190a15049e5cc8a1d1ce1015602a8ba48137131425840798086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17345d343ad9bb626f2179cb9d05a607bc00e801f18322fac63c41dd9f0a0a0a0cfc19f07d22e6c0ee8df9033e0bcc7bf8733110633c445183ad174e2e94211846d0cae27ec50c83e108ee2fa414190cf1f050ea667888a300b22c741d443bb99e2228c02c83a9a12a15ba0eec19f05e60eb45d38b9d03ea0ea42af8ba507d221c421186730a5615547058b9b1efe220c39985a5127a195c4fd891316be2d8c2f887b319163ddc37e88d1219a01645b581dd0e1a119c1dd8cf28a43052452a43a9833e0fa41d4873317350ea6179872911da2b747d48d3f07f2384c05a8a3d1a8a1e3c70d8fef079221747148e31075a2e9c5ce81f50d9e067c4818eef1bb63cd45d28f5720d6195c4fd8a191c963b6c7e589eb1dba2d7c5b18b9b1b8e3dfc49388830e5a0f9c7fe8ab1101a3b8c77b83a90a8614841d887991f2e24e440587b51e16229c58b87aa87531ca4791869707511eae55c83fe8f332b745d38673082e13045a98c15223a2ef234bcba70ce6294c34541dd97363dfc441831f03ba0a0c3088697032e264a179c2f30e662e6a2d2c6570e910bce0cf83ad174e2e941f48ba1082e14fc17988a31736220c6fc8657143211dc8848add0b33314c5f443e996d224f2179cba5075a2e845ce8f35174e07d420b8f99033e34fc33985a5159a2d4c7918add11da3d5c835893d14321ebc60a89b50f562e6c6e383ff20ce3b6c7d4890307f2384c05a8a3d1a8a1e3c70d8fef079221742fa8a6d1b6238a47188b9d0d9e376c1f38ffd156237245ff8dd51e422b8c4768599102e3ca479c8dab1f3a0bcc7d789251f7e213c7dd83e921061e6447a48319dde406c76e8ab720ee3ae44188cda875b3d540cf438f9c8e0e3c1d64a799c160a0a52acc191d75288e511889494131ccc76749bd9736371c49391008a0b195c4fd850492ab0c0c88e48ff8cae2d945c548919b523ca243bc6310dae30b43088a090d2d1a265d084c1173a103c344840a8cbb182c32e484595ba3242400c7131b791fee72b82708def2b0437b47999dde1f1c63e8c0712e5165e51b8b3c88cb0e6c1ce8ce68787135c25543a99f2e372449c419f974a067c5cc864b050d067e0cf8ba70b2e0ea41e181f519e22e721e1c19f0f32165c1d483c30ff62e6c5b483c30752165c6788fa908c91fee5b48ba711da286432b8b9f0a8613ac5a98e5f0e26386469d8f1f02e2251c4418b9a8f33165c1d48b9f033e2e9c2a185211736067c7e58f57141e3cd47928d3f07f2384c05a8a3d0786394c4328d45203621742fa8e1b0752165c6788e291c622e743678eb91b921f643948fa91bb61fec3cc83e71b8d1fee1e183a90b2e33c47d484648f333b6c2cc8f291e721f9c4488dd51f660fdc57187fa88cb220c6898d55173e195c50c89e512260cac4fa8a031a9e1ccc4938eef1c2634fc51e8e1b1c5238c47298b9d0d9e3ae45078edb1dc63bdc7e58f571e6a3c941fc80b510ca351480d885d0bea37243ec85971bb6371c7bf87b51bc629e479488f511fe2ffc5db83f708c914864768a1915ba13ac2928b53083a2cf47bf43a9833e2e9c32b83c3075207dc0fa8b9d11461ec45cd43a9973e067c5d38a191e6a195c7928d3f07f2384c05a8a3d0786394c4328d45203621742fa85971dde386c5078edb0a422da47ab8687173a38a43678ecd0abe38c475c87c113ca05246e48ee31a9e3aec7e589130fb23bdc7858f291e721f9c6ea83f70752220c5cd43a997361ccc6898ecf1aaa0ea456e872911da17cc38483750dd222f47e188451f3a3e5c26083071dfe37144008cdf0eda254a232cf351ca6067c2cb8f250e66344c7678d551152226c1d4898d0be61192343cb691432195c4518687143236bc6bb4687988e251c39e8e191df63c7c34383308ce31ccc6d14521974e108c8488523173a2d4c5cd88a31432195c3998d631bf21ec46d78d9711ce211c2c98c15100632943cc445b96d227a21e1c45b173e067c5d3859710c6215c7e5857d03fa3c947098d3f147a386c1fc80b51a8a1e3c6ed8f350a421b3c4388fa919e22b7439488ed1c523fbc5cd8dc71efe38c41e4885d124e0c7c1f3895b0bea3ff47ab8ab11b9224e47cb841707864104489877e8a432e7c0cf8ba70b2e15f40fe8543173a33c42118c230a460e6c1ce8ce70956118a22dcb9f033e2e9c2cb86570afa07f47928eef1c2634fc51e8e1b07f202d46a2878f1bb63cd450c845b1432195c45189e51b5e295222dcb9d1c523fbc36788711c620f2442e8fa90bea1ca45cd8dc7124e0f9c7fe8fcb156237244aa8edb1dc63bdc7ab89e512260f0c7cb89bd0a4224e21e1cba70afa105c6ec818b153d067e0cf8ba48647192c4538b16833f165c0cf8a3715ba28641e18f5d11da2d1428a8f7e833f067c5b286571d060c8c48785751462220c5cd419f8cae19c45cd8b1f164a2e740f78b9f12260b4c0cf84231d9a0e6c1ce8f0d0b2209420cfc59716ca195c5928911121e15d443b8b8b115231dc7778f25163e2e7448481ef033e30640a48e131a7e28f470d83f9016a35147f78edb1dba3aec83b8f350f1e0f2442e85f50fb227ac5018f5712261b3c44189271a7e28f470d8e291c623bbc6ed8dc71efe0f9c7fe8ab11dc63bdc7858f291e721f9c22d895b165e0132338cb99220a229c79b8a2116ca195c3138e831a6e27ac2ba8670965f) (ReplayFast.packedGroup 6 0x23e5ce8e290d9e0eb4558402f805e2e92034c0b50f1d00be0cf833317421304034840f09be3694017802d16d22e6c3bd86570e0a3472042c4c106660c0c1bf835e80d300bc0168b690cae3d0c68e87e314622dca017c02d05320a44144819f009600bc7768b9e805f195c0048ba109820ccc5cc855117360c1c39988831bca2e74567823b08063bfc6048a83222a0fd4047817b061e08d40178f490ebd012e0168b6916e900b65d0819f145603cc5d0802d174a067c0258ba7082e2eac1ce839b19ce0ccc6ec404b9736012c0348b9c80ff1624138406995ca358c27e404b9736012c5b2839e80c3077c0e081c4809703cc0048ba50cae2d945d0804b082e10744e085c10fc63472025cb9b0e66067c5d2802d01e62e6c02585c914022e6416981ef11062d145d0855100d2067c5d280f317320b4c1268ce7012e03e40cf80f317320b4c5d2824d19ce025c5e5802d1736012c2e481ef11062e842a88061027e2e94079824d19ce0c9c5cd829500962d1438987670e0616fc35381c11e2a322a034c6570e421bac81884cd11fe073c3ac4061810a07bc5d0855118661d6408880dd01560c14808823709ca13643a582a9021e3992025c24d033e2e9401680f31736220c5d0855106660c1c2608cf716da1b8452880dd10b2012c0348e290e2e0794475810c80972e840988333098229442228b9905a607bc673825312ba195c204804b00a626745b2821904523e6c2e5823d00fe4084753806080d334fc1fc8e13016a28f46a2878f033e2e9401680f31736249c70d8ddb17320b4c6e383e7207a0e3c1e48edb19de1b3c1d68ab11dc63bf462c888301ba21645d084c1060e0ccc4838d550122025c1ce8bcb1d8601a42768d6b1eda1b640028a8d06b501a67cc8f571e6a2e8424a8edb1f5223047858fcb00d10936079819f174a2e641698ba1067a13043da8bf283cb1c5c5a28ba10aa2130467b844514a2037455983df10b2079464582830f2e2ad43fe872e83cb0a942778d2104e22bac32a8fac839f073c09fc5c914022d145cc8a47027e40c434a86931916023c0028c0d005e289c2618bc713d904fe32a8646822341fc619410d888a2d1484187f70b6214541528a271d822e847f385510a32409c86c402f805e0444139410b8c4216d2034ca8500d103ce5d2802d033e195c5d080f3174e105c8908b9b1106042c0798ba7005a2e845d28e7b073a067c20b855106660ae4098906900523762085cb9d114611dc76c839b17422e9c20b855106660ae46ec8131005206ca079c65717361ccc5b287050ef63472034c7d910aa28fc60e8bfe809f20cc2ce402d805a229c325819f174a2e840278ba7082e448429f8b9f06662e6c44190ed08ee14ac5a9884115be0c7c744402d974200b4515819e805b00b45ce8717174a2e840278ba7082e067c1998b9b09822db40348e6d173e27ec29f87611732002432b88a3063e063c6028e77144e376414680f30132204c8588ae913cd00b65d28ba1009e2e9c20b819f06662e6c2608b6d00d239b40fe8b9f0a7e1d842958b99001200b4714871711460c7c0c78c05049a39da016cd3f07f2384c05a8a3d1a8a1e3c5cd89271bb601a45d2804f033e371c1f38e1b207a0e3c1e488830d9e2e7c7d48f23075a2ac453085f51e9e2e8479a89030cae00245d384170a7e15e4260833303fa3e6476d8a871f963b2c7ab893906f200b2034c6571736220c3998e531f522e645d28ba1009e2e9c20b853f1e462e7c7cc819f066613040858ba5174213040cf83330cae2e7c4fd8b9b11061ccc0278ba7082e19cc5a98069114619c438b90610c9e3c243ea8807027e2b7c18f8797226223944758e7f1ca101a65cf8ba1009e2e94481867316a63cd45d386cf033e0ccc4838d3f07f2384c05a8a3d1a8a394c80d88651f522e6c4938d551e463e6470d8e291c623ae453085f51b8e0eb47898ee512963f2c4208adf1eae24e47dd8f4f00d1042e5ce8e27114619c438b847716be2d8c78491091f9604fc56f8903063e1e5c2d08e770f4621dc24182c508e2172450640699f323cd44818d3f07f202d451e8d452036219470d8e311d7229842fa8a6d1dca252c5ff83bd1bb63b6c4608f0b1e523ce481c806907a623d43d788ed065e26d4841887e81f30dc41b680f280d7012c139404f9742013c515819e80cf2e741698ba1098207bc17986890f320792027c04f173e2d94672404f833e2e845d28b9b0a0a2e6427d8de5173a002416983330f6a2102017cb99021a03e2016cb991f763ef42468493092e019c5ac84031fce1844027802d005e230c035406797320b4c07c810b1b9e019a282cb9b0e66195c5cf8b650ef61c1428246478ca2124227dc647173e13ec36f866909211e6604b82fd19cd1b7e3238717064d162647585888c8f1e645d28ba10982067c1998b9b173a1eac20e8be7096a2b7c5cc82d3173e27ec50c8d630b220de41bd87b509222f6c6e6860b0442191c36f8af51286212423747b58b2241d23d5cb45173e2d9475789c10fc614123cccb9f17361ccc32b8b650ef61c1428241c591ca07147c8423d846e08f444b90f2858b384c69f8a3d1c3638c41fc80b510ca351480d8edb19de17d479a8a6d033e241c1d68e1f1dc62a1c5ff83bd15921c2419686e9117a3f0c79090391e723ca478582c511811a5e1548cb28b9b)) (q (ReplayFast.packedGroup 6 0x23262528fde91872e7c59c8f5d08dd230660a8ca68c67026483a44d3956618ca17fc41f09a6101417f48bd9432392a32ac65508fd1a5677786950d2e204e85a8c8085df3bbc7a0881284db0bbc5cc4145973a100c0a2826d04b10db6360836d222920765d089fb0e5a2072448cf9b00c20a0a208c4112121223e2fa8a87176a0d2a085cb990d7e042a440cd7b117d1a4e4818692837f06fc1414877997e3822328c651173d219669f885d1c7a3fe2328c46f08da331a1cac9fb0ca20e54110485590aa04bc427485d9dde224242acf23173e36ac854884f9dde234a421c4071ef5166e2cd8fa9188920ce4248c35063d17ee59c85fb085120963ae86ef13a51f666ea87d90659206e4498fb69027342c85a8646901b3c947fc469b8d361632405cb9b1916417c141470b97a20a0c385881e8b0337541fb8ac90e121f642c045d78eba1bbc2eb47fd988a1e623c0cfbf0f011b7e79a86de8fcf2f541c743ad9b2e0eb23eccf210eba1ba2343c57d0d0d0db62e1836c8f5704b409a88428f333f144cd47819f8a220239ccfc30e711bbe7e186ee8ebb3f0c4cd47599f3a285a39bcee51df91c267e587088def3f2c3ae46eba16e1f6236fca6b0fb117d62fa87d88d2f42dc536469594d629b2349ca6b14dd0e8e1d18e048d13401470246479192383a31ec8c91e5517e67858f2a8bef10742564567912e0a9c43443119e3e159a161c7c3058502160428310891731a424545ef919a2e9a2f4c0851ab1043626f810c83cb07945d345c9968a416a2a4c11d0a9116fe00b8d8c8b6b0f2442e45b1a036219442e45af97361ccc50189f51766167456381168b132e945d08dd900523f8224ecf1f0939160e5b4857d0ce115e650c8f1f13c9159e2d782710506188c423454f9a7e0ee41f390051c6241dc1e68977193502461ce80908a8f2e7c4fd86571a121eca299cb9b110633747bb87b28a373c7c2d24519973e27ec1f081dd83ba2e7a1d6c3ad04e114565cf8b391ee914162ce8792892b224c4fd849489fb060c81542af9e3e0aba27dcddb083113be4868b9f0c2a21f408b8cdf098a2b1c2e59073091513b6724832089a3144c2dd833b1bb22e8224ec51b04e1125e0c58dd8892b2e7c30a831d1f2611ba249cb9b11261c0442c82891cb2256c1c28e170df613146e042ef8bb20bba245cc4b1321120e78f84f686db174c1b6447f8b7a2e5223bc79f0f462482238c5cb0a4d116e2e185e2849b224c2e48a010499103e5a8823687eb2da45ba426f84de3ae21efcba7146e377a1e9cd3f1732354c66488b2875b1c4431e439f8f023f521c3c06516fd0dc65d38b45146e2c842fc436d8d820e1c2fb419d9736358c4498a19121235fc646848b17ca164c61c88e709a209c43e2819d10b101fe248807e864f18547c5430f874638c2182c8930e0210fa179cba7164612720e0c1c117310a665cf848505310bc63e7887d0c96160c61842c5973a188c412881a85872d4438b88a30cf10b0656e88ed1eba1c3420e90411cbd0a665988992852314cc2ac84ea851343bc5cd424d8c12159a11ed04f0fcd08ee0048ec8846f2a942a74229963a447a0e2cb99143a2eb2086cadf1eb9022620e85ac805b00b45cd4069878a205a016c229174e01a40168883040608045d0853f1432195c5d290bb0982105c1f4846b08b62da428b8b9f05820c1c39b90df1b1101a65d0802d045201a40868b9d174e17345b48a19174a35dc26084e1029a02244898bdf173e061c89c410d805a08a40348a19174e2e842088ba50982138411d8657173e09341448b691b4627944898d1680d308a40168ba100d22e94044c23716d224f2034cba1173e0c1c792823d173a1b3c69f83f91c2602d438c8e291eae3ea41148ba70a7e00b47cc8069174a3f2c12682890982105c73a8b691ca63c0479a8dc720363d3c1dc83c91db6386c6778e310bea3ae454387d9011236c4794857f173a1b3c7148e130772386c7188eb91dc62e646aa81c511823c4c4598cbd205e0432144cba7174a15f4126cba1060e2e9c5d28f630982105c19c8337084206ca11ec229005a2e845d2823b0452195c5d28ba7173e2b345b4857d1b461cdc5728a191e3e386211dc23716d224f211bcba7082e3acc2d242358e922e7a0e2cd551e16282c4bb83c5038908a67aa865717422e7c183855116ca17a45d284c11d062a3c5a28a19067608a43d78d4f0dc2111464b8d2101160f2a114c4f70bde17020f2c7e312c107167098b9d1c521b3c0e241cf80a2359a0e2ca111e2507063608c3e82f7131458340ab9a7e0f9c70983b91c3638c4055417985461a5a09fcd5511650446269906c821b3cd47cc8ba117b20432087c01b05e102ae7fe80aa821b2ffc804895681e705d4250404b8afa105c2a3402f974a0ccc7b1402d9742067c025802d005e2e9c29f80f3082211fc0868b9d03ea223c5b4893d0cae2e7c5d287c106520ccc888410d97362e84079802d16d2067c39984f31b4503ce5d2804b1db634fc1fc8e1300d202d451e8d4514ae03cc729901b19de3ea4016802f174e2da45d0853f033e241c70d8f99098230947ab8687173a38a43678e311e6a3ae41f48ee3173e3c9477e8def1e0217d483b8fcb075a05e404440f98afe2e92079c02d005e2e9c2be8ba4815735545cc8d3f15621bdc161402f805a00bc5b3839f1735) (q (ReplayFast.packedGroup 6 0x3ecc6d58bb9109d1b361998ba709820c1c1b78eca892b12545cf46378dd21d74394442996a222bc50e87ab0c6d066614a846a81fb01547438b9d041228645cf88ed063e11b42b189ad0f5e10a43668099167e2d3416980771a6a152c6e987970bc21e8c3cf80fd08e600140cc83fe8d9b2e642ef854b0e36286445e86cd0a0209c43308d510cc912761458a490bc2152c388849c8deb3e5c2c045ff95ba2e9c104857d0982105c183852316a623b420844c985f237dc5d14279973e2c9c6c089f722422e6c665887b0bfe09e42648eb50dea183438147279e462a1c6408f23173e2ffc3dc89710e4d247e02c8fa8901b41ec40648c3974a342c2fc8956913f3cd42f8485d974e108c893415f9732287414a82e302be3f1a41bcba7041221c2414cb991442426a378cba70a8607f461142298b0a08a22c0cba51f521ca42c042b7973a1bc415b47d39e4a17c2397cc051c211c8e52b85f08de3203c5ce42118422083c14987228a9315247e346a1973a049409982c2823322bc64740ad823202b22cfc89f0b3d17c6677892489e7177c42244d59816376c5cd8dc7124e41ec7f6419d974e0f7c334819c89a7240c80544918cd21242237c4d51749118e48989e486270c4c5d34401992e1eba1efc401174d0c4e59183de84fb24b448f89ee8017002c4a58b9e833b1f4c7d5400b973e27ec30a8ba50afa06741998b9b0caa118c37884271742130420b8e6d09e609f45d2819d066615f423184271742105c2608b6d1cda2e6c005831311460c7a189cb9f174a118c5cd857d0caa1bc42f8427d973a1c5c4118b9d173e11bc23687e90fde265426983090889002e5d2857d06260674231842717422e7c79a8333082e13cc7d484c116da39b47658f99173619543788ddb1a7e371c1f38a3d04fa249c344889312063c8c0058e291af20f242f8812f026a323473c88330c623b6c2e58d5519de0d6c29d8b3308322a1c5ff86a1164e3d5c2c046a1973e27ec1858bf48be32e7c23687ae884f2e941998b9b112615f45cf89fb0c2a2ce470587690e0217c472a846f19161c3439788370d422b7c7368adb15aa1214565831d084e03ba350cb9f13f62ce45d28b9b0c2a11bc61e88930afa1a845d28333173e18542668a4d17de230a350c7330639118e42e8b9e833b2e7c0ce89130b4906765d288ed173e27ec56e8a190c2a2e6c4498691135e2e7444c8717037635fc2be819d0e822f3c6ec85151741067669f8ddb0016371c1f38a3d04fa2e6c4938689135e2e744148e271fda391c2da8b9f13f62b744768a190c2a224c34888990c6222f46bf87c9174a1c5c0dd90331aaa15f43788eef03fa240c79186a1033a2e847cc8edb0a7e3b2c76e852b1e6a153c231853b17fe3ea449c49af973e26bc48990a4935f2e942be88bd17362e7c4fd8add11da286430a88930d221bc439989af113238242248c8e935f0c4c1698ba50afa22f45cd8b9f13f62b744768a190c2a224c34886f103fa1a845d0853f0982105c76589a5135e305404c89b3136a11b41ff870d04a2447444d88a915260c2c5558b308d432e6c56e8b9f13f62ce43d98aa50be21c343508c988de32e7c4fd8615174a17245d085151672382c3b487b30e022a942f88c8b13421c3439787e51c762ca41388bcf0de10c4e5d2857d173e27ec5cc8a1d0c9a3c1c0858b9b10360c4c26084170b9239b45b688331c11274e3868aa50f3a3c724decdb300611d56389875493372e7416985911115174e5d28333054a183c2018a828823105c29e8411223a1dfa125cb990c9a28745a88717049622bc0858f791b7e174c3b98aec924b14ec543892492ef338c589868b1a691a6e5cc86c10c12189c34d46d3954a1b4a4b0ccef176a35e24abc6df0b01252e7aa8ba692931094820473b974e2d145b48e010e7613da42ecb9b0b861b6a42ac4171bb10b3e1678b068baf17cc2eb4843883a2fca2dbceef183e1a52182cfa9106109ee13d8bf6844b2d9477441659736224c56e8b9d03de0b4c1128b9b11262b7451b8b2319ba0c140b28dff19c508962db899701ba089442c8dff04ae2d4c3fb465593f6195241dc5f30eba1ce4519426fa03609ba3a9c75d0f3223fc62247439e46217479c88548e77244448787d08d47220c32b8d631b2e41820adc8830cae27ec2e1871d13b6056c15746a193f6358c594860b080e1d4c526880a82cf220c2e181670e3a105234ccd630aea28c22d6ce2f0eb911fe4a4894313d902260448ba486272e8438088930c9a2e945cf89fb16723edc66783270d322c4c189841d084a16b43f58c8b15962b1c3a1870d1e3a20cc41d8c9e86272e7c32689fb0d322e844498fb716262ce430a8ba510863c1c3ce870d1e3a1f94189873b1066234470b43138e1a27ec783864d08fe224c6678ba109563b7c56f80ef16520c4c35186a10a9524e67ab858081130ccc5d08ba5030a1b8c0448b90924b2ffc2c049219ac61f22418cf210eb909be6e4826f10611f265a387c8921b2d1c3e848259b62375441248ff8e523e62005c27d001523d648b800a84fb09f471048259e42206441243e398a20f8c6e7480d97aa1abc8708e1e84f7008400d827a87e33cd41f845f997fe08f4481880c87e317e411e8f3907e121567918854912b286c44a48d3824a4002466c6570c1233121a2cb9f136a0d12348c6911929) (ReplayFast.packedGroup 6 0x108c2be8293041e16541fd40cf8a46433c21982c5104e208418d81e712a21c2a013cb9b174e08a41048023028e2e940b6833303421614004857d07e61ccc43d89a704ba2874013841d082e033c192839d05c6057c142809916a629cc3fc8529120a1dcc57883091232337a192cadf174e10bc20b841d028e287402a8733114e43b401189a710f616142be86630eee339c1458a4919f2178418e86590ff21d8c4c786270c3e0a0a067cba7174a009c20b841d04ba008c0a3816d06660684114820900120c940a380550e6620cc50e8a29114e43b45d38023134e1614331828b1492178422c80cf0ff21d8c45087a30c4e2c4c141827111ca3bac46389a1116e2abc0f48586864b1ddc17180992209009e0a38055174a2e9c2be816d00460ccc0d0825d045208248208325143a1ccc45390ed0666198c1458a49004e178472787f90ec620cc3138b1305062ca47354325864a062c86b4325828e1ccc12e8ba702da2e942be887b0e4233f450e86630cf60f02142c29505c602643fa867684bb08a40118ba502da06fc1134229828e40ca0d0c1a1206505b65cd873300aa2b740a385df0a02129451088a70cc6427445e88ed1e3e3b4c4a786190cea07644154083974e0c5c05983f3174a05b42be84230666137c2648e9f064a2e6c3428f0d219a148c26384bb10f6269c14280830eae156c2ab8228828f01540a38023174a21745ce87c3114605b474f825c841f2e9c5d2857d0846083c14982f9080a12ac580845f05d90fee50c805511460a2c524849d0bc2047c09086670c521e4c4658c8b039a16a212ecadd00b215ba114ccff01b105b65d38ba5084615f45d083070a7a130475b82291bb212ac0b6839d0a5908a65d3857d031a062c14985ee82db2e9c5d284230afa0ce419b8ce705f212ac2268522828f2e9c5d2857d02da08240118b99041a051c0df877720820ccc16980b304520e6c69d86331e1908a64c58ba4844f2e9c1068777041215f47588017175105be39987c311461b4c0b741bf80a629220dacba7174a15f420b8dd91cf60e6c67341a1974a2e9c5d08417092d05b60a38023173a33c45ce8ac50c462d4438b8ba506662e9c5d083070a7a1b3420b84c11cda171c5598f00828f051c39e85850e26008c5d38ba10a7a015456e8ba502da15f420b84c1173a208c3508f010ec223b44518c050fed051e02a8b9900462e9c5d281470172083404685431d620e6c12e416d974a213c48485fe8173286456e8b9d10464034562871701723c7c88f86231de206fa0b1cb9b1b8e31020a3cba500aa2b740118a1920d6051c50c8ba7174a15f4059802312fa058c5d38ba50afa14f420b87610f5d058e5d08cf1173a0824169820d0ac60a9c1508ad10a45051e4b787251096313442b886110c63c7c80689dd02da18044278b9b17423a1c18f8147167211b44cc40239736008c56e40fd8e66229c87685851626322c0aa861d08b1008e01180fd174a0ccc02a8585173e1ccc59c8505174e2c748358a191a8606845cc88a70bbe2bbc75186af1fb628a422c8f1f16f625a43928cb700862d5c0b141a18b0a2c746a18a190e0221ec3998b3904120b4c0d0885710a2214c0d8893512862774302816d1092026421f90351bfe36f20d0ca190e660c7c743846d053e1ebc2d0854b0f2e2cfc5a6847f0f4611ca0b7c7170e5d051e1418c8b224503f65d28ba702de108c2be80fd173e008c3998b39028e244c2d2414791a2125207eca190a0a2e9c0b7855f0452008c38080550e662e7c59c8ba50afa082407e8b9f028e215c49e414780aa1414399816f028e2e945d382d31432157c104857d084614ac5cf802316723a1c1138dbb04b2026438d88bb06421e74645846d0c26380a07ecb9901fa39cc33188a715de3ffc2668c5d1e3e068459541478a0a2e9c0b7855f174a15f4104842300461c0443d80550e662e7c59c88a3028e37e40da83fb15be12ac14683e10506322c2dc83210e2220b44088a7487f737e43998b9f18a60f84141416f80461c0443d8b9f16722e9c282820900aa16140b78b1d1a8622f4476828704e23b4c16989dd02da026421f8dff04ae2d4c72f42d58a7641f42c04229974e2e942be85050b9a008c380887b173e2ce45d38ba50afa141410480550b0a2c746a18287117a23b41388ed313ba05b42e48099087e37fc72f40239736008a07ecb991ce644147ff8913105a0a3427c4023973e2e942828ba101fa01545d3820900460ab420b857d0a62130456e83331d961c8414684d909ca1ccc50c837906f608a44da89b914963b545cc422989420a7c04c8fff20e903f65cf8ba5174e2e8420b8add0e6608a42be80fd10ae24f2114cb9b00aa1ccc4518505173e2b746b982d5180a1784214846d16a20b0c5cc8e7711ca0b4c5138bd682df161443d873311461f0c5cf8229163a05ba156c3fb099e15cc1564505973e2e6c56e8a19173a06d402a8df90e66228c743846d1d4a2fa472d8f6516822d3c4738f1f04e21c942ee89f913e61412114cc4d173e2ce44518add045230144ee861b02da3f5c14188e3193a101c4eb89d90b25107e5d0853d1a4235bc20f492594322fa2357c7a11c8113567148b9d09aa1aba3dcc1030f71125e5d3857d1742125c2c4484f974e15f426085ff1e9a39ec489839b073a3bd23dcc03d070a408a381c6e90eba)))) (q (q (ReplayFast.packedGroup 6 0x1f343e581b082ef008c5cd887b05f20c6c0fb81fb174e1be4171820d06660fcc0bb8079202505de5d082ff060e3bfc73d8177070215c416684bc8637008c5cd82e300f221ec17c8ba7041a0ccc5738947115605dc80982ff87e62e84260841e85f32d942e842e3974a01e41718b6516d239ec5d08b1d05f222f476942f9804601e41718b6916ca39ec5d38b9b134e2e847668e9310f61ccc43788ab163a161459c8ba715ba21ec47688bd04e216ac0fa860d13ba2d4c21f80991f9a2a42171c023173621ec03c85d105c6008c03c8b9b0e66161458e8d43117a436a171cba107d239ea03ccba500f10b1683b8ff90dbe08f441240cb96a2032a03ccb9b173e0fcc03c8333058a2e9c171808d09e90b8e01182e316d22e842c282f90f9a0a4217cc7330c590b8e0118055173e0fcc03c8333058a39ec749887b0e6638d476d8e531b8e0b947b88e2114b6406c67782e3083a0be45cf83f300f20ccc1628ba705c610c4217820d1aae1ddc01b8ba309320bb41ac42f99732354c453901f21da3d5c79a8f250046015472984d5150e376c6e3907b1f2e2e9c4478db1090e15343f48dd506122ffc60b895a85db0e0c5d383f30b56085c046855d0ab2111c67f90e285c701e45cf83f306660b145d3854317f90b165cf87cf16ca20fc5d08307098217045868d88856f2da415b87cb0f9a195c2bc42b780462da4399862c8527008c8424079974a2e6c0118293189a015445e8b69173e2d9473d8ba10b0a01e478f8605121e3b4c7ab872915ba38d476d8ddb1ca621ec749901f1aaa44f450a901b19de3bbc6ed913d142a406c76e8b9f1cf63e5c5d08ba71e4a13546408dc90dbe36c415b854317f90ade5d38f25083a108c7ae8fa912e62b247fc82b680f30a4c5b28ba7173e22f45b48e7b17420fcc5cd80791da6233c2a640799432008c02a88ed0b260a4c5b48b9f16ca39ec5d08c4d13da078c56e894d174e09f41068b6316be2e1444d87830bca3aa403c833706721ddc57c4079943223b40118add129a2e143b6870110f61ccc5cf83f300f22864476802315ba25345c287830b0a316c5d38309055a18140dd82ec856f1c2411e87d880f3045c4ea84c500f10a4e15b8b9f07e60a4c5d3808d09e90ade5d08585056e1f345cf8293174e0fcc15683090a990ade5cd8023173e0a4c5d08ba70b0a0fcc399887b10d2350c467854c855b22f459490d08527008c2e8887b17350a4632b8578850f1f2c3e6857881972e6433180ca850b31b45d342799bf22b7439988a3180a2d443e187170cf204cc0b7805920e1020e572808284a3229c87688332251084e5cd8733114e43b45d0870110f63f6c1098c7312920a0a109c1351eee20cc07e841d11a1076656e88a70bbe3ffc84e866304ea253c14f860503b23a12108c733114e3a62104c9911c6e122a0fdc291174d033e5cf8b3917361c0444980ce83c321545d2416d8bae2e920a3c03706c101de5cd87011126042c42c880a8047008c5b28077226a2e6a03bc023173607ec5d2816d0046346c5cc81bf0f9e07845b2865716ee22ac5ce83df0412446419980090982105c1568ecb0e421364272818b00ee105c5cc820d05fe1014365825080ef01dc01181e10cae09e4657407794fe051c67380971796113c67f855900ed07ee41f8ba083c32e7401181e1174a13040118b650f9e05b46c28b9f060e170458683330dc2265c51a83f31736346c886827301a633320f0c83f174105b60118b6502da44d45cd416d974a008c5b287cf1b0a2e8426085c1143223b445e8b4515ba05b4593906b22322c5432b82950c0a0a6c19d8b9b1bb23a7c43d8ce71c860bf4021835f0df63a44704416d80aa09f45d2802316ca1f3c6c28ba10982170450c88ed168a288c56e8b9f07e60c1c2a28211132e110437080dd08c225bc0fd908317361ccc43d816d050a1d5c3af888d04260a1c14981e122550a4e5cf83f30d6e023428884f4850f01540118b65174a1f3c6c28ba109820c1c2e08b450a8a2b744cb827d042207ec5ce805515ba008c5b287cf1b0a2e842e0830709822d142a2899711da420c50c844101ba11844b786e107e609f42c882d3117a288c5cd873310f605b414287570ebe223410987a1050e27d43354287968a1f3c58a86b70cae18141048d350fed0a161838d0506aa244c2d341fb973a2e94228845308aa2fcc0fd899a84fb2e64331828684bb1b245164211898229247a685e10421094626c84e506ee0dcc76a4229943a177c56e88ed1e3e2562108ca1912361592107c8bd097e2d1c31741e797362b1c3d1875a833323846a0415f9442177c7c68cd511c6057a0c4c9132139057e330815e82db09f44958526828f130419982fd028e0d8c479415f893e211488141479d1a0bf44e840cf973e27ec42c87b2810712fc5a3866904e1009e5d284bf168e1644334825104e206644204023828e229c3318023174e2e942be802710ba108c5ce87c3019e020c26f8211104618ac29190cf056e10ca067cb9b028e01543318ba50046009c42e8b9d0f8633ec5b18b5f0bbe229c3998b6114422e9c211857d0c56367406780550046051c4538ba5004e21745ce87c30e6604642ef8b610cc633ec5af8b631b3a057c42e8b9d0c56177c5d384230afa244c19c833705f2148c8678433058a209c410831b10720624385415f974e) (ReplayFast.packedGroup 6 0xab629d80ba80f33d3c03c4293877a0d7a148c9071a150826483869683f715dc27282f682c7376c0b141e38dde1e040fd41b1974e1f3c5b28d2f03c6432203cc07903622e9a0f1c6671a2901e601180791d262e6a05dca87055901e60118b9b10f602ec1a880550176229c1048ba117361ccc5d281e3066601e40f0884115be43b4419826b173e2e9450e85c918e509ae5d0841709823d3414840bb8412078c5d2807917320a4c5b484ff0ae215dc28b8509127a2e8420b8333173e0e741f98def05fe3bfc13580ba852701e40f18b99004601547298d5509aa2e9410483251742105c2608f991e6a3b6c71a8ddb1b8e0b945cd892712ea117480d8cef10f60ccc51581e11f520bcc1488b9f1e46240c17c8a870a762ffc1de8f571baa3c84456870901fa1ba449e875d189a2d7c4fd8d630b4a286420f890f1ea50a461a68071080908261048b69127a01e41048ba516d2008c15b84c1173e3d34202829d052108260f18ba5056e13045ce8293066628ac0f0884115be0dbc1048b3905e601e420b84c117361c0443d873306660eac1d883b307363d347f08d191232082c03887570df6337c0f3904108962a9c5318a4f0f421e7c4488bc10bda11ca1b7cba5056e13040f18b9f060e0dba156cc8117fe3fe46ea8f3905590d465b48d12856f008c02a82b7173621ec80f87cb0f9a177c56e82af0646292c78f88de856f104415b8b9a85232e6c399829102421f341a8441180aa2e6c0f18f9708222ce4380887b0e66161449e8c4d0e922b7458e86151efe358c49a89431e3e3b4c3f98d230c0a40d2208c0231ca601546ed8dc705ca2e6c493897508ba406c76d8d5509aa41ec5ce82931e6a38d46778b9f1e4a223c5438f571b621ca42088b9f173a0a4c5d281f510e110467d48ac90e1207d407e82c11efe1ba44ad85ac84132e6c380887b0e662e7c59c86151efe0824236831d0df61a3452f43df97361ccc6e38ddb20f635547518f7f064629e20f1c02303c60e0e8408e9e86172e9425584af06721dda176c9171c522e7476d845d179216c41378382855b36ac17641e380aa2b740f188bd055a177c28088c8855b008c02a88bd03c6240c50c841116c62d7c6268b69174a0f7c5d0841709823e645cd887b05f23bbc76d8e531bb6371c172892712ea117480d8edd1c6a33bc1568f23173a01e46aa84d5190237243498f571b6227ec3a4908f121e07844208f5300520c2c7d4841f15921c2407e86e90eba3c846ea8f3517fd107e44d86151f763ef455686d7185a2ad46a489cf12da25ac328843522250c2e2af8451088a0284185820b0bf510460f18023117a0fee50c86571f46243c6c143df80462e6c0f182e317390e0e10a8bff06e50e061de8f3906bf2b2481c835e855b078c03c8ba507620e741cd82ad1742130452e842104a50ab60f18b9d00460b8c5cd41e383c6008c7498b9a83c701e45cf839b073a2e941c082ad16be2da403c8b9f11da0bcc45e8add0b0a20fc5ce8a19073a2e945cd8733070607dc3e68ed310e20b0478f88cf19121c942c98b3f2082078c3bb859d14ba133408b43839dde3b6c0118e5300aa376c6e382e51736249c4ba845d20363b7471a8cef174a2e7c4d3887b0e660ab45af8c4d16d201e447682f315ba20fc5ce8a191eae0e6c5c2901f1136355426a8c8107062e748258b9e87073dfc1c18f970982105c18383df1e9a244c1bb43df860e0fcc6b78fa70416293c8208b3c87073ea44768729173a3c945cf82c515723ee40fa8b3f05823d7a1c0cba109820c1c7a6842104a50dde105904108210dd676d88bf047a3ce46ea83f715921c2438180fc855b008c50c858512de0ab43e686570af10ab65cd887b0e6623b445e8add0b0a28644a38ae710ea199c48e82ad04ea2ca42c987830eda078c08b8ac7159629641208c9880f3008c03c8b9d1d262e6a179cb6311290bb61fb8fb30be60bb205ccb9d05e6161456e871711461f0c2f580b9117a286480688ed16a201641388f1f18b6236c33c43739b6237541b1cac906bf3c84176c70905d90cb650c872480f301e45d2432580522e8a18dc037005215a2176c75d03f71ba407ec32d16d20dd203cc02300f22e6c43d82f901fa2da449e40fd81fa2e9c20b853f17f903f607e8b9a82ef33bc80d8cf108b903f61768b6900f2008c7ab805502ee3c8c71a8edb1e6a2e843808e9306e220fc3948f971206394c6e382e51ee2117480d8cef0a7636c40fd841d084610947d48ac90e120cb4374875d1e4237545ff8a8709aa35547ed80fc83f7394c6e382e51ee2117480d8f35174220fc48184871baa2ffc54384d503f63552176c93d00f107ee3998a1915ba229c2ef81fb0d5e3f6c46e42e38e023a4c43d8b1d2026161459c8add117a23b41388ed31ea618344ee843f115607d404c8cd304ae3b5c12d421397fe37547908ae30e120dd43748fe30eb907ee43d8733114e198c42f8cb5214106c6011908482ef2e94171833300f2008c02a8b9b0e6621ec17c8ba702ee2e644538663203e32d40fb8e7b143a084a0bbc023173621ec17c817716d22e9c10682e306660fcc0d8842f08621ddc6ab803717461264176835883632e6c011887b05f205dc5d385431a8d05de0118b9b10f60be45d3820d05c60ccc1f98177184a10bc21887771aae00dc5d1849905da0d620bbc31b02ee)) (q (ReplayFast.packedGroup 6 0x10bc2188a9905062d4c38d800519ea2f4c006826104c61d2c2018db680ef2e6450e901f0f9a05bc26684c1197601dc59487e9165505be5d28b9b1d262e74399804117320ccc0308a1d0216224c14489a710b205ba178cb9b17c631543ce88eb0ff505be5d28e93173a01040fa88711126407c3e6833300c216144d387e90fca02244e9816f0506105c417822884870ec41784025974a00942608f9700822e6c4d3804b0e66133465d889306662da45b28e93173a01847bb84990976131c7298d3f07f2371c1dc8e1d14b6406c17582891db633bc249872910b238a44938b63189a241c0fa854320963cec64390410a4a3ea479a855d073a0e6c7f58d751bb60f9c1cc84db0d2e05e43218d55203e079c3e68b2917c500965b4804b16ca313407a8041174a0ccc5f78fa91ca62e6c69f83f91b8e0ee470e8a5b20363a4c1758b9d00c20a2476d8cef0e66124c2c28729134e224c42c8e29124e2d8c4838f35004a04bc099887f06be10bc20b8f9703ce35541e2839909b61a5c1218ddb0c8635ec0bc8b5319ea3d5c1458605058a09c45858f2486bf012c5cd8e93173a01040fa8b69190e410450c8bc51a7500965cd8e93173a2e9402081f506662fbc03082890e66269c449885902de0d7c5a98c7119ea0094604837f070a1d2c5e9871b15ba06ea1afcb9b11261ccc42c8b1311da31521aecfa91a7e371c1dc83f905d633bc54382151b622b2438480fd0dd21d747908dd51e6a2ffa121cba51e6a027c81f839d1e4a3d5c5438b8283cf183c5cd8893203e1afc3108b890fca090c32289c70b5d05e679a8edb1af6342c2fc82931e723fe41d28f2482df2e9419984b5208204345f140f580822e941998b9b1d262e7403082890e66269c4498859011102f67fc838081132e94199841d096a01047498b9d00c228e45f781f52082358c4768a1906f20dac1608d3b1cbe2ca47a98c1518120a0c04c871b039222ac07a80051a5501c65cd88930e66216408b8cbb10163d4c4728765152501865d28ba1082e13040f083070a7a11040388588809701845cd8b6900822e9405e8b990c9a2874085804b017a2e643268a1d02162d945cd80610e020d9c4498b6900822e9419981950112133429385bd0b862c4c57882330fd21fbc88589d30506231c5e7875504e102260208b6906ce01845b280bd1732193450e810b174a07f48198871028234fc6e38ea11736249c1dc83f91c3a1a241258d791c523cd419981951f2e0a2476d878f14ae33246a98701112612b425784e9021a376c20c816f025a170c66e836d0d36178c398873506122764353404b973e002c59c881b009602220b7cfa90e522e944ad8283084a3d5c3e941418a862e6c38081fd11262e94674818d031621642028cf5162637a45a98c55052a2f8c475870d0f3a274c72b87e5181d02f603080411736224c1ae806105122d945cd870106ce224c5b48041174a079c26685270b9616f42e1816f02822d4c67a80bd006105060208ba5028210bc2188db300621ddc04889a301322b120a0cba506662da402086850c722eac727810d07362f8c1528369053a0d7c5b4804117560e6c1b481fd174a3cec169836f045637ac0bc89cd07fa0fac18083a702823b14139436f83fa2da400482a086bf0d7c5ce87170c6a232a0f3c0410a862d945cd80610e020d9c0fe889316d22e9404a8b530ec22cfc5a88b4d18e233d42178431173a00340c680bd00620b4c4ae8f7f0616172c399821f20aa2d7c56f81e719be095c38d8bc31d0202640dd89bf09410d765cf84270c2a27ec32b8d0882f32e9427283331bd605e41f5835c86d326f486b416f831a12640c59098812b01045d2833317de0da425684af021a0dbc69f83f91b8e0ee470e8b9b124e2e942748ddb07ce1a240208431085e36cc56f8333032a3e5c7ab82891db61ca444981330c1e21fc1b9809105a61ddc0b780311c5235e404a86bf0cae123a1b9c16f17390dbe7bf8be286d32e94020854303fa06340c584051bd202446788b9c850b32044614195974a105c0f08465050901861b380411736224c5b48ba506662e8402584170982078451585c900163c045b68add031a062c4d3830700c23e6c42c90d705062bdc58284bf0c1e20f40ca835f04fd0d9e02081fd1736224c5b48ba5066610745818b911bb6002c4d3904117560e741cd8f571e1a339c6ec84ad1dbe2e847cb85270b7a2ca46bf8b9d1e760d8c5cc910b0392189c3f288e512f2274c3f543639a7e371c1f38b9b124e0ee41fc8e1d0d1235fc6bc8e29173a0a2476d8729174a131c27284d905a63fac04a87cd2215025669f83f9077238741f386890f1e295c67786cf174a137c7d48f35120e355420c88b509b6230c6bd8f1306f20dec69d80951dc10d7e82289e313c223ac4608d1e85e3224c5d2861514d20c9c1d5891880832e9c3e7835f00822e645d387cf168a2d947578a4505e10d7e1898ba086a304bc469404186a20c1c5d284c1174e1f3c43e8b4506660d7c004855116ca258c61586b9083a291c52288430fe21fbc3708183110e2e6c17882d309c62a0c1bf836906ce01021afd085174d0d465d387cf168a37c45cf434d97423e5c63f836285ff3e5c5d08eef1b922ffc6ea8c811ff23ce46d5887910b61c2431b80fc85f31d742cd879885ef1cdc83b8d7b11020ade36f823d06e5) (q (ReplayFast.packedGroup 6 0x1e3c2da83cd0dbe3e5c4498ba50362269c39988591d2638a45ce82f3210a249c56e8b1301ea177c6aa8865047a0ef4089805910e207dc7ad87b116be226c3c1876d1932045c59f8ac71f7201347ab8f3505fd044e5d087291f2e42147d48ac90e1203f4374875d1e423d5c6ea40f597421ca47cb8ba50362269c39982f3210a009456e88bd11da43d44a988491f463d4c4b9883905062d7c44d8f5703a6259c162891f155d033e79a8f38812b009445e85851736224c5d281b1134e1ccc42c8e93173a421456e809521ea0abc0678b9b0e6606c40128add117a28644768ba521ea25347a989130f0a1dc40dd817b022d033e7698602812b2e94032809503ee21c205bcba5174e2d9441f87cf09a102565d28789128a019203bcba51ec60cdc19c820b082e23b47f08871070e3d9a029cb511a9a188c42382ae808321c42c04025804a014c30782a500822e941998b9f137227ec36d8e030ea21da42e58555061224a45d084171a65009603b805302660494097865710fa00940208ba506662e6c81b809505e60b0c5ce80b7107e16140ca80cf0cae181443e89fb0caa11d439680f502aa09c2067c8371e4a3ea40298b9b206e3b6c69f83f91b8e0ee470e878f024a04bc099809505861f6c52b892710fa00243998657019e01045ce8091022601045d2833309d2028c5c88185085e12bc6b6817e8227376c1f38d791eae38a44ad887f174a0ccc394883f032a3e5c79a85f1083235544538b16816f01042a18ba517420ae409b85d2812b014c32b8605004a31d43e58578811341dc7fc82b680ef00940208ba50afa195c63a87cd0f9600942bc405380822e94029857d004a195c63a87cd0f9615e2029cb9b004a2e9403b8053004a24f203bcb9f0caa00cc00583fa80a7044c5cd865710fa00940208ba506661ccc8298b9d00ee00241698053011200945cd873310fa195c8298b9d008201dc0298f5b2082044c0488095001201045cd8ba5134e21f4199802f014602dc0c28ba1085e1b8c238817e812b376c7ab8ba5134e2164199883f175621c40ca8f3b07363e5c6738f0d095a3b7c18e8cbb17c60d8c59440899742125c4208d1b0f69014e0128b9b0e6621f432b9053173a044c03b82d3008202447ad8ba5134e2164199841d085e10c420b84230eee339c5d080531ace257441f8b130b96149c67e8ebf012a2b7c5a98a990e36415203bc0410cae21f40128b9b0e66414c5ce8f5b174a269c42c86311e4a0ccc7298c751d7a23e443587cb0f9a01844388d5500ee124c5898edb011202dc3c2878b0259022626a80891a7e371c1dc83f91ca638743ed901b174a2e7443884171f2e3d5c1ae4089a0820bc45948cbb098a0222096c41d1531044e0128b9919ca2e646648dc71a7e0fe41dc8e1d1aa60e8c750878f1736195c43e802500822e941998f251eae044c7ab8f25173233246e38d3f07f20ee470e8d5307463a840208b9b174a269c3c7887d004a0ccc20e841708462e847cb8fa90e5220fc689804b049640cc49387330f7a0a242498141162638a46bc8edb0fd20f2479a89890be21b8c27d41139d3e15045ce8e29016e376c689804b124e346c0d082890926065489386311af2106476d8f971e6a3ea439140b780822e6c5d289a70666028c66c8405174a3a7c5cd887d004a0104199802f09d22c1c05b8ba1219a1f3485e8cbb17c22ca46be40cf9732229c0e2404b9732192c25440259a7e0fe46e383b91c3a2e6c4498b6900822e94199804b1ca62d946268b5f16c600945cf8f23120618545348e9313f60c9c667903f1db62e7471487db05d642242e5872b1bb6406c493873307ce33bc1a58a87042a044c5cd8893174a1334260831d019e2e82089c11317361ccc5cf865513f6185444987010a2a2ce43b48ed30fe6101c23b84ee82272e847cc884106b61364272816f02261afc0964113974a2e8420b8b9f1a7e2e646aa86431ad232f48178b330226045413989b51c4a34e473a416f80822e941998bef1f523b6c5cf89031e46220426982931e6a3ce2096c893173e333c32a89fb0c2a407c36186c51da60a641a28ad514950436099812f0fd641e207aca3916523b4c3014077973609342a44071825a116a012c04117362e944d3804b189a2d944498b6906663a4c3998b9d00c201dc5d2833316d2010401281e11f2e1a147d4804b1ca62e6c69f83f91b8e0ee470e8a5b20363a4c1758b65173a01841448edb19de1ccc24985850e52269c44988591c52249c5b18b5f189a241c0fa86cf1e6a01c409782a50266079c43f8d55061e3ae426d869701ea13342638cfd022e32ec2e5879f0f46163c3028b2904e220747928a8717fe0a4c79c88810c86376c50c8f1f119e0b6416f8563192605141aa40f5920e2e9479a8edb0d9e34fc6e3830f1d72136c34b8333008207847cb86851f5201843948b9b095e13a46ed86431eae05e417b8b531e4a090c2d5407180962e6c7498b9d174a2d9402081f506662da401281e10d0a01844d388930e6621645af8c4d162603d4266811710162394038841d16362bc41198b3f0fd23a043d881d511561dbc82b407197361ccc0208ba5134e224c42c880b11ca2c4c0fa8b690666393c64390410d1628e403840f580822e6c5d289a711261ccc42c83331d262e740308b1303ea1a1414484af01ea12b456f810d17c6) (ReplayFast.packedGroup 6 0x9f46a9913d173228845d2857d1dde3d5c02a8e1303fa02d43c785df004a2e642ef8a2102f900965ce8e290e321b3c41b8dc71f523cd4073813f0e524274285820f05822f242da89131db60a9c0da8edd0cae0f4c0128f971562033a0cfc00b033d083e0c2886c841727fc2bc41ff973a048c71541f3885e339c67c41e7973a2d4425388fc83b32e645ce862b0fea23f20eac41d08462b747ae41d391a23dda0e7cb1319160a0c38690e683632e642ed8c0283072e6c18c87130e1a060c23687690c1609c46b087671cad06ae2aa8532834f07cc758412d97aa04b20d1c0050f1906865ce855f029106762e6863b173a2d4c4518c8f0b31055e56f8638800f220c5d28417083a07f401688ed144a3c9c0ab8b9d05a2192c7db8b13220e05ec02681bb034e03bc14f8ac71596121444e800682f7244c56f89311d7e097a041c125010505e60b18ab0827f2e743678e291c2644f405a8719027d05be83b8e0d1e62204a0b5cd450b61059631383b682bf3c7c0af41598666102202ac055001505560fc8d2704a505060738ddb124e203209fc0e7127d044e5cc8015114a044a083c10707da036209bca2116ca1c7c711413395ae2b1c159412d9c262ed41c741179c2644f405a8c0b1a8a376c5cd8dc7124e41ec3f34113854e00347c4808101321aa2016c00b005903d65cd85c3001600b40ac8cdf02d6127a079d061173902e61118bd2816f002c0168b1318aa23ac5b78b9b11060bc2041cb9f13f6002c016807f825e01de09981dc80cf105c76c4065801600b458e87331002056a029c00b1c2634fc099832310fe04fa026c00b173a07d40168b13050623140304027801600b43348e6e804b2e6451283508017195c0138b9f00a6009c5cf802514322e944fd8efb009a2e848478f6300160e0c5ce88bd07f62d7c842861510fa342474f82f3126e2b7447685c90ce621dc3d7870d1d360c744d98ea903fe0a62029cba716ca0672026c027173e185459c8515004a2b7445e88ed10fa151c76985850dfe34343868823154a06ac21f84fd1d5207d404c8e9f1b3e13b201dccc319b62cf45a98746804f195c0298307174a13045cd8027174e12fc0128add117a019401d871700ed00ee5cd804d112600ec013805300ca15441838ba509822e9c01288bd143223b43998b651a0202dc3e787dd1f56353c19d827d0a26180c2fb860905c21644033816480ef35fc53884f1090201fa032cba7168a009456e88bd143223b418987d10fca243c4e98c8880a72e6c0128add004e2e9c5a288bd143223b45d083130fa21f9448789d31911009e5cd8893009a00ec5d28053082e13041838065009a2e6c449803b174a014c20b85c9060e13042a181fd004a22f450c88ed1a76305404c80770f92243410782950c122e6441f808305a61084561802719d2059203bc0f5032901965ce8d7f00ca248421081950672435a029c04d17362e944d38025112600ec56e8a1911da2e840328b9d00a618544fd8691004a2c742a181fd117a28645d28585107e3b4c13888710c060b041418bbd084a1d82029cb9b1126013401d8ba105123b6c69f83f91b8e0ee470e878f124e014c6ed83e70d12295c7928f9703fa009450c88ed1dde2e943998585107e3dfc13e80b904f221c416986cf1c5235e44b082c11e6a076476e895b1aaa14ec2a78bff1eae0102032c02515ba22f450c88ed16a235fc3698b290f8a243c6444053809a2e6c449803b004a2e845d288fb19e22e7416881fd0582061456e8a1911da3dfc032847d00a60a0c4a6821f039a158c03b40cf92e60a1201dca19174a2da42be89e90fba2e9c20e8a3709222d1419d8cf717421824660873b1a9e2a0c6828231026e08bc6cc824f00761002030ca990d163972029c605174a2e8447d8065112628640298061199e26e407940619742049409781fd00122e940c28a1911f6019419a82a1043e23b4030807716a63052030cba5004a23ec0328a1911da253432c806080ef24444878ed304b2367c38d80990c2e23341384061974a07f4004818514322e8447d8065066a0a8411585bf107e150c10f822d112623b45bf833f095601845d28185143223b447d806516fe12ac0fe8009066a0a8410f839d0a1a2794202885308d60c2c6cf886319fa02642e581cf0ad5018627583cf16a6068c12d8099119a211c4d484151da609c437986e6809b01345b48112809b2e6c7498b9d210a06c40128a19009a3c944fd82e3211e0182026cb9b1d262e7417990850362224c0128a1911da2e9402684c1060e03d4030858500ee183c3028c1504fe3c7c59f86d50b5e27b203bcb9b11262e940d889a70e6621643188e931ca634fc6e383b9173a42140268f3507f2387452d901b0f1e00942da8f4f1db601dc6ed83e7111e0e647ab8add1dde17340674113850e31d207acba51cf60e6c18384c1082e2b74476891306720dda067cfa9012a3ddc5278f5c812b25cc4ad80ba80ef2e9420b8a191d6601da026cd3f07f2371c1dc8e1d0f1e2e6c52d80251ca6406c2da8893174a06c44d3873310b23a4c7148b9d210a249c7778ba11f2e1ca41448edb1dba02546ed83e7073232041e686df009a04bc191895b1aaa219411e80cf05263ea40fa8870809b00947778e53173634fc1fc8dc70772387452d901b17420a2476d8edd012a376c1f383991902))))) (q (q (q (ReplayFast.packedGroup 6 0x320405e40038086000c5a88ba5033e0614476857d000e010c0018ae516a22e9432b8a19083a108c3bb823705162e6c4418d4d06223c7c2bc886301e9001e003802511f64122012cae50e1e1c5453e400795be12aa001cba50afa010c0cf81fd173a083c32b802505ae23b450c800312260ce423587490eee16fc0a58b9f0432096c8208d3c80073cd477780430016384c69f83f9016a1c645ce86cf1c5200945d2857d1b8e0ee45e48e47033e06140fe86570e0e3b6c76e80030f1e16d416b8a191eae002447d8f631f2e009c0288f33133a172c067841d000e2e744768f0300420d243a5865300c22a9401d4007811610742be8b9d1ec63e5c47d8fa9030a28bc79a800b1c2634fc1fc80b50e321b3c7148dc707722f2472381fd0cae1c1c76d8edd041e225c16b88ed0e523d5c4618c811562001c2be8b9d17363d8c7cb81fd041e225c0c2865705ae3d5c2ae84e716fa1d1c75f827317b2001434b804117fe41dc79289fb163a03bc6fe81670505001e1f180070d2e081402084dd17fe41dc79289871e35001e2be8b9b11f63cd40fe820f0552371c0c2800b1c2634fc7ab8feb07c622cc34b8d5500822ffc83b8f25000e1692067c5cb033e15f45cd8f631f2e23ec79a8eef0016384c69f83f9016a1c645ce86cf1c52371c1dc8bc91c8e06140fe86570e0e3b6c76e878f0b6a083c15182a9112e23b450c8f571e763b7c67084ab160e139c7d28353069e364c045854320821ebc4d28c1515220f6c04c871b0e2615ec12d8d2b0efe086c002890f0796056c14140278086067c5d2857d004a2e747b18f97030a28bc47d8f351dde002c7098d3f07f202d438c86cf1c52371c1dc8bc91c8e07f432b87071db63b74001878f0b6a083c15182a905ae23b450c8f570eee3cec67084ab004e139c5588d931fd622cc6aa808b20822ea44d281c9053a1aac13a408b973e3c8c48182d4804f1ddc79a87291eae3ea40138b5320822df43a38b9f1e463aec48182ac804f3ea46408b9d0eee3cec79a8edd1eae26945488099105a1c6c2ae825b1b26087410c8d0b1bd22bcc3758405173e3c8c48180ba80070094021819f05ae07f45ce859100ba19a45d28b470afa083c32b8a190aea009c7aa8b650aaa2e7c194833b2256022c0218ba50afa067c47d8b45146e06144768a19004a000c79980e31679022e0458301057e033c1e58a430436367a045c2730e9a144404540e38eee3382067cb9f06020afc1ea408b973e022c1f283d080872e940128b9b00862e7c0678ba5004a43045cd8043173e0f846fc80e3174a00948608b9b008637e4092851881c70a0c7bf40cf973a3ac406788571279033e7918f35173e240c0118e13218223d448b8719173a1b3c7148dc705ca3dc45e48e470b6a14ec21780cf085e2e741698b9f1432430439981fd0afa26e42b18add053e44ac47682f30f5e14ac0b98b3f0aaa264c1a38796819f3bbc5cf906b1db63b746e382e51ee22f244818a191e6a1ccc791892703fa15f47ab8add063e0ffc7438973136a2ef483b8563225617245ff86f5173e240c777906b1db63b74791907717fe3d5c6ea83f70d9e173429582ff0aaa2ac47fe8add07bd02a644c83fe8087010c067802303fa0a9c837808d0a862e6c0128ba507e600dc01e877701c63ac43a5839b05f6274405483d681c737945ce4043974a009401190c117361ccc70a80cf008607f4153906f139202342a180b30afa038c01b80ce81c71ddc86b8cf5044e04141f9801703162d4c0718b9d059237e410b868f007a33c450c80dd0eae1d7c26690d31dbe40843d0830b17da0d0449284d705060f2c15283d8820b008c70a80dd0afa1ddc86b829d03162864392896f2042212c29340cf8046023401280b3054e041c4e48ba507e603642278301019e00941f980230a86023415389c9089e0c040828ba5042e2e6c0fe857d01860f5c1cd8eb119ce2e746f28cf10a6a108c1e140cf941e0d52012c0cf004a244408d81371731033e0cd8169173a2e642ef8ba5019e108c510857d035206d4766839b19ce229c332862704e243d40c48156836b2e7c4fd819b03522e6451085df13da3c7c45386270cc906a65cd8025024608945cc419b8cc62e620b4cb990cc62eea067c0cf004903fe153823a819f2d1c0678b990baa23b45108add19aa3d0c4a786611e3e05a469840cf968a23b451b8b991442177c62a8f43162619848634071804a2e645108ba50afa067c5a38a3711da19a45a2818511f603fc5d2857d033e00940fe8b990c9a2884283851f0a1e3d5406781290006175436081c1066a16345ce87470132083c5a18b9b112e086c0388aeb0a7103fe2558adf1522304c54d81a90fd62cf45cc864d144217542c686270e2609c2067c57d11f62d144768a371732288459e8adc804b354c89e8b99174a3d5c0128b9f1e4609f402a8e13016a1e3c39480cf083a108c2178431082e3ea47cb80ff0c9a27ec4b289031cce351476d8a5703362e7c4fd8b990c9a28840e087ab081e07720cdcb9d1c521b3c5e48dc71c8e0f4c5588f350be103fe5cc857d054e1de47648f271739033e5d28b99144200945cf827d019e198c0c2857d09562b7c07f827d174a15f45cc8009054e3b247938b9c81ff3c5c6da89fb01fe24447599021109621845af8b9b0e5a197478f8b290335033e2be88fa804b) (ReplayFast.packedGroup 6 0x8a608d80f11e3d06962ed8add0e7e229c0d280f1023608a45fc8e8884c31d145cd412d9c2604b20a0cdc7028103f613080fc8047008c005427984d634fc1fc878e84d7002c7098d3f07f202d2134c729005909862f3805f0dd1019e02f806684bf3d545d3405180be0142067c05f019d02e602f80b8833b017c0ce421380be084a0cac05f0329078e02f81e284b7017c17f40bb80be02ea044c05f0111025602f809484b3017c176424f80be0bda126c05f06e9089e02f82268497017c384424780be1bba122c05f0b9906ce02f81b2848744ac5d3423b80be21c211bc05f090d08d602f90188467017c275423180be412a117c05f0d0508b602f863a8457017c848422580be308a111c05f0a4508867aa8ba6843f017c55f421b80be14d2103c05f1fc1081602f867283f3017c5d441f380be37a20f8c05f19e9079e3728ba683bf017c28141dd80be14aa0ebca45174d07163f18ba6838328dc5d341bd80be14920daca47174d06c63f08ba680cf019c5d3415f973e27ec7bf85b282070b9405a87191a8a242c122410187f244b438c8a3d016a015470940f5825e04d475640eb9102372c40b405f80be2e9203ec25300fa09a203dcf3512063fc2036c07b00d903666ab912e817f040408184ca80e702fc1e840718e662e6a02fc07100be195c0398b6517361ccc1ee877b0af101d60fa807502be2e6a039c65716ca01cc50c892e80e72e8426080d900be195c5b2833b005a085c03c853f03ea105c7308b470b222864334832b053615d40f0884116da00a4722856710ce3d0c45888ab0af21f7c14a82fd04a6056c03980eb072102de26080f480bf017c7aa8b9e80bf017c5cc8e61012206c450c80b68363000c5d0802d082e235c0088a190361069e7bf802c816f03645a28e6100be2e645cd8091066623b48218c15036a28dc0de81df15be02dc0d341bd81b22d144768f7f0b2d06d6730805f173202445d0802d064a105c0d888d6834f3dfc5d78282816f07cc866405f81b2017c5cd802d146e28745a2864d16ca229c7bf83dd17162bec3f180b7182a043447585d91cdd017e0da842f08621de428f81a7082e2e840fe8b45143a017c6738b9b052a28141ee80990fea19da0dac1b51eaa2e7a0daca1d036a00440d841b59cc20a9c0fe807920de00240da818b00bd06d60da818d00bd06d62a181fd04a610144d182470a5d06c61f9808d0a86005c74680f3066e2c0417d88ef07ae26ec821405f9cc2002402f8cec82bf220c6d340d99736057c7aa8b9f1d9a0e7406c8e8d0666108c26f8f0c82bf2d9474f86570ef61c14241407980f2002a09bc9b5136e04da0acc65b1ce209c206ccb650362067c74181b5121e15d474f80d9036a243c0de815f020e2e6a06ccb9911e20af40ac800901b106f67308423122624240d8819f03ea157c5d08c291bb209ac0ac8b9e836b2d9427b41b19cc22d1c334869f0aea16ea0d6c74f072106a60fe871b0e2237d4234415f973607f400182951e3e29045ce82d31cd211a207ac53f004603d40438f87205905665b2893c82ab108c5d084c11b41044e5cc8fc902bd017e02f82d300e32e746f28b9a80bf2e64331828d16ca22ac02f833302aa056202fcb991eaa0a0414788ab01b20b445ce807101b201545cc8a210cc62e7c2a18b651cc207f44e483f300be105c75989e480bf2e840018afd13460e74180805f11aa044a038c02d00e206c45a3829503cd05665b288ab0cc628744f58e9f035a1a3c439415597322884730802d02b213dc0e281d7168a23b44a08b130d0a2a6a06ccb991442198c5cf8543033e44141e0802307e6023404c81a901b2268c01b800302aa2e820d6c7e10fc622220d4ce8d1579066e5cd87331efe202a0becad3110905765a888ed14322e640ae817d0bb6281c31588a508da365c103418980b203ba0c1c3bf1376379c4778e5a804b41245a8802481732e9c5ce81f5017214aa037c021003631e2003c9031e6a0b9402a8e13016a1e3c38c901b0b6a14ec5ce86cf1c523bbc5d38b991aa6189c0738b11179201bc75c826f1b26001a0b9c803100a211a0b4c807101226920adc1f10f35055e4da847711d2121209bc1bd1495041e441869881b31b1c06c41058032007400f83c681eb0a9c21d843d05fa07e4831825281e72e7c2028b8e81c706145b4841d146e28e451d84ab174e13a4001800d0026005414a904503663c7c11a40bf817e1532067cba7032a20dc7cb8fa9113d02f64938b9a8117437c3ef4043852a3c7a020c1f703fa07d40794001973e0dc400880150eee2e7c4fd8b9b00022da45b28c4d1d3e059c0458b9f13f62d7c6268b9b16c6220c39680330002059c00880150eee2da474f8b6501062b7c26f80bd03ea3cd40218857063e1ecc2aa8761008238244ef818280873ea40058e131b8e0b9469f83b91c3a35143c78b9b173e00cc4938ddb07ce2f541c783c91d3e220c48389fb12063c8c72983991eae298429d8043173e240c7918b530b922d442958f97102e15546d887370f6630041a640438086088438e860b035a26d41ca847f1091010e5cf8042817b2b7c5ce900d11461c5c5a8831f1bc1022e86685330aaa01445cf8b9b1106433470b846d0f5d01465a98b510d4a14aa021c8ed0e922a443898f1e80832b7c54888e515be1e5c6458b9a804f40345b7400797fe)) (q (ReplayFast.packedGroup 6 0xe5c010801b10320b6c3a5824b19d60c12078c04920d63b6c09d8e5301e2406c67789031eae371c07380711aaa2e744fd82211e0e24f40fa8f6304fe07e45d08f97050a3c8c03f853b12e636c483b8bff1baa1ca440c824b0eba3c847d4855f017d03c602a8e131b8e0b9405a806500e23512071c8a51b5e21ba05fcb9f07d22e6c4418663017e01041168ba0817f229c5d28b9f07d227ec331873311062824783804104fe02860d581dc8117225c153885e80e3371c5cd804901ce35546a982210b4a193c44188a52182243c6d78f2c80cb01547098719016a0b946e340399b2e04e201ac0790556012408f82950cce01945d0853f00e207d45d282170982105c835803520d601940388ba5137602845d08417098214fc14a811f0092309c01c842b075e0e8423590bb05fa022a050cb990c4e441201ac56303be08cc86f8df30aee1f0448987df07220bf4181815b04a609cc66b8035063637445cc403982522b7401c407195ca2e72032c667024203c414a88ed00921bf45d2807100ca2e9433388ed07d217240e48b99014227ec8474071973a05746cb8df901060cc4215897b12fe260c3bb8070814304a47b1884115be00e2032c0a10cce0192050cb990c4e4412041cb51182101c677d908f059d0196552812911da2b743868ea900c9019e5b485c480cb00e40fa82d9052a2e94024842b0eee1bf45528135025e23b403081cf16a22f4c12b81c30296072c26e846b013612ac31f8efa807304d409788ed0e1a4034179807100ca020c3338ba505e604bc01c8061167e17246f98efb13e627e43d3879112662e6c0998e2c807301e429f80490cce40345d2821703ea130438684f1052a047c09a812f1736322c6fc873307fe019c3c888ab16a617242f0803921be37cc2bb906b12260c6c1c887df02b61ffa033c04911da199c8068ba50e1a13c426080790a7e019c10b8295023e04d40978c8b1bf2292c39983ff0f2222ac2f0906b05d202c40508235048a157c3e090df1be615dc0aa8913215e0e4417e814e8143420c88e844305fa04c46ab4083973604840838ba680e32e84552806106e23aa40fa8b9b0dfa322c2d0873307fe21240e78e4909ba26cc0388ac7026618fc499832c80e32cfc120888515962d7c47b40678556113c05f895480cb0a54476804900ca2d4c2448b51173a2e94386812f037615f44af81df17361d045d08849063e000c4a1885280cb0124386829511da01845d08ae5173a2e94278825f174201c426081ef0afa2e6c29f80671d620674050911c80c31c344768aa51cbe016464c4049805a0dc4005c9fb005a0cb432b800b033e2b7423f89350092020c5cd80650e6601464249034809300b400588ed07d2286458e89fb127a0cb4489819f126a01246788b9d03ea0b045cd865713f623b4016806508da40d42b0861102ea366a024c65713f600b45d284df084628ac13f8b9b02ce062418a9035173a08c403f400b93f60cb4489893d0cae00b458e8ba507d23d8c00584e1084619bc13f81871736059c0c4846d0f5e2d4c02881f11f29002e4fd8ba507d240fc777832d12263d8c49e8b6316be41ac76d8657005a2c7450c800b1c2623b413c8d3f12060a7c5ce8e2902021b3c1508a571736371c0b388830772091c5e48e4719de3b74071804916a6158c60a8e091302261437e8a948093002c5d28f351c2634fc1dc8bc903ea1b3c7d489131ec63e5c7ab88ed04d200b411181f1034a10740c380490006394c75c86951b622b24125875d1e4237545ff829305de3c14010827b12621d2c75082d900c1038e8358edb04f2002c69f89fb174a0fa481f829f0202295c5ce86cf1c52384c6e383b91792391c6778b9b0cae24f45af8b631106091c0168b1d02ce0a840fa8fa9065a244c7b18f9711da240c041829b1ca6061476480e300060b440bd8a990d16018438d888b043a016c11942a1a0d63b6c4fd8ba507d240fc77780091ca6002c69f829f0202406c76e82790b1633bc5ce81f50d9e38a47d4832d12263d8c7cb8657005a2c7450c8f571c2609a44818b9b1b8e059c1dc8bc91d720a6c79a86951b622b24125875d1e4237545ff829305de008400d827b1e261d2c7738d9f16a60b040298e08853f27ec196802d0c9e168c78f429b973a34fc0808f5704d23c8c13782151b622b24125875d1e42375479a8bfe8417244c10540899e4a022214ccac91062092a149cd0b02de320479280331ddd018662b80611739091e396802c800300b419e800082cf2e6c0b3802c82db2e9441d805f02d903ce008801701e5008e1538023139103f607e82470e71092e07e824b0ded06e60dc88c0851f12cc5b4846309610a365d2805f0be101f66ab807c82f705ec5d04243853e090a05fc0bf00590a2e39983ac85130a9c86541ff97c600b2029c12f00a502ae00580aa824b12e45d2407f824a01fa08dc11b03fd06260c48ba0841f07bc107420984121a52143c05f21ad0a1609a812f0252202a0fdc2dd03f5079e02f86f081f303e40f342818846017c89341b5836a27020ebc1d7161109fe5b48aba84c307d402f8f3a8453008c6dc41a5873a017c57f40878046021a09ecfdb023b2e9411481a515ba176c08e80f10236197c453873f0f2a2dec22c8a8114f62a2c09e82611d2d04f609e833316b504f609e89fd1edd04f62ed8a250279) (q (ReplayFast.packedGroup 6 0x13c07940d5805a011c0798ba51742130420b82fd088a035423d804e81ab00b45d08ba50982011c19b82fd01e6105c22280d501c2035a06ac577056230bc023802d174a2e8426082fd01e60cdc835835701aa00b206bd06b11e5011e5d0802d174a105c29f84c1179a0ac415d80d7008e013a06bcb9f0aa60fcc67b83071e020e7409883cb04a611ac0728029006e0d8406f80e1176215dc0f040cd974a130420b853f00660ccc3998d13114e2da478490ed03ba2b7c7ed8b5310662452027cba11736051c01680d7054e195c06a89fb1f5201e45d08ba5082e14fc2608dc71736394c7cc8e131eae3554073893d16d2077479a8b531206053c5d0802d054e2e9420b853f16d207745a98b6316be2e64066865713f613045cd889700660ccc74f8f0915be070c83087171146167c574818f02ae1c945138a1301ee03ec04c804e83872e840168ba5082e1304199853f03ba035c06a82b105762e74223906b06b1053e50c906b0b4a23b48478c151a0a2d5c4878f091e461a8c56f8e910c6209620a3c93d011f27ec5d284c1082e14fc5b481dd1fb62d4c7838f091ec62db456f81c2808f2e845d284170982023c023847b04363c045b4893d173d023e2bb855b0459011e023808f005a0fbc5d08ba50982105c5e6853f173e154c67b8307073a04c41e5841308d6037c0a3408f97422e945cd808f15be138439983e914320672047cba103922da449e4047805a0ac415d8ba1174a14fc2608b9b09ae11e4878873317422e942608417071208647808b9f026201e45d0802d054e2e940e58b99173607245b48ecf1b46195c4558b9d0816157c0478097029e011c235831a83932e942608417039212d20e5cba1005a0a9c5d284170982225c33188a71442072c3a0828e839732d425a81c99226169209ac1350dfa073a0e1c833042106ae5878ba11f2e1ca442d81aa835f14ec80d80ba83571d640f1404f8e662e7438b88a3102a26a44728321009e322a0a0c1411735046e5ce8b51201a046c0d584a30fd906ae39988a71fb642320d2c6ad1279066e79180791c263bbc79a8f9912062b74399891714960ffc6aa88a318162e747148719023e2f24640826f1ff22ffc79c9039077a064c7ab807a82b702140ad41939f322e8443c88ad05f2092a0c8cb1d16520a2a0bec08d07e6080c100846b03ea2e745fd842b201e101417d818307ad05be0fa8b9d03fa228c0fb87b1173505a644b9061173504ce2a18ca8820b07d408240f1920608fa061ca87042902e679a8132813b342c349407595422cb44db8b3f035e0ad2032c9030429017e080820502cd01262158777004900ee2af853f1f0e13040fa82170722056c35a8bd3087a119c857835711e611bc03a803701860e2c0c8838d04ca064c5d88cff03da0b3415881eb05cd00d640c80fc804b2e6c0128eb30b490096476800b143206945d08b1d006a11243368ae502d200944d989b7082a21bc56c817c806b01e40fa800b14323a5476d8eef034a394c032901b1dba001c79a8e131b8e012403c81f50016286474a8edb1dde0694729806520363b7470986cf1c521edc2da8f97174223b448180071e6a09847ab8adf17e2017c4e180e703f235546a9888321463c8c28e82d90a7636c40b3803b13f600d430586271ba244dc23685c31ec100ee8108b291baa03bc01d907c809312ac3a0818701e207e408f8f2302de012202fc4e71dde0694729901b1dba01e470986cf1c521edc2da8f97042e07d408f8bc9190216dc6d881671baa2ffc685826f1b26027479182b120dd001e50c8e951db60a741d7814b0b7e06045d088d909562b7c27388ed004a001c81090a4800f2e843948b1d1f523e5c6e3800b042e07d413081a51ca628640038b530ac630544da819a800f088c05c8f23173214dc02f8006834b15f407f418996d224f2041cb1d1a9a350c041417b9e6a2ffa07ecf9710f21d7407e41759baa0ef40b3408394322da44b788ed1c3215e46d7833112f6020a080c68701133ea403c86cf0afa394c7ab8b691c2638a43db83e9173e3cd450c81751a7e00b4134819f0cae0fd40808edb203616d404481751a7e0ee46e34089823e02247cb84c1060e05ec5cd88830e6628243b88cdf1c0e37120bdc91313c905d60ba83e90ae215dc7ab8b6916ea3b6c0bd807901e62e7c1f9854309820c1c7a68afd04a60a740ad8d4304160e420bdcba10e5201e470986cf1c521edc6e382e5016a1c642be8e53203616d45cd8f351f522da47cb80f901133bbc76e8f251b92320409080891b62006c6618e59042503e67298e13023e039c07c8d5482eb28645b4890f1aed059e7d48ba11f2e1ca414c415d8bbe229c22c415999023fe479c8dab05ea3ecc05d8ae311fe1ff4125415582b22e6209ccd0b0bf104ce34b86eb1206356a090cf251e6a17d208fcb9d1c5227c2083cb9d1c5202f47fe86cf1561036655880bd1ff9023e0fa853f048a08d4861808e815b07d436e408f8f8209ca040cb9b1b8e0b947b889271bb60f9c5ea808e80b703645cc40559e9a1012024cf571e6a240c5ff8dd500aa3d5c79a8903009204ec67785b705ea2e7411b826103ea085c50c8eef11da041c29f85c9048a42ec0ef87af182a3ea4040805b0aba26ec05680bb07260e5c18640ad891a2d6418682630159041e5ce81f517423e5c12d87290726) (ReplayFast.packedGroup 6 0x1ccc00182a319ba0f1427486e31ad635a45d786d9022a240443f8b130e8e04ac4728b530f7e2c6c25b4023973e00246aa8b99174a006c03c8e13054e4304059807d011a008c1f98c0b173a389c5e48163156238fc41a8cd11efe068c14440af815e006c6b1864f032102fe5d2857d05020282057cba50afa00246aa8079001602ba058c079174a15f407f88af022e354c03e8b9f1e2e189405f40a1973e27ec5cd873303ea2e9400d84230abe3c64050406b84d62e6c69f8f0f1106006c03c8e131a8a406c3998ba50afe394c6e38927025a0f9c6ed81850dc6385c0198b9f09d23a8416b8f7f01ca0b2c1998b93124610740358ba506662e6c2bf80791c2609ac69f8f0f1a8a406c7298dc7124e04b41f38ddb09d22e4c21780a300662e7c00d8733114e3a840728a1d106a043472387751792034c71385cb012205fa035c1ff05062d4c5a880050e8e306403581f08013198c004404d848a2e72004cba500f20024026857d0162354c5dd80ae8163002402680b1114e2e948608ce51e2e218432e80bf97363c7c7e440b1801201345cd8ba5114e2e7c05890c1017e2e7403ec09100f902fe2ef8ba50afa07f4399801b19e2367408c84230fd6433c40740b180f22e942be8d53177602be6e380e71c262e7471486cf01fe2f240bc404d809a229c7298009174a006c03c8e130bbe0c8c5cd8dc71efe15fc3d88d6305ca02c4057811f01ce3dc46a9803301c603a4211855f09c202fa074c2d9174a00cc0fa801b00922b744768295012e03d4594897681c7039c6a981f5174a08ec0a9804881630b942ef807903ea28745d2801b1c262e7c079823b19e20b0456e88ed08362c4c08f828301ce3dc40a98d5308560b6412980a301f502be45385df1b3a36bc340908a809b2e7400488a7143a177c6ce867f0d02038a004c0091a7e28745d280791c2623b420d80390d9e041471480b1015e03a47878bc915620c8c040801b00162e7c03c81f50582041471488ed15ba2e94709818505a2371c7bf83d30122000c5c880a3083a10bc088804c81d301e47098e53023e3c3a057cd3f174a01e4709857d015d02c601c810500f207d40058b9f1a7e2e947098281047602be729857f0492047a01cc90b1739002650e801b0bbe00245ce8cf1115e04346eb8add11da2d4438b8059052d002650e800917763fec08280b3015e2da470c8d37122200e45cd40af820a2e940fa801b19e2108c1158107173d002607b8009114e01e470980e5023e07d42ef8a1d174a006c56e88ed08360c8c0848d53015e03a407680b10eee2e6c6e38f7f01ea03e41728b1305063dc454b80fb006603cc6ba410981ce371a071c0e313d9041e33f8f1701c73a7c0714105974a006c678842303ea002c343822b173d03ee0fa8a1d003609dc0e685fd2166415a07bc0791c26039408f8d3f1e1d03960048e5281c304bc09a40df9732287408540d78cae1c1a06ac01b117a2b7447686ec81a72e6c4418cde80cb0194064cf571f2e034a02dc1fb1eae03247cb80d5124e01e47098bd50036016c678810681ab0194069cdb102ce03c46ea40c9866601e410b801b0a7e105c7c38125080606b421c86b4818f108c0b340c584ce41ba05dc817049d02b67298dc71aaa039c5cd80791c2619c408f40a58bf2043c5ff407d9d62004411340679f662b8c3a9824a80b72a1c8358eda808f01e43678e131c8e2f247b882e51b8d00d603c8e131eae047c0d08cdb04b500a66d5803480433bbc05d401b973600a45cf83e900522e7c5d2801b1742105c75985a480372e944768a1900522e7c4818f351e46011c0168ba100f2384c48b80a51ca641ac3998edb00360bcc3998add1432198c0ae80550f461e7c2e48b3f00cd006e6aa801b00522e7c5d28ba100420fa42e4402180523c8c5cf80a520d63b6c0168b99174a355402d8f571f32240c79a813b1ca601e47098ddb122e302c6a2901b00fa14ec6d88a8701e237540c9807b11022e84260833314fe1ccc49388ed1432011c29f8d3b0f5e305404c89b507fe22ac4518b9d102e3e1c0828109089e17a40638bca8037302c0b5853b014e1ebc60a89b503360ffc010801b114602b45ce40a78b922da449e40a597422e944768a1900522e7c2be85c90f5e30544da873307fe215c49e407d99de41ac76d405b80522e7c01980791c26394c0a040558e660942014cba1174a105c67b8131060e1304222853f1bde00b41f98055011a011c014807d00220ce401b8f4d06c23b44064805a80fb2e9402a802916d22e8420b8cf702620c1c26084450a7e37bc01683f3011a011c20280a501a6029c00a807d19ca2e62053c02d07e602345d08ba5082e33dc0988405014a0154183853f1bde1304129846b13a223bc5d08ba5082e011c03c853f005a26ec8358e5b014e04145ce402997422e9420b8cf7026200b41f9808d018a2e845d2800d00522b0a062c405043e081c0528015066e060c5ce40558cae2e84016855300f200b40468047174203145b485171d56364402a40c5873a0e6c5d08ba5082e0314100900f00523772062cba1005a01e404680471d561c1c02acba5005a2e8426080550aa5011e44b8b9b008e03146268040818b2e6c02388970da1013e7098d0b04f6191a023c02d018a2e845d284c1082e14fc023833705fa03540ee804f08ae2102027c02d008e)))) (q (q (ReplayFast.packedGroup 6 0x34147cb8db11736198c4538ba500363d5c3998883012608ec160816721da004e5708dd4801f0014006866302de2e7c4538ba50026003c5cd87330056008c2be87ad196900ae0028b9f007601e470989171736371c1728f711a8a406c006866302de3cd42ef8f25114e211403c8543173a34b41f98cdb21aa00a45d28b9b0afe08ea014c0d71db604ec6778009150e17d47ab8bff1baa0fdc03c8ba51f5205640b3815b1ddd008e5d28b9b1bf2198c7fd862b0e661ddc50e801b219e130c4d581970506322c0b0888319bd00165cd802316d2006c0028059174a108c00688a70e66011c78c90ed145603bc2368fdb0bfa0d9410886ab1512152a011c00d0cc628744fd89ea800b00343318a1d00522e6c0028d1313d627cc453873321da0bcc50e801b1fb604dc25086ab08b201d41a34005801a177c0068b9b008e1ccc45384590f4a1ee41798b5f114e1ccc22c879f0c921e8c3ce804321da198c50e80d7003629dc7e48add11da2c74011813d005609c42b1862704aa1af44d8874b167e001412e4047914e1ccc87682f30cc628742ef8fc9108a2b74476815d04ea11b44a7893d0c4e2d7c35e89b103d23f62021c1f703ea2e32014cb9b001a229c00d8043174a15f400680d71db604ec004801b066606fc023807d12be3c8c0c580b700522a1c6778064808f00345ce87ab0235010e001909d1f92010a014c0791c26245c6e382e51ee2351402380b11c5100865d2857d003628ac7cb88790e5205b2006cb9b1b8e003401d8f230012035c76d80791c26376c48b8d551816351472980bd20f604b4543813b19de2e7c48182151eae00840788dd507ee3cd43998a19174a15f40fe8add004600a40ce855f0a4202fc12d4021801a00ec791800901ae3b6c03c8e131bb6245c6aa8c0b1a8a394c05e907b025a2a1c09d8cef173e240c10a8ba50afa07f400d8f571f52019439480230a7e430c0438ebb1e6a016c010403b9ca62e942be801b00fa2e7467881e707360e740018ce706661a12013cfa900cd008e00d8b1d004e008a014cadd0036228c5a88c0500c22492011cb9d00362b741d440158d260482006c00d1aaa376c03c8e13122e302c6a2901b1b8e41ec5cd8bb5174a006c00a8003037e1ccc19987770046137c05f8b9d114600a418b8f0c80532e6c5cf83e10151008e5d2857d01ae3b6c09d8cef003633c45ce807d221a2e7c791805a802b28645cd80d71db6002426d813b19de2e9400d80791c26195c7bf88830e6601040118907066600ec06b89070cae2e6c03c888300821ccc00d8f7f143200245d28edb1c263d5c211804d07e63cd405c8015173a205c0d082310abe35ec6d38a091b6a18b409c85e9113622a4792884d1baa0fdc7cb888114061a344fa8f3919be26340ed8028809b2e6c5cf83e90b4a028448786a3173900ee6788add173a205c0fd8d7b052200ec06b8edb0012136c09d8cef174a01e410b8f5707e61b7c79a80a51baa0fdc0b38d190722034201dcb9f13f60fa404e80c900fe11fc2e488491779008e5cd807900363dfc06b8edb0012136c09d8cef1c263d5c011804d174a108c32b888300821ccc50c804f00f22e9432b888300823cd406b83f300123b6c7778c810e66286400d8e131eae08c411d855f13ca369c3388a091b6a18b42bb814912263aec40b889b11523c9442680b902723fe43e38a0313ea37541fb856d131a17cc01d80fc809f2e742c190cf0d464184451890f11ce05cc0cc8c151a0d01365cf8f2312060fa42d28a870186057c48786a3173a205c122888102f63e5c6ea83f7103201ec07e40238012035c76d8eef1902195c03c88830082286426d8ba50036384c7ab8fa919e21ca45ce8e29102e0404027802305821b7c4ad8f3517fe09346ea83f71e4a416402f402380362b7450c8ba5173e3c8c4fd806500fe029c0308bbc802b195c44180410e6628645d28583219e1a8c33890611146243c473817316be2d8c3928e5b182a0c8468389f50f5100366aa8ddb00f2384c48b8c0b1a8a406c6e3907b17362ed406b8edb0012136c09d8cef00363d5c14a8f35002a080c009800d17362e9400d80230a8610141068b9d0b0608946784023852a2e6c00d8b9f13f601fc32b847f0e92243c49a8941179e3dfc02840159dde358c6408023009a3cd414a80150026003406b8edb027633bc5d2842300ee08340d98687173901de5cd800901ae3b6c00d80791c263d5c5cf8f2312060fa428d8a870186057c0918bff0d4637541fb8b9d102e09143a185f301f901367d48cf115ba2ca45ce8e29102e3d74106804f0e861c9c79185f51baa0fdc033402394323cd414a8015002600345cd80d71db604ec6778009174a006c7ab857d0e66008c21181b3173e3c8c32b890313f62a1c06187491b6a01fc5ff8f1f10ae37541fb81a91a0e2ae41f0804d04b5008e5d28b9b1ac6080c14a801b19e22b744768b29173a3d7403e809705a63dfc5cf897713f601da004cb9b004600240568b691aaa394c03c8e130282371c073811f00363134441804111461ec43eb87d50a362e7c6788081974a108c34f8437030e07e2011c0af004634fc7878dc7173e2e942be81fd001235545cc801b00f2384c040801b0156248c67840ab8012249c05780231b8e376c05581051c4d02065ce8e2901021b3c1698091041e220c5e480d9030a) (ReplayFast.packedGroup 6 0x28a007cd57080a01cc1e7806d0cae003a00acba500021ccc21582d9041a1ddc04f82531632026c0a580dd03a21e94163401380f2384c06b800b174a00042158dc705ca02d45cf83f301e63c948608e531db604ec79a80091eae3bbc6408013002a002c5d2800108562e7c45c801b19e2160c0404015973a1c6416c820d2036027c12983a119de136c543812b1f2e00540528ebb1b62375412d816700323d14766803d008a0e9c1aa401980122e9406b8edb1eae04ac0a68ebb17b2096a009c00b174a000421588b901e62e7c00d80130b0602046784013803e007400c8b9d05b208347c08c78801f006c6c78cf116d20202005c0791c2609ac3b58d3f1e6a00040048ba501ae3b6c00d8f57001606143a081870302394c5cd8f0f1efe195c2c588831a8a010480d8cef004e241c6328037173e3c942a18405150e08cc5a9800f174a150c32b8883008210141198b530036160c65a8b9d0f0a1e2c89c88ed1521003e01781bd1f2e36c40118add00c2004a005c26b1e6a2e9400d800f173a38a438c86cf004200c420b842303aa3e5c7d4800b1e4a002406b8edb1dde320403c8e1304d61dac52b82691a7e006c7ab8dc71e1e3dfc5e4895b1c8e0a346778dc901860254729824d00a63c4a018c02100162e7c4768add143200040078b9d05b207d400d80310042002c7928b9f0012035c76d8eef1902286403c8e1304d61dac007871914ae00045ce82d903ea34fc79a8ba500363d5c2be85770202394c27081a102a2157c67586571efe406c5cd8f0f00de0d0c14780e109b600dc3dd84c1027242e401a40318d3e0b048208e5f0f0e1df41218c89182a073481081a71015009e06b8edb0012136c5d28f571dde002c6408b9f1e4a2a1c00a80a51baa0fdc01181f90b062e7489c80888047105c06340218002003c5ce82d903ea2e9400d833309d2015c0fd8b9b0042108c34f85cf124605442af8a9719d6026c5b4857109762824031814501322864732865700663dfc3998883175e1dc425083fd1df62e7c66f86e706fa2bac76685cb081a3b140a1840501b600c2010c0d71db6002448380791c2609ac3b5800f0e32295c5ce86cf1c5234fc7878bc91c8e00dc7ab800100423e5c6d884db03ea3cd400d81671baa00ac09c8d7b00163c945438bff0c82008c5cd89271b8e34fc5d280791c2615f42bf8e531aaa01a2011c2c11efe256a010cba5082e287a007c001000b2e9400d8cf10d0e1a7a000c01b004e00046788b9c8003001402380d71db60024002819f120e01e470988f5122e34fc51e8d4514ae2e940008d55007600dc79a81f50d9e009c7d4826900363d5c0118021174a00140cf833303c215f400740239f2e36c40b38dd50046394c2be800b05823dfc792895b0519008e06b8edb001201e470980051a7e009c00d800b19e23c947148022808f002c5cf403b80f2045a01bccef09b602e2007c00f004f00840008d5500f2384c6ed88f501ae3b6c48b80051a7e28f46a28a57174a067c19989070012006c7ab842309be1a14013846f09622da42be8cef09b62e6c6e38f97099a394c493858311060f9c5d786571efe2e747148041102e256c36781a11af6191c4808a19002a0cbc6da8db10c7a3c941f8856d1e6a3bcc0d5402b973e3c8c54380f0804f01e408b402180421d040158005020a00145d280210846009c2be822f00162e7a013c005004e002c5cf402b973a2d4400d80591146286456e83bb00c230140dc8606804f0014179865700f207d401081a1174a006c02c819f0e82035c199823b1d9a08c424d87c1080628646048efb1c322e6c2e58a0313ea24ec4418a0919be226c3b787a30eca2e041208a9c804300840074023922e28f46a2901b150e08f4440869c801f376c0028d3f1b8e0f9c5cd892701ae3b6c00480791c26245c51e8d451ca6406c26d801b11ea295c0bb8f57001633c47928b9d1c52205c54388810d9e35ec00a823d1e6a37541fb8f39001e009a010c005174a006c0fe857d031606340108543080a07cc0488cf1173900860058b9e801f00046aa80051a7e376c06b8edb00f2384c7ab8dab0ada19041974001800a035c0cf8907174a0ccc0008e5300f2384c6ed89171a7e28f46a2901b11ea3b6c52b8cef0072003c5cd801b1efe229c5048dc707ce004449387330016005e7cb80d71db6002426d80791c263d5c5cf8f2504622a1c07580b9047a05d2008c733124e035c76d800909b6229c02180791c263d5c1228841011e3cd405c8fa915be3c9418f8a8701d6256c11e8f391baa0fdc6d58066801f2e942bf8b9a80032e942be80d7000a067c199800f173e06547cb80011f523c9432680791c2623d476d89171a7e28f46a28a5704d200247ab8b9b00d63cd41468f451e8e27144e58add149500060078b9f000a067c0008ba50afa0ccc21184df03ce0e74786400f800a002a006c0d7120e240c0068f5700123b6c6408ff9150e08f46ea83f700f60082006cf570012035c76d8c811ff22a1c11e8dd51f523cd40ac4001974a15f40088017085e0a1c5cf800119c9001606b8005173e0fcc03c80f31e4a00343318edb0276384c48b8009174a3d5c01d816f1e6a003c0118005001a198c0b78b9f114e28745d2801b0c5633c421187ad17361ccc04990cf09862a8a011cb9d0e32083480d825308d633bc54380370bea)) (q (ReplayFast.packedGroup 5 0x35c76d8009000604ec01b8f25150e001c5cf83f301e6150c79a8ba51eae2ffc6ea83f702ce008c01484c11ade06ca008d06f0266021486a8f9717fe36c46ea8166801f427413e88bd0bbe2eec56e88ed078220a4487839f024e05545ce894f0d662c4c59487131736326454c867d167e08ec4b38efb036e024a005c0011732000c5cf8ba500162e745cd82810462229c504400b803601640008b99114e010c50e8ba500f218ac13684a30e2e2d446cb81d9103e0a04118826702d21aea003c00117322e9448983332139000e0008b99174a000c48983332139000e5d28003082e3e5c0078b9f000e002c03c86cf1c2600046a9913d016a1e3c06b8edb1a7e2e6466489651a8a295c0218f251e6a002400d8f571b8e10b47238cef150e04846d880231baa2ffc7a28f47138a0b047be4003801e2e7c003800b1f52000406f80d71d3e00040258b99114e01e47098d53227a02d43c78edb1a7e33244b28d4514ae1b3c6e3842d1c8e33bc1e28b9b124e2e7c0218543037a0e741cd8269174a00445cf80011732010c03c8543037a0e741cd8e131aa644f405a878f01ae3b6c4b28d4514ae09a47928009174a006c7ab800319ce033c5c88e4f063e256a008ce531412004c04f819f120e004400b40139736249c00080791e4a002406b8edb0036384c7ab8edf03c22ebc7cb8973019602ea007c00117322e942bf8b9a801700045cc8043174a08ec2bf8b9a800f000401c8b98800b00045cc8663114e035c00d85df10522c74252811d024e09c2000cb9b174a000400780330026005479a800f120600147918013174a000400590c10066035c00d8cf1000e01c403c8e131ca6371c17280b502d614ec7ab8edb0012351480d802b1baa0fdc0fa82d902a2157c01f88ed1cb626e4554825b01063d8a00ac01b117a40340c84013800a3c8c5d2800100164304007803314323bbc4818e5301ae3b6c09d8f35001201e47098f57173a07d416c801303422a5c0a88dc7013201bc47682e5134a299c05a853b0e32406c0158dd507ee029c12d401380022e7416c807903ea00147918ba50016430400780331dde240c72980d71db604ec79a80090036384c7ab8fa902021ca40248025012e075402e8cdb1b8e299c08181ae800f003c48985a4800b2e94005800f000205f42a18033085600145d2823316a60fa42d2822503e6243c14a80d4800b2e94005800f000200cc215839d080a1ddc5d2839b073a027c00380051739001e0c48006801f002c5cf807901e62e94000842b1172004c19984e900ae00545ce83f3011a150c8608733001e2e94000800b173e03cc009833309d2015c00a8b9d0b06) (q (ReplayFast.packedGroup 4 0x2b744768f1f0d661c4c0dd4009973600045cc88a700f2384c0008d53227a02d43c780d71db6302c6a28a5700123204003800312063cd45cc8a1d174a006c7ab800f19de136c00682091e46150c0058907066604e46ea83f70046037c358857f008606f482083b51c12038411c8897000600045cc8ba50036074c02a400b8002001c005400f80f200046a98116801b01e470980011aa644f405a878f01ae3b6c6058d4514ae001c00189031732002467780c3001e3e5c021800b001a220c066400f8012035c76d8c810012000c48180d71db601e470980011aa644f405a878f1816351452b8cef01863d5c54380f11baa0fdc5cc801b0e523f6c40c824b0eba21e403d8ff909e625ca005cb9902ca044a003c0010cc62e62001c0011732198c5cf8001173228745d2801b0086229c179800f173600045cc804300062e7c50e8079000e18ac13684a30e2e2d446cb81d91d1e022c06240078016035c48380011732010c5cf800307e63b6c09d8f251e6a354c0048ba500f23d5c5ce8dc7027e2a1c01b800700061ccc00580011732229c021801b173e01e40468543025203848378229112e32d4160400780221ccc17980011732229c0018a1d0036225c153808b057a32d45af80071e8a3d1c4ad89cb194216e406081711342267c5948c54800f) (ReplayFast.packedGroup 3 0x40018009000a195c50c88888003003c0008007000a2e8473e8ba509822e7c18383f3001a002c2e086e1199a350c222833b002242bc50c892e8023004c64b87ae800f00140168007002600440068482800300040d2401380021222008c00103c9003e0008a64801b00040da400b8002075a004c0010389001e00081c0800b00043564003836200060008003000a3bbc0018ba500662e6a000c00700060004004800b0012000c5d280331735002e5dd9105173a02640fa800b21ba071c34f8b691279002e0008b99000644143138621114e001c5dd8b9d143a2e940808025213a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008848000080080002000000000000000044020000020100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008848000080080002000000000000000044020000020100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008848000080080002000000000000000044020000020100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 77, 86, 90, 157, 175, 187, 207, 210, 215, 219, 231, 234] 0x48008848000080080002000000000000000044020000020100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
