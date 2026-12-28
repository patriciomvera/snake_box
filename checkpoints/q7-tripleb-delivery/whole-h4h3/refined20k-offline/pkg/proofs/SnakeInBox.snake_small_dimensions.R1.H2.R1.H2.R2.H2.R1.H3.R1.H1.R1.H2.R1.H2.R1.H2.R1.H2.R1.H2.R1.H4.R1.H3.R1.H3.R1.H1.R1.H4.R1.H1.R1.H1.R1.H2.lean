import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1b21642b849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c63857)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4c821) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0x12a824))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x15e2ac5388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc21742a81d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3985b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1da3345688d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44a815) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc3d802fe)) (leaf 0x1121b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b616c2984b) (leaf 0x12581a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b23544c859)) (.fork (leaf 0xf21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1a432863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x16228448889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c71867)) (.fork (leaf 0x1021c43786d) (leaf 0x125643274))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae31c61847)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c668cb)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcb58f240)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf61742d853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a433849) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1662ac51883) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3346288d)) (.fork (leaf 0xe61ac33863) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1da39471865)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11b806)) (leaf 0x1de2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ba1742681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61ac2d83b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca1b432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc758730c)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc21742d81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xca18c22825) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xee1d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc05792f0)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d234464889)) (.fork (leaf 0x1be17c2781f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xda1942682d) (leaf 0x13783e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c63857)) (.fork (leaf 0x1ce1dc33863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1d439865) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc21642a819) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433865) (leaf 0x132834))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844f821) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xd619431843) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19626c45883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5563234)) (leaf 0x1de2fc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12789e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c69893)) (.fork (leaf 0xea1b432845) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43a859) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c234466851)) (.fork (leaf 0xda19431845) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x16625449883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c434831) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11d80a)) (leaf 0x1822c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2022043f841) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d639c728e3)) (.fork (leaf 0xe21b43282d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1a433827) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcd593242)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a432849) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10c14b) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3344684d)) (.fork (leaf 0xe619c31823) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10ca17) (leaf 0x85)) (.fork (leaf 0x15e27c4780f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3b472865)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa33462845)) (.fork (leaf 0xc217c2b84f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21b43582d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ca19422825) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x120890)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba16c2681d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf61d439833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11e88c)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d6334658c3)) (.fork (leaf 0x1021842c851) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xe21bc35867) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21d432855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd159b244)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1b21e42c857) (leaf 0x123896))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc33857) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844f891) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x11e23445883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4561234)) (leaf 0x1de2fc578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3585b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61ec35863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762bc568ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61dc39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2981b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1021e43b869) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1d21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x1111a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219431845) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5b036)) (.fork (leaf 0x340580a012223846010) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c437851) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a232463889)) (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x2023846f8dd)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4207c0e81b)) (.fork (leaf 0x13e26c4781f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d638c6586b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121812)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61742d84b) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc33857) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0xd619c31823) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e470881)) (.fork (leaf 0x15e27c4888f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0x10815d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x10817b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de3ac578ab)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc8589310)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xba16c2a81d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1cc32863)) (.fork (leaf 0x15229c52889) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca19431825) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c53867)) (.fork (leaf 0xf61d439863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc157b2f4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842f851) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b42682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ce1dc37867) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xea1cc32855) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x122894)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21642a819) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3ac5686d)) (.fork (leaf 0xfe1dc39837) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32829) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16629c51883) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xe619431843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2444688b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1bc3384f) (leaf 0x139842))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb6565234)) (leaf 0x1de2fc5788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ca1d436865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc31853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434839) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e234466851)) (.fork (leaf 0xea19431825) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6a054)) (.fork (leaf 0x1a625c49883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbf57723a)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d232462889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1d239c728e3)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be3646b857)) (.fork (leaf 0xee1bc33863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d439865) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xce595242)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1d21c434865) (leaf 0x133836))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xa213c2684b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da39452865)) (.fork (leaf 0x10716f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xc217c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xca58d240)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635469893)) (.fork (leaf 0xea1a432845) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a25449815) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc31833) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc357f23c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c32863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x112a23)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe21bc3384f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c336)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21dc39837) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1922a444809) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11a804)) (leaf 0x15e2ac5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec3983b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61ac3182b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xd219422825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x106a0b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21e434865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea1a432863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x5a034)) (.fork (leaf 0x1a22c448889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c437869) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbcd722e2)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19231c62889)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2022043f87d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1da3ac668cb)) (leaf 0x15e2ac4582b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xee15c1b817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d638c658ab)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcbd9031e)) (leaf 0x1ea2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0x124818))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433829) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xda19426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3346284d)) (.fork (leaf 0xd619c31843) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2444788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2ec578ab)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e636c69853)) (.fork (leaf 0xea19422825) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc29833) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc7d8830e)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61b43584b) (leaf 0x134838))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xda1ac32863)) (.fork (leaf 0x1111a7) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca19431845) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x1a62cc49883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c63867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc0d7a2f2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d236464889)) (.fork (leaf 0x1021842f85d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1da1b43284d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce19c31827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb214424809) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4781f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1d439855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122814)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1dc39857) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844f821) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3446688d)) (.fork (leaf 0xd619431823) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb5d64234)) (leaf 0x17e2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762b4558a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1b432825) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4778ed)) (.fork (leaf 0x1021e434859) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1b23542c855)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e234466891)) (.fork (leaf 0x1ca1b432863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x6704e)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c428831) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d88a)) (leaf 0x1e22c4578a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232462889)) (.fork (leaf 0xbe15c2781f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c841) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1ce1bc34867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23bc758af)) (.fork (leaf 0xee19c2b837) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21a432829) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3344684d)) (.fork (leaf 0x1c61cc33863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1da39462865)) (.fork (leaf 0x10616f) (leaf 0x13a844))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba354668c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1e61cc31833) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc9d8c240)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61bc3582b) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc2d7e23c)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d636c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfa1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c244)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b21642b819) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a433865) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c48821) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da344668c5)) (.fork (leaf 0xe61ac32863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f4768dd)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e639c718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb4d62234)) (leaf 0x1de2bc5582f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19a324628c3)) (.fork (leaf 0xba1542681d) (leaf 0x12781e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca1a432825) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61dc39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xf616c2581b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1021e43a869) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233464851)) (.fork (leaf 0xd219431825) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5d03a)) (.fork (leaf 0x12e25449883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbdd742e6)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043f861) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121892)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1121ed)) (.fork (leaf 0xfe1dc33837) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31843) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb215429845) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2d857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba3546685d)) (.fork (leaf 0xe21b43584d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ca1d432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61ec39833) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x120810)) (leaf 0x17a2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742d84d) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61bc35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde14427847) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a453889) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ae35469893)) (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2644a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf61d439853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11e80c)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021842e851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d639471863)) (.fork (leaf 0x1da1b42682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde19c17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd0d9a244)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20230440841)) (.fork (leaf 0x1c629c51883) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3346284d)) (.fork (leaf 0xe619431823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239471865)) (.fork (leaf 0xde19c2782f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb6d66234)) (leaf 0x1de2fc5782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b45588b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc31833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1822fc5789f)) (.fork (leaf 0xc21742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e42c839) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61b43582b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d432863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x73066)) (.fork (leaf 0x16626c49883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61dc3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbfd782ee)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b234464889)) (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3ac728e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d439855) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xf616c2984b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a432849) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31823) (leaf 0x12c828))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x4e01c)) (.fork (leaf 0x1a224446889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x108a0f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c6b8c7)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcad8e240)) (leaf 0x1ea2f45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023045f8b1)) (.fork (leaf 0xc21742a84d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e638c69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635469853)) (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc357f2fc)) (leaf 0x3603c0600b11582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d63346588b)) (.fork (leaf 0xe619c32863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15226444809) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c4b857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xf21dc39867) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd259d338)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x132613287cb0e2e1c4a263cab10f96131652f8a4689771ee43dd847889731cb43c944b584ca1c5c3a6871289670fd41f88258895f26144c3825489571244254c6110bbd129e4ac895d157911e64848478894b25344a38abc89470e4c1ca825089432abc539885d139e26e2108c21111c211e6486825a88ef0c14128407f80fe1f9a23acaa50c22024411344738e5a261c38944718f3a2d343cb44578d822a7c07d8451823e048412c444594da297c2f3443f8c26177a21bc8b3116e0952217c5df084f0e3c1c6825088132a941188af90459084655688dd042223821fcc38106fa09421efca9f088e01f407943d78e5a2a943088aae87ab0e141c1825087a7119423888b1127d0f461ad836104b10f3e7a08f5085430a846cc43c18542365a1dfc2a11b290eee1508d92876f0a846c841cd839a32aa1d9c1cd19510e8e0e68ca686d707346524359839a328a146c28d19390d261468c9a86830a3464c433d851a325a199c28d19290a3e1478c7e86470a3c63e431f851e31ea17bc28f18f10bd61478c7685e70ab460e42f1855a306a177c2ad18310bb61568c1685d706f45fd42a5854a2faa174c2a517d10a9e1538bdc855f0a9c5ed429b979a0abc14d8bbe85cf0abc5dd42e595321c8a0b2ca9b02c9015654d8054858f2a8404b82c588d6044215bc38b04a10ad6395879a8567098c35d88bd0d690ac608a8aa0855736b46d782a385ca2aaa150cd8d0002363a015caa1022200ac08b429d80fa01da148c98913160952027caa9064e013c197409981322a92147cc7304ca31d2146cc91192605863978aa502c22aba142cc8115e6320a0e6cc9f04d23282005c00b18b23122005c2b1039a0ab460f829f18220aac60082a517e20a3c1468291053a0a84142800b1e9e3d345c0400b80162e3a142c28517390a861508ba6853b0a745da429185222f12146c28d17a90a3e1518be2839b0ab414f81bd054a0a9c6198c351842308c60e8c0d181e300c5fe8beb17ba0acc14d828f177a2efc5dc8bad039a2eaa159cbcd178e042c55042b1986e3112157c2af175209845d542af851e2eb2156cc1304ce305214fc1bd05562ffa0dec2ad055e0a7c14d828f179e2f445e48bbd177e2ee45d681bd17550abe1538bde855b0a945f642ab85560a9c1518be085570a945f742a797ae000c5ec42a597ca098c5f342a3851a0a7c5e9428d85220a345e14291853a0a445d9429d85420a745d242a185420a8c7a68f4b16fd0a8e0058b8c85430a145cd429f851a0a6c5e0428d85220a345d84291853a0a445d1429d853a0a7c7a58f4916f90a7e0058b8a853b0a145cc429b851a0a3c5d7428d85220a345d0429185220a6c7a48f4716f50a6e0058b8885230a145cb428f851a2e7c14782911e8a3d0c5bb429180162e12147c28517250a36146828f1e8e3d145bc428f80162e1a146cb95050b2a6c5c8400b952e2e0a004c009167e002a13fc009167a002a139c0091676002a137c0091672002a135c009165e002a003c009161e002a002c005159a001a134c0051596001a133c0051592001a001c005158e001a000c001158a000a132c0011586000a131c0011582000a130c001157e000a12dca9d15322ae212cca9b152e2ada12aca99153a2ad2128ca9715362aca127c00b152a0022125c00b15260022124ca8d0015091e545800a84872a14005422594fe002a111ca2f00150866516800a842f2594005421190d6001a103c869000d07b639f800683d71cec00341e98e6e001a0f3c6cb000d0796364800683bb1ab400141db8d4e000a0ecc6a1000d075634e800683a71a6c00341d18d12000a0e6c687000506f634280028377001c34180048367001c3408004835b001c33e80048353001c33d8004834f001c33c8004834b000c33b8000833f000c33a8000833b000c33980008337000c33880008333000c3378000832f000c3368000832b0024334800a83230024333800a830f0024332800a83070024331800a8303197c004417f8cba00220bec659001105ee32b800882f318bc00441778c5a00220bac62b001105ce314800882e3189c004416f8c4a00220b6c5a9001105ae2d3800882cf169400441638b4600220afc5a10011056e23c800882af11dc004415588e600220a7c2f70009050617a8004827f0bcc002413d85e2001209dc2ef000904e61768004821f0bac002410985d20012083c2e70009040e15a800082030ab400040e38556000206fc2a500110376151800881b70a8400440d9853a002206bc29b001103560be8004818b05ec00240ad82f20012055c177000902a60ba8004814f05cc00240a582e20012051c16f000902860b68004813f05ac002409d8282000204dc13f0001021e09e800080f702b4002407581560012039c0a9000901c6053800480db0294002406b81460012034c0a10009019e04f800480cb0274002406381360012030c0750001017e039800080bb01b4002405b80d6001202bc0690009013e033800480970194002404980c60012022c061000900ae02e80048053016c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2a7a07ac0f5153d03e607c8a9e864f0c9c554471184c200b2192c32515510be600282f889f713ec557470f8a062aba280c501155d13fe27f8aae8b5b09bc2d6406f800601ba386c2650e2508ae1158aa4845b08b4552422984522a92154c007055108be1178aa4869f0d3c555432f865e2aa2196c32d15510ca61948aa88e1709fc544435786ae2aaa1a6c34d15551c265268ab0801300245484707948a2ac2382c7e715451c0e5278ab08ddf292c5584661948e2ac22f0c113154104460888aa08a2b1784558451184c61ad218fc0090cc10bbe288851515750a9e18f82a718ce317c62e8a9f024e2a82153c2ef188e1bbc54f8c3718760a9c61080b918451c06144826c8dff204c5a988168dfb0c3c18a82508193033406482508df724e45b0893e8df3337c3d38ce08def122c1284117822e2a8215ac79f056907a623881e90f46096a1a8caab069a0d4416b805b04b11bd651086f393e62d8c4f546a78d4e2f2a177c2ef18a115fe2bf8f148de315fc78946ef85de314a34dc69b17ed1a463488c068ddb28644f946eb955200ec02e83288dcf3bbc77886e70b222aba374c58d0afa2aea21ecaad087210f4554885711c91b9e7778a231de10d8e70083631c051b96729890f1ca91b8e554832702720ca2370c885062224ea36cc7b503fa096c36bc00504b11b566b988351ae11b4e6a18d1f1a4d0cae1958aa881e32a7c0798ae501e11b4617185028d9f2aa4365c32f0d932b4419546c7819e193c13646c382ba2a92360ca5914ae2af235eca5f14c62ab416684dc8d6f2aac17e84650cf51ace252893e8d63242c4838abc895312a455846af8592142c27046ad8d821aae54f80fb15a203da354c2cd0bea1372345caa5012e186c34b44fd841e0834128440b944212e21b7c40b121e2ab21a9c35315550bc63b3876904a90bae243855d09b90ab627e8aae853f0984345428f8ec21d6412a428d9546297438d87e6813b02740818250850b22f445c825482372a841588adf0235073650089770cf906f61f983ef157503fe700836f1c05034e49e8b651271002e14286a9039a0a341528c8f051e0bc4175800b037a0a7c1568c6f18e230dc07f8c2118ba2fcc0698a9e81ff2fec60786ab1842317460180ff15411aae60e8c0b183630c46208c4918a90bae1758c2b186e30fa178cc3705e2310462b800b18e11aa634c8cb8850b332c66486a9050a32ea354c2a519160d241d983238d3232da152c3230d520bbc62b82a505e2310a354cc6d05de314462442ef854a30dc61f42a78536309a152c29b05d630b214dc2ef0d521aac15282a70d4e0a6a355c69b17f11aa63488c088d4f2a845e3805317911a966bf80071b011a8e6dd80051b791a866e488851b951a7e741846d1d0917de77285731dcd15fe2bf8f110bee3c3a2bfc57f15611a76798827f1e650bce79c80091e750bc61758c3105e61a4414f8c0c85d70bc434e869b05d51a763488c0a8d372fcc5518bf5099a2a7a34cccad0ed632ba34bc22715491a565518a5d0e421f9a348cc0301323012347c2dd061e0ae2344c72b0f311a1e25c825483d31e4c0f487968d0b023c12c46839a6634d43fd8aa28d0307f40df467f956229145b38a4c856f0e1c15b423184622a9233ec9ed16aa27d22f2c5e5156119ee55583d104b2011c28c4679956229e44be8a448cef0f8408483e687af05841eb872d155e19d617184f88ce725cc4ba82548ce301341a6404f95520cbc02784e509ba050405582588ac3155c2b08aba8cdf209454f803d01e919b60ae82268cd7157c24484dc8cd3142c28682588ccf02ec05f8250893f127c24e82508ccb15642b18aba8cc7229c457825a8cbf00140bc817705f1197655688e116ba238a32cc3d10651195e46e8aac8cab17d424385ea8ca73b244e58eca8c6311e41f1862f923a248412d44858c5e12144f5462f93d6260c557462d923a2464490825b0f5e2af2315ca0110f227b22b9c57314162aa2314c14b0a55189e286814b09c11896286814b09c5188e3b881c515fa06fa30fc2e3155518565528159047608a22cbc3770b2d014e0298aaa8c0f0b6c20083e2848334cc1208d348bdf028412c451d91a21472017c02f153d173643b82548b8b233c2e245c79e2e188478c45c590ee24ea2bfcf0f1e2215fc5308aac8b7f26044bf82548b7b339467d411982322a822dac8e51559167623f859c8b671c6438945b19df209bc77d43f79ca60fdc72a45af82362a822d5c25b10a2239208acaa115ba04522d4c74913e1169e7128e3a8b4b3a3c1358e908b433c6c2d045a39646179a2bbc5771e4916862bb8f2287970f2c556446d88da2aaa264c7430e5a13222cfca7514de2af22cec5f50bd1166e4de8aae8b331d444f945978bea178a2cac7c30e2505a62cf816887970f2458a83ca8b271d1441587a10f35160613785808b0f3b242878eca8b03155428385790b5915fe78785fd1e2115de78f82731e4115ae2c28aae8acf1f443e782548a8b23342a245478e9227da2a2c8cb04a914d65388a77157914ae2708b1509c508de69982371a69148e3a8881884230844556451d919e095228ccaab06aa2c641a8450590f627ba1aac355155513be139863089d7178c55844cf86020bec12844cd81061b0455644cb89ba1394055850b04b111de185847680ff01f403f8a5f1559) (ReplayFast.packedGroup 6 0x219e105820904a121961618730850f20d4143881090c709c413d88168933126424b825090bb2aa41668571064d21662fa85ea90ab2ac452d89710cc1113622689571559214e4bc897b04a91126429894f08922ab2429c9531551211e4a7894b15522a7c2b2803d06510b3e16788591551211672f8e6107ee391c7148e3290872ab44a5865690831d144108818907f1d6c36e88108c0b2abc28486050e1d1f5e54f80fb15b603d21b5caaf0c36057427c42f78efe1f5c69f87830542354c17b86a10fce34ac1b58de30f0a1fb46a086a51c1a1e2c2d38d571c4238d419e83a31bca37e47078e231c6e1fd4726880b1cbe209c737882f078220ec75185771d5e0d2476082f31da2168434f87ae907b3aa475f47979d523aea1dfce9f1cf60efa3cace571cd10d061a08e488f2338bc724478f9c5e390a3c5ce071c391e1e1558df08f0b37746f846a59bba37da1b5c6a506d51a8635286a08f0734e46a747819a7235523bfcd0d1a451df66868d2886b30d6467d40bb8176335a3bdccbf19ad1c9605d8cd08db332fc668469d876e1e5c72c43b786821e54722434186821e44718434185da1e3c70f42ed85da1e2c70442ed85561e1c6f942ab85560bb41a083b71b450aae1558dde85db1a6417687851acd1a662fb87831aa117de2d887811a7516c62d8877f1a4916c62d8877d1a1d16c61ac877b19f90d6617a869919cd0bd605d835919a50a76131801307aa0a7205dc33305ea3302016c00f001a098402684cf005901de13180bb00fa080c03b45958f5a07d436c42e78eae25bc132872d0e36165214cca7d0e49016614c805885370a6c62682e70d3a3192199c29b066617dc627457f8b6215fa3d3c7a70afd1ee62d887b890771e9c3dc48399d8e3b5a41bcec51dad20c67638ed4905f3b1476a482d9d4a3ad2413cea51d65202e73986909007394473247ff9c9e39923face511cc51fc67278e628fdf389471e47ed9bfa384a3f5cdff1c251fa66ff8e148fcf0eec6f442a19ab60a823f2cd5d05411f5e6978d448fa734c46a347d19a0a34623e0cd071a35002e0058cf28f7f002c678429b8f7e0a6c61447bf984a30f2179cf2905e50ece79382f286933ca479643239e4e3cb2152c2a519b50ba61528cd880170a940058cdc854f0ba466142a58f7e0c8c1d98349054e0a9464647bf85d2331a3ddc2e919890bce79582f28aef3c742bb457f9e1a15fa3dccf0b0afd1bc678486f08f5f3c1c37845b19dc616c23d3cee10b611a9e76f86a68d3f3b74353469b9db61a6a348ce810d210f0673f83c08b4b39f42d2869f1d1116962d28e948f2f39043cace2d0f23386c3c7ce050f1737bc3c3c2ab1bb50eee6d583ba874736a41d1436b9b4e0daa351cda506d51a866d0834085570edc35086a31b3e0aac6d846a38d4636fa350c6a11b990a866b782a0867b35b419e42f79ad60bda36acd6905ed1a966b282ec876f1e141db86a51ac61b546ba46a58d4a360a3c2cd4d0f0734dc3c0cd210eff342c3beccf90ef7338c34ccccf06b30bd465e433398c60b9a17ac69d0d320d641998c8518c20bd234cc69919611a7662585f7984a30e2157cbb9055d0f3e5db82ae85e70f3c179869d1e6d0bce1798f3e879f0f3c2fb869d1e6917de1798f3c8b6316c477b85f71dd916c62d88f008d4f1a9c77a85f71dd51a9e2d88efe8d371a6c77985f71dd11a6e2d88efc8d231a4434f8e8c8d23169474c43c187821a7c74543c18b4a3a5a1dfc3bf0d3e3a1a1dfc5a51d250eee1dd83bf055636e21dfc6a31b8d0eee3508dd487470e8c1dd82ab1b6d0eee3518dc487471a846e9436b86d60e8c1558db487471a8c6e1436b8d4237421a0c34106d60aac6d9436b8d4637021a0c6a11b9d0a8615083410daa35f21a0c6a51b150cf61e0833d0daa35ea19ec6a51b110bde1df82f70daa35e217bc6a51b0d0bb61dd82ed0daa35da176c6a51b090ba617483a3054e32241a042e98d3232d2173c2e706d60cf417b8c8685cf1a6465942af85da1a4434d82e9055e0b9c3534779807e2a7a3bbc97b0e361f2c38647759cf239dc3ba8e77089239e23bac94f155918b648f862c885f2ac4307842e8d732ac4309842e887b10d421e46b584c61ae435a46898f3e1a22368caaf0c1e1b423b5c9f30b222aaa347c0010d1d050e13284830292050a35ec2630162024403b45e994ba1af22cbcab106ee17d42cb8b0b0bd11a062cb8ab08c3f00ec340450394422abc513861f0a0516ce13285b28ed3098c04a807689ef143431442b980020b0424082b889eb098c03e837900ed089e55284f509ee089a1c8cab1072210fa239c26508e512ae2558ab08ec70f9c58d83e885671b6c3e282b28eab0fac56f83e48bcf04e40a084e08bc72ac42f38b290bc51d4e55885e91616178a08ac115023113264c384c8815f099c057474d8bce2ac22efc5df15611d1e2f48ab089f313e455747438fd62a8a3a0c7e915450f161e28aac8e7f0004422473d84de28c239dc9bb155d1ce61398a828e6f26dc557465b937e2aba13fc27f0cb503de07b8a9e8d9b099c366473591c62ab2399c8df155905960b081648e63000415c472f91c22ab2391c26b12cd1c7e4528aa88e3b228c554471984ca050a1e1c3c315590f1e1e38aac87930f2455643cd879a2ab223dc26b08f51c4e131807681f703ec54f40f381e6))) (q (q (ReplayFast.packedGroup 6 0x2a7c412803701e92b7e3e38aa295ab208441281c2959b1f1c34a4acb82a6062c38c44e7829614342734ac9856201940884ac7801e004c36184990e312b1636e851c95872ae4015867704b102e605c8aa0958329e42a28a50957f2a8408b81150116011c3344ab99542047c046811680d703cc03580f48aab15544654ab79562081421f4ab586e6030c22f89ce83fb337c67081f503fa0962559c46b154f025c1f040a78382029c0e14a9d8246049455d42bf86ea0b8415f4a9b829e096254cc09509e9289e75c882f107615dc7608ed10d3e1ebc2d08a26945706340e0433385360ccc4ed8c46881f1124236840f1285236e40c88350d162a82405ced10d3e1eba392c26904b50d664298874855f247c6668a9f055e30dc39285bd14160d62373c6e711b51e9e37387a68eeb1dd440543bf94561dd41df469b8dce1a6a2d2c7750b491eee48f87ba8d43244c35042ab923e244c48b82ab1bed1a8e48986a28bef247c48b85f71aa90e8e48983a28fcf244c3f342e9923e0ba2153c91f054d02ee48b891f01750a9648f82a48f0f245c48f89130f0d16c648f89170b610ede48b8913123e0eda176c917123e244c1768e1c952f245c48f87248d33247c48b8698952b245c48f85f71a9d2a4e48f891706b10bd648f891705e90cce48f891706650a6e48f891705350bde51589130dce1dd417b47d180161f423e0c00b0f810d0648f8913122e0d0241dc6e7107515fe373857e8f731b9c3dc46a78dce1a9a34fc6e70d3d20b6515882c904f28ac41343c18eea0f02348c7751cea1a42548ca2b1d412a3e5158ea285a30b3c1688aac8b07185c2c18467052e191418f4a8d953e048401b80fa9517057438c404b8382012c0e341a3955a0b342198373078906860d081a304a12a263698d091a212a1e4fc89ff15791fde3fc87f704b52a16550846b022e0ac4049804d04a12a0e526847b15752a0607c8acf01ed29fe3998b5b0e5d29f646088c304a929b655080b7022d279e09d82588807279c40943fb87f6100c55d476b8ed627cc531ca21155d29862668aa286130c0c184825094ab2ab421a83ca934f2ab471583f7134d293e1948a4d86ba0d7c55d4a4b90fa29264a5893a948f37b45558e0f1c2229161b18df51bae378251cca2b0eea3a9c6f68aab1bc637d47088e231c6e392c72f8e6f07823a8c75788391d563a842d28e6b1cb6391c7198e211367382c70683631bae1e1241cc6e71d8626cc41c87b90d3e28c62bb87af0b42289a517c64f102128b650089f48f7f2084551400b923e1efc00581ef1999002e174800a94573a6c24d8e9c923f32040a68c828dcf1b9c5554917855e2a7a489c913123e2ab23baca9f0eea245c5544a279e5e0bca428c8511559288e05a818d1391287e0c78a138b0a154a506ca9f017e09c401880f294171be465d49f1955e0b8c4f4c58509f127860c689c2873f0e9c1cf80f28087010c01787108b3b2ac4307859c93bf25dc450825893bb0b6c1f8875493b7317c0938c5c840f081c32d49cf886a10b24e5c0ed01ca0f124e4c04d1385271e4b88a50938b270455549c380621c422a3ca090a8d1cae16189c08e4f095414787270e55270616f87308113022403c4207840e1cda300c601137f17b42f549bd818a0962472c8e50e3d0d9e1b382589377024403b49b980fa1af23a1ca5f0e8526de3cf825a93673b4476985871d6e3af24d8c8490e7d26be75e8ecc935b17ec13f49a79c66264e7238e5a879f2a8c3a08b4b0e850a6e61b829a855f0f3c01f82ae931b382c4c1cde11be925de556808107ea0f2a0f7ccdf03de33824b7ce53080e3952470c61b05c60f8459683ec8e570a4447041ed8e56196c0f6879a8a032abc1568b190a0125b67558ebc92cf337c3da8ce092cb187430786ee92c70a8c1f54961823219dc228495f82422a824abc98912ad18be729862f1ca9256e50489ec83cb16d40f2865692af212c39f495585020a4c46c495386260c3412849418402080c1284933811602ba492ccdf0f5a338246dcaaf1d72161c4178ec11da2236a48fcd9b05a2367248dc00104a1245e73b844d1cf1244e6cd82cf1b39236628488d8921334cc3fb8d3491e7114407a48f183aa1e6a472cb410e3904de26680f28263317c62e8131026e0962471c70d04a9238612a87150e19237e7258e5e80f301e438948dd82c62aea1b7c36f04b1236e41d869f0aee1ebc19185a1076523662838aba91af28243a48a2113dd23566888d2691a71aec288468d85f209622d5c68d053d0846556821108f21afc2d5485188f2096c4288734919b2ab442b8a6b0cad232e2bd855282db05b455d48bd9542033c14481108bfb29b42fe8aac8183177c3098aa4817b02f40608250915f2aa42b2803d064d229e12a875b053d2296307861d0e0d228e4108745103521be2fa886e8393070c57881c891432ab416583f107991d6e3ad875704a9227e0c58250913b118405b842c91371d3c3a582549133120c240825089372634558849b13062aba44ac32916260cb2448caad0d7629ac446488f8e9616ca446caad10ae210a445c96d12de095243ac84d0e7d079e55686bf0e86079c39748738bfa17d437748718c261884383408381062a7a437c5fd0cc121b63a88a0313ed1bde24486f6857f0afc398486b85c21cc22cec59d156121a655886130bbe) (ReplayFast.packedGroup 6 0x12bc55786c311b514be01485c90baa2a84555852f0baa172401482650bde2b1455086dd0db609542e885bb02da2aac2eb84d111021cfa297c3e5012e2a9206fcaab027a03540bb83d108a2096433d80470072117406f806e89a30ea442f808701362abc5458aa4821f2aa4552815d151608ac28084f90a5e035408783d109a209621d4c6c90752217c2b546c985461d520b6c6dd04ca1b6c12a8a9f05a22b6c427884b02da051c5558aa90aba0bfc1e886c9009d17be2f78a9e87cb0f9c58b83e48bdf052457e86eb146e099439d851d005219342e885c90bae17542f7864d15d22a8a2f7c18b0e322a8c3e38a5115ce0fac08386ff1626157c0e3804b0bdd2bf63758a370c961cec014864d0b7617442e485d70baa052457e8ae915452bf656d82650a3a2bf40c5893b0e3222145558b230b8a159c12a8a5115ce0f9c04c82b315452c8e554803d0aca0cac0e280a107a12b6e55683cd15b60f1a375c46d0ba2175c3758aa502a2051c0c587188dd7192c132873b0a3a1bec49f844912722214375864d15d22a8a375caa9031600f42b286e304b21bac0a481c4946f00a432685bb0ba2175c2ea8a371646297c5514b2d85960962591caad16462b6c1e38aa314ba0b2c5748a3496472ab41e68aa314ba0b2c5748a3492c7217c4b14a358316157c0a4852b0e32029412c804b16261bfa39dc0290c9619342dd85d10bae175439d8a37146a2c8c39d8a5f15452c8e5568b2315ee2a7a591caa910fa24ec22483cd1546297444881490596062c2af87190a56029412c804b16261bfa57bcaad059a2bda39dc0290ba217242eb85d515461f1c0c581490e752bde5568447079922460cd819715ed1cee38c81610dbe231c51d86c30e760a8c3aa8aa08dbf29445738aa1154a025c1f3846b1555130e224893a859f025c1f3402980521f1c5514029953e052426186df0c9600a455688bb04ca16ec2e88b2314960954556894b11762a8c52f88910d760b3c32b4b238c9a1b7c0a48aa916462ba45514b0b955a252c45d8a5f16152cae02381149647062c57f8b130dfd2c6e1fe8aba962720945514b0f92962a7c57f8aa894c3298454f4b0d955a2bf40c588bb04ca297c37f8825153e2bfc5548a4b04aa2c2e44886bb0cae0b3e2af82cf09b92bfe2b28aee95fb062c4a58a9f155200f42b281c1154620943e386fe95f7011c12c4af79042226c4094af58f8e297c52844d180720caa261c6df0c9600a455685d10bae130c44084d095bf000c4cfc40104b1134645d893b0892252c54f818b133e252c554844915560bfc268499f9552159438c8aa915560bfc3658adf133d134655484d109b2051c1e8832e95df00f40e04adf82a22a92261c8810dbe192c0148aad117616ec2e885d7127611244a58a9f155215742618aa90aba021c17584e30276029412c80390cb22aaa261caab05fe1b2c0278adf0986062c38c4adf89c6051c4cfcaf50cb32aa417f86588dbf00a455685d10b92175c2ea86df0dba1b6c54f899f095e2b7c551416d90960b3c1758aa881bf037c0b64adf954209943e38a5f15822a9404b8aef03161c640a28adf15552bbe550809702a22aac56fcaa10e4211ac0848add84b21144508c0470231267e2e885c9133e1b0c557499f93e22aaa43aca5f0e09213604b8aa4902f000c12d472195662a92365c13b027e1b2a2a5caa9059a013a07cc85f0e7d012652e8a508053157c024864d0c6618fc2dd85d10b92175c014854b01f11a564108aa28a6325e434a43a990be14c2115caa5045e2b7411540f9805222145518adf102e2bbc54f80370f8e099404386c3038a2abc550812115d22b1436f86dd0db621d407c8255095e0ea455484dd14ba1c8442683591422267c5284aef82921c6256fcaef15be1c624cfc9a3133d21d636f895f150121865548447115d1a5643b887481f32a7c01c844701f114c643084f88053062c01486950e322bbc55187c7102e14c2574c7c710421bfa40bc1f703f606f2298caf7102e14c456a4ac79442035a34acaa3158e208434a4ac78f8e2bec41286fe8d2b021c3a888130d8629045578a2101ae2aa4354886d06e3220c440856681af21ec2a34029961600a43e38aa280532a8c043809b153e2b1c55780290d2a1b7413286db04aa22044c48aa1153e0fc43a88ae90966114406b837114422bfa34acacf04ee07140de80a103f612ca014ca9f15fa2a8436f83f115f62ba429184b308a220d401486949617062c0a4871895ff28244fb40298052046a57dc09b010e2bea57ec09b010e2a8c410882515f7012c0e380a109650dc65548371088e00e41944acd906a2b3257bc83515422b365668aa48e9f290c28e874f10252bd601c825895e721dc39f4ae982a22a9256fcaf309652b3604b86968d2b1b7c4af80fa8a6300dc54f40498a62012206dcacd1545035e36f81bd0d2a00a43eb80db01ae2a941048613045a025c5504695823620d4420408395560d4c1ab8ad7154101262e885d715ea1934319863f0b761744024818b15462a7c01b8ad503ee07ec0de404995be0eb4041818b0292137434a80490dfe1b7c5744af583162bbc38c84b302a22a92579c15115492b9e53c8ae695df05142594aed92d62bae53c8a508093015c02481c492bf257c54f4ae9953e00dc3eb8277029207140fd81bc95cf2abc5458aa495c3)) (q (ReplayFast.packedGroup 6 0xb5616a873097072aa42ae82c1064d2e0643d8969144228044fb4b7f8326255a5beca9f088e00f4078429d81be0a725bdc7c915452d464fa8b5113d52de6550846100552dde65d877b19d233ac0f78ccd0db12db6556894f0e5d2d9e42582850e7d2d9672d8e5d0dca38fc3c7405380a62a825b1c37b11762ab23e9c7d31a3e34aa5b0cb390bea1d4a5aec94b11762512527c88313d922b60088017056e0b7422f83e0905b38047018363115a2aa2413caa90ac2293a348c69110591b5634888268d471b5435142e985d233b2547c2a519dd20b6547882c8b4b2a3c75843bb8b4a395c73643a38746244c1dd8dea967b0e8c6f34a91874637922d2c5a515210f0673883c08b2316445108aae8b231644555427b84f62a7a565c015167910de0cd8197110610da09ac19d026924ce010893286b3067c1ac4963944225f42a3472b8dfa094437b896283db07b455741e783ce2a8a1bec30d06fa1caa4e4c8bb15e91e760cf879c821b05145654025821a009408287d692af02cc4e4486590f2255a060c7c715621f2406046cb89020b84432429d801a0a72182c6cb15510afe1828493057d14c64678530902f149c40b448989120dd4161868e94ff29fc55649e1817e2782068c20301a20e2c3b4474b8f861c5c3a5870c912b2254554477b8f761dea5adcaa10116045a204c40915492d56441888104a92d3e53c8702969b297c3774b4b8f8e19825a4c73104a12d1e42b8a6b11cd2d0e73783c0898f2ac44c584c6968315d413f4b3f85221c1a59ec49913812cee2b4850709c92c364be8ab0840f081c12d479d833622cc42f8b0c88130a24204470b809a04620ecca690e15074e0ec81d30f392ce6246848f04a12c3e232842c819f2a8414480cf08ca045a05cc0b9153d1dd63ba88268ca7194c557436986d22c3c55d4b3385ea2a4c2de81ef19992cbe550811715ae16ba591ce5b162f2a4473585a496270bfc51a86e09507236c54149b78f4626da588c021003e04c454f4a6794ce1c2a587ce011616380a586c673109e1cfa1b4ce031c020da4555436d86d20db455d4b0b86da2aaa3cac795077d0f661ec8e3e95fb3ab441c4aeb917e2baa57bc0d315d70ddc556487d91020bc22e6c87d0b992b9e5588515164e1d32560c6dd0db616fa545c767130227aa2fec5fd15452a06557850d02b2140252dcaa10512045a524c189031a0942469ca81153d10de510828f13d504d621b88d2825f236409781350cd1290e09f8258947f349c69e4333953e30dc199480b9d82202a51ac94b1551283e14888810e7d27c61208237157524ce228893293ab286c51286b0919323144648254931f2204462893a8acf09542b386db10210bbe091812505de1142371c0e901da1b8c22845c5929622ec52585c504a925e61bb86130ca9258e16e837510c921ae45d8a48904b124c435466784a2199c38846eb954a186c33640c7818e043a354cd330fee34d2297caa906562c44194450f895e2baa1d4caa90aba19620b6c1f703f62aea087c0930e25037e05880b304a100a60a485d50bae17242e885bb0c7e18cc32680290a5e2a7c1d4810f0dd620940b68aa10db61b744b1855d09c61aa42878aad155e12bc06f8a5f1545205e2878525155e09644ea881692c71f1c55148db88862aea412c8250f8e2a8a412c1490dfe1a5455146eb84ca290c56286ea821f17542eb85c90ba216ec32680290a5e2a7c1d4810f104a236a02ec05d04b1236e04389f1155520965508aab16da296c043826515461f1c4128acd107d13465478eae821f13442ea85bb00522a7c1d48a5b04ca18cc31f85c90bae17440878ac50dba1b6c550885301be1f1c551410f953e0ea4326810f0f8e2a8a087c6ff0d2a2a8a06fcaab05fe09945288825155e16144488ae70136043c11580df0a0122461718754904b2b04552874f812e0f9234ac821104a15ae0c58afe89a30ea454f82650c9a2bdc0b6814909a21474551889103162bfc4318b1316a6204a1d4c14915520ea40b685d10b76192c3268af70a5e175c34a8aa9005217242ea84d11542231c2b583e515551a563a786950dfd1d3e2af84e30a4a28d45868aa28dd7099445d8aad0e7628d434a874e8dbf208c507870a8ad7025c55244d189a217542e485d100522bdc2eb8aa314ba062c36f44d18ba2175c0a486eb0bae17442dd864d15ee05b41d484d104ca21f412a81490ad6157c26e84e3027a2a8c51a8b0a89a305b43258a3f1276252c556816d0baa17442dd864d00522a7c57b852f0bae263c39d84d08dd725ac46d8aae875305b42ea85c90ba216ec325864d00522a7c57b85d7119e21dc2e286fb12962ab456d82d1075225e439d84d087530ea455044d18ad628d20b6c02904ca16ec2e885c90bae175456286dd0db605b4550825510ee13440a486ea89a31cfc55584d10d911bae2e885d70dd50ea6236873f15560ea44b1808701362abc5458aa495ef1f1c5514a5b94b62bda572cb11079129060ae85008a5f2a7c2ea85d70ba216ec326864b005214bc0a48a41147e15ac0c587190dd61bfc551855f104a012c0e380a104b21cec58789e5127528de36e86db04a9236e0c58a8b15491cee55682cb15b51bae0c586dd0db612bc5578a8b154915ae520864d0bae2a8c2b586db15d117860888ae50bc117be36e88908ad7208437f87450dba) (ReplayFast.packedGroup 6 0x31b65548439064d31ae5578ab112fa2d2c5514141953e2aa436786ab02821142634c5e115412d2e5588a5f1695319e43d89f698cb114408a4c0b9a66302c69a4c638e5a12d2004c833001131863a887c710250efe1df83b71c7e1b943ca4c5b886210ec46e49e993d22a924d8c4e90d15216e42d89b0985f139427085fd185d10fe1c4843e98b31d44409486d92d221b262bc26516a931565bd8205102531166668c44931b37b45558aa91bb20d8c4c64c5389fa177a622ca97188931463538a30989f1dd44174c4d98160962625c96f04b2311e72984011ca931162de8a0b0d3926ce6f68aab1bc637d44d94adf9ca639544b78adf0c5d05160a88144980f1eb43da825a97cb34cc69e4b8b93ca19824e6ca5f1545010630189be805f00bc0204711939a274c55e45ff956217b42ff8746806b2aa401a8711067e0caa599c3f71c512bf6213868e8f5f1ebc2d04a8f8b12293248fcab10bda180c3a649178bda17c455d49138bfa29ac26e405580a60152199cbe506651a766038be51665171e2e38afc877f2e2c5f28c07151e0efc4898917123e1a747344a278b8e289a41cc5c7107128e62e38b8b14710abe5f28c07055d1b9e2e386e68f172e2c3c542ab980e2f9454782aa8bef2f9460385f68fdf2e2c3f745a79716169a05dcbe501751e1e5f28c070f0d16c65f28c070b610ede5c58c0717ca2a3c1db4a9797ca2a5a34ccbe5180e1a6254acbe5180e2a52549cbe5180e2a4a17acbe505e90a6e5f2829a85ef171c5c582f68b7b301c2de47d1980e1f42005cc070016341468d43419716301c5f28a8f068115de2e385768b43171c2d04c4397163882620cc071a0130fe6038cfe987b2e2c711404180821c4261dcab10e8e2c2428a4c39867e045261acb7b040a1bfa619c035005930c60a48718985f05343824129850604a45ad4c2d82a21c6246ec4e111ba05c626e817109c130ae5548439115d05be55885ed0e8e05bc27242ed980e2e2c5f28ded05d928c62e387b9146130a63618acc95df2804554857314062bba42acab111762152613c97d0de91e063c086a2984b014c0b08792984700f460e4c21956229745a54c1f963a0c9260ec149038315c40e04c1b940225c44f64c19829e035412c4a4395520bec44a405b80ea016c5214c1787a22252234c469063d3056554887b0cf9304e42b8bd682a7054c0a2c1450e31304655485710649303e55888bb1699171e2e38aa48f83301c68087c0936b34b4369461d82c218744da8500981b17d455885fd10de2dd43774c0b847e2a92604c64f1025301e67a8b7b19ed2a2668f8d2b1511301655885f506fe1452601cab10712184c5ed4bfb97f62a825edcab117b6177a226c44d1551015e02b8258980313447604bff9562121c5fecab10c261a025fdcacd13d220525fcc4a50b6916a650485a897ef1d7437a489f8326227a5fac7830d410ea6554825900720ea25f9c2cd17e501de04a837900ed2fce2fa84e497e30b341974bef8f1e1e52571c3e915c60faa5f6cd33047634d251fc23f1a1234d46888a3e97d72a7c040844711a509b6144818f04e202d4326826c97d32f945508c4913b60bd25f3c33317cb308405c8c2297c7344c693881696c3184c1bb8b6093d3025c4f44be1952237e2579c833157923164628af290ff21e443f825497bf09445eec09507c12f6e59a85e48f931f24060839106ee2f5a5ecc7c30f8a09525ebcaad129616d25eac92316252f4e440886c96bf1d9c386465b8b362d7c32d4bd18326062c2514a2b806228aa392c401123a1c925e6ca9f02422eba553c61b154d2cb659684b3179a09625e7c2e30c362aca3b1c3f5011a1d8a5e6c66905f12f2e3e386fe9793025c3bc4bc78d4634f46a947798ef20f82590c4f717891de659083e28e3b1de438e47038e061c1a5e2c4b313ba0f9c04682589787052426e4bc1809a2aaa5dfc3c500e20f320a1c15d02851a8e54786a28d432a3c350433d951e0cf23f2ca8f0fc90a8654782a08f0f2a3c3c342ed951e0bb217bca8f05ed2ef61718aaa97772ab452f86568e072d643814bb984a205245dc47258e4a09625dcc8990cd214aa093caa1016a049c08b4bb78142027c0e34bb5955e0b8c36880a509f117ce2f9827e9767109c2754bb19542296e04b8a5a975f2a7c01b87d686f70dec45f8aac80d30fac03483e0975b183c30e8708975737ec52344c5956222ec2624ba99562231c38349918ae6264424d84dc974f112421c8447127622ec55649d78fee2a8a3deccdf0f7a338240bcd3f1a121dfa1b3cec91d96275c40b40ff9c02380c07f836690a306b40d98850974b11244a588ae8f431e843d284a697472a94144822d01461a5a5d0caaf12f61614052870e973f293436740e981d203b41934b9d85d6157405584e493d30a2434b497b93d22aba039c073045916ce4bd85b28d8b022c59746b58d8a1ad25cdcaab06ae2b5c1a94b99903a20ac40c4b9793f6286c4fb47cb8f961f3412a49af962e1a6c75589ae972b2074415881a8cc738043318e0297272aac2c7805106992e4622788da90d721ec4354b8f8b2214a44f94b8d812e11841f04a8f9ac209ec6af42a5951e0a945828cd4854b0a946764b0599be33845828ccc9717386470b837b117e2ab240bcec9102e3b2a5c4c85311c52e1e21a84c2970b10b421d84311575)))) (q (q (ReplayFast.packedGroup 6 0x1f9c3f685a71cce3adc61b833316ee30fc6888d271a7a354c351898d1472310c350853f0f063b24765877f0a4e04c464e4cab8172045455082c70246025c2288181122e2a3c0a5852109b53276624869c866f2aac5548aa5153e00f42c8875d0ae200d419a89eb129e31ea01ac271155200f42b88613110a1b3c6448337067e2d944f08b39193a307401a4c9d8312063464e8a489937347c69e881719361aa211fcd331a6a1aa411f823b0dad32a66998d35047e08ec1e84ca792762b044f54ca58fba1f7c3974ca38b4a3b02615c45f05fa30aa4e9c38d149108667648ecb13a6086455e4ca18e2a16c24ccc969133227ca64fc14b0a4e2cd62708b3509b5199e6ec8aa9155637b41b18c72806b2aa401e88850d9e2aac19f80350cce327621385249937259c2de48ad82962372394c27103810326550809708c2186c55582e3115a2f7c064804d06261ca408a4c998ae627ba64bca3710d5097e05c825f102132562c889710eba1bca4faca01192621ec36d86dd0ce627d2649c94b10f624ea1fec3fd080a2aea648c0a10a01070601e81c0826704cc0974a238626288a647c28f0de532366ab833c8e4b101c3924c8b83ea06fa644c33b0d9e2a7a640caa9007a31b263ec0a707a10bc6178867313e52dbe6748c3e866b0cd4193462393de2dbc4f540bf83ea188a01ac0bf006931ae0c4814297bf0adc5ef45478a8e312a612c4cf1665151e442854695370e3c54d4bdd811a101c1f14b65871e2f72599c42716372b2c1284afd9c16310a3e6cab114be1f343304ae7852a0b1a56ac0b910d50cd619a8324898731b4261832695a7019c03d83e4956f11b420e8942901738fc1bb85d51c523c1471b883b1c9615dc72f834916860bcc268880b0b4100d655483010069236e5548a4d11b50cb6236833b127e112419648db91b60cb217cc35b05f128e67538a47187a38dc71f8e4b10061dd475b8aaf136628e46218e531caa25bc29f892106cd2a6e04983e0950f079c7654a318b7a344a4c8c6f3132227ba4ccc99b1332195a454c5bd0efd0fae25983ea905b3804701882d11522af2516ce531caa25bc392496392de07f24abc69b11971bc42d047fd950e27ca3e4cde31be91c9649087248d0f0a3c343478b9c16310c719472986aa016c1f1471995560b5c1ad83548e2b337c67081fd04ce301a29fce3f1c7214fa342ce4716450fae1f583e705ae1a1234ccd530d45197e2de8d131a4d18061f580691535162e16e83e08a8f2aa401d83610655150604b8ba28a7f392c40188450eea2d0c41784d11d823b4434f8a308a7315cc4f9452995621f2c262432d865a2aa2292c2dd0e61102e4b48a2c88072634621432d865e2b4c19642079976396c5b2896f188e1e2c0fe87850d321a820f6c1ed040d079e292852704b103a60748585155505c671a8e4716ca2ccc72d40e981d2162c555416f8e62082c128416b8e2a1ca45af40e9954a03a42a0853f0a722a7c6358aa104160824555895701d72bf412840e9954a14f42a0853f0a5214e454f8aaf18d603a443d875d0b222a8c07580b90dba2b040b58aa11296100c3098979012e11140b788350ffa2b3411681e702c2028c5558aa1012e11ac1638b2f1572014c19f834b08a21e6432f85950a8e09e42f88c7d04fd05be63585910a7a14a429c8aaf01d22a8c54f80eb154209b43ae8b8112f2150429f80b908162aac55080970c26232c235895702de052426e81710e3217c46128a8e82df109c39086010bd60d2c2f88a8e82d72a844a58b7b0f8e1f0c0608bd9154a2b9c48f8389164e212c6388b67012e17f42f8894315560a8c3e4846d119616242a383e305062c6a075caa5153e2abc63580e90a7a14a429c8aa312c6252c43d893b0712030463f846d08061d745c0853f0a82184c61a820504f620445508835012e02dc44e8a6d024603ac56a80a702d62b0c63a8aab0b1205ba4b1caa50a7a14e43ae894b10f624ec1c48601018214a429f85410c2617ac2f88963106a2a8404b80b70a8e2aaa4b1c81104da2a822a3caa11196162454e8b2e880721ec29c853d0b22151c4108963158232041c480c108062adc55240e981d22a92641c001146d00b6019802c98570e2421c80c3085903a60748aaa951f2a8408a8c830bc103a65478a9f155200f429f8ba518562a8c29486cf0eba31ac2a0833b06b60cfc074893b110622045ec8c89040a20445508835190d322619f833b0eba24ec441888117b22a8404b826d190a1782643c0970bc103a605c811501d22a82642c83510212a3e5478aaa9907060454e4a8f9546208454f85290a7e1b3c3ae8c6b155e0cec19f8aa1012e178441a8289102a206405c86dd15822dec3e38a8e9903279463dcac112752f4e51b893a81d3114407480a6951f14a429f86cf155214e42a0853d0b220cec1ad833f022a048c22880e90e0221045ec8bd3173a247c2f88a8e918b114459745158bfa244c28a81490945102e4a5875d08161f0c5ab8815146e2b04425885f1189102e408883f10321b6c5608c7b04aa1cb4205870d0f3607ac3ef81d504211d2e396874a98ff252c43d894494d329a45328abc98fb03ac0e14c7b90f231c23c3c78705da1e2c63cc3631bad31de5a2821098eb25f453c8af486d3375c1b48c738f0a1e2a638c84b01f105be1c4846102de2e12637c90d14fd) (q (ReplayFast.packedGroup 6 0x114459788d30506316a4b1c27b08ad21562ca8798907304dc53f480b8262202c1718aaa901704c429f8ab115461f1c52f8965006a2a845c68aa48fd7264c1e0453f955600d454f853f0fd6321c098847f0b1a313455247eb806a2a7c29f8131155618d40bf847f189a2a9225bc4b7097e1e0e0e38acf03891b9e22f88e08b8f2ddc61f45b19c1a310a29fc3330b2221ec3ae8622866700d45548571153e10e401e83351555081e54f803d0cde03d4138881882eb193c6154035954605d464986db0dba16945518131006a30dc65d81751926312454f8aa113b61a742c889f5048221ec4a5894308da0a9c15287c11882342468a87d31a920a841998b77187e34444da8d57067a0e8c5528e671a3e2f8c6a986a3167a2a8404b85871d4e1b7436d861b1c7e164476c8aab1bda14fc1718bcf1bf234cc69a89090ef21fa4523823b15be38a43ae8c3d0b4e38dc37987f11c962b0414887751cbe3ae4782882f040d16965588291169514fe55080970b0e312475386dd0db6186c71f85911db22aac6f682e30b1e2f3c6fc8779199a1fa45238e290eba30f42d38e370de6392c560829110063ae45408f050eea14fc4178c4313661a843c185b1124a2b7c72f820790162d0c26886e682eb00d46a48cbb054e0a946208d091a2a2a8c098833316ee30fc68889b51aae0cf461b8a9f0f821f4c1508e671db237643f38a9102ea347c5508c4913b61a745f18d530d4637845d58dfb187a1fa43f785a519760a9c15287c11882342468a87d3006a35241508dd90fce2a8c098833316ee30fc68889b51aae0cf45488d1f154a30dc54f817518922a844ed869d17c6354c3518de11bf61fa45d58c3d0fde09047338ed9040d16965588f03169625f475c853f131a310a103c9db012e347c55485711d4e00f46ec861b1c7e2aac6f6898d05c6163c2be858d06c6102c5788335179e310c3bc8ccd088638e471489f11c9638cc40188451c8e1dd45a1820709a22c5c75588391e0a17742e0833713620a0c46c43bf91b228fa120c49b08fe2d2a0bacaab154629ac6ec80351a9232ec15382a51882342468a813106662ddc61f8d11136a355c19e8a910f821f4c15087e7155230dc54f8aa50c36399c71f85911db20b8c2c7857d0b1a0d8c2058ccd0fd61d743118d1f1bda221444188811a4e37e41208bd91c1e34f442a8c3d1aa62a8462487ef0d46025c4ed846b179e26343bc869d07c6310c714877f1c7238cc3c18e4b1c8e1a844018845040e199c5a18b170f1e1a442d283bf154211ac2c886231102220c442840b155200f44e385710bb20c9c1958443067e28e441a82830ace1ba43bb81750c390efe78285c70ae20efc3ca830512c500d60988aa50c36164401a8c93129621ec4fa80b9101e1b6c36e894315421bcc4f7848505222a7c2368097051215cc3138ab104e22ae40158ac3040a132c1c7838d0b6e1baa01ac03515551bae52487008a8f063435c40359bb22aa40988aa50c36399c65d82a7054a1f046208d091a2a1f4c5518e3f1db215f42c68363006a3a9c2c38571153e0ccc01e840b16ee0cd46f68c3f129e111c2218d111c5227c44da87e50fce1fb42d38d1f1a4e34f46ac833d152237e47078c3d1c6e392c40187750a8e2aa42b88af105c6186c5b286eb1541151e5588f031696131c4be8a270936262451b84d11502151a01ac5910eba2a8c55286231102220c5ec8855006a2a7a375c6eb13a62f3a62fc1251865151e5a1893b0a8e397a611c2710312308a62ec6db16a930ce23f891709952bc61a28c8882f705ec0b9c17315752b9e163833f068e0caa54dc33f06611abe3578258947f245c19b46eb840a025c1448bcf03021baa378c5bd000a28fc0fe46eb8dd6109a095cc5f0256317234dc84b11260a3c28245a18afe1a6c2bb86f106921684179457588d62a6a29fcea70b0e14fa205caa9007a113c2ba8334866f139457884de8303032c619413195462abc6558337154a2a7c5738591155e04c443d840b190e2aac1c4861315422e3404b8461069617840c08ca7189932ae558897d1695329e24d8bf692431afc4908a7e993b17f42fa8656990f15bc2f8843b04f209fa573ca9f066e2abc573849b12fa25a45588aa50c6a05fc6268aaa915b048c09288ad08a1313622f861307122a8405b8097171a1d3c33b834b022a048c0928451029623740af8a9d122e05d426f4ae782622fdc55748db84d203fa19bc131155e324c5608bf682cf2b9c5504131953e04c45558aa9087200f42b88334826304c4557897d0b22059c442875d13d5059e5578aa3026225f45a5833715522aac54f803d0f8e2a942c888db066a0cac227844302ce0d6c19f875d189a322465589eb0db61b7444082e704a93136554803d15560cac19f832d102220d451ccc871541236e2b88aa8848308dc12088da933334cc69a823b189904c65548131153e00f421c8571066a2aaa167c461059d02765588389180621a4105809c8a4f2ac4102864f17b504c63ae8aaf15522a7c01e8591155615c419a894f194e2aa45578aa515622a7c01e8aab0b222a8c6848d1f1e0a0cdc3ae8571066a111c714894f1db22214441888106560d6c6548131155e266435d82e704a904c67538aa915560d8c6f68dd91a9232ec15382a5188234546958d411aae0cf45488df91c1e30f43e087d30542) (ReplayFast.packedGroup 6 0x24fc475865c8b1f048c61942819bb232ec15382a5001634543e98c3717ce1dec2c78ccd0db21c9c6888d2d0da615dc55483630fda2a7c01e8571066a111c71485a71892161c753825f1cce164476c89db0d3a1df469e833d152237e470787310fea1dd41408885127627ac36d86dd052216fc7828eb9105e20ec1a482f30f5e1a7c7688ec109a22d0c72f8e4d1c662bf46fa8de10d321e046a4877f04a62b9c68e4281955215c423f8a9f081600f40bf832b05020d6c456428195522a7c01e857106560cfc23f862707a20cec205828102322064031827b01f51bc668f8aa519361bc440b45158cce14523f3caa105de2afa341cd331a6a1a0c3f984a68fb3161c75387430fb21fd462747e599be301c67047d98b0e3c1441d834905e61ebc34f8ed11d8213445a18e5f1c9a38cc30786811c510a0655485710c4e2a842be858d066a0cac0ab833b067e0f445648955050228fa3eac39313810a76009801505391f0643b81a516cd1e760cd819f141d05ae4c087c302d50e8e3f283a285430a841d145778fca1f9a1a4c57706910c8e2bb83228ed730f43f74743987a38e2398cc3d1c6d0ba61748c40854b0a94620433d9ab20cf2393cceb187d18863108aa489eb2fec55244cd95461c4c27a84cd0e862ab20b1c0b502c51c461f28aaa8dd71f2c39346cb92422ab2136c20504d91a860088aca8d27007c499435983360d6218bc885062d19fe31a8c86805b02cc016465b8ae62e3a1bec48106f9043624a810c8c0f230443242e586ea1b2a0c6c14d05c905c60b889a6830301ec60c4135831a0602076c0350b222abc076834b0269079e0f38b348bc31e74350451f8a3e148422845ab954211942c88885068e254c4f78115029215cc091812511b9145658b87911cb50d2e43d8ac10dba1b6c545896485ef044445e8c8485a708143754135826a2a8a158caa1153a29b210ccaa102422caa0b1c2710dd504d63ae8aaf043225f44b4898109362aac0768c93153e00d42c881350b7e21fc130828713de15cc55282d3006a2a7c0768c930432126c557896912fa2ac43ae8981026a21fc2df82870b2227bc55289fb140a09844bf864f05622d5c40a882b10661ac4557821912fa2ac40768c930c9e2d5c40a883515562a842328a9f016e2ca431a817f0b2227bc4fd8a0512d2126c01a894b08522514253827314ca0bdc2fa8991066e05240b18a9d022a2cbc1a5809516910bde5398a7f04221f5417b42b195622aac5508465016e18d40bf81df181228bc40e88330d620ac2169c60718062a8423280b71562082c1048b090946254c128874712961cc42fe821106960b4c1348c6486e3024412842b1903a252c4a284a704e629cc53282b114fe08443ec82f793a21ce2158caa10bea0cdc0b18a9d0fae045401f815f80a6229a09ac75d153e03b46498aab0432126c557896912fa098c3e28035032e04d404c8aa502be2a8423286bb156216444a5887b128a25644ae89ef11d615cc50289fb0562081462a8811103a20d455e85e114ca01343038a7e85632ac46438aa1016e247c602872f0bfa14545e0833702c62a3a0afcaa108ca02dc558817f0c6a2ca451788350bc22634597804d0696048c092873104a208240a488dd02be2a7448b860309d50a1e34985aa84332abc5fb80ec83c71c4476541e185a61cc20efc27b04e2204a076caab15522abc076857103be2a7c01e8335129e10e463d41df84322aac56c80ed15522abc551857112fe260401a888513c62a9454f86cf06762b044418b5517b204d4550828713a5075e54a86a083872a1c76440ed9556086454f81d703c2078c0ef8aa9007a1d742c8857113d626cc0e1888501da0384195833b056108be34b8067045d002653d800884332abc01a85910eba08645588a7912fa19fc1b889ea84332a7c557803504322b0405c8aaf0eba2aa42b8803d0b2227ac3b5888506562aac440835b06760cfc5508a370e5a196c552811508a2265464f421995562abc3ae8aa90ae22a7c01e8335129e10e449f893b08da220c4428aa106560cfc10c85bf15461f141598099154a2b742f0421999760a9c1528c4115522a7c557875d0ae200f419a8439006a253c49f8c4905362ddc61f8d1712762214195833f131e37b41b18eb70f821dac5528ca904322aa454f803d154a2214195833f154202d414482c6843308642368aaf144e2a8a10ccaa31d4e2aa421c894f1276263c68f8d49127e2a844ed8c49110625744ac84471c52399c3ae8dd90dca3b6463a8bd91e0a0abc40888131a2620ac4118d270432342417b4add906a0a244084a279542220c3ae8bd905ce20445aa88350566274e04c85e0825304a455046a39a3e2f8a2fbc5f70d451b1e10282890d8d26ce554859113d615c4442832693631cb43bb485198ee21424c9ca9d0fad26361a283470221259643f8c7104a9181e55885f51876181c26e480b8b7a1df232ec94f088e19723cecd091529181e0a483d48b43252c43d89428a7f243c53f433389a23aac7608ebd1da23b3434f85a0826322043ce4035826200d41718aaa806b04c41998a9f0a7e2ac45518b4b192a00d44058b2506e60e2c1c3875d0f8e297c4b28aa515562a8404b80b7131625f424d8a5f0b221634540898d15422f743038adc931b29fc53086bb10fe0a444f782610ae609440a484e10a16))) (q (q (ReplayFast.packedGroup 6 0x954429871b02e511564638aec88a71cb42e64169905620cc35841658d622fe2041c08305822b620abc7c70dfe2ba413d80a681c72a7c40881df106a2a94550808f01e201b4116408395b2038c2ea808315422aac5658aa48107192c554894b11762b6408080e305a217542e486330c7e2cdc5558aa10106192c56c82d1058622ec4908aa314f2252c45d8af50cba2eec4c3892d0b89020e557897b1742161445680830e1e2b945548aaf0202038c45d8157172611b4490415782022aa45558585115a2a7c22880b9129622ec168801705862a8c12f8bbb121e2984469815708a6236422a827702d22a340b28add04b12b9649f846b069a011c4768259011a0fb41d7825f15452b7611a86928b8b1aec2e24ad98baa12745554ad38e5a05ca4f8c9f115612b2e3098ab28adf112c2b7475396e627b2347cab10c1e12643a9449d893a1a3a564ca9f088e01aa553ca2113e50f1e5568ae5078d2a6e0b08696952b007c00c808d09660f9a122c27b16f609144094a8f86ea0b843aa40af87ea023408f80ae9517186c1f64a87856e2a9a53dcbe70f7633545b786a2919b280c4f646bd84161af45518a6100fa2332539ca6100fa29fa0ebcd1f03ad078e0f18ec886ab2a8462489db152d0d3e555834f163e0d52533cab10a3a1982088c21b042a044251fc0990221072606a80a50451015e0e480a700ad19e655888c70cf128d65588a79175128be5b183f115b526b62598ada8143028405682288adf15bc4d64a27929a299a50fc565143d283e44f85650aa527d655888bb132927c630884ea93c719a416c870e813f029404f8b348a0b141412c49d392d62aba3c0c3870f011fc62d387f08aaf155c1af86ce93a311b423280d293832dfc12849b38c1a11bc18f49a7910a0bfc51a894290db0b6412c4561949a158419744c595621f1c262461996aa21b2234c61908d1265655887c71323297c432498f95621f1c5a64965906a2cba3f1cad304b108ce1198a4c8e6b1cd43f185b491cb239455449338a3616b2490c94b10f6250a471caaf0c1e2ed246ec6dd0db628dc1428b550e7d0a565508051052a0cca305c60b08d1236e4108bd9102522f63098bb28d8b2a8408f86c4915b041c09c8b9a8783037c10c4333954211ac51c41719c7e05c44228b1707820cca216c45f085921963778b750cc1205e550811f16b51fce69e833c8fdf126c4f547e7901e27aa3ecca9f186e2fa23eace0f0ed51eae32688bb15611ea649a88108f030c3429246f188622362369c4790f661ac21a4c30d0fa90bce1a482f28d3721ec4f7468d811a046232eca79139224ec4c38985146d17de10481428be7347c2fb45d3867a0e8a2e7c6bf18dd16e672d83c08b5702dc587458f967a37e2284c8db0cc51416001847889cf082c35e447b84f217ca205c49f01d505ce3ad88e282b7056c0b943b384ee0702076caa1016203b21a5c6dd0db628dc445884f01f10c8e19183b286771bc45f2432d8f521eac55e42f180a61e620fcc29b0db10606707873082ff212c12f417d867630e2003c53d000d042e0a782d707c503b6049811880df011c0374007800e2aaa06cce4d1cbd001e55180070c6a03b40be847f006a2a7c5528611021616ec63a85d7066e2a04274850b0a122a84115845108ca02dc08a8abf04320cfc06c818103f21ba2085c0ed006a042c0be8007154a2a7c3ae863508fe0bc42fe85ed0bea2a7c55080b708ca05fc2be8a9d022a0cfc10c8b190b22106428288d30ae629843138a7f121e11ec374828302521f9c34642f1954202dc232861116322ca431a847f02fe0cdc275850d05de082410581150b5601345a441f9886211ea0b7ccdf03f23382003c0ed02fa11fc0038dd7021600d437285911db205fc65d82a7054a002c7338c93129621ec55b834b0dba02e436d89431d722a846248a9f186e2aac6f689db01762fa458c857d0d3a1c9c68b8d130eba1f4c69686d30de614142bb829115463424502857313f60a04351833d152237e43f48aa51a3e1a0c08a877f068e013419f87811c0237845238df50ed62bf43ec85d3041205ba0bec10b0eba16445008504800f042c01a80ed000e042c2c8875d14021412003c00715562a7c0bf8aa51542119417e857d0ae200f421c8281016e30e419840078b2205fc4fa8c93129621ec36d80b9156e250c23f857115422a7c555895d007a15f43ae869b0a0a28144fd82f1154605f4223844304be1ac400383be85e30a045528115068e2a6a140c11f0246048462f425f92962f5c5a2873482171d7454f810b15562aa421c803d0ae20cd2085caab154203b454f840b155215f45528aa3007a00d4372817f05e202e405980b1093237b414080b9016202cc5528611155216443118885110622041968bd904be20d4085815d1849042e273810b0d2e174c1048b1a89cf31a404c8c250566315a140c5711a12189c19a894f088624ec4c783d313e222144418bd906560a0419f83d1106a16e2178c0ed153e2aa42be8aa5007a05fc2c78a9f155200f42c88623110a220c44085cf01da2aa454f8aa3006a16444a784e70ae60bc435d82b30db619722e7c5710669163e2b883350886139c1a38345022a086408f858e8b73022c63444e7955205fc552840b0afa184401e832b06760cfc1ad811508a22a7411c81590456173c2dc84e68cbb) (ReplayFast.packedGroup 6 0x262c51b84cb1545121654080150026050427c807100ea1da410f8a8482071d7420d8429084210ac442849b020612145fb859115562abc189889908fe2cc430d82e3013a025427d83e107da0564463871b09662ab45a58aa28e37086454f434d97ee2aba022c357008a0d32389caa1012e2de232ecaa900761972370c9711841196e32d83288da3287439e43c58bfa0f12364c8210182204a35ec75111b519761b088948a5f16444f9452d90ca2ac227fcecd1e063142272caaf0e1e2be427f43b1806201aa036c06d00c608a21d6c2cb066d0dbe72a896f06dd012e02589bc836329840408669185d04ce1d683b109c904be0978133025a19a20d7c1b1035e03ca293c47d11b214aa1e4caad086a01f429388d3079201d44f34527955a10d403e83c485770aec16a450f8aca14ba11cc45104722a72265c81516ae2042239c75313dd116e500803d1551031e03e80c6880b1f1c2f788da879b01f427340db94c2036a1e3caa90aba2fc215cc2df05710efe55883890a4d0ebe3a8895a86b3005c00884270c260f8218dca010cf90a765b786f90b8d0a364888915157908ee5578611148108564b48aa682ab2a84092845b022d050655789e304b104fe3e78472821f096416484ca82131f1c4204107953e00e409080f481db29ec34c40eb84f60502053c821014d038e72e8b1681571b2439f40498f8e0122053c8751545024e45d8aad059628ba014c0291545021612c83d105b22e6a041c8ad15b604fc0848b9a805300a4555402f8102234a014caa1005e2ab43258085118e2a7c04185d50b76175c59b846b12f6227c034800f0052029c08f8081015e0f1c1e48aa908922a94618821510f62d6c05c893a805f021401788c718e900be550802f166e2abc2c286d1027a238c1718a5f010a231c3268a9f05a21f1c2ea85c90bae18cc31f846b05de024c04683ed121e01c41fa8bd70b6a2aa4224803d0eba234c05c80e2812711ac041802904b201a402380ec810b192c32685c90baa00bc54f808501562a8452f88bb0bae1c84426810707ca024c05c8aa501d6248c4d3894b155222ec168884706360ce423580830baa175c319863f18d204643468283024a00a4034810f14c2039c3998405104d03ae04288bb14be172401782d1153e02ac2ea8aa1109a0f9455280830b6a2eec2038a610052139c03440938f8e1d742358093102102ae04285d50b9200bc1d783e5109a2a82042ca9f010617542e485d7155a2a84235897b152a00a4034c6fd138100be3258aab005e02145568069153d0216325802f08922aac2ea85bb153e01a41e683f500522a7c01784491556020c2ea85bb078a01f437e825116fe2a82034c8bb174a2f544d3402f955617542dd85c90bae01a445d88c7119e2ab4550846b152a00a454f8adb12f61bf4017406995422a7c0aa864b155601a43708b7f010a24ec49f808301be099452e846d15561f1c04180ab10f6271c5aa886111f603aa0aacaab00d21b845bf80850c9a1f1c04185d50eba204455288350d8a00a412884e7012a1af459780e7115d03ae1598aac8157193455087c70baa17242eb80eb07ca19dc3ae881101272b6441a8c69045a011c03d8258810b2a8459b864b155601a449d86e1153e16ec19b855f09ba02ac5e1893f010617542e485d7010a020c5558b7f01d502165bf80df04a201fc23687c7053a1c4c5568a6114be1cbc4f28a5111d219dc296407f810a01e2034caab010616ec59b8a9f15420d645bf807f04a2022454f8aa115560d645bf808300fe09440148265146e1b6c36e87c715ca024c2ea85c90c96213c5aa879d12862adc15188f900d1024e04185d50b762ab40538ada8113157c5e1407f86b22a8454f86db01721b7455587c70baa17242eb807f14ba264c0498157155a01e45308657111a213c5548a370aca1c6c14686cf0e8220041e88b8902c208ea03fcaa1153e02e455585d50b7617242eb8b37066e157c26e80ab01122cdc2dd83370abe1374055814d06b22a8454f86db01721b7455587c70baa175c319863f00fe2a7c5508b7f010603aa03fc29d0e2601e4556807f14be143c55780a516760bbc0238ae1165e0464552815505060efa044c57508d6024c04482d70a5908ee115823b154914b657d896086b3192c5508a9f01722aac2ea85bb0bae2cdc442852d05fe250c55b8aa915ba0d6455583151542020c07543598cba1b6c36e87c704ca28dc5e1835911f22b9232ec6fd053a1c4c03c8aad14c2297c32e888d155e02944af8a1095cb29744298a5095bb2aac18a8aa1010603ac55582ff1552221455b852d15422a7c05c85d50b76172459b83e106861a340148aa50dfa1af456e40eb811a024c0754add953e2a8419b84dd0156258404b8aa492c32584550468d9542047c34642eb82920baa4c9c0930539156603e88d282af024c38940a78bae25ec1fa80ea814b157c265402f8106175c3268a9f12f6227c3e385bb0b9218cc31f8b3707ea0fcc01480df04a20984018802f0966029436d86ff02ae09ec2ac8992814b2a7c3e3875b014a2b34420881904f61f5c0538559153902960b080a50b8a0cda56cc811154a20d45668097014608b24bdc0930539013e5df804e81d700a41284083966e020c00b8011002a03ac555445594ba1152041c08305862ab2496c693046a08f455d45c58f8e)) (q (ReplayFast.packedGroup 6 0x11fc46c84e2849b2ac44b58c2080071aa4552800317da0962107c8ab0f661b42106c6bf0d9906c64bf8814832b231c3a841919102220c29441638e92054e4be8a2113e5046e0ca81910dd2182a086c51f1539040613a827e81b7052424184e0818f25c453d40ab953e047c5f5407991621682013c6dd004d0156165850b185d009e5528aab153e0154557847d004e01e45588aa1118e1b6c05c82890d8a01544af80ab10a6308455140ab955e1614488861b028101e65528a9f04da2a8202aca9f00aa2ac4550826d1549015654f8055154209b45524059895e28d202ac027101a25f451a402780aa009c557895f101a02e40c786db0dba2a8454f80590abe01e455884af154a01dc0638257154602ac54f8aa1062a2aaa055c2510dee28bc132814902a228dc562890f0966198460685e917862aa416882bf0b9a02aa063ca9f15422a9403b805502c608040348aaa80f32a7c550826d1549016636d8027155e1b744458aa305ce01645508a9f04da2a9202cca15156101562448aaa804f257c40780270db61b74550805500b201e400a80010022124c170882504aa031c30d8aa4818f2a3c25983ab0d1e2a941448097154605640e489b1055901e64af80c709660164550807911222aaa063c05900aa031c54f8aa1062a2aaa063c079018e1b7436d885306160944132810d158a23e2063cab10c9a124462940798c362a9202cc0550dba1b6c1bd83771562214c6108aa280ab009c54f82711542257c40688050172157c23e82e509ee01641bc82bf036208341ce8a411786047c02a825080b302e401382e50abe11f427b8a9f1542016436e86db12be2034402807904a6095c06380db00420b2c4ee8bb9148206c418b83b91419036e5508a9f0abe11f427b845104b2046c3b18ad7155501e6013855f08fa063c5098aaa80b32a7c138847d0c9a183c549885908a213f402ac0310fad009e4af80b915421b7454f82710a66036c23e84f709660154326860f06ee2a4c42c859d151e00bc107802680ab036c23e8533145229f45508a9f04e21b7436d888512be203440280b90a9a15bc02a810106ea0c6202acab109ee2a8454f8271110a015427b8a9f04e22a844428379057e01641bc837b153e2a840d8820d08820e7419b895502a5015618c8b1505960154520802f004e0934046807886332ac454f81b116fa2a8c55483191176303c4a589430c4211b4590431989ee12cc18b8bbd0ea90c5e27b84b3153e2b6c2fe8ab105222eb2013ca9f110a114412c87d70ec6009c207825104ca147215fc2cb073600ba106ca9f141a234c08f8bb882a713dc2598a410786103c55c4059873e0e940138bc304a1015627b8a9f15422c5416582cd1482114404687d702362cbc0138055062e016418c40db81b62a8454f83151555036e06d830f1555036e1858251031e02e44068aa1153e09c436d86dd041a036c554885312be099424a8ac5146e229447c853102a6121415184b3057e1982185ca9f00ee2a9215fc3770ea9036e54f8b7d007a0afc18583df01b609440a48afe841b2ac432684910c1e0ddc2ef820d041e1bf45554a938c1e0ddc4ee4a7d86222aaa47cc4fd11f1257e05c8a9f04e2257c5d74a7b94ba1e72531c435005d290627b83ac947f0a445584307860e283a15dc2bb005d28be12886f7186128a654f8aa5052a2aaa335c2c30cd528565628c20918b2a8414488c493cf1ccc53080f293c72abc308847f15010ad651082b48ea329e43a88b590e0d270654c872a937b2c5c1fb8e5a934f1f1c551499388fe0eb24bdc939128602e4224802e92b70b8c23583ec875b096433483ac842b1d7410a49238e9208521d7c291075d245630d8bde9223157c27b402f953e11440178258921f184c43888fb8a3a2ac247ccc21154522f65588a7d16950dae55782e306d510ae15182e30856066a390c2e30e4122ce5b682d1064d22b64ed8aa0911b00a432a42e985d2337c15282a719762c0c67048758ae628520b2c1651559158617f856087930f2454f486583322b4a1a5c8b10695209e5498a7a81ab2abc55281590456035428040ed952603b23dfc8bd156116a6243849b08fe298c2d440db8f7e036a2abc2ff0aad11ee225847a8b9f173c55640099452002240ac8b318e1200645a8c748f83304c55645a39562168c2ef479d95621c245b58660879b0e141e642b985f60ae209fc757027d01fe058807e815f0204057456f84f215ba24ec38d09391da641a8a3e862b0c545bf4349892e0d220cdc19b0f811d4e467879c86df0dbc7294751969e2ac23a0c01d003207f239ec023003e07f2390c61b07c500fe01f80f28e370b4401a448594ba2a8a215c985155d10862598ae2814f1c5c05343fd837a0ff412fc25f1559012e271804b038d106e1688bba86271b04377400d801a0c44555400d801a2aa417e8aaa861b0c341898941061a254c5248142820728243a489ee813b25c418d400d801a10a42108103013a2ac430985df0412254c555409d8eba00342158c27155e2aac1718953013a09942c883470de6262451b8aa1058e20d414484cb154502764a983110eba0bf45548313013a126c44c834c813b309c1b5400d9556106c215871b08420054214800d013a106c215875d0206309c55782e3155e2a8404a8a8b0c3622142428591131a27ac41a82891312) (ReplayFast.packedGroup 6 0x25c0b8855f090e02e43b381cf147a02e4552820b1542025c1c78aad02ae29840538aa300fe09b40d2819d14762dd453a8a6f030a154451088650e5a0b9c5cc814d0c2e2aa401e805d05a2156449384a513ee088c3cd879900a60c2c555405d864e1b3c27080ef0bce01740df41cf947a2a941058aa1012e0e3c556815714c2029c551855f04da18843b381a5033a2dd4432872d14422e640a6878303ce2a945508097154601fc13d80e51032133441a8acd045a16bc0e787f900a621520f3c1c10c2e2aa20b8c58b1555054e05c862114f228ec3b38265034a06745508aa5147a2dd4555829508d6086443284fd17ee054c3968a21029a26743b9888502e22aa42b9892703ce2a84555846b009a00c418589e10e321a3440c879b04b209ec64541e785c2109c03f81570aea2f3c2ac82a30b360b440f3458b862a162a02ec0c500b9185e53c838f155a28ec5198b750c4221ec5398805172e28142cf89190e21029e0538aa28bb700a44ca439191760e422ebc617063d172e55080b505121b122e1c9e5032116f655080b5043116c65568377135916ae30786748b3b15cc2ae871e8ab3298403e8bbb154502f654f80bd0ab115fe01489788a0b2ac41c4864b0e8d0d96555836506ad12d6575801796c62ac2007c017001e004c558849f087d11562d88ded0f09110e21c85aa841f083c2ce4403862a1fa20b8caa5154608241058a9f0b862dec0e886db1542110c2578171062a01a43f480010eba29e451b89c90e5a1c3455641718afe2a7c55280b903a2081436d8aa1096a110c22a8ea7186e2f9c3dd82a50016342468a87d313b6312405d829d1512352464683a30b7a2cf43b18d1f19761a743bf8aa31cce17744428ed910f6100c20688a10e862ab4714876b100238cc71f8bcf0fd23934723846b1d6e013440182190d1a1dd40e1882f02e111565518b7b08aa1fa418a82e70ea9110e2e185d7153e2abc43d8aa9108a2a9436d887d154202e455185cb0bb62dec2828835043e0a0c14b850105de110c46c45058b962a945508aaf153e02e4362888510f61b6c0e888810bba2f3c4938aa30bb61bac2824845889e09e45a0452388de163418f4505955215c4540840d07a22ab43678a5f05a20b24282868e896b2a9454f820515421b6c0e880b9154608242ee85cb0bb62dec410887b16aa0a4429184b5155220d40b084c9155e140454082b90a161144542458b88d6162a2bfc5dd0bae21ec5548885153e10e42d58aa082e338fc4228b4309a23b040b88ed10cce1a7c5fa857f12122fb41798adf1196396c4d7442d8a2e10b24d8cab1098a2dd4607497f895e2ac2156caaf02b2143415641439282050c128496b8172145c408495f943227ec4fb4955931626244f28bd2927b2a84230811691f306ec4eb48a19bda2282455cab1116a263a279c4f30d2d22966f68aab0ec61fb463c8a9091432cf46fc8a46913707fc1fd466d954a18443364891955a2244074411d8242011c08e489185a2195a407c3f1027600d4556437b86f622ec4078ae287eb0dec45d83e907ea2ab2445cccd0df21dda42cca891919179631085c90e0d13ae2f28b3709d5214e43384a88887110c103482588fa189a40acc450efd203e1f88aac892f184c24b4067954a023c033822c892f0ddc1f5442f8eba28844fb4011802e00445588497085d1806300870e900b1d6463347e986b2219a3ecc75d17010abe6248aa1153e276c157428d851a394a3dbcaaf05b2142c27247b3918e2d8c5e747638fd237b46fc45bd954232ec624829b0b8e1d8c3d981ef0fb216f23d9cc490536171c3b18a9f13b60aba2c5c251084e162a1acc46b012e0b741ac46d997ce1b6231ac6350c822aea3d8c389171914e6510875d0a710cee19d86988f030a8c2ba8aaa8eef33545b747638d461a6455282051a9115062a08aa48eab2d542df84fc8ea3003444e4717955a16d44a789e68e1b09943bb870d04a2053433546f18042008c00e85f513251b5e4be8bf684fb09f41458aba8da31944408443b88761bc21ffc3ff15151b36550846114b510fe558864b10ce10fa354c80912711a3e55688b10b69165e558860f08fe165a24ac2ff092918666958d408c1719cc46643e790f60c6a056ca010159019e033807b07cd17a666f8ce10f621edc55e442186e610822cec59f157a294c5284599954a184c4f4459594061662299ca0118cd116e44282ff0c45071e31086130e1102b622d85730a662aa2054c0a9015a071a2bcc751156115be2b9856513e5153651086188a67307c2b9845b064d14c650d89f913e514a649e8b691275149643d8a0108e50e7e24d8a35073d147e68485f2818f031c558428d851a395228ecbed0dae1aa228bcaa1016a2a7a289ca5714e21bba27ec75d144227aa24ac55d142510365548447007a21721e1caad0bf210341e1449385861e0215ecaad06e622820f0c2bd03c112163e1898118c5051e0a38c2c85df0bbc2898517153911066708cdf1a6634d460587f90b29101616887808773233c468889b08090eae54f827b007a03ca1d2c00317e90e7e23e8aae8007302c001439d955e15e428384e4873713dc5208375804200ba18cc0b7017224e218bc37709660fb2185c835058e2a92170cb3904a2109c15fc2c10a49015e554857100ae0b241ad832484ff053438b81c084eb))))) (q (q (q (ReplayFast.packedGroup 6 0x26c4556872b07db2a8402682c687832a8428b818f0e0209c454f429995520d6c14c432b95522934195423d811e182411e822c877f2aa41ad82c906550e762e6885b04a90c3e5588613077d01d655782e308fa183c03a86690b0a0dac550846b008a2a8418783c1153d03be102844c819b2a84066870a80eb19bc5508075016e2a7a03ac66f155e2a842c180ef00ea117c006808f08fa1614171860506d60e74094811907f6013431c82b7170a2a7a077c66f011e117c55782e30c360fb41c3847d0b0a0e2c212836b055a2a7c077466f8dbe19d4458866f0dc223f44c78aa28dc319d436f88b10cde1b8436d86dd0b4a2a8a370c8b11272170c551466f953e1b7c33a88b10cde023c557858508fa0dac1718aa108d6047c3708427151623840388aa309ce1bf41708b3315520b4412f46758cea172c54f4675953e2abc30d82e30b0a11f41b5808f0dbe2a84235872100ea19d4558807b00e22acc25a87030abe1d7455880b915aa037c58986ed15520b0441a803d139a08b42618b7b17151c0e469894f1546255426246ed89962a8a370caa108d6013408a80b3153d19d65508675009a04540598a9e8cdf2abc23e861b05c60ab4244808f0b0a0dac550801909661614171846b0cdd1b7e0478019155e161423e836b0c360b8c1568aad091212cc550846b0cdf0fb41bc866e88b32aac1ae845906ad15462a88b6f0e4e2c1436c46258c4a043a369cd090afe347c454460d80522f2a301c6030c1a2932360c03911291ad60f78b6e8843117c00e82d708411ab64a489448b3f1b042cf87088d4707bc454469d955a0dcc4ef460f955e1614272405180a21e4a2bac60f05c615d2196c90b065a1b4a336c2090cd91a66171846b0cdd1a5e64688a48ceb109c5e74671854a2a22337caab0dfa19c41284235850608d4045822c858b0144162465581322a845528289040a1a5a17cc2c905f1168645d85a08c2f1d7440845f386423354393888b197607e22acc55314621be465d42af8fa20aba201c559054a1f4c544840281df03bc55045eb8c46153c57789f681770c8405d45e79c221cc22e9ce110e85171e708876a8b5f2cf43b145ab967a37ea2cdca910ec516565488dfa867b34fc19e457f9a7e1a62174c2e91a2915861748d1680170ba400542a5854a345a2acc2a50015155e34e877c8aa71a74689455197ce1dea28fcbe70f7514762b08aa883cf079c55740bd904e147a00ac0150179060e4298ab0828729240a1405980b22ac208dc18302350b8626782e089d7209c2f944e1834a2192266c7451056207c40d44978b562aba1fac8c707e911be552809708110dee463837a88870bf4221444d8afe2ffa215c85f0f0101761b9805c857f0bec15f43f192e216520cac19515610d3e3708ab0864f22dc35a42a18e062ac214ec4eb156106c643c81b0848706a447c42239a922f9c3dd82a504460a7412182a0860b33541828b6e863b292463e42af8fa60fc2150c2a1069e323214dcaa114523334174832718920a6c3dd888b04860abc18e85d318920a6c3dd888b0d45100e64682a087e3216415043ab8e9228241a8c87b13d90d3e68b8a88864f31244ed832682af11ac0ab432799760a9c152829b0b8e090c61b869d0d460c742e9432185361eea18ecd171a2626d2182cc0b0e821ef428e429985921b3a121c00b1a2e1f4a111caa11892276c05d420f92fa10da0f6c1c70c36274a0f5c82118c103de54f86ab089a03da0f3c4b90e5a1e6c0ea81ec83a3157c44f8552831b19ac03440f98db628dc5aa80f8830b11bc2c4831e82e327f43764167894a129c4a1402980522a820a9caad07e21cea077caab08d6094437e804d0d1a0d4408c40a7913e28ba02ec4350ea100a65558aa50172017454f80a701de1b7436d84af0052272455140ef955a0f342bf8489041201a2053c97d09fa07444428bf714421d744f9802901721b6c3aa888112621f3c432872d14a2061412189970eda088c0f58875142e103414c8aad13920632014c029153d0176550805102cd00a60a980ef014e00a402e8a79154a2a8404b8a3b1466188405c8a3700022aac10c840315422a9453c8aab0432000404b862103ce00a4310817110962ab41bb865482e30b4417f8a79154a00040148a3b0c42155c4308aad109e121c2ae86cf041e17041c78170841f2a8404b83e1137e17ac19c85f10666046414b8a9c83cf079c5558aa314f22a9404b8a3b147a28cc5ba8a750c4221dc39f82a313462b2c3bc83e30bb21704556825f10861d744a58bdd12321c942008a6104b215045cc820f15560c8418e83ab069e20640268acd02a2109a107cb9d14021b7c10741e788562aac17f8a79154a08640148aa31542025c51d8a3d146618842ec8377071e157419381e705ae0c141f1442b87c20a8c3a944039552100c19383e1085619545564403812e125c556894b109610ac2da83e317ba267a193ca79071e17645528621012e227c0a2858a83cf2ab43ae82ff1542231412c84510d8a20d440c827b0cde283c35684491121073e16b813b07c506163cd879900a60c2a0b8c48701d2022423b8a0e82af2a945508097051215045614153954211ac55540ef954a029c5508a7908062aaa053c05d0db61b743aa405d8c4229e45528aa102a600a402e83770caa100c555405d8c4229e41328aa51542) (q (ReplayFast.packedGroup 6 0x169e2d387d28e671f543fa45c78b8e1fd22a8c55113691a7e51889b4878b297c1e2403f807e2a7a321c78715550a4e149869e875329fc39940f9958203e2197c32f0751046e321811a90ab193444646a38abe2152182c30515490dd600c83748ab31a8c40a4201840231aa0ecca0703b10c0e1818aa8852702ec2ac411b8526046a448ca5314e22942446c49110f91a665578491155615d41ac858506d61a62277c13b09dd144e2898ab08e2b1c54176473391661cca3a8cd1f154a266412c875117e91f3646187cc817702ec337488b85c6117c48a487d85fe287a065c0cb154121de52480428ec738fc1fb88de87cf25c41f347419c7e1d8a383cab10e821c1a43ac3f70b711d065b886ee8e2b1c54639412b98922a843a0812a8baf1544693433f867e175a432c70313051d6663985688a8b1d642a2445d955a1ac422e46b597ea11042f0469f8d6a1be42208cbb0d3d1fae71f83f70fd5217e0498c26851f06c414786f48e2b1d9c38a445d94d21cba13ac45d04e915a63c889bc89bb0fdc06c44bb8eb61ea21a9c4bb0d610bee2b484dd09c604f428d825885bf2aac16f82fb06a502160428aaa8037391c00d878a86f70b5c1bd40cb81960fb2197caa90aba0bfc164835b065d0d3623f834c83d3014c0f4403b86c200ea37ac5bf0de9216e41a805090b3105c192403b80760cc242ac5710ae63052429c75d13f6286c34d481f92de207a41dc1430026245240fcc4703f904ae09581d689e73b44279465394061d244f944338b0e194a027caad0866108c214804e8cdf147c33745d7903e096227fc561151113ce26884fe8613308c18444ad895a1a72278c4f109e5118e23186490bad20c613080d1113120a64b888cc904f19445a8481f85b62cb240dcab1118e0a822bccab1118e25f42bc48138f5e0bca080c5f10201204650189228d3f155c5e346199db21a7a182cd1f0ce20c1430c41d9929a20a40ec43c3955a0b3422383c2809f280c5048573009d1dde5588a71115518962b886248a9717d42a54257954202dc12b4375803e0dd2189c535062507be0f78776901719b417946639c8e198c3c540bb83de02ea402c83709a2200e2c38eb68fff3aac3ff43bb9cb60eea3cbc7971d9d134626888308fff134476147f99c9a39823e9ce4b0ffd1f467258e608017002c3e947cf9e0620ea3dccf030f711ebe78187ae8e1b3c1441d46d39e0a1ee2336cf050f5d085e49c82171275044e23688350225144653085108b3f167c558432d920e0cb231dc6d3155911a62c48468892b1c3455244218046108200ac0130029061e23e84948237061c08d44e1833a1382225c63b089511ee319847a87f315a41fc4235846a2a922f3c66d1549155e2a885568aa7179c55545518aa2154a1c0c38113751ef623688168f77208c50281d88f570b0c43340bb81762dba356c9590d5917ee2d387f4866315c419840e781ce045a2adc0b90d890f0e1e88a4d01020f0a1a5cabd094e25244a140f98dba232407c422998ba0d2a054c0a90451112e2ad85fb089604023c9c48900d11e161b9800d139d1e066ec89828eff30dc1aa4563922e09d223dc56308f51136433844c858b0b14550423384660f423bec88117b118ae4b9862a8ee7008400f8019153e02dc531430386061dca3bdc571015629023b9c03d0ae20b046364295954a2aac14a8a9e8edb0dcc2308bc48ed7098c5aa42439a6a090c69947678046008407f4663834e06a433141b3836606ec331401b8032006c07f40c795621f1c0634763955a38ac1fb8bee8ea70acc5aa475191522c4454b43e586ee12cc1f24743904627fc513473f955200f422382cd081a2c74608473188d62a82395ca3716b91c9e24d89710b451b4e35d88b714fd0e76142839c8d6b202c369445588aa38ca2fcccd50d69136e2fc84da8e4b1f1c55847039a3e1c0a2f9caa905fa0d842f9471f8f861d9c40c433d94620cf2234c63f08d1174e57e85d28e3302e428b88128e23280433989ec867b347c69387110679179e2c785e687f737841fd470394621c0a249c48d09250fee2d583fa8e233424454470d840a2e8a287c50f1551152624d87650a9227aa360c5910b0a1b02385c5730abe19f22f3c181148a179a384c6f914621be46a48d1f0e07349c36947019162084237ec46d04310cc616683308ddb1b9471f8e468dc320d411646df99be33840b7889b03f91a6655585850d311b063ae89ea882f22142248417127516566f0859480a3014c02843e987c62c9c1f44073906a01cc597423d954a0f4411e8a4c8d030ddc243888d0d0103de53080f68d4b378c35243f983e624ca16ac25107f20b52331c66315520d8c55540ff81fe2aaa33acaa904b20f442f94583955e14342c1466f8aa2222c65d45f388721b022c1c15909f51266171861b08d62f22245c09712b5109666685f287f7179c6f68df484af2a8423282188407133c24c836a812701d4101864d01262ab43d589951545094e55080970055024e101825704a6145c1f6809313822a7a049c2030c9a2c0412b8aa108d6025c28b83fb0916051c5588075153e231416b809306f63032049c2031602095c24581470a2e2a8404b864d15622a8c54f88c5059601d4049824d01110fee101864d15621f1c55143c1955215741df42038a2e01d455183c116f608045838203040a) (ReplayFast.packedGroup 6 0x7645558517000a126c3a584870fde14e421b8171110a220462e8b55050a123c3b58bd90566076c55081570066013445184cd00121da40b4846d07522994359400595422ac4557863715562ab4552811d052a2a9455882051556145c5578289155a22c42e5875d0b322024403800903b22884309846b012e15041998253153608b4093825900a60b1400286890f461e941a9825b0fee083419388ff120a240c22086a913b21cda2cccaaf14421d7455884df8c26025c1998a9b00a10476144881114421d741028613012e2a6c144851708d6025c08e8613040a08b42a085990b96055c19982c504b2021c02887a30f3e00140e7810b100e096c3fb84df0d7e17f41e74637954a2aac049456d958e2b04649403983861afc486803907510406227856d0c6e04020d4c78b0351032e5508ab106ee08144dc80cb116516fe43d88d68b2f2ab43728e291cce123459187910b2e199a037cbed1332114403741a99c8e2c8c0d445a9955e3ae42c385768353391c75385a70ff21dd42df401b8352006a0abcaa1154a184c10280cb084e055a0d4c1a904d916863808aac8aef399c2fd80d90aed165e55688b10f8223b403c446390f601e437e82ec82370484037401395622abc23f80b5057e046c009846282372abc08d846b016a032c5d8825105de08ea00dcea70b0e38fc7148e670aa6260c2d3801b0aef1dd4409401b9c7e38a455688df0fa2006c51643758cee1f8a037c03906c201ba11bc23717da302c5c8832e817b1aec1d4402786ea1f1c0138aad1176297c55480bd154a024c55540bd8dae21ec2d0886b155e11b436e86db04820a443f38bad1556164405e8aa486eb2a941ba8aaf04022aac28b846395622abc308847f040a2a842e5828908d6025c0658bb10b7a055435c87bf024622dc31b85ed0dd10ebe550828908d6114455f437595562ac4552820506ea2aa443d8027155a252c27e8ac1192614a425a861302ad0dd65558aa501250cde43d83ab0206126c2814157954202d40ab8aa085db1d2450485a911ae21944f742c38f722a82136ce2907f609b42d3846284db38a41fd89831c522ab446f87d10cc618ba071cccd102a2fd44018e470ff22d0c1d28b2301c625bc62382ed0f1d03be55689670bd2299410840bd8b96230a013caa90b2e009c36b8aab01262a92013c0ef11422aa42cb8aa113b61f1c4638dd7052a2abc75c80bd04e22abc07788a11552165c55087c70a2e231c013839f1556161443d8b87179a0dd4552861b116d02f6429887b0eba144c2c382c3199a3124212800b064219c42bb8c3707ce3a9c46387c70a2621ec36e86db0b4a0a441d78e2b175219f465d8ded14ee02ec5f0859b066e28147338ccd129222242f48e03017a09b219bc8fd12850b0e37d852912a22e54253426d8302260c42840ef9552165c13686d701de2a92136c8a11552165c5508517118e2abc13885f508fe21ec552826d05120f341f386f10f7a0cdc161814300621f5c22889e31555230e2de88b690cb164445b48518b8e1e2c43247bd8a1a2a845e688510f7a19a245bca810281219626e886490a32f344bd45978b2e2a944288aa88b2f165c55745d78cde333454b85d6914322845548aa510a21b5c0498aaa90a32ac410280ef194e2ff235acccd10a21ad2459cb61156122b63a083f491432aac5528aaf09322a8242dc271155e2a040a5849b10b6226206bc8a301ae226e36d86dd0521216e3858a2a8cbf31242128ccd06aa175e2eb8a0b0cbd214640a88ac8fcb07cc3c1470192961c023eac94b0d76239a3dcc68d10b62ae23cbc96710a21f92342ce3f07ee1a121abc78b06ae200a376c0d90dda1fe2353cab11176264202ec65100b9043617d810c8a3f2364272447988f20ea2275c66d0a3e1a9a1fac7ff09d61e5a176c1fd05d9023604683f48f2f1f5441b87b90f2e0bca40fcab10f96299a219c43312d90b1e68482c715451e5e3d786a71d9a10cc3cb4561828a0962163cb23103e0b1a219c4331d4d002e2b0800a911b07bc2b045f98bf2158243ac79109ba21d2246cb43091900264ae800890bb1d2c3aa480b859a15c4405476b8fde1dac59c480b983e2172246c6910919032e14480ca89a313443ff880a902720bc5a1881290cb1dd45a182f08ba71f242e948139802202e38687f50cda0bca275ceb70fa6161c279448d89d612323e6c7cd1561200e3528454891b3a9c1d242bf891a0e3415f47f390ca1e2a2dfcb430749147e76688030f2d0bc660084d10a3d0b1e71f8b2301c6394c72a8c470f1e24740018642858b2a8404b82c505e20b1a1d2c7ff100a1c341d282f28a3f1e9c3fa8812888327cc4f788830b7d0e9633687f50c32161c75b896c86af1d9c0d983a4867b0dac21342f5955615f41af83568177147c05d82a51512347c17a85d7067a11043f947fd9216241c4ea87fc8ba7174c3c5880b09ba118a2e3c3f70b8d0c8e3c387cf064520f676686a690170fdc2fd44638eea2d0c23144eb994620dc38682f30cda10cc3fa44639802134441e87f510150aae27581d71bc60aaa145c58d0516118a0f7c51f03de19ba2fcc425064217e23dcced30f711b4e76986d28c333b4c30c46a79da61a9a41eced10da51fd676886188fab3ab475e47d39d5620f22d5cde30b551f3e76c89568e1b3b6438647a79db21f3a3c3ced90f4d))) (q (q (ReplayFast.packedGroup 6 0x2ab401987c714be231c455879d098e23f447a89890c7621fc3954033800a2aac019826904e2030c5548439007a0bf444a806b07a102fe5548439007a0bf460b4033806621ec555800501862ac40198885156a2ab445d8a5f04e22aa421c803d026e24a432b82d10ae23202019caa5156202fc55688bb01ae00cc05f8aab155a2d2c24d899500ea06ea06bcab1118e00cc05f8aad14be168426380d7146e1d744c78c7f050e23a431d85a481af2ab44a58ab114be181c4c4884b103623bc34740bf955600340024033954a2aa401e800508722ac4555827101861d7405f8b6310162ab45a5898f132a126c3108aaf10fa01ac01940bf9556001455482fd087210b205ac4e70122039a006c00d156902b65408583093614ba04ec4a10f4100ce5408aa905fa17cc45b86750b22326414c40278f5e1fd4219861880232ab4715878b10e9001601380ad0022001404e8aad10021f1c3538032815b001400880ad013a2ab455288010f8e1a9c5558aa102ae123c08e40ad954a024c555409d95560014008809d0dae1cfa04ecaa51556024a01dc571155e22ec120803d0f8e041c03580f50cd20494091870f0b1a15f43128917098e2d2c4c48c97146e0cd445182c9030e1142008c0270ae22abc002803b117609040088271007a2aac0808aa503760692042c06b020e1d7455780d507a2096404e88850cb6021204ecaaf05b21b0433e870f027a02b2008c03b017e001445d8027089e0274557824115562a8409a8517154a0a2430d85cb1502063c10280110b1a15f458c80b503e2050c048847508122cbc2748239153a05e417c40bf954a2aac28b8271004e00f401d8137155e001445d82411542297c30d8a810b960f44557810701e60504334825916320b2417c8c11076a14fa04ec0270ae22abc002803b117609045508271007a2aac0808517154a02742e5861b01ae2a0422483d1031e118c05f8885077e1b3c22b841a81af0014557803b117609045508aab0a2e009c01e82710b96186c540810707a22abc45d8241028209642c882c901ae30420c7c8bb08920f442638b4b1312325c51b812707a6105c33d4187837e2aba080c8bb0a2e2abc42a858505fe11f45a5898f12aa1884224894b00d6197445b8aa48077009c5568447155600f41388aaf02022aac556803b000a009c552809c8203308c2b8851715920f7c26782e5063a0cc201dc02715560bfc5578855031e159455684470a2e1d7413880050f8e1cfc01d847d030e112c323810112e229741a78533175a2d8c28189770cd1080e01e8137020e01ac1e787050c2a053435740d791761f1c649880901ad034e51b88fd01a624143a9417185de05c205fcaaf08fe18445408447155a22ec568840f0b9616f412c88b7077e02d62e58289155e11fc05a898d068a02442de80bf099d0216083806b010907c61c682c10d4106fe0a5850d192206fa0ddcaaf154211ac2de80970b961c8430d8a810cd222dc12c8337101d06965578aa108d602d42de8289012e2ec42e5861b150222dc228898d077d068671f84ff191a2f840c085a7033206763ba8b4302e5066671f88df0fa225bc6238e4703fa1fca0b9caaf1d72161c1784103999a312421284ff191a1b947338be1030217ec3ba82f1168623f406c89430f1630dc4a6894713060d542f48702813b1cfc223803d0ae20b3443d809d04e22abc1d58103093616443138aa10f6e02d44794171955e1404307815910d9055604b8154825b298401f4101807a111c0808331003e02041e1812d01f90406166833107a2052c0e581f1018a136c52640cb955a06ec0d6862f036638a446f80d91c7e1e2c2d0878080732ab401c8366817f19a411d4005955600140658aa480af0c0410140138bce0942008caa1155604d42e58289016a184423f8c230f6e22dc4f1845106c2011c59782df06e100160138aa5000a2ac40808aa100262aaa002c027000a2a945588271002206640ce81a504ca1f0c396898102e611fc0b8827e80230014558847f155a06844588aa50eba004455585cb044e02fc6498027154204d401e82710512145c5108ab1000a1844102810100ae089c013857118462ab40d088b1154a004455585cb017e324c55082890a2e2ac4002861104c60834159405796aa188c4e885290b7a112431280f501e217b4092812300ae1ba412e84a9063e017c5268a430285089e14a8aa1154a2ab43ae8011034200244588a21000a2ac410281d903b612141628aa515420a245568aab0b96145c55880050c22081401382630566026432a86c3165e125411384cf04590b16220875516aa27f421b8217135226844d5859302ce1ac453487390ff611ba116c12101090836267809905322cbc24a845083b71b7436d8ac110b906860028ab1154a08140138aa10512025c01984f1154a2ac40088aad023a2aaa019c033155500460028aa51562081432684ab004e00441c781a1030e2aaa002c005154105c6558820504ba151a05fc027007a09c414a8a210eba1b7436d8809101a2b0414784410eaa15bc27e872d16be22143cd814d0532187c05f8258800b2a940138ab1155a2abc55585cb000a22c4144851714421d74102861308d6137c12988090a82324c12c83d1024f00f42b8829905922162002c0271562001455580339846055a002caaf14421d745588aad004e) (ReplayFast.packedGroup 6 0x22c42b8861b04822a0405680fb163a00dc3db82c9024e16342be8347068a02e41408114806f3ae4557858715522aac07d82fd1cce010c03b80f5000a0a545508bcf057238a437288b10ae21f1c30d8241150202b475383631a92276c6248c37199a17e401b8cbb0aa232346ec8ded17c2060414d859b0e661dd4417875d01d6260c3c580d9168630043fa878705e61f3c766896d16461e4433380fd154211ac1808867155e01fc009805712d60d1c34640fd83fa347c2f040f78dde1ddc53b84ff191a166c069888505fa37b408140d395521f1c52f88b1154219844c484c70dde2abc30d8241150215c401e875d077e114407b80d281f700145548aa1008601dc5578aab179e0ae4458857114be1f1c30d8241150200f43ae83bf012e11ac24588e10cf601c41d484e7002625ac4b1881881ef2a84554843908ca02dc05f8207106a205a075c005052a33341aa8aa113b631246a48d090525033e5508aa9087202dc0be8328815b22c400282410eba1f1c5cc8a5f15421d0c4b889c70a62224453b86b102ca1294168884f13361cbc33e89f3149e298435d888516aa171413287890c3a037c0758818806f2aac557800501ea010c52f87c70c362a845e788b104822aa42b882b90eba208401b81090e3220d404b846b0026033c05a80ad09cd03d603a8aaa81cf09dc52640d79a9217e45448c8d07f61c2461b8a9681a3192c22140cf8f8e1d1441081090e322592065c2770372158a059c78b06ae1d9c05940c3930638a406580d90f160d5c3b38ca0816706cc65040ad81ca080a04ac3a90e2e115c1688824811f03c453083a880ef1cfc5554013906a025c019801280c702e4469404f8f8e1834353404591362ba2021caab0e7e2ab2020c8210eba21042f78c590db6182c3398c5d0ca61e2444740378f8e1d740848ae907e220a43c485b318b900d6173854d032e067c36d86bc80670134059830a801b0b8c2358219062d00165528005001a19443278ab100661b5c5548035000a00343278ab1006625f4510865115560bf402081910fde209c2b88765006d0106555873f155900de64084b10e5100d6002800d0c9e2ac401986510dae0014006864f156200cc4be84c5000a00343278ab1006625f4328820f1552288455682cd006a13240b18827009e22042fe881e806b01dc5548309081900ce002800d0c9e2ac43288aaf00822aac171845f015a09c402180330b22011424d84810f9a323c01b88c110f200d438584b1154a28ac41d4045954a00145558aaf0402011415b8a2315410116002800d0c7a19245578aab05c6117c019857d0c360ab40618aa10d9a025c22883ff153900de55887cd191e00dc4808606806f2ac437982a10ec21512019c0051556117c55782e300c600cc0478885008900ce552800d000a2aac55782e30c0a018c061861b0402139427c8095000a003431e8aaf0c92193c0208043025e141c555803700662ac452f8271018622d407a80fb082210c421d8a6102da09f453f82a904361b9a04ac0cf0c36117c17183e1012a0c3402240cf883e0e1c1c58877056d018e020806310f6023e24d870b154a2abc00680050c9e010402184831662120424d8033015a09c455582e31562186c27d8161011e222c1308a2b029a1f1c5af88bc811f126c5588a5f116a1e7415088f5120229fc3038a6110621f2a031c00d000a193c558808f019e10445b183870716018c55240cf800a023c5558aaf05c6117c0678aa480c70034002864f0082010c0198ab114be09c4555845f155e0b8c061861b028622dc01880631071033e557861b055a1802047c00d000a09c45558aaf05c6192431e80c3154a186c10084e5055a050409780cf011e10441d882b6819f010c002800d0c9e2a9455888b5098e01040198a5f04e22abc06187cd054223d44808a7f0c0e298407b825511a603442da82610822105416889c50285023e0218005001a193c552808f156222d4020803314be09c4555845f155e0b8c06188e1151618ec53f8071052203dc06882610b6a10140a14033800a2aac5578aa100662a92021c005155a0dcc21a8aab12ee033c06b80cf0b2200145568373086a0104555887b12ee2abc1be80ad018613b42a48aa500ee050c42d830d0085035e5528aaf06fa0b8c061861b00ee050c156830d1492010e4f08043067d033e0208005155621ec05680cf09361c2c06b8aa4819f00145568373086a2aac4bb80cf1549035e5568aaf06fa10d413882e30186186c03b81430b060c345248a2b008612b2067caaf06fa030c30d820100ee050c45b895310ed02b65528041000a0034328874914122aac55782e30c3602b430d865101860cdc28583ae81231f24035c80318f21e2a019c37d144600ca032caaf0c360b6c1f1880f09c9018e20383e300ca018c07e4041954a2aa40028aab05fa00f421c8aaf001a192431e8aa10b96288c14483030ae2225414c80bf1282050c1af81590122033c11c823080670e040a1400d8eba2aac0028033001a2a9442f830e801b00340028aab02ea2aa2019caa5001a2aac002820515420a2433f8aa1144609c436381890946119412b85cb01862abc4f18611051611fc0a08259008215f4158809105a60c340f0400d954a0014555845f156200cc3ae8093184e2abc1718201001a2a845118a86801b2ac40028aab001a)) (q (ReplayFast.packedGroup 6 0x21142988a7702ce129425385351106220449f826b0db617140b0861d045605dc557868b092e0a0c37440fd806e0ddc55640df955e2a8401b8aab0b0a124418a833c817f32ec00282951a9202fa02fc06901be017c35540f5852e148a06ec31515520bfc1c2838308f6283c433863f016503661c480368037399c71f8aaf0b0e10947538eb9199a347c27f85d7191a0cec2cd801a81a3184406f8209000a02e406f8c290995015e002810900ad02fe68486b481670c545548565007a0bfc1c28447070621841ea850f113e0e841cb835d06be24b40a28658809f00143e3804f1032004c5574077835a069c550811f0d8a045441a81e880872d0c1c48e66806f00dc55240398bf603643ba8b43105e300438687f501e900de021803713ea001401c8aa10eba00dc03b8aab012e184c23580d1008601dc01b80391556184c00282951542025c554836313b631243ae8e2910021b9405f800515520a6c5558363008600dc01c80771bda1fb445886e510020a54550846b012e333462485f913b628843ae8e291bb2352405c81db0db61b74560821919761d5461b84fd0a720b9c3e1872d09c215444428937124e3a9c1618c8d0532070c12c8be101d606044c1878b0aee3adc12088e10166189a05fc4cb106a20ac019833300a602f465d803d012a3a9c15f8867159a1b8405180dd154211ac05b8ab9017d03767338c371a120302068ce3f179e19dc75b80cb15520d8c0028295199a31242fc8aa113b638a414d8dd91a9202e40ed80290db61b745608219197637b43aa8c3709fa1fb403782e702d6154449b896f1d4e323473381c301d609b2065c4cb0066019e3f480668183001414a8ccd03f20a6c6f687ed1bb2352421284ff191a2f840c085fb1a3e235419d89830f16036436a8b43074a1ad428a40bd8eba132c41a8a211042121462c80f70f8a2a6c2208b550eaa1e643b7829e81670b4439a4095801222c4510875d042a29ac17389690e86188c22d85730ffa02f45aa406f800a2aa414d83630fda0a546668c490bf22a844ed8dd91a92076c36d86dd158232ec3aa8c3709fa0b9c2a88937191a399c5f080eb0302260c0d44039806e010c4fa8aa90aba00e40028aa1006e28843ae80430c26121c55582ff057e2b2c14c82a300de00e40028aa115562b2c1518aa90aba0bfc14c84870c2600dc510875d00862084242804f005a02cc3f4863f0c66019c14e84cb09be17b456088dd05060b445cf406f807a0c543f480670996137c0148ac1052e0a0c434829d0a9e18cc2f6832b05a2134c46e8aff04f61c7a01cc0370af2184c01b8579020218cc31f853d0a9e001414a8aa115562aa401e80431162034461b8e670aba0bfc14c83630dca20046668c490bf2276c03b8e29053637646a480c1006e15e408086330c7e14f42a78005052a2a845558315155200f466680431162034461b83551cce157417f829906c61b944008c490bf2109419089db00ee38a414d8dd91a9200d4182870901ae03dc68f8ea7191a165414e859b0e6617f42f687751a1215646f689830f1603645a1806f17ea199c3c88b230ffe201401c82bf08d6025c01e82ff0aba0b8c2fb88e105ea116406f80cb012900e675b896d0da60bcc336883d1d9200e425e82350655030665d855101d6342464683fb0b2a03f42cd8733053a17f42f68ded015a0304554803d09aa135c1d9832a81833a9c0618775168603040eb86670f222c8c3ff880501ba0afc23580970bfa00f417f855d05c6122c2fb88e105ea2e6c0ad80df04ee025206eceb712da1b4c179866d107a3b2425e84bf096e0cac06e81c080df2aa42ae82ff053201bc4cc81fb046d040602180370af2200407e861317b503f65548aab006e15e455083150412082c17040f79042121407b40fb9c8e2c8c3ff88050f1e1e543e986d309d60bca016c193005903de61a8c8310cd019e550846b012e20d43708acd0666019c0518afa81eb19b417940c188d6337c670873d02de1b7c0ff8451150502ce30980050e8a03042ef86c9108208241058a370066246a056c1f90526260c059403780ee38a4021800515520a6c6ec8295199a35245578aab06c603d43ae8aa11892276c5e784250bf21b94458803715620ae41208a891a1232342cd803d0ae202b417e830110ce30dc4f8835505260fec07d8aa9163a22144f18aa108b613542608591064a08ec3db84e5081e037c22880f681f73a9c2d4878b1bda260a056caa91bb2001414d8d49155e0a5466680f5189217e42128037151232342cd8d0915622aac0218aa1179e22c412086e513b60d8c03b8e29015a30dc1aa829307f603ec03b8e291bb20014554829b1a922abc14a8ccd01ea31242fc8425006e2a24646859b00862aac5508bcf0dca22c45588241015a30dc4ed8d0906aa0a4c1fd85fb0ae200f41df89e306c63ae45358ded13061e2c06c859708d619ec6058bf51a3e205207dcea70b521e2c6f6898281ef0d0c08a40ad9542278c5548571007a0efc2288aaf0872110c23280b7017e19fc32080cf112a0454094835d0672147a03fcaa108a210e405b86b7040e015e41a86c4806f010c5558aaf000a0a5407a8aa1179e22c4624842515520d8c75c80771c520a6c6ec8ccd1a921f1c52f861b057215c42c38241150202b475380f7008601dc5578aab01ea2a845e78aa90572) (ReplayFast.packedGroup 6 0x77a027cea701f60f641c7838d084e0ccc234889f10ce011c0a38c1d04b209e413b8ab9047a0112024c4cb1582012402780f9146e0b4400080e9071e109c0e885b705d5017e02f873f1555017e5568e2910021b9461b805f155a1d744b48131012a10dc5ec8b9880bf3a9c02bcaa9006e0e247338cbb13b62aac1b18d090181013e5568a210eba1f0c396816b09c212e440c879b0fba1f7c0ea847880930b9c114404581c20ca201dc01b05ce00dc5558aa1005a2ab40988a370e8629ac4b4882b096a200401a84871552159417f803d14421d742178af71276130c4fc84a70892211c26a84d902d209cc01d82090416091423b808e80771d34319863f01ce17aa01acaa1062a0e4c433803a805b0c541c2838308f6127c43380b30b120372001c005052a2a8400d8aab0eba00dc242873f155a01040228005052a006c55580350e7e2ab43728e291bb22aa414d8d49199a31242fc8425151232342cd8ea71042183437c8aa113b600dc01e82ff062a0f0407b803b1cce035c61b85fb06aa1dd43848003106a0ccc1ed8427159a011c0a88d090ea21a940164003800a0a546248425199a00dc25a8aab003600d439f8aad10421834550831501ee00ec61b83550e12399c75386e51bb22aa414d8d490bf22a24646859b1c52276c06b85fb0eea0bfc01e83c10eba121402085711a3e1be426580b9158203e451b842f05a221243b888af0d9e000c238844f081e342402988a91bda04545fa89830246180c016404583b6132c4e883dd07b620d40198a3900a602f2020c8831102317446d403b890e2aa417f8571154200f45948395072619fc5e88307123e15542c48a9d019d00b6002801b155200d45558821006e2a8401680f71cce157424382ff0c1a12141b1803b1552157424382ff088e0b341e383a707322fcc2a585a306ba1a4c11a86330c7e05dc28e403b9c521e2c37680430082001414a801b01ee2a840ec8037117e2084306848514422aac3ae82670116047c01d87c516aa011405c83190996044c41a8053045e2a6c3cc84270d8602744db4045800a0a5400d84850eba2aac550808b04ce00d475386e5144200dc0398667056a132c07d80f9146e0f64424807704b5010602087c516aa011407c82d10d9e0f445ce809f0b6e17b42f8822b04660a5c0c24045806e22fc555875d12761124197842702a213d2020c00510422a8400d8035090a2aac554884118b203e416886cf07a2027c566403b9042210438c807280372a9400d8aab00ea2a9200dc005052a2a84555803b08d62abc1718ccd00362ac461b83551892109401b8b63069e3a9c3e38aa906c61d7414d8dd91a92126404b861b155a38a45a582411bda011415680650fda01fc73381a08077001414a8c49084a2abc00d803715622d8c1a785871d4e1f1c75c8aa915560d8c14d8dd9199a35242898aa509fe00ec5558005003600dc5588b631552157417f82990f8e0e7c5508aaf0eba00f439f8aad169622ac26385c31312188451b8a81174e132c0ef8451170603c4197883500be0574036403b991a166c39f8aad1c5222ac0698a77110a0bf46f6810280372a945558041009e001414a80d9154200ec0248ccd0e7e30dc1aa8c4913b60a6c6ec8d491bda006a027c03b0092036400282951556010439f8aad186e38a455785871d4e333462485f91542276c7338eb9053637646a486e5009e2aac020873f155a1b9401d8049000a0a5466680d9186e0d547148aaf0b0e3a9c5548c490bf2109455089db1cce3ae41b1829b1bb2352454480d70e1232342cd80390f1637b44c1404f99761544646859b01d60fec01c8ded010900ee02480d9000a00dc25a8aab00821cfc5568aaf08fe2aa42b889e3007a1844550875d0f8e0e342e08a5f007600dc2ea80050092036414a8aab00821cfc5568c371c522abc2c38aa913c63a9c6668c490bf22a844ed8e671d720d8c14d8dd91a921b9402780370baa2aa42e0884515562a8430880f50f8e11fc2b8875d10421c6402b810f023608640fb81b504e9013e65d8551191a166c6f68be10302021439986ed00861dd4600882f0fea0c8c766896d16461e443338d1f017d00ee2ba809701a20b8c2358013009e0864420827b021e019422b810100750216555873f1c522a844ed8c491bb2001414a8ccd1a923424056404980ea2aaa020caaf000a0a5466680d9189217e42128aa113b6399c75c8aa915560d8c3ae829b1bb2352406f8ded0fda03f461b8355009238fc2ba83590932004c71484cb008232ec2a88c8d17c206042d38d1f0332197c19d89830f16391c083800515521d745558aa101be012455783590aea004c26586db0dba19cc02080d108d6086404b8499006e12d407e803d0c2217642ee804f00ca09ec5508aab08d62abc1718a6b006e12d455480d5010a115c0808258820f0b1c246410197ba2db2032c10b00c9012601b804906ee38a2024c04901fa037c557800501b22a84555875d006e0ddc1c7838d0026132c0208cbb15522aac1b1800505360a546f687ed0dca37646a48c371542276c6668c490bf215446468be103021ccc75c835514d6109468f865f0676260c3c586ed0b2e342435a40418dba1b6c3ae80410efa182a024c0fd000a036401b84b50e862aa455580df155e1844550875d0f8e17542ec85c10bba25c402488911732)))) (q (q (ReplayFast.packedGroup 6 0x31545fe401b800a000c0078029154221ec3ae831b0c4618ac4ba8591146e006c265403b801a2ab4002800f1542000c3ae8029155600ec265804b97fa124c01988668077003c12b85f51542000c43d875d0db61b7437a8711155e278c027400d80962ab4002800f1542000c43d875d0b76175436b88c70ba217245558a810076000c00786d7155e2ab4550804b0b9217445558a810172003201dc4cb170e11ac41a803a809f1dcc4c9404b955a003c55080030bea00a40278003001e00a455685f500960ddc61d404f8c260ddc3a386d7155e1264555404b800a003c0018aad0bea2a8443d875d0dae231c55589e30096003c00186d7155e18445568aab13c62a8405c800c8097132c5c3846b106a0ddc01dc9df008e28e201bcd1f13b6001414a8d491a121ad2006c097001900d67158091186e38ac5568c49154202b4095877b1bad00a624d834c801f2a843ae803b012e184c0078003000a132c36e8aab06b211ac027804b090e01d40148ac1006a00dc5638b7b0f862f645ff82851096066c18a806f04be0a8c215854f07c62f740368250806b001400784cb155600ec14a86db0dba01d45608a21090e11ac05c80970c26210402f8315155a1fa42af8035096a22e414283910d0e1cb4270854f00a61e6c0a6896103ea1e0a01ac03b1556001414a800f10820c541ac80030996012c2438075005210fc3f4805f155a2064510846b009e02e404b8613124201bc2a7853d00e60e3c2db8427014e02240a28161039e00d2039caad1296208c43d807515822e5c0148a21090e184c5e78acb0e9e0a7415185fd03361b2c51b81e707ae05ac27082490f3618b4652406f800a0a54001803b001e132c36d86dd0abe2aac02f8aad12960c543f48075158200a451084870c26111435c8265031605246188a37073a1e0c0b0884b0f360794603404b97021a6201bc487000a184c0078aad079a0ddc2fa868102a62dec40c884104f6157c01b801f0296012c335889e80db10042b0405f80760f3404b8613001e0c541ac846b0b161fa424f889f028a0f94027c005099602e410c4037806e2ab201dc75d00762ab445880031296003c002804f001221ec3dd81b1099628dc56087c3172e138440c8b990d62329202bc92501dd013e03a8aaa8093090c020cd4917ea347c40a403b879a184c34082090f262aaa01bc45116f617d400284cb103202e413d8bcd0fae16c401887aa805b2da442b8a6b0075003e0018295106a2d4c0168aab00822ab4027800300822ab44a58aab005a0a5441a833300a6003c40087bb006e157c024404f86b2184c04b846b00660ccc4338053008e2b343708a9b01460dd425a8389084e099404d8087144215b464987990ab628dc2af825910961e0c16b825f0f5a1ed43184049801e2aac0198613090e010455688b10006097c168884b093a219c5668049010e09944898a370c76292c12a4049893a219c21387bf0092102a01bc8b1129620cc4158b5302d223dc476832d143a0acc4a184530f31003e555803308d6025c309848700822ab44588003129620d401b802d0622192c05b8389113a29b40aa80b5024620043dd800f0a0a102c48b826f05a205a412f404989ce17f453940459bda154a020caab00661224226403d929622c442b8a6b0a521bec2e6803b856623ac3ea40378c7e16244d9402d80ea2aaa00dcaaf0c2220d400188e308d6025c019833305c60dac213804711c20c5c55688b114d61f02001c0371556006c0168003154900b65588b63132a1cfc5564003800a0a5400d8a2115561d7401b80031c7e0ddc5568e29154211ac0168041005a001414a8ccd006e000c1c48377186e0d5462484251542025c4ed8e671c522c9c1c6838f1c7e2aa401e801b14422aac3ae829b1bb2352441a80330666347c27f87e904a2014c023865f191a2b3454d826501361e6419d859b07f6021c0a885a71896237c5a1869100763a9c2b88045006e000c016838d071e2aac550803304a2099459387e9159a026c043803b1d4e20d4199804702a2312c1bb8c37189238a400d81db0052015a022c0bd197630740e2827b1a121ed4306823f01c5010626580b900521b6c36e82191bda1d54037872d097223c4516403b800a006c510875d12d20854311843715de220462e827b17b21bfa016c0031556001401b8aa108d60e341c78aa9007a006c510875d05fe0c5444f80690fd2127c1e08c31028e0584228803b000a00dc001838915422aa455582ff007a0f041c6838f113e0c5424f80690fd2051c2288265012e11ac1bb8aad117e2c9c3ae88350dc200b41998b2f0082011c05c893b04b2211c03d833907d100ee26580510172045201ac2c304b100b6555803700062a8418a87e9071e0e340348aa90aca0bfc04b8b27007a20d45668469010e05442b5827904ee1b8c11e8045165d000e554803d00362aac0028aa11892000c02f8005052a2a8401b84b5155200f400d8aab0eba0bfc18a8565005a2ab42438049006e2aac0028295154200b455686e51bb22aa414d8d49000632ec4ed8ccd189217e400d8801006a30dc2a88c8d0b3638a417f803d078203ac1fd85fb1cce121c2b28315106a347c05f86a508aa1bb45a186910cce013c01b8aab154200b4556831500062aa401e801b0eba0b9c0988a3707b60e3c1c684270076227c4418c1d17b2) (q (ReplayFast.packedGroup 6 0x234c16883ef07e6048c54e852703e60bec55785430dee14dc3c1826307f22ba426485cd161624ac38e404194ba2a8a01cc55f14c200f42ed8a5f155e0e6c01c80a4807b2ab439d814f026500ee2af814b007617f408684e28077157c2968aaf1222209401cc2d1108500de296879d0dde2abc24d862102e100d603a8aa4805b2a7c0008aa280530c44555402786262ac200dcaa3000a2a7a009c8c71561003e2af814b0f060314295400d8296126c488855f155e14ac4c28987018a159c3af8782801723942ce878280131a143488ca3106e1e9c01382f280030004552400798e606cc38a400180060014007875d154200340008613012e2aac2358007155600043098005001e2a843ae80030f620e2417182d7155e2fdc56080ca800f001c5fb8ac11926132c25a80330cee019a003c005001e2a840008aab08d60d6404b8613001a000c3ae8aaf093215d45e780d10e42004c25a82190052278c003887b0eba132c36e861305da2104203817f17b1001e032845104b20464203804d04be1c6c19e4001800a003c006800300020a5461b82231a92333462485f906aa1094016894b116201e44ae87bb12b2015c34f8c8d114a006c5558c930db61b741478ded006a38a475386e51542276c0038005000622c46498295186e088c6a48ccd189217e41aa8425129601e44ae87bb12b2015c34f8c8d114a1b6c36e828f10a61a0c6f68e290dca2a844ed87090aa616a40488d090081001e65d80ed0aa616a40488d0903ad000601a8aab005a38a400282950006003c00d8ea7001a22c4372894b0f76312421283211542276c43d875d10a633346a480b700022fdc2df800908e62b0465d8c7f099607e46f689590d06347c27f8403106a20ac0b48057191a1b14534825f0e06229461b85cf1126154c2f085091a12375c2fd809106820edc06185b907761b541d24001800a003c55582571542119405b8035005a000c014800d1162252c3dd887b0eba214c55786110cfe00f4001800f001a00b45558257155e18444f18aa108ca02dc01488b112961eec3ae88530002002c21184290832001c550811f11a601c42454007916e19a412c8591000e1404168813902c2097c28c816900a1002e00d8003001e2aac12b8aaf0c2219fc4f18aa108ca02dc01a80290eba03d401b8aab000a0a540078aa1155e184407a800d0dca35246248425006a33342fc801b1512323400583a3186e0d5468489db000600b414985af1c5237b42a985fb000232ec33f85871d72119405b80291d4e099c094803901221bb436a882f0e1a0bcc33687f5180216e402187910bfe110c1b44037916e19a412c85910afa08ec280869b0ae600ec251804d006e045201ecc7f099625744ac8835105605a455e86c508ba097c13988b70cd20bb453082d10afa16342808007153a00ec20988d2806f044401b403b895217fc10f8221056100e6458894b199a35240eb80490f2d00de092812305022a7448b84ee8003001436e8003001e003455582570c222a842328035005222c44a5887b05da022c08f855b019a20d44208b7b17b2178c000884b193a298403184190826060a01ac00d11620014001800f12961eec4298037001e00140068801155e18440018aab13c61d743e38b9914be00b401488b112961eec5508853016e119412b867f0072001414a82571542119405b8801155e1d743e38b9914be22c4001894b0f7621ec42986db0dba24bc148803506a22bd4360824b04d6093c483814102ca156c094884b110e20d414b88d90dd61c8c30e81d3042100e663f84cb12b2129c41a816904e61b1412f863b116e19a416880350afa163411d834904c20dc41584037992601e436d86dd12b200d2016c0050006003c014800d11622a843ae8aab005a1b5c5fb8ac11926012c265402d9556000c00688b115422abc4f1802d00362aac4f18aaf0bea2a8412b804e805b324c03c80b908da086401640358eba1f1c1488b990a6a2bd2016c61106ee12cc245401b801a22c40028003001e252c3dd8aa110f61d74429852506360734311885714d618ac4ba8aaf155616445128a37007a18444e88c7f099602dc4ac802d105605a43c68abd114e097c5a3843d04e6298409688d304ee0914092872701aa10a431a845105b20d92006c005001e2a843ae8003155a00341bb802915562f3c55786d717ee2b045fe84cb00661fa2006ce2b155a001414a800f1892109455089db000621ec3ae8853199a3524006803b1cce30dc1aa822300362fdc2df87d9001211cc5608cbb1d4e28146f684cb0a52347c05d882b1292225c44485d7114a0a340f18dd71c060cec5f083fb13061ccc3c5877509ba2d0c26880370eb1006e0028295199a000c0078c491c56003401d8c3704462aac73385f91542276c43d875d10a635245578eb90b0e006c7538053197615440758c8d0b5e00e40028295001e000c01d8c370446352455089db199a31242fc8053197615446468aaf1c5600345558aad1cce006c07585af1d4e161c4f18eb9005217d405c8d091bda163c2a980350aee25bc1b780ff0256174a01cc4cb0a5220ac4198951006e0a346f68553012200e2029c00d001e000c0148aad0eba20840298005001e000c4108aa11556278c557800d155a006c378845100521d7402f80b9154220d404b8b2e80bf20645bd8bfc80a7) (ReplayFast.packedGroup 6 0x5745568041154601fc47e80c88067002c003401f800e002c0298003154500662e384dd0339001e14a800700062a8a003c00710f6010c0298853155a2abc00c800700a62abc5558aa5009a2a8200cc21712762544552804f0eba2aac551807100c62a8441980270931001e733804700ca010c003806500862ab4023801f00321d745558013002e2a7c2598aa300c62a845528835006611ac057874f0d8a015c10e821301620b740534007999a30dc44681ef155a2a7c0408e2b162225bc3ae8ded15562a8c68480050e4a01b41a78c0b151235240ef8cbb1d4e2a846248355154a347c02d8c8d00f62df404480451bae019c00385fb09ba15a43ba8b4307ea1d0433c807480cb000c5514047954a0194023867900ea2aaa032c0151545011e02380151545011e045806519760a9c0218aad07ee38ac43d8a9f1c7e1d746668e671bda2aac55089db08d6011c5558aad09322a92023caaf161a257c3ec842f154a3a9c50280931a9219bc30b8403054a2a2468f8c49106a20cc4158c8d03f20ccc45280470fe21dd45518d090b3e235461b821706760224028804500ce07f44cc87630d0a1fac32188ac811b0b5c02888710ef101960328aa28117000c5514089852a1ad454f408795520d6c0934085802a00044d8407f80021c94607407b85262a8a03cc695153d00ce0198a9e80ef0004126407380020652038c005173101be0028bcb156101b60028ae9156101ae0358aaa80cf02445554065800a07ac5584063800a132a02fc0010989005600a8a9e80bb2a7c14d405b95120abc34b4005800a2a7a02ccd09052a3334174400380062a7a02bc08d156101561f38ab080a71b5c558405186f62ac2027c9a7156101363d98ab0809704fc558404998362ac2021c86b156101065ae8ab0807b2b14558403b89922ac201cc989156100de4678ab0806b2614558403194ae2ac2016c8d1156100ae52c8ab0805329d45584025930e2ac200dc98b156100060008a9e801f003c550401580021c92007c1211421003659f8ab080172a8454f800b15620004551400b954600340058aa5002a265403a8aaa801b2a7c0008aa280172a7c0148aad086a002c325837f1139002e5568373153e2ab405b8015154a2a8c00d87c700162a8c3e38015001a003c4828706801f2ab454f8029006210d45528aa300361f1c01b841d005600b403e839f0ee602dc00a800d0132157c0078a61153e10d43e3841d005618e41cf8773000600a401880b7002a003401d802f00722414439400f804a2aac574831500862abc606803d04b2003c0a5818b0319002e230800b0cc201245e6803500821b6c4314049955a00543e3800b0a5a2abc37786210cc2126c3b6834f1221010e27b82bb1771009653087730db61b7408b811500b22abc27b8669075a00bc29583bd00aa052416a827b004900ae54f80b7001a02640908ae1005620d43ae8818806f00a45568a9f016e11844e74031816e191423389ce805b2a7c05b8aad086a006c55188d3024a048c3e3839f0ee62a9400a802908c2273c31c802d0abe0f2c01887c7073e000c2968a35078a26144c3813b146e096437f87e1007500c655784f71482149c02d817b035e1602016c7c714ba00dc5554015802a00b43e38aa2805b2ac454f80011545005654f802d153e2a8405b800d03ba24d425a8099005222ec4678aad0eb610d444e864b0ca21b4441a8b79154a002c00a8aa2805b2ac40008aa2801b2a84552800d08c22a7c05b802d15622a8c00d87c7006200d402186db11a214444318a8c8087010433088cf097501063e38a9f016e118401a883f052100d641a8252806300340168aa3003600540168ab115461f1c006852d006a2aaa00acab10f8e025c2308a9f016e2d8c45d88cf118e234449a83b9155a1d6c17b843503be1ea441a8031153e025c05b893d0246055423087850c7219145588015059e1de405081c907e606f433280410a7616b419c8aaa80832edc0544031805e0dec55540158c12071c0f682b10cca126c28d8628801b00b45588aa50016297c551400b953e2ac402085fd016e2ab402e89a7006209ec0058713106a1d7440c400b953e2ac455689a700ba09ec37f8935126e24ac13b80b708c21e1431c8645005210345518373086a025c34e814b001a04240db81ab106a24f407289cb155629540d182d107e60ff4005857b06da0fe2006ca9f155a10d434e814b1562269c02e827b0dfe24d413b80b708c21e1431c86450052103455183730abe010c5568a9f154609ec13b84350d3a003454f8315155500360a58ab1134e017437f89350dba1b6c56780b708c21e1431c864506e625dc014840d0abe025c0068835155624f403a80e5139612bc52a82d10bca0ff405082fb0a860712006c14b153e2ac44d3805d0dfe1b7421a855f012e2064006875f0eae243c007878301421bdc0828014808728e408a883501ca272c40c8a5505a21d7c3f283fc80632ac454f8aad00ba17f40208aa3016e11843c286390c8a10d42af809700522f3434e814b0086064c01889c3004a072c0f980a10c120ac2021caad0bfa2a7c21a80b7179a1a740a5866b0c7219141b98977005210342af8461008601f444f86f7001e14ac17d81090a4220d415840438bfa2a7c5568435016e2f3434e814b0c7219141b989770abe0f1452a81a301e6))) (q (q (ReplayFast.packedGroup 5 0x347c46a8aa5003a00146a480031c5600940158017146e00c437f8cbb04f60cec025875b0b9a2a840068063170e01f41bc89b900c20c2c01f815e80972a8c00380311976007400286ff1a3e30dc6848e2b04c6003654f80051a922aac5508c4913b601a4044814900f2003200acaab000e01d4552400180020052008c00100210096000802480930004046404780020142021c00109e5010600082a0807b0004026403b8002093201cc001009500de0008678806b00042964033800200f2018c00100d900be000803a805b000401b402b800200d2014c00112fd009e0008030802700040094023800200b2010c0010055007e0008028803b0004392401b8efe2a7a000c0011545006637684dd155900366eb8802800f001c0008aa2800f001c006805f1545005e14a8ccd153e0d52008c07705ce23ea004c00b1ccd001e00380011545001e5528aa3001200445568aab0842031c00f8aa300a62abc00480110a162ab41658aab0046007400b8725000e2a7c43d8015126a0034351886f15421b0406d83c912a6020a004c01f1546001414a80531a92333402c8d09153e38ac733800d075619bc5508c49186e32ec6f6805b1512276c0fc8557191a347c19d80890aa6163c75c8e2b155a019c3e484dd0b8e00645a180c7001100465518017155a2a7c21a80050eba1c94550801102422b8440c88350e262a92008caa51a3e266455180051a9201646848295189210945448c8d055e23545e385af002a007c3ae8a9f155a2a8443d80491d4e276c00b84350e4a01c40298ccd1c5630dc01788150e7a2fd42d5804500222a8c0028d491a120a5454f8aa113b6312440a8bf5084a23545e38ded0f91004603585c709ba1b5449a800d075605cc33082a10de632ec5558ded044a00ac1238643105a004200ccea71c562ab40358018802f2a7c05b8aa0801b00e400d8020800f005c00f8aad009e001c1b98aac800f21ec00386db0dba003451f8aa10cc22a941128aa300562fdc3ae807110a62abc3798aab144a0d2c24c4021946e005200fc003154500565558007003e2abc54f8aa5002a2a8c00287250c2e2a8412b875d106a02dc01086c5179e0964171861b07da0e2c44c82ac8043004c01980030e4a01bc03880630a2621ec42986ad10462bca00ac01f155e142c5558023154a00cc54f800708be186c028875d010e21ec42980210bfa009c24d8661002a2a8a013c5030a0227bc0ae8a0515461c940388063019220cc35680268043007c5528aab153e001c22f8051155e021c285802109362a8c5a58aad086a0af2010c03300aa21ec552801f155e186c0108023003a001c5558501075a) (ReplayFast.packedGroup 4 0x10c76581c3134a0b0a005c001153e005414a8aa3000a2a844268aab08d6276c666801b1892008c016875b00062ab400986851c7e0fdc6a48d0900b230dc0f78a89191a017471580b90dba00cc00780110e5a3a9c552803d00f63adc2d7896d0fe21dd40228019168630040218a210586070a001ca9f15462aac0038aad09120a5461b80051a9234247158ccd00062a84624801b13b611ac426800b017200cc007802f19762a9403d8d1f153e2aac23589db186e00146a4804701122664401806b0556375c05581fc80172a7c55089db189230dc0028d49003a00c437f8cbb1a3e09ec03d8089001a200c03e8b7d1bad000e5518aab000e2ab42448295199a07bc0028d49003a342468f88d500062a7c5518aa5003a005c0398d09052a333461b81ef15562ab468f88d50e6200146a48e2b017208645508c4913b6213440a80490afe26645fa8ded00cd000e01886ff1976000c36c833b0095000e54f8aa3002e010400f8aa5003a21c40398d09052a333461b81ef1556001c55684891a3e235401a8021004e000c39880051a9238ac410881d0fbe1f6c65d882d007234d400586d90f162f1c01280b904322a84624800d13b60de4155873d07d500962e682170bd222a45fa8ded00cd005e54f8d09052a33345518c3703de2aac0038aad0912)) (q (ReplayFast.packedGroup 2 0x1d455240018002002400340019a3e2a84551801d002a00dc54f8aa300ba00146a48d0900b20a546668c3703de2a2464688d513b6312440a857f0b5e0054426800b00763a9c5528aab0e62000c55683f71c5638fc34284990fe23adc3ba896d000202e436e86db001e00a4020804500322d0c651875d1442) (ReplayFast.packedGroup 0 0x154600040038aab010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008004000084080005000000000000020008000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008004000084080005000000000000020008000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008004000084080005000000000000020008000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 101, 156, 158, 175, 182, 187, 206, 219, 235, 250] 0x400080008004000084080005000000000000020008000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
