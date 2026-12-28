import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10760740c)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0x9e12c2380f) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x158900)) (leaf 0x1aa33462885)) (.fork (leaf 0xfa1e43a855) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13365f27c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842c821) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444887) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x11de34270)) (leaf 0x15229c51827)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1546a1540)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd618c2582b) (leaf 0x620b414825))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1ee39c718a7)) (.fork (leaf 0x114195) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x111e1c268)) (leaf 0x1c62ac528a3)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d63346588b)) (.fork (leaf 0xf21d434859) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x142e7e284)) (leaf 0x1762dc59893)) (.fork (leaf 0xde19c31827) (leaf 0x3a05406805))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237468861)) (.fork (leaf 0x1622844888f) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x128e4a492)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xfe1842f857) (leaf 0x2023fc6f87f))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc38841) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x16fed829e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10616f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 37 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 34 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x10c611266)) (leaf 0x1c22844e899)) (.fork (leaf 0xe218428849) (leaf 0x1fa3e47a8b5))) (.fork (.fork (leaf 0x1520a412809) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1408d0)) (leaf 0x1e230458891)) (.fork (leaf 0xda1a432863) (leaf 0x73))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c4788b) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12363f272)) (leaf 0x15229c52829)) (.fork (leaf 0xc21742a81d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1942682d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b819) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x116e2626c)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xc21642b849) (leaf 0x2023e46c879))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x14c69128a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21c434829) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12de54278)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc217c2c851) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x113183) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x17e6f52a6)) (leaf 0x1822c450841)) (.fork (leaf 0xe21b428831) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11519b) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 40 [36, 48, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 44 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x109e0c416)) (leaf 0x17e27c4d88f)) (.fork (leaf 0xe214427849) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2bf)) (leaf 0x1ae32463887)) (.fork (leaf 0x108175) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13f84e)) (leaf 0x1e2304588af)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x5a034))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15226448889) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11fe38270)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xf616c2981b) (leaf 0x1121fb))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15aeae55a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1d239c648a9)) (.fork (leaf 0x1ae2644b817) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x11462126a)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215c29817) (leaf 0x2023e47b879))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1448d8)) (leaf 0x1ea2d452895)) (.fork (leaf 0xd219c24829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a62cc4b893) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x13c8c8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021f430841) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1776e72a2)) (leaf 0x1171bf)) (.fork (leaf 0xe21bc34851) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a26c4581b) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 28 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10e615266)) (leaf 0x1822844c821)) (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b8e7))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x108177) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13e6754e8)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea19431825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13a2344280d) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x126645274)) (leaf 0x1622a452829)) (.fork (leaf 0xfa1742a81d) (leaf 0x1fa3b46e87d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021fc3e879) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x168eca29a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22644a819) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11a62d26e)) (leaf 0x16a2b452825)) (.fork (leaf 0xb215424819) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x150e9a28c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61b435863) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225442815) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1306594b0)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1c21842e859) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b634c6589b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1422744a81d) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 26 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 36 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x108e0a412)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde17c2780f) (leaf 0x1e23bc74871))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2b7)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x13466127c)) (leaf 0x1de2c45788f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x42004))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13222442809) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x11ee36270)) (leaf 0x16e2a453827)) (.fork (leaf 0xba16c2981b) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1576a7290)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe21b43582d) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2644b887) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11361f26a)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xea15429815) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da334658c5)) (.fork (leaf 0x1f22043c859) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x145683286)) (leaf 0x1141b3)) (.fork (leaf 0xe21a433849) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c236450861)) (.fork (leaf 0x1a625449883) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x129e4c496)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43c861) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1736df2a0)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10c16f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 37 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x10d613266)) (leaf 0x1822844e821)) (.fork (leaf 0x1a21c428849) (leaf 0x1f23d45a875))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1d232462889)) (.fork (leaf 0xee19c2b837) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x13b66f280)) (leaf 0x1101b1)) (.fork (leaf 0xea1b432863) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x124e42274)) (leaf 0x15229c44829)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023f46e87d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c69897)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1656c3298)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23a464869)) (.fork (leaf 0x1b22844c895) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x118e2a26c)) (leaf 0x1ca2a452885)) (.fork (leaf 0xf21642b819) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10817b) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1468dc)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21a424829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x12f65727a)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1c21842f851) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c698cb)) (.fork (leaf 0x18a29446885) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x181efc5f6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1e21c434851) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [36, 56, 104] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 51 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 36 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 59 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x10ae0e41a)) (leaf 0x1822844f899)) (.fork (leaf 0xe21842884d) (leaf 0x1e234458871))) (.fork (.fork (leaf 0x620a413809) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b857) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13766727e)) (leaf 0x1822c456831)) (.fork (leaf 0x1c619431823) (leaf 0x43))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3846f8db)) (.fork (leaf 0x19226444809) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x12163b272)) (leaf 0x10d1a7)) (.fork (leaf 0xba16c2681d) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x15e6b5294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b42682d) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x114197) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11562326a)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xee15c29847) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x149e8c288)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1d639c71863)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x12ce52278)) (leaf 0x1762bc5582b)) (.fork (leaf 0x10c15f) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f236464899)) (.fork (leaf 0x1021c430841) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17aeee2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e21c437831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17626c4981b) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 40 [38, 48, 56] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 43 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10fe18268)) (leaf 0x10e1a1)) (.fork (leaf 0x1a616c29813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1428d4)) (leaf 0x1762d459893)) (.fork (leaf 0xd219c31847) (leaf 0x3205404805))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c50861)) (.fork (leaf 0x11718d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13b8c6)) (leaf 0x1d22c454889)) (.fork (leaf 0xc217c2d84f) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3c871) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x16c6d129c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b226444819) (leaf 0xfb5ef25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c63126e)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1b21842c849) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233464851)) (.fork (leaf 0x1fa2043e85d) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xde1ac3184b) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a25442815) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x13165b4b4)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc216428821) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e23c43883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15787e)) (leaf 0x1aa32462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x119802))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x106605408)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 30 7 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 36 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x108609264)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2b3)) (leaf 0x1ca33462845)) (.fork (leaf 0xf21d432855) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x133e6027c)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1c220430821) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x15226444885) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11e635270)) (leaf 0x16e2a453887)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234464851)) (.fork (leaf 0x1fa1f43683d) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x156ea6290)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1c43686b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225c49817) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1358ba)) (leaf 0x1c629451883)) (.fork (leaf 0xea15429845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43a859) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1438d6)) (leaf 0x10f1b3)) (.fork (leaf 0xce18c23827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c236468861)) (.fork (leaf 0x1a625c4a893) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x12964b494)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc30841) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1706d95b0)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x108a0f) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 25 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(start h 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 37 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 31 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 34 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10ce12266)) (leaf 0x1822844e891)) (.fork (leaf 0x1a218428849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xd219431845) (leaf 0x7f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13a8c4)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc21742681d) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14c868)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1c43786b) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b22644b819) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x117e2826c)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xc21642b819) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10117b) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14d69328a)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21a424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2644a885) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13d84a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x1c21842f859) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18a25444885) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1816fb2a8)) (leaf 0x20230450841)) (.fork (leaf 0x1e21c436831) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422744d88d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [36, 48, 104] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 44 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x10a60d418)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xc214426849) (leaf 0x1e23a468871))) (.fork (.fork (leaf 0x105127) (leaf 0x1ce32463887)) (.fork (leaf 0x10c175) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x13666527e)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1c619c32863) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746685d)) (.fork (leaf 0x1922a44c889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x139842)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xfa1842e85b) (leaf 0x1161fb))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x114e2226a)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xee17c2b853) (leaf 0x1f23dc6c879))) (.fork (.fork (leaf 0x10712b) (leaf 0x1da374668c5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x148e8a288)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12c651278)) (leaf 0x1d62b45582b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23846c899)) (.fork (leaf 0x1021e438841) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1528f4)) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21bc28831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h 18 0 2 (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 35 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1348b8)) (leaf 0x1c230450821)) (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3e47b8b7))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc3a869) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x13f6774ec)) (leaf 0x16e2d459833)) (.fork (leaf 0xde1a433863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1c237c6c861)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x126e4648a)) (leaf 0x15229444829)) (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3e861) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x14e86c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc758e3)) (.fork (leaf 0x14226444819) (leaf 0xfadee25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11b62f26e)) (leaf 0x16a29442825)) (.fork (leaf 0xf21842c849) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1478de)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xda1ac3182b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a2744a885) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x130e5a4b2)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1c21842e851) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x188f0a2ac)) (leaf 0x19a32462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744681d) (leaf 0x105e04406)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 33 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 36 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10960b414)) (leaf 0x14227c4b88f)) (.fork (leaf 0xe21442784d) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x2bb)) (leaf 0x19e32463847)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x134e6227c)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15222442809) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11f637270)) (leaf 0x1ce2a453827)) (.fork (leaf 0xf617c2d853) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x157ea8290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x113e2026a)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xbe1642b853) (leaf 0x1181f7))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3346588d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x146685286)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c234450861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12a64d498)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1be1842f81f) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b235464899)) (.fork (leaf 0x1021f438861) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x151872)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc36851) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13a26c4981b) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 37 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 28 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 34 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x10de14266)) (leaf 0x1822844c891)) (.fork (leaf 0x1a21c430851) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x13be704de)) (leaf 0x1161b1)) (.fork (leaf 0xda19431825) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10d1df)) (.fork (leaf 0x15a27446885) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x125643274)) (leaf 0x1622a452889)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d47687d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x14d86a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1c437867) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22644a889) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1378be)) (leaf 0x16a2b452885)) (.fork (leaf 0xf21842c855) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14fe9828c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1d21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2644a885) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12fe584ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xc21742c851) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6989b)) (.fork (leaf 0x3105209411822042804) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1422744a88d) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨(up h 40 [48, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 36 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1338b6)) (leaf 0x1422744c891)) (.fork (leaf 0x1a21842884d) (leaf 0x1fa3e47a8e5))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1131c7)) (.fork (leaf 0xf21dc33837) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13866927e)) (leaf 0x1e2304588a9)) (.fork (leaf 0x1c619c31823) (leaf 0x64048))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c4688b) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x12263d272)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc21742a84d) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba35469895)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14b866)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfa1b43284d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1f23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1368bc)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1458da)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12d653278)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc217c2e851) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1b23244c859)) (.fork (leaf 0x14621441803) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1538f6)) (leaf 0x2023045f841)) (.fork (leaf 0x1e21c436869) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 35 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x110e1a268)) (leaf 0x1151a1)) (.fork (leaf 0xb215429815) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f21e43b869) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x141e7c284)) (leaf 0x16a2cc51893)) (.fork (leaf 0xee1bc33863) (leaf 0x9211404805))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1c23746c861)) (.fork (leaf 0x19e27c4780f) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x128649490)) (leaf 0x1d22c454829)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3c841) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14f86e)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1de1c43782f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xfbdf025c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1388c0)) (leaf 0x1131a5)) (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x153ea053e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1de39c718a7)) (.fork (leaf 0x1aa2d44a885) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13e8cc)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1021842c821) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18e23c43883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x18c7112ae)) (leaf 0x1ca32462845)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb0559232))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2744681d) (leaf 0x106e0640a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 27 5 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 41 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(prev h 34 3 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨(up h 44 [48, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 46 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x132834)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0xbe13c2580f) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x18ff182b0)) (leaf 0x1ca33462885)) (.fork (leaf 0x1ea1f43c875) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13365f4bc)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1c218428821) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1922a444887) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x11de34466)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1488e0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13583a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e43a869) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x143856)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xee19c31827) (leaf 0x5a09406805))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237450861)) (.fork (leaf 0x340580a012223044010) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x12964b276)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x1be1842f857) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1706d929e)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x10716f) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 25 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 63 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(prev h 31 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x10c611420)) (leaf 0x1422744c821)) (.fork (leaf 0xc214424811) (leaf 0x1fa3e47a875))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x139e6c280)) (leaf 0x1e230458831)) (.fork (leaf 0xea1a432863) (leaf 0xf3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1962ac4788b) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13a844)) (leaf 0x1622a453889)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023f47a87d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1b42682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22644b889) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x11762726c)) (leaf 0x16a2a452885)) (.fork (leaf 0xf21842c857) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14ce9228a)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1d21e438869) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a25449885) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12de544a6)) (leaf 0x1622b4558a5)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14a23444885) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x154878)) (leaf 0x20230458841)) (.fork (leaf 0x1e21c436851) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1422744d895) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(prev h 26 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [36, 48, 8] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 39 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 35 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x10a60d264)) (leaf 0x17e27c4b88f)) (.fork (leaf 0xe21842884f) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x63e)) (leaf 0x1ae32463847)) (.fork (leaf 0x10a175) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13f8ce)) (leaf 0x1822c4568a9)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x5b036))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a448889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11fe3846e)) (leaf 0x34c3985b0ae14e28843026)) (.fork (leaf 0xc21742d84d) (leaf 0x1141fb))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x15b6af55c)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43282d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e25c49817) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x114621440)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xbe15c29847) (leaf 0x1f23dc74879))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1f43d83b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x148689288)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21c434865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ce39471863)) (.fork (leaf 0x1a626c49883) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x12be50278)) (leaf 0x1762b45582b)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1c236464899)) (.fork (leaf 0x1021e438861) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc34831) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(up h 40 [39, 48, 56] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(finish h)⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 31 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 28 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 43 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 35 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10e615428)) (leaf 0x1c230450891)) (.fork (leaf 0x1a615429813) (leaf 0x1fe3e47b8d7))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c177) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x13ee764ea)) (leaf 0x16e2d459893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x19a2b446885) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x126e46274)) (leaf 0x1d22a452889)) (.fork (leaf 0xfa1742681d) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3e871) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1696cb29a)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1de1c437867) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x11ae2e26e)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14785e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xda1ac3184b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x130e5a27a)) (leaf 0x1622b45282d)) (.fork (leaf 0xc217428821) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f636c6989b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x15687c)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 26 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 36 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x10960b264)) (leaf 0x14227c4d88f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2b9)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1346614c0)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x380400610bc17028020) (leaf 0x4c018))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1922a444885) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11ee3646a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xbe16c2984b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635469853)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1576a754c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1b43582d) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13225c43817) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11361f43c)) (leaf 0x1c629c51883)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x112a23))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x1f21e434859) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x145e84286)) (leaf 0x16a2cc52895)) (.fork (leaf 0xe21a433829) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x12a64d276)) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43c841) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x173ee02a0)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc36869) (leaf 0x19231444885))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 25 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 37 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 31 5 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 28 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 34 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x10d613424)) (leaf 0x1c22844e821)) (.fork (leaf 0xe218428811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x1131b1)) (.fork (leaf 0xda19431845) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x124e42482)) (leaf 0x1d22a453829)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1fa3d4768dd))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x165ec4298)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1de1c43786b) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a819) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x13783e)) (leaf 0x15229442825)) (.fork (leaf 0xc21642a849) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c17b) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14f69728c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1d21e434829) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2644a815) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x12fe5827a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1c21842f821) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18a2944a885) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x15587a)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c434831) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2744d895) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [48, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 33 3 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 36 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x133836)) (leaf 0x1c23045089f)) (.fork (leaf 0xc214426811) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfe1e43b837) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x137e6827e)) (leaf 0x1822c454891)) (.fork (leaf 0x1c61ac33863) (leaf 0xc3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x121e3c272)) (leaf 0x1131a7)) (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x15eeb6294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1da1c43684d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644b895) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x115623444)) (leaf 0x16a29451885)) (.fork (leaf 0xae14c23817) (leaf 0x1f23d46c879))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x14585a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a2644a893) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12ce524a2)) (leaf 0x1762ac5182b)) (.fork (leaf 0xc217c2e859) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f236464859)) (.fork (leaf 0x12621441803) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x153876)) (leaf 0x1822fc50841)) (.fork (leaf 0xe21b434851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17626c4581b) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 35 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x110619268)) (leaf 0x1141a1)) (.fork (leaf 0xea1642a853) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc34859) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14167b284)) (leaf 0x1762d459833)) (.fork (leaf 0xd219c31827) (leaf 0x5209404805))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19e23c4580f) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x128649276)) (leaf 0x1622a444829)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021fc3c861) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x16ced229c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1de1c43784f) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xfb5ef3dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x138840)) (leaf 0x10f1a5)) (.fork (leaf 0xf21842c819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e83d) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xde1ac3182b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13e84c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1c21842c851) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1578fe)) (leaf 0x1ca32462885)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x119882))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x106e06262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 34 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x108e0a264)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0xde13c2380f) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2b5)) (leaf 0x19a31442845)) (.fork (leaf 0xfa1d432855) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x133e604be)) (leaf 0x17e2c45788f)) (.fork (leaf 0x380400610b816028020) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c23746689d)) (.fork (leaf 0x19226444885) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11e635468)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e238468851)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x156ea654a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13e2644b817) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x112e1e26a)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f22043c869) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x144e82286)) (leaf 0x1111b3)) (.fork (leaf 0xf21c434867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4a893) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x129e4c276)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1be1842f84f) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021f43c871) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1508f0)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10a16f) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(start h 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 37 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 31 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 28 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ce12422)) (leaf 0x1c23045089d)) (.fork (leaf 0xe214424811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1b232462849)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x13ae6e280)) (leaf 0x10e1b1)) (.fork (leaf 0xd219431825) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a23445885) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x124641274)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023f47687d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe21bc3584f) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1422644a889) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11862926c)) (leaf 0x16a2a452825)) (.fork (leaf 0xb215c24819) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x102a03) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x14685c)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1da394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13d8ca)) (leaf 0x1622b45582d)) (.fork (leaf 0xc217c28821) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18a29444885) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x181efc2a8)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21a428831) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨(up h 40 [36, 56, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 33 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 59 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x10ae0e264)) (leaf 0x1822844f89d)) (.fork (leaf 0xe214426849) (leaf 0x1e23a458871))) (.fork (.fork (leaf 0xd20a413825) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1e43b867) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x136e6627e)) (leaf 0x1e2304588ad)) (.fork (leaf 0x1c61ac32863) (leaf 0x60040))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15226444809) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x120e3a272)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1dc3783f) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14a8e4)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1c43682d) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x114e22442)) (leaf 0x15229451885)) (.fork (leaf 0xbe15c29817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14968b288)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x12c6514a0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x10aa13) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23846c859)) (.fork (leaf 0x1021e430841) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc58841)) (.fork (leaf 0x1e21c437851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 32 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 43 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 35 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10f617268)) (leaf 0x3403805089e13826048020)) (.fork (leaf 0x1a615c29813) (leaf 0x1fe3e47b877))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc3a859) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x142854)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee1a433863) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c688a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13b846)) (leaf 0x1d22a452829)) (.fork (leaf 0x10915d) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3e841) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14e8ec)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1c43782f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b22844c819) (leaf 0xfadee3da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11be3026e)) (leaf 0x1ca2d452825)) (.fork (leaf 0xc216424819) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233464891)) (.fork (leaf 0x1fa2043e86d) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x152e9e28e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61bc35863) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2744a885) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x13165b27a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1021842e821) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3846e8db)) (.fork (leaf 0x12e23c44887) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x188f0a612)) (leaf 0x19a32462845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x106605262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 27 2 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 36 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 61 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x109e0c264)) (leaf 0x1be2844f88f)) (.fork (leaf 0xc214427849) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102175) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x134e624c2)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x54028))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x19222442809) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11f63746c)) (leaf 0x16e29c51827)) (.fork (leaf 0xbe16c2981b) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3785f) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x157ea854e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1c436865) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2644b817) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x113e2043e)) (leaf 0x1c62ac51883)) (.fork (leaf 0xee1642b853) (leaf 0x1f23dc7a8d9))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x144858)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21a433829) (leaf 0x5a0ac0680b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20238450861)) (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c848)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f438841) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x176ee62a2)) (leaf 0x1101bf)) (.fork (leaf 0x1021c437869) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 31 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [5, 6, 21, 22] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10de14426)) (leaf 0x1c230450899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3d45a875))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x106a0b) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x13de744e6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xea19431845) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x125e44274)) (leaf 0x1d22c4548a5)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be35c69897)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14d8ea)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21bc3384f) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225444819) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x119e2c26e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xc21642a819) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15069928c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xde1b435863) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a885) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13065927a)) (leaf 0x1622b45288d)) (.fork (leaf 0xc21742c821) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f636c698cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x184f022aa)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1e21c428831) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 26 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 33 5 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 30 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 36 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 60 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x10be10266)) (leaf 0x1822844e899)) (.fork (leaf 0xe214426811) (leaf 0x1fa3e47a8d5))) (.fork (.fork (leaf 0x1520a413809) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x140850)) (leaf 0x1822c454831)) (.fork (leaf 0x1c61ac31823) (leaf 0x6604c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13623c45883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x122e3e272)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xfa1842e855) (leaf 0x1fa3ec6e87d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14b8e6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0xc216428849))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1422644b889) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x11662526c)) (leaf 0x15a2a452885)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3344684d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14be9028a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25449885) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x12d6534a4)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1021842f85d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23644c859)) (.fork (leaf 0x3043085109211421841802) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17def42a6)) (leaf 0x202304588a1)) (.fork (leaf 0x1e22043886d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x10714b) (leaf 0x1da394668ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 26 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 29 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 44 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 35 6 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x11161b268)) (leaf 0x1c629c528a3)) (.fork (leaf 0xba15429845) (leaf 0x1f23dc5b877))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1b63346584b)) (.fork (leaf 0x1f21e43b859) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x14267d284)) (leaf 0x1762dc598a3)) (.fork (leaf 0xde19c31847) (leaf 0x11221404805))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c2374688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x128e4a276)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1842f85b) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc38861) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x14f8ee)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xfbdf03de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x11d633270)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1b21842c819) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466851)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1546a128e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf61ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x132e5e27c)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1c220430859) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18e29c47887) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x158880)) (leaf 0x19231442845)) (.fork (leaf 0xfa1e43a865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1131ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 27 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 41 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 34 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 31 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa7e754829f9d560a7e74f829f9d420a7e74b829f9d0e0a7e73b829f9cca0a7e72e829f9cbe0a7e0b7829f8fd2343200cc019053f0a8c74d401980320a7e14e8e8a80330a6c00cc0191cf50a6e14c829b854a39aa14cc2990537099472a429984c60a6614f8e4284c70364131c29b1c4d036670f80d984c63882009c01301b33b9476840138532004e15280138032004e1518013853a004e13280138536004e76580139d9a004e75a80139d6e004e06c80139caa004e73580139cf6004e74580139d36004e75680139d5e004e74f80139d32004e74480139cf2004e73380139ca6004e00982a79c4e0a9e71e82a79c660a9e08f8d0a8027387c009c0131c41036614f80d98536036672080d99c86036671a80d99c4e036606c8e2085330a64153c2a3054f0a74153c019054f0a94153c265054f0a7c153c29b054f0a5c153ceb3054f3a6c153ce8b054f39ec153ce6b054f3954153ce43054f38a4153ce0b1c210a9613282a5854a395a132ce4b04cb0994726429985460a6614c8e9c85473a3c151c0031d210a6614e829985323a3214ece7f053b09ac740429980320a6614c8e7c80330aa400cc2a5003339b400cce6f0033397400cce570033392c00cc0191c990a6614c829d855239c214cc29d05330a6472d429d85460a7614e8e4885470a9c151c2a31c610a9e15582a7854e3872155d2110557483c70442a985320aa61528e5885330a7414cc2991c8d0a76151829d853a38ba151c2a705470a8c70d42a7a41e0a9e9068e06854b0a64152c29f1c890a6614e8299853238b214ec2a3053b0a7470c42a3a41a0a8e9058e04853f0a6414fc29b1c550a6614e82998532385a14ed20b053b4824701429b85320a6e14b8e148533482414cd2071c010a5e9038297a40a37fa149c29323a10a568e782939a424732005c00b21410a46005909e850f002c84e42818016426a13dc00b213109e684b800b9a324252004c009001736f40054277801209de6dd800a800f0024003cdb90015001600280079b5e001a13ac00504eb36b40034273800a09ce6d5800684e30024138cd7f0015000e00280039aca001a000c0010007357c001426f800209be6ae800284db0004136cd5b000509ae000826b9ab2000a132c00104cb354400142638002098e6a3800284c3348c130cd1b1a61097e690825f9a3234ba12ecd1b04bb348c696425b9a32096e6908d2a84af2efc0054255977a002a128cbbb0015093e5dc800a847f2edc005423b976a002a119cbb3001508ae5d8800a844b2ebc0054223975a002a10dcb83001508665c0800a842b2dfc005421396fa002a106cb7b0015082e5bc800a840f2ddc005420596e6002a0f7cb71001507b65b4800a83d72d9c00541e596ca002a0f1cb63001507865af800a83bb002c0eecb5b0011076e00581db96a600220eccaf3000d075e578800683ab2bbc00341d395da001a0e8caeb000d073e5738006839b2b9400341cb95c6001a0e4cae1000d071e55a8006838b2acc00341b79562001a0d0caaf000d067e5568006833b2aac003419b9552001a0cccaa7000d065e5528006832b2a8c0034193953e001a0c3ca9d000d05ee54b800682e72a540034171800e05c6549800482c3001c0b0ca8f0009057e003815f951a00120adc00702b72a2c0024153800e054e544800482a324240014149920a000a0a0c851001504ce427800a82632134005412f9096002a096c849001504a6423800a824f211400541219086002a08dc8410015046641f800a822f20540014115901e000a086c80d0005042e3ab800681f31d5400340f78ea6001a07ac751000d03ce3a6800681db1d2c00340eb8e92001a074c747000d03963a2800681c71d0400140e18006038639f800081bf000c06fc73d0001037637f800281b71bec00140d98dee000a06bc581001103562bf800881a315ec00440cf8aee0022066c5750011032e2b88008819315bc00440c78a8a0022062c5430011030e2a08008818314f400440bf8a76002205ec535001102ee2978008816b14b400440b38a4e0022058c523001102be00480af8a3e002a053c009014f147400540a58012029628d800a813b002404ec5190015026e004809b8a2e002a04cc0090133145400540978922001204ac48f0009024e24580048123121c002408f890a0012046c45d0009022e22b8004811311540024087889e0012042c44d0009020e224800481031114002407f8886001203ec441000901ee21d800480e70014039c433000d01c600280718862001a036c00500db10bc003406b88120002034c4050001019e201800080cb0ffc000406387fa0002030c3fb0001017e14f800080bb0a74000405b8536000202ac2990001014e14b800080a30a54000404f83b20022026c1d50011012e0e980088093073c0044047839a0022022c1cb0011010e0d080008083067c000403f833a000201ec19b000100ee0cb80008073064c000403781c6001201ac0db000900ce06a80048063033c000402f81960002016c001005b031c001402b800200ae062800280530004014c0c30005009e0008027817e000a012c001004b02f400140238002008e05d80028043025c000401f812a000200ec0930001006e04780008033022c0004017810e000200ac0850001004e026800080230124000400f807e0002006c03d0001) (ReplayFast.packedGroup 6 0x10163be84058eea101612e84059a1610166868405963210160e48405964e10160d884059972101623d840589521432201cda708071644201c2ad0be510065f7840197ee10062b083ff8bf20ffe6d385f287fb338c1fecd1307fb30d41fec3fd07ff260c1ffc93107ff09841ffcbef07ff2fdc1ffc56107ff17e41ffcbe307ff165c1d243fd9a260ff661083fd84260ff613083fd92620ff608c895a87f703944af43f981ca09721facd2507eb338c1facd1307eb30d41facc7107eb33741facbeb07eb088c1facbf507eb15841fac5f907eb165c1d243f39a260fce4c183f392fa0fce49983f3834209721ecc03305350f5636c83d59a4a0f5667183d598420f5668983d5986a0f5663583d598da0f561ea83d99a4a0f6667183d99a260f6661a83d999ba0f666f383d99a3a0f661ec83f39a1e0fce5d583f387ba0f321eccde707b334741eccd1307b330d41ecc56d07b30f641f9c3dd07990f8658c825c87b3379c1eccd1d07b30f641f0c0751a150f765f583dd97ea0f6e21085f287b3379c1eccd1d07b315b41ecc1ef07b3344c1eccc3507b308a41ecc3d707b309841eccbeb07b32fd41ecc4210be50f5e68983d792620f5e447898287ab344c1eacc3507ab30841eacce307ab31ac1eacc6d07ab379c1eacd1d07ab31c41eacd0b07ab0f341eac48307ab343c1eac56d07ab01d41eac1c107a3342c1e8cc2107a304d41e7cd0f079f0f2c11343cd86fe0f365c78260879703c41e5c1e912a50f261bf83c5910e09821e0c25d07832c641e0cc7319b50ef65c783b9973609821dac32f076b0d3416243b38b2e17c21d8c6f31a110eb661f83ad986e0eb668983ad8c4e34921d5ca731a3d0e9e43783a790b209821d2cc2119750e8e32a83a3990a34921d0c28d073f08f41cfc24504bd0e76692839d98e20e76674839d99ba0e761118cba873705bc1cdc2fb051d0e6656b839995a20e6609a839980ea34721cbc0f112ad0e56686839596160e56582839583120e4e05b8d1e87231aac692424191c20906120839184c20e4613b825e871711b41c5c46304b50e0e3548d2486ff344c1bfc87f06ff24c44c142c79a2e0b1e16389e686ef06e41bbc1bd06eb279c68b437398d60dce6f68c6886e3480c9094001800244721b7c00122350db6000911886cf000488b436580024452152c2a51fad0d861528fd486bb0a947e9435b854a3f421acc2a51f9d0ce61528fcc8027004c7b2411d823a3d42195c11d1e9d0c3608e8f4c861704747a54309823a3d2214fc29f1e510c1e14f8f26860b0a7c7924303853e3c8a180c29f1e41006600c8f1685ff006478a429985323be217ec2991ded098e1318ec085f3098c75f42ab85563a9217bc2ab1d450a8e1518e9485d70a8c749429d853a3a12173c29d1d0505b60b68e7482d705ac73142e582d63982132c2651ca10b8e1328e4e81b3036471242d981b2388a14bc2971c210b5e9028dfc85ab348c62442d39a42182a168cd1907b50b3e68c83a2858f06d468542c593d6345a161c92f05870b04161c61b1a250b0649782c192760afe1798d12857b344415ec85d12a50aee68882bb867a0aee19a82bb9a260aee68a82bb925e256215ccc2118d90ade1188d0e856b348415acc230c190ace6108c6485632204158c88d04c10abe0068d26855b16ac156c5b304bd000688880018002444a152cfc9054b09bc7e540198532006677e801980320a9214dc1110537044c14dcd130537096c14dc795053709cc12e429984c60a6614d829880330a6c00cc0191d91098e155826384c63a9a14dc26305370a6c75542ab9d3e0aae75080f181e20aae68682ab8ef23422078c0f11a150a6676282999dba3b42131c26305330a8c74b426384c60a6614e8e8684c705b4131c2991ced05b60b5816d84c639920b5ce5d02d7397c05cc0b902d734340b5c7311a11004e08e801380263d4a08ecf45023b09c47a340138026047600c811d853604767a0811d9e5a0476768811d82d60476770811d9d8e0476764811d9d6a0476754811d9d3e047608e8d0a82d70a7c0b5c01302d7098c0b5c29902d70a740b5c29b02d70a8c0b5cf4102d73b440b5cf4302d73ca40b5c2a902d73c540b5cefb02d705b40b5ce6502d739dc0b5c16b05573a1c155ce971d550aa679782a99e5a0aa678182a99af63c120b5c26302d70a640b5c29d02d70a8c0b5cf2f02d73cb40b5cefb02d73bf40b5cee902d73bac0b5cedd02d73b140b5c16d02d739940b5ce7702d73a1c0b5ce9702d73a9c0b5ce9f02d73a840b5c16b05531f8c686416d9dd605b6774816d9e5e05b6796816d9cba05b672f816d82da0aa63f28d0c80270a7c009c0131e550a7e78e829f84da3c7a009c013053f0a6c14fc019053f3c6414fcf1b053f3c0c14fcf05053f0a7c154cea905533b24154c2a505533bec153cee9054f35d477542a59da23b8214fcf05053f3c0c14fce9f053f35ac75040198536006600c8eae85370a6c14fc2a31d310a6e14d829f853a3a2214dc29905370a6c73c401384c6004a14cc26305330a64733426384c60a7e1328e5284c7098c14fc0d9053f0a5c14fce3f053f389414fce111c15004e009829f85320a7e14d829f80320a7e151829f853a0a7e780829f9da20a7e770829f9dfe0a7e775829f9dd20a7e733829f9cf20a7e744829f9d320a7e757829f9d92)) (q (ReplayFast.packedGroup 6 0xcdc072cc2101cb338c072c6d901cb03940cdc19b055b2e74156cb99055b2e6c156cd1d055b0ab41e7cc6b079f11d41e7c3d1079d0f5668783d5844e0f5611483d5808a0f321e7cd0f079f0f3c68543d18382342a1e6c0c304bd0ab60cd82ad97320ab668e82ad88f20ab65cd82ad9a1e0ab65ce82ad98420ab615683cd879e342a156c1c11a15066e0cd82ad8382342a0cdcd250337344c0cdcc350337338c0cdcc21033731b40cdcc6f033736cc0cdc37903370f440cdcd0f033721940cdc19b055b0ab41e6c3d7079b0fcc1e6c3c1079b23041e6c91d079b0f641e6cd1d079b10841e6c55f079b141c1e6c3d5079b081c1e6c3cd07eb2c5468f43f39a160fce68783f390ca0fce09a83f381e2254a1eec72f14c10f461bc83d19a4a0f4667183d198420f4668983d1986a0f4663783d198da0f461e883dd96920f7656883dd855a0f764f783dd9a3a0f7668583dd83360f7645883dd8ad20f7603a83dd90ee089a1e8c3d107bb21cc68443d79a4a0f5e63983d787ae0f7666d83dd964e14221edcd1d07b32b2c1eccabf04b90f4669283d19a260f4661a83d199c60f4661083d198da0f4663783d183360f421e7c075079f0f3c09a43d79a4a0f5e63983d799b60f5e59383d783920f5e28683d7997e0f5e6d283d797b2347a1e8c3d107af36cc1ebcd2507af338c1ebc3d907af14341ebc42107ad0f6600383d99b4a0f6668f83d997b20f665b783d993e60f662108d1c87a336cc1e8cd2507a3338c1e8c50907a3141c1e8c3d107af34741ebcacb07af2afc1ebc25d07af31cc1ebcb2719b50f462b483d187a20f565e683d597ba17c21e8c00707a32dbc1e8c3cd07a3347c1e8ca031a110f3625383cd894632ca1e0c70d1a110ab655d82ac83df280c5b741d18a12074628381d181160746047825a8233343c08cc5690231066e689819b9266066e1fd8980823301d411340e5866e039619780e5866a039636c80e59a4a039667180e59a26039661a80e59b2a03961ea80e58232039668780e581ca066e6df819b974e066e1e6819b9a3a066e638819b87ba3372072cd2501cb344c072cc3501cb343c072c37f01cb338c072cc2101cb31bc072c19b01cb0984072cd2501cb338c072cd1301cb30d4072cc7101cb3374072cbeb01cb2fd4072c22301cb336c072c19501cb3084072c3c101cb3474072cacb01cb32fc072c1c901cb0974072c93301cb2604072c0e512b1066e692819b99c6066e610819b9a26066e61a819b98de066e6d9819b9a1e066e13b819b910e066e0cd81d19306074649981d183a207be5f781ef97ee07be15681ef878207be68e81ef87a207be56581ee87a3342c1e8c1c107a30de41e8c3c107a334741e8cd0f07a334941e8cc7307a3336c1e8c1d307a307241e8cb2707a314241e8c50d07a310641e8ccb907a332fc1e8cd1f07a31a0c1e8c4a907a32f841e8c5f907a334341e8c55307a30e841e8c86707a3231c1e8c8c507a327841e8c71b07a320141e8c0f102690f062af83da855b3494156cce3055b2b1c1e041d19a26074669281d1986a074668781d1910e07464c181d1926607464be81d199c6074661081d198de07466d981d199ae074666e81d183a20ab61f982ad82e60ab656382ad95960ab668582ad9a3a0ab60e082ad86f20ab62af82ad87a20ab610382ad923a0ab646182ad80f20ab609a82ad87b204da103c421040f17c4103c507040f1a0c103ccb3038b2f8c0e2c59b1a3d04662b0811987ea0466692811987fa046663981198232071613081c599c6071661081c59a26071661a81c5838a081e499820783de081e156820783d2081e10383d798de0f5e6d983d7958e0f5e56583d79a160f5e68e83d783820f5e03a83d7844e0f5e09a83d7826e0f5e45083d780660f5e4be83d785360f5e1e883d797de0f5e5fb83da87a334941e8ccd707a312fc1e8c4210a11081e5c68207971e081e68e8207844e0f5a0f7cd2503df338c0f7cc2103df344c0f7cc3503df09740f7c19b03df31bc0f7c1ef040f081c1e8c3f319ad066e692819b9a26066e0cd83d1832a0f464be83d18426335a156cd13055b3494156c3fd055b31cc156c3f5055b0464156c261055b338c156cc21055b30d4156c2ad07a331bc1e8cb8d07a32e3c1e8cd1d07a330841e8c3d707a3254c1e8c77b07a3342c1e8cd0d07a312041e8c1b107a11006066840181a217e21ebc0751a150ab661082ad82f6254a0e2cd25038b338c0e2cc21038b344c0e2cc35038b260c0e2c981038b084c0e2c887038b22440e2c207038b335c0e2c22f038b31bc0e2c1a1038b07a40e2c3fb038b09740e2c17b12bd0466692811999c6046661081199a26046661a811984e204661bf8119926204661eb8119930604664c08119823207161fd81c58802071611781c5845207160f381c59a1207164af81c58efa071612e81c59a1607160d081c5833607160e282ad80ea0ab603b82ad99ae0ab663782ad9a3a0ab615684039742100e2fc84038be6100e2018405885a101668f840593ea28d2200c56b080315a4200cc6f08033474200c19b08032b2c12e43fd87ea0ff669283fd99c60ff661083fd9a260ff661a83fd99b60ff666e83fd87fa100668f8401880210161308405926210164c184059302101608c8405834210161fd8404880f1434203cda50a111016684840592be) (ReplayFast.packedGroup 6 0x7ee10181fb83f6349a2b7c2310adf089c2b7c5570a75152608185498212349a0dec85d118105be688816f84aa05be119816f874a05be210816f9a3a05be20c816f9a3e05be216816f84ae05be610816f997e05be589816f962a05be686816f837a05be196816f82de15262b884f882df095c0b7c23302df10b40b7c41902df10840b7cd1d02df09540b7c3a502df34340b7c32d02df17740b7c16f0a9315bc2a4c0f10a930cb42a4c5490bf70a3c2fdc1e912a517be4c08d128bdb1c2c68445eb9a3e17ae4fa85eb8e66299a2b7cd1f0adf17942b745e78bb60a221bec37d1a2d17963998d088ba734542e9c9ad0ba5178649a85e1859a344a2efc7e50bbf1f9c2a245dd9a1a177668f85dd8312177605c856e8bb3257468845d5a3f647f22e9c92f087912462488d108a7b24bc29e45cb839209722e3cc2f0b8f19f465d4317862e34522e1c5c31a2507d668b81f58dae0de20f8c1f503e307c469345c39a2a170e1a585c3859a0c5a2e0c9590b831bac4ad451b92b2146e4ad851b9ba2342220ec41d0a35167634d8d248afb15f469240bd8bea02f605e85f08b370a3c2cdcd570519163e7b3858f91123da22b8c0b70ae1159e2b3858f975234722c2cd1f0b0b29942c2cde514c5160e24b85838942096a2c0c4770b0301d409a457f8dda34222becc350aed15ee1d685768af309940b5457799ba34922bac6d30aeb11d428343d794020f5a2b9d0a30ae7281c85245719a3e15c605c856f94ce15b64fa8d0888c31184284454d8a9a15122b5c0b90ad702dc2a2456399be34922accc3318d5153668f854d9b9e29aa2a4c8e10a93091c68a454594ca347a2a1ccd91a4914e65d483b286af0d5c29c454189761506260825a891f218c24741bb93d606ee4f781bb83760e1222cc6b508b114fe0a5853f82aa096a29ecd130a7b26b44c1453b83fe14ee0f9825e86af0d341abc9b51a290d161a2835786ae14ee68b8539937a344a0c2c0b7030914de63a853799c60e921d4cd1707531b141d4c33d06f50b3e67e82cf97a632ca0aec15d059f058c12d42b59a3a0ad668482b593fe0ad604082b5859e0ad615a83a9875214de2e286108a6b07e429ac1fd1a4d14ce4d989e885e7344c179c2f105e70bcc299c1090a6707e469345318ec614c649c89548a5f3424297c6f50a5f372c377452d9a2614b616682f287db0fb468f439596120e52108c21104bd14ae4038d0c8a5331dc294c65f1a49149e6388525978632ea291c8270a190fbe1f78d1e8a430eb4290c61b18d9063e0c78d0c8a3f344c28fc2f10a3f24ec28fc2cd1a29147656d84fc8a3729fc68f42f185e2344a28cc9bb0a3326cc28ccd130a33345428cc2cd05e1145e4978517926a145618a8d148a0b2b14282cab904b9140e6868503900a140e6e688028a030a14280c28f0a03012c280c0cd04bd13f65d08c6489f3061468644f78b320a12279cd1f09e72f1c279c25114d513c611384f183ce0f52277c0ef09df039c12d44eb90b6139e49b895e83bb0774273c1db09cf16e4273c4cf1a49139668984e5925e13964e38982826b04d468544e381e2138e68584e3878204d226fc33d09bf0cbc26fc33f09bf349426fcd1509bf31d466e44dd9a4a137663a84dd936613766748cdc89b71b2c26dc32906f1135e18d84d7866a0e12269cbef09a72fac13044d18c06254a177c2ef1a25133e5fa84cf97ee0982265c31b09970cd41c043c590fe0f1225eca81097b2a0c2f844b99a2e12e668384b9922e279a25bcd09096f1cbc25bc9f50dd912d620b85f0895b344c256c35705d907a60f484ad90ce343a253c597094f1b3c2f842298452343a248c1e909233424247c77512a5123622085f88793344c1e4c3c91305122e614895289133084244ccf718c9121e19484878b2e0a12242cadb090b120c68e42ed85da344a23eca73145911e658983fa88e33434238cb0708e3209c3ff445d88ba4522236c45d228d116e22d91a088d711748a5446788ba453222fc45b234511768a1845d84ea451222dd19d08b709dc8cf43cf91a20f3a22cc4bb08b312542864457867a115e6898457867a115e19a8457868a115e68a8457925e2602214c42922c11156214915e88a710a48b1445188524592227d173089f132c8ba444da37a11362dc91be8893247415b44478be2111e2fa844781621102222cd0d088b10ec222c25d088b1f2c4004443800e14ca220c5ad0883169412f443f936627aa21ec9a51a2910ee3b0843b8ef6097217ac2f51a25058e3ea816382c6345221ccd170873209c21ccd0513cd10de238843788ce096a21ac4771a390dce1b9843598ca10d6102843597260982219c46f0867119412d44318ca610c632f843197c210c667c83a4810f26ec4f540859a4a02160428087810e1aa2159ccf90565082644482098412344a217caf7085f2c0c12e4429a2b610a6002915c884b215c4644411985e3442120c8db0481102619e8384880b345c202c1c106f1100e064840381a20a32065c0cb0807035414643fd960a0fee5f08cb287eb2c8c12e43f395fa0fce587825c87af307c1ebcb0d15410f4666d8d24879f233413042ad9a2207be497895a83a331a40e8cdf518c901fe497895a806700cc03fc1d100ff01fc283419b800e066e5e781ee81cb0cd4072cd2501cb0cbc072cd1301cb30d4072cd9501cb))) (q (q (ReplayFast.packedGroup 6 0xf1c68e479799ae34923c8c8051a1908be1178d0e845b08b46874227844e343a3c7c97d1a251e364d38d148f17261468947899306344a3c3c97f1a251e164ad8d108f0725646884779900234323b9ca691a3d1dc60028af48edf298c68f475980061d6214dc10105351db613a8ab68ed728c468e41a384da068a353c6a71a490c461888d148d471a8c69246ad8d5a34923b4ca671a3d1d9e51b8d1c85ab001c5b7413b8276342a135c3ad05a9034e13580d28ecb0dec68b43818702345a3aec8c71a1d0de61bc8d168eb7230c68747579192343a3aac8c11a1d1d4e4628d0e8ea3200c686474f8ffe343237ac6f51a111bc63788d08831306246864137826e342a09ec13d1a1504e609c8d0a827f04fc685474d92aa34423a5c9531a21062e0c58d0c831b063468643f187e2347a225c27308950fde1fb8d1e8e9328d468e4747945e34723a2ca331a391d0e5168d1c8e83209c4024241849a090239fcd150e7f04a439fc12d134d02ce14480b3850a02ce12280b3847a02ce059825e8e7b345c39ecd050e77345c39dc82713d11ce63668737883217c203bc0771a151cc65308d1e874714a41d1c3a31a291cae5cf872b97220982394c0ff0e53043c12d472584e62a82391c32f0e470cf4391cd150e4731d469246478ffe191e295864782e6191e0e7864683ef22240fbc1f71a1d1c86687871f8ac2089a150c26f05411c7625187198832141a38bc8d10e2f2f2c4804715925e147a06cc0d91c711c4e7ec8fdc8e233f647ef470f9fb23f82386d03520711c2681a903a8e0f40d481b4705a0ba4182381d05d20c51c0682e905e8c4f189c83846ff8c4e41ca37ec62720dd188e311913c8df7188c89d46218c4245b237cc62122d5186630c91988c27184c8d446118c2246c2305c60b23ad182630491de8c1b18348f746f79fb23f8a379cfd91fc91bbe81a903c8ddb40d481f46eba06a4102373d05d20c91b9682e90668dc3417483446df8c4e41d235bc62720ed1abe311913e8d57188c8a046a98c4245ba352c62122e11a7e30c919a8d3b184c8d546998c2246ca34bcfd91fcd1a4e31390788d2318348f8401980323d8a346c60b23b11a2e30491e08027004c7be46858a9e1a160ff822e87272f641c946799a2219e6330867992a619e63be825c8a2710642894673848619ce04f828e884b01e4212c4251a1119c605c8671816e19c668f86719a1219c64fa8671960a2982335cbd50cd72f44335c393050919a603a866980ee28b218ac53f0629199e68686678936199e0aa818a8c6f10b431b46658eea3422331c8631a1119264318d08894f3494253c195094f066466d448390e6120e42d826088ff1c2c68443bb88fe342a1dbcd0f076f2e8c170c91d118108c661a8c6c819f3444067c0cf04633434118c67504633084118c673046319b4118cd0b046306c4118c51b0463120c118c66f0463371c118c23105c3343c170c2e1076f254c1dbc661076f03c41dbc17b076f13e41dbc18b076f02dc1dbc097076f347c1dbc385076f0de41dbc135076f04ec1dbc0e5076f33e41dbc035076f34541dbc2ad076f344c1dbc10f076f096c1dbc44b076f0edc1ddc3bb094f18dc253c4a70c932aec324c42f0c910b864318d088463342c118c1b104633444118cc21046301d4118c385046304d4118c13704630394118c0f104630f2c118cd150463254c118cd09046324bc118c8630463344c118c2e104611986688866192b6198607689528cbf0704685465d98da197661a8d248cb72c4c3244659891e344232ac21304c119461098651825e0982067c421019d191e07c825c819f191c067cd0f019f19b4067c671019f1594067c5fd019f033c328cd0f0ca31594328c5fd0ca313c4328c0751a15192e5d1864b975617c2324cbd1197d0cde1978337866e192669286499a26192661a8cda8c8f3444323cc210c8f123c684463997a2347a31bc1c10a0d18d61e288c88c6730ac4a946318fa610f219fcd11067f134c19fc33f0c6324c44ae424f849e0982317cd250c5f194c68a462d875a18b63468cde8c5703b421e40f581e603d607a843c8c531f2c314c7d304b90cfe432833f90aa134a17fc33f05ff272c68942a981220aa604b818c853f023c14fc09503190a5e413829790560de2132c50f04cb36a4286415982b2096a0b5c5411a4904767688ed88027004c00cc11d0033342c00cc2970033098c00cc2ab00330a8c00cc29d003305b400cc16b0033099400cc0d9003338e400cce330033006414fcf3d053f3cb414fc2f9053f048c75a4297852e0a7e14c829f9da23b6214bc019052f3cfc14bc307052f3cf414bc2a91e21036606c8297852e382a00cc29f0033006417fc2fd05ff3bac17fcee905ff0bfc314cf030c5335d478246278c4e18a668a86298c5218ae68b862ba0da18ae19b906a8c4f189c315cd250c5741b4315c9c920d518a6836862986ae41aa313d06d0c4f0d148354623a26e188e13991388c431884311cd0d0c4745a4311c4ab22cd18868b48621962e459a30cd1950c33001c8cb4613a34e184e2b391a48c2346b4308c009235d18368f5860da3da1836306860f98fe3452306d1ed0c1b14a48f5460ba3a6182e61191d48c13476c304c3ad23b9180e2548603895632da2fdc25f0bf711042fdc54b0be5177663385dd836e28c2101c4410721) (ReplayFast.packedGroup 6 0x133469347c1a1ce1f0651f90e48f6b43243dad0c50f6b1c043da47bf8a8214323deca3d04b91eee5c387b9986231b23dbc4210f6f15942f847af84821eba3dad0dd0f6b43643dad0f30f6b43bc3dac6e70e0b1b94382d1290e0b449c382c7050f6b1be43dad1890ddd1ece2418d088c5f26b4317c9bb0c5d1eae3d58d0e846b08d412f47b191f60a123d7c92f0f191eb602587ad84be1eb62a587ad818617e22bac4210ae91eae29d822e8f531cc43d4c7690f5305cc3d4c1cb04b91e9e1c5850c8f4b343c3d2c0750f4b159411346df9a2e1b7e367837884571dcc115c22b0e611a2e68f868b960a1a2e53e87308c471004311c58905190d961b291228c43434c8764619a1a643a2305d0a9217509e613c90c0860742a4860429d86060a72180c3010539098e131868a8c13401c34542f7a00e0bda0b6c16d1fdd0b6616c8fee8af33e147cf446d9f0a3e92185cf5b1ed90aae7ad8f7285470a8c15543098dbe09e613c827b84f60c0e18482e38c46098e31082638c3205b6171816d8c1605b6304816d8af205b6236816d861605b6131830281b303640b642f981b20be208ec0d902391c2606c87088dbf036436f427981b209e213dc0d904f50c2606c83088c470364311462181b2188230cc0d90c310b8e06c82e28c170364305460981b218222bcc0d90af111b606c846c86170364185430381b20c0a131c0d904c51c4e4e98c4c8e232cbc41e46159802226a26ccc0112550d7e1af84d88b930d7c30a45c586be17221efc5c507bd1c3e6458bfc8e1b322c59642999916226208ec11d05311c2608e8ef285f30be4384416d82da3bba384c16d1de9098e0b682628de71bcc8fb46918d2247d2383c6f323e90a4e8e282928df7470c149445b88b646ea377c6ef2375114622886fa8ddb1bb437d470588a245fa381c6ed22fd000687c80008dd743e43754701a1ee1baa37fd0cd21c11ade86690e28017002c85a469f8d6e42ca1aec69f06b91abe34f86ae8d3b1a7435746fd9ffe405a309cfff20310a967d782a488d73ebc309401380263e5a183c0131f290bf617e830685330a64235416d82da3b5237bd1f923f90b5e70582d688bb382c22e445588aa46e2229c4530ded1bee22991808df3114c8bd4429885245e237bc42922f90d861b0917682db05b475d411d82da0472348d1e90d211bce8f386908c1b47943064293a3960a4a14ad1c90529116e8c7845a8ddf463422d4451a25a1142376d12b08a1000688780008dd74434000436fa2160dba373d10906dd0db6883836c8dcb44141b64367a2060d9a370d10106cd0d9687f83648dbf1b7c85e427984f242aa36fc279214d002e849800a8d6f42440054291a11a0a42143d089050d0a06842828084f71adc13d429da10209ea13cc29d04f11ade14e908286bb416c1ae46afa0b20d721add05706b51aae82a835a86b3414c1ac46a9a0a20d6219cd04f06711a96826833886131a941844301a0920c2214ec29d06011a9614e904a8d3f40cc375469da0621baa34cd02f0dd91a5e81686ec8d2740ac377468da0521bba345d0270e11189e81287088c47188c38642f7a0421c3214ec29d05ed188e811829d853a4012310d009053b0a747f64619853a3fc2152cfc50549184e7e382a485d73f0c17546119f820baa173cfbf05cd183e7de82e685cb3ee417242e38c1e0b8a16ccfb505c50a7614e82d88c1f3edc14ec29d1f39182e7d0829d853a3e0a304cf87053b0a747b545799ede0a7614e8f5888db0a747ae432b9e760caa186cf3706190c2e236830a85573ccc185429d853a0aaa236c29d1e690c1e789830688d73c4418343059e1e0c12233cf0d06090c0e233830285473c24181429d853a0a8a233cf0b053b0a747764263853a3bc208ec26302390be617c811c853b3b4c14ec29d1d71036606c857886e347fc1b8445fa4020dc216bcdf905ad11766fd82d685270a4c3454295852a1822149c2930d190a5614a860a88b7116c34c445588aa184222dc45b0d39115622a861288b7117422f445588aa116a22ed1930d3d11568c8861888a31144352445388a61aa2214c4290c410d861b086f888a3119c228445388d6114a214c45d08510d861b0845488cf119c8ac446b88d6455a22ec45d22a90d861b0915288cf189c233446b8c4611aa22ec60f08b90d861b0846c8c4f44d43554623a2661aba307d1310c450d8689786fa84f341fc13c435d8dc21a4a1adc6e50d6d0d6637386de86731c0c37f43098e0a189a180c6fd0603411c38042f7a03e1c1a152c2a50d2d0bae1b086f285cf0d7437b42e586b61c3a171c3590e210b6638982d99f660ce2155cf3106110a8e783830082db05b4155429d853a0bda0b6c16d05450a7616c82ea82db05b414e42d985ce0b6673982d985ca0b6671b82e285af0b6416bc2d71c1d14a6294860e8f4703c409a451b8a3634420ddc1bb0701109603a842489e313c4687439b9ae60e6a342c6851a1d0cde19a83368cd72f4c33545318a62344229ccba10a711dfe2998d1687af09cc1eb45c18b823442247c48f1a2114661ab851889b7136c68b44cb8996345a03fc07f1a2118b6078877e853f0a7c68642a98552343215acc770c5902ee05d82b48f4327ac68b431986323452189c3131a290c3e1878d148f3f26a468a479d93d2345a3cdc9a11a291e664d18d14878f)) (q (ReplayFast.packedGroup 6 0x1294283495d87762562471c0bd11c7238c2fa495b801e349a4acc4a50e31255e38e8d1e92ab157c4a9c4210be125462fa89519b4217e207bc0f712a3042c21e494981721bc24a3cc6d128f379c63549459a3a25162b38920928712cc68f42ff868a0bfa0f2c1e103c9250638587428937126c4a0c4b10e51061625981848c3b187415f493f9876319a49ec9390f0524ae242892b95a2142247cc55b11f1153e2ad854f8a9e0e82494c0bd016523a668788e991d21d723a8c74f0ea303a43a84923817a248e2fa89238aa6238a434cd0d10d31cb4434c7750e9d20f6434883d94060b521e4c92f07910b2668a82c9859220f2490c417124316642f844b58abe12d226fc72309bf0cbc26f491fa242247e216911e92331b5c32a4033806604da32acb130cab195468f4849848a0c5a272c4e51091245685c89159b3a42da3eac6290ef119666888659984219620b1c70902c73bac0b1cee902c71f5c0b1473f9dd61cfe3ea8ee884833e6c120c2411f31195620a890c8c6b343c31ac8630c69137e32a84df8e7e137e26f891584320982486c8ab121b2c24283490b9d6a242e0888eb682c73b440b1c2f902c7058c75a4909a1ce24266d190e4920f218c3a941639da2058e685816385f2058e38481639d6e058e774816382c60a6a36dc2430db7028c144445d88ba1b6e36d82d6920b347c482c7331159240e851890393fe429247fcb9511ff27ec16a48f98a9e097a464cd0b119301d446448f58a8623d610583d08c6b18d4687461f8c3e0bc2479cb8b11e72e5c13042b19ed20ac61588f66875f42e41d7c3af216d23c646388f18a7e0622477c39511df10bc477c2750a7d23b605c88ed91562392475c82d1a2923a66ea875691cf1c8c65c47938d4a1e4e893879385021e4e3728793a15a1e4e8788793a17e435214dc79305351b7622e86dd8dba0b5a472c7fd09f1238e068825e91c313e4470cd750321237e0c788df9aaa062a46dcd0f11b71d5c46dc75511b72e5c1e248d9813e23660a7818e91af22ac46bcb0511af2c2446ac1851a3d233e68588cf8e16233e1e088cf9a3a23262408134918f1264463c4af04b5231663d88c598e2212a461c3351a49195639f865491832194460c85504c122e653a88a88c93343c324c3c10c9319243aa48b58e5204ea459ceb511671e4c75b48b180fa14fa312cd130c4b1ca4312c2f10c4b189412d48a38fae228a457cc75197122b668f88ad94e621aa455cb1711572c54455cd0d1153129468f48a78562229e00482108e0b0c0c382d0db0e0b43d4382c6e70e0b182c382d0d70e0b43c438248a590da3422451c15d11471f34451c27504b922865c3889f987631b244ec5650969226e4018d1c913327e439248979a16225e03a8897886e04d2447c0a3111f02b4693488d883e223603780d291170284445c0ab1a4d222663a8cba910b45cc442cb2522e9044e089825a91070f841e84881962621f620c8d1e90f72f2443dcbdb04c10bfe17f8d2490e3224443848799a1621e602b8879826e21e600882b6824f049c68443ab875619c2093c9f5024f049c25b48778f4a3472389c9ff0e8509ae4e8826b8e2609aa3afc75f10ef1ddc12e408981120bc23e4cd250f9310f43e4c7990f9304c43e44875987209822a8c0750aa315441134871911e09822c0c5811a1521ae4fa873090cf2c4c68f486193ea19a242fc0b90509216668b8859838216ba030c3ef00c30fb4030c01f00c30184693485798ea32e2429c21b04c121463ba8d08894f3494253cc33094f129c635484f960a347a426c7231971212e6928849866a3452360c6c11a49210e42185ae908f19243a545af9a2e16be36c83788b4f16bc2d3c5a704bd21166858845827621166a4813e9087345c421c1c11a1521063eb88418f9a09721cbc3970c9120fe3b18d08907b08f418b438da1460e361c690a4848f3e6c123c2471f3120d663d8835978e32ea3e5cba70f9520ce2178cb890633444418c931106321543c2452d858214b62968d14905f0d34296482d9a1a20b629f818a9057079c415c1df105714ec415c55104510e261c4844290472384411c8db04c107a60f48d1083cb07946324821984e2086580882194021c9240fc3ab1a39146628f85198a3220761a28d249033343440cc6290a55205636688158aca205621083b2902738cc409c0771c6920467f488118bc23faa407c6cd101f108405e42019ed208061008f66871f181c1c7c38f08850f8658f83e084230824108480d974e20363e5864a90173bac405c1571dd1011602282108f1b04843c6c11b0f19049e09383b08eb70f143ad47b181721ec2403c9f50e852016632880598ce201660f8805987a0972401cb8d10072e6413048018c5e0b123ffcc250fff2e643ffc9f305a91fae2a387eb8aa6097a3f4cbc504c11f868b987e18f8645d23efd1bf0fbf133c8de47d981721f6605b87d8840b3194102c20518d51f662bf87d993ea347a3e4c2610f93134c3e447d195f61f3e5f08cbe8f97108468e47c9986215da3e1cb290f851eb604682f48aa315742a8c55104bd066e5c9819a8f4f343c3d3c28d0f4f1eb411741fb8d6a07ee36881fb9a4a07ee4d981fa828700f40a1c1430f4d07ee67782c483e307c40fdc1fb04bd1f1e61887c7971a319a3e2ca150f8b282c69447c3964e0972263c4c70f87) (q (ReplayFast.packedGroup 6 0x33dc27fc3bb09ff13ec27fc4ff0c831904525cd0b149711ec525c47714973194525cd1d14972e84525ca43109d19062b386418c823192477cb0911df3434477c32111dd213e2f8884f8822213e33e884f8b32213e4278cb29493345c524c9ad0f39291e214918a948b2e9c6324a438ace290e5d08812947f0eb451f4a418a5232e251fc529147f33141a2cd25068b0d141c149059a3e241658289048f1710bc65946a39a4a1a8e1c186a39b821a8a1fcca3f0be1071e0e383f987f21e2a51fcdc10bed28f61dd8a3d88f631920e6c3a5039b07346594a3b97c228ee57d8cb2914b3444452c0f1114b22943a54a398a321e0a517ca2f1a1918fe1d6863f8c7e31aa51bcc3904b9164604e85918aae16422c3c5a50b0f161c2fa4a35a19e28d648a860a8c5743c4315c36f0c5717143154a2b898a349a1c5c4630717160c1c5ca2b0717142c1c5c4bb071525b62db8d26923f13240d1476b8ed6247e6f28746806f00dc4b6462b93ae18ae48f862ba24e11420acc6d3130d03a6074862a829b05340ac4a3386de28ce2288a33a24e171637285c586da171648490ea84b3171412c4a318c361932517c18d145f35cc27c4a2d98f6277a515c50f145736dc28344c39b12240225fc4c3097f12fc515c7c31457000c12d4a298a520c5a044c08b0111289e2cc85f087bb347c1eec9f507b922e645c871a944b00d412d487990f2343a511c421144311dc28347899f121e267c587899efe1e26100830a838f1e240e3c1c70f151f263e48a2199d63492062c0c51443030c1c84a159a1a28564138a14943b342c50ec729143b10dc09b43998732342a50dc42d0a0d2866674888889633434258c4f90963063c258c4b10a7d285e1e08136942b2c243a7415d9dd60576774815d8e7e05760ae8d14942711548e041019d6a04060808eb6941b0c344da49e78a5a1e12389c7131a11266e822899b9336410a469cf9b11a7234c7cc4451a252114622889e78df2279a24ec69b0a11124e249849d893a283621989c6941700cc09a4a078282200a502cabb140b2b1c12e44938926281625d850a893b096c24ec433093b127428347d59a1a1f563af87d494033444500c86d14031dd43a5438d871a34224f3d1890ddd0e9e56883a798ca0e9e5c683a79a220e9e1d389e693fb3da44fec8711ecd27e669289f998ea220a4f8c86d1a1127b668889ed90da19e24f5cc3b18dd273e18e89ce93bf34444efc9df04c127a661c8c6e90233fa4408cfeb102320444f4c93b1a29279e68889e798ca279e40189e792621e124efc3a713b324dc3c242a78daa0a9a127c8f5049f093c2a149d7a38e275e22686fa85ab2e7c16acc2b05a9274e57d89d3947a1dc24e8cd1313a324bc3c549cf865e0e124e4cd091393218c3ec49bd937a063a231c463138f130428449c3817213e24e0c3c50ea526fe25284f8937b128429f49b9863a34524dbcb410a0d240e4d689039366240e68989038c3634922c8c5f30b2317c42c8c5910881204e0e285f0879b012c1e647398b2a1ce23dac5670f6b190c632471b950a1c6e54085068e0b12ec286441d883a1c1653d850682c704d40b1c3c1076d01e603c816288d7204c235c9030e09114e409845392061ed21b0c90308a50c26481836085c71c6c171c079061109ee38d827b80f209ea152c71b054b01e4171401380260a92195c01308d5036603c80d885f301e417c42ab8e360aaa08ec11d06551c2603c87088ddb240c37642798e3609e603c827884c71c6c131c07904c51146481845088b7204c22d430b8e360c2a377c8130ddd115640984548e07240c38146f992061be2214c90308510a7603c829d8e360a720b6c07902db1c6c0b649b58e363d7a4d8c71b1ec1006600c8f7a935712944d5c639095522a654088a8935330843a549a785fe269e1e289a789be344a255c4ab134f12a465948a9950a22a653a88a99152141a491c9230be1269668689a5905a269629f89a59156269646f89a59a3e26965f0890493472f4c4d1cbd5050926863ba8d1087830f044d0c0771a1d250668e894193ea2502029c28500a70a34029c01700a7014c693499f9392267e4d98764932b34344cac6290f21264e53a899394f217c24c3c419054d261661088ae93070eb44c1cc35072126066928981986a1e5a389cd1d0e271c2c38943cd81a20f324bfc77512ff218c4af476f84a21dba4bec0b912fb1cd4142497b920a342211cc5ad0473152c2fc4235847208d23dec7bd0b0925e64978d1092ef077c4bbc1e704bd1c964f88724860f1b84183c36705fb242430c42a78ac217c2009c01900270c1c009cf8100273dfc009c013054f3d9c153cd831ed1047603c811d823a0a9e78282a79e060a9e15382fc921343ec484c90921f9240e8a7890387764542409d1b7102707148da401980321c6e7aa871b83d23d5a03cce3500f301e438dcd1d0e37204c38dcd0f0e371c6c71940799c6a01e6685807980f238ca009cf7900250bf638482fc871b0e34481c9031a3925ce0e6825c91cb02e447248c788f62562120c22f0483353415b4081848e02061208d1480c30424030c10300c31ca4030c08100c119164638d1e862b0c5468a401589f2005600a818a8abb19146324203840634921c4c55d071125b601a82f092c729344b1ca490de103ae37880eb81d615fa4b0c41512c3) (ReplayFast.packedGroup 6 0x234e8788a3288c33454230c14b0a290cae26084608387277456040138032004e19580138386004e68a80138026234e4698fb0838700640e1c2470655006608e80198032070e7ba81c395c6070e68981c383862b961008f7e95c70474571c01915c73dd4571c1c31023163c7c04573902234421c6c38d0ae715cc68f432b9f560caa570cc250e9514ce2998d16917722ec570c077044d102e2058ae18836349a471c28511c70a24471c04711c5047608e8adf9e5e2b7e0da8f2c95bb344456ec85d00fd15ce2b98d0889ab159c26acba312410d7e0b2835f89aa0d7e1af816895b710b43a14a6795a2299a56cc9330f05275e4eb870695ab2c4c56ac87d121918ae31587068b97067c2e54545885a151620c85459a3e151639a85448d5b3424356c8630d590fd68b983f587ea45d2569c4a5145d270668789c18e562702567c2e7159f091c7d14915a192245686e8915a1be24568678915922a430a425cc7d109731cc4254acd8b420e7a564c0d5051523fe61588ff90e623fa561c9f50f51035e1f880d781ae0a2a461d121118710b488f437d91860df2560c2ff0ec90c7e65f831f99660c7e63a831f863e345255ec329157b0c6c55ec8af1a292ae607885808107020c55cc729026d2ade5078260956b1ed4409481f8abe207e2cc881e956729ec68f4ab1923a27ba22ac72f08a92abe6598aaf844a32e2548c86315231d8c5484aad99722ab66f48cba955723e4555c5ff08852aa653a8aa98e362aa62518d1e954f2e84553cba3154f3474553c0751a1d2a9685f8aa58dca2a9686d90ee954716942fc44e5867a1392550ccff19652a7e48b89ee826304c41de423199d608c254ecad11a392a6e05c8a9b8e6a121a54cc3f30e4912de1e084b7950e12de68484b790da12da545c46515152a5e1dd8a9784ca2a5e0d98d0a944b342c512c1b3144b289409d464f957e3472057cd25015f02bc327c64f04052a5668a8a95935a2a564978a958ba6095612a879e8fff2f7c3ff4a938c462a4e2cb87a6944b3434512c4a9144b062c512c81d0a19227e5c7889e92eb10844bac47712eb1b344bac4a90a0d207604a881d811628923aecc6d0ebb25d43ae434d95060d361a6881c8483343c120c53b04812a4649c895e951f10542834a8d8f3a0e12545c6b5151713042864a89986a2a266778c6a939722ac4e5c4a5139712a44e5c3fb1a3d0da60d882c6869b0da41a6c1b5069b33bc1a6c77f069b2a0c1a6cd15069b272c1a6c34d1a252a1e3ba8d08950b159c542c56118c92a0e0da8a8386d21e72249c6bf0925214605c8851816e2146686885190a2285253fcbc714ff2c1465f49a99a4a26a621789a9986626a658f8562861b3444186c8631351002e80e800b823a002e7ba800b8032002e7c6800b9f5a002e308800b9ff6002e809800b8d2e002e355800b8026002e37e800b8d3a002e148800b80160c36858830d8e120c36233830d941a0c367b8830d9f120c367d4830d8c1e0c367fb830da01e0c36346830d8d520c36143830da15e0c36864830d8d6e0c3606c830d85460c36185830d88da0c36172830d9fe60c36805830d8c4e0c36352830d85020c36856830da18a0c3686f830d8dd60c3253ec3bb14fb342c53ec1b30a0d28c667f8a31960a32da3b5c76b1a3925b623d8a30923f16d44b641a7828a069e0d3891e938f06cc4e3ca7d138f160c4e3c465138d29f62858a7d8a0e29f62378540890b121409d497b80ea25ee4bd8d1c94f702dc27b4a798bc6141a53bc47b1a1529c63a48a719baa1d9a537c0b914df2c5c537c1810e9d26c686889b1922a433a478c8f11a2918c668a863198fa18c2478cc7511e326cc21e41b5836a342a1e8c07507a30f4468e48298ca615f22bfcd0b0aff04d42bfc13f0aff03fc21943d187820f462b6857e847708ec1e846698ada19a222ac5a31a3d0a4e22a8292803300647c941c380323e4208ec11d136106d60da81c39a1a070e41481c38386345a2eecabf0bb920ae4788d0c89bf0bfc26f45519056343a0a1c5511a1d00e601c81428c8f191c6864a5594aa3432536c6bd0811261e36b89868c9301d43244185865a0612410cac7104120be4b3882e85ab219416a49d398f2274a3dacc230f6909061208d0e91bf237c68647b183d21ec236ec6dd1a1129ae2f0831694d33424534c72f0afd299e67b8c648fd32f3c3f446c19a2e1b0647386c190ae1b06360876494cb2f446594a35a1aa28d686b8a35946a43420e8c47b03a30eec0e84a639a2e298e48e8a6399e21e82530c9b30689297e5e889b594ea0f723c9cd110f2707a43c9cc210f271d2c3c9c7751a110c36384830d88ce0c361868793936a1e4e6898793a03a1e4e48587938d1a1e4e06c87938d521e4e1518793850e1e4e15587938f121e4e85787939f461e4e861879385ca1e4e86c87939fe61e4e87a8793a0161e4e37387938c4e1e4e3c9845094bb06646364a578e8a295e0cb874287930f2468946ad9a121ab63ba86ad8e1612da353c6a70d5b364c35649558da625524f9ca571a2d0b565ec82d593e60b5252cd0c314b342fc52cd0d914b3435452cd0f50c550fd658d83f494af24741ba4a558eea294e397874e8e6f1b4c39b4a5186423452427c813109d293e5408a4f9aa6293e3358670949b223c1454a4b8822292e33786418a5232ea27fc41109ff))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea4050c2eb01432bf4050c61301430284127c567049f173c127c1d1049f0acc127d1bd049f04ec127c17b049f1bec127cd09049f043c127c0ff049f1d8c127c583049f0f64127c7e1049f31cc127ccb9049f2ab4127c1cb049f073c127cd1f049f43f4127d0e7049f3bac127c0d9049f0a8c127c30b049f11b4127c2e7049f2c04127d015049f1a5c127c35d049f1a7c127c24f08a33454228d04308a323c4228c6ab08a32224228c29108a3400c228cfb108a32bcc228d00f08a31bfc228c68d08a1093e05b8a2e8143343c050cd250143345c050c0f101431604050cd1d01432d6c050cc210143251c050ca8701430eb4050cd0b01432d94050c66101432dfc050c1c5014317dc050c24f01430744050c2b3014304d4050c13b01430f64050c06f0143043c050c0ff0143040c050cc730143160c050ccb901430994050c1c90143073c050c06b014302842d5cd150b5723c42d5c9b30b5724dc2d5c5430b57133c2d5c5ab105f16cc417c007105f14ec417c977045d028669280a198e6028655680a19a3e028665c80a1839202865b880a1945e0286050882f911620be3c2882f8a6a20be4178542849f2d94127cd0f049f3494127ca87049f3084127cd17049f03c4127c581049f3474127cb5b049f2e64127cb7d049f3454127cc75049f26cc127c985049f061c127cb6d049f1e14127c1c9049f073c1274b7f98422dfe0e68b7f99662dfe0c38b6c96fb343c5bec0f116fb34945becb6516fb0eb45becc2116fb0c845becb7d16ff2db45bfc77d1a112df66928b7d96e22df66858b7d800a2df66398b7d8afe2df665c8b7d955a2df60378b7d91562df60e48b7d9a3e2df65178b7d83162df600a8b7d828a2df60a58b7d91162df62198b7d8a862df61328b7d86ae2df65b58b7d80d60bca5bdc6cd16f5093e3cc824f926e093a5bdccf716f72dec5bec6bf1a492dee6878b7b81e22dee3698b7b87322dee6108b7b98d62dee5b28b7b8cc22dee6198b7b96be2dee3be8d0896f3344c5bccd0f16ef03c45bbc6d916ef16045bbc6d316ef1afc5bbcb5b16ef34745bbcd2516ef30845bacc35128d2dce6928b738a862dce3cb8b7398e62dce622825c96e3342c5b8c05716e3042409f4ac39a3e2b0e3b18ac28f9f2c143e74a9d8ace2a762b28a9d953a0aca5b7c84516df00d444b4b6d98662db612e8b6d96ca19825b5c5e10f092da66878b699a162da602b8b6982722da60088228911716ec445c5bd11152d9e2348b6788e614fa5b2cdd11a112d8e6e88d0896c30ffc5b0c5f916c3347c5b0c1c516592d7e2178b5f968e09725aec5b716bb16d444548cb8546232a057c09b015d0b2e68a82cb86960b2a5aacb551a1d2d6e67c8d168e0b125c382438d8e560e325acc1f1045d2d5e0d98b5789922d5e07d8b578b06143217bc2f706012d5629d82b691970c04465c30b05ef232c17b43058e060c162338305860a2d56782873f8e7e03625a9cd0b16a719a409a46e58dca2bc25a7c2a30615253e687894f9722253e23f8754916b22d46854889929e222649b888990f62222535ca6b1a292d2e0dc89be8a4b31ec2924b4798e632e221fc43f1a2d035e68f80d78b1a035a21fcce9087d0b2e68a82cb862a0b2e165825a93f334944fccce713f125d61898975809e1452437c1b312e91ffe43787fe96830c0c5a0d0db168328345a0d0f516812d0e1a98d26968300044694b398fbe1bea026c04b009b013418b46e18dc22c2a4e8c5ef13a308644e84b3398fa1f424ebc9d70ba92cbe2cc8736954b0a1c57a4a278832289a515c4c9145511ae2358aa586062a964d88aa5a1b62a92596cb0515412ca64ce8784964f0b9458b47af9a2a1ebe4d687ae964708543a24b2190aa276258fcce9163f31d4556479b8f3e1e6e3cd8b1f8a520d120a3c095028f025c1a24039828e00e230bc2030c2f185c12f4b1d85022c5258dc1d50b092b7e2da8adf882617ca51ac145031d1146236845185ca114658b8451a0161146313845186b21146143845195ea11462288a35962a28d614083398d4a0ce619c8a35a08628d617b8a35848e232e2bc82d891870f140e34573931a1e121c6c3c51195002e461800b8ae6002e56f800b871a002a506c38d14691c0e56f8a0c88d70e34235c8c308d50b8e2b982e395be0b8e1c682e284f715cc13dcadf04f50a962b982a595be0a921b2c8c306c90a8e56f82a28c170e3430546ed91861bb213cc57304f32b7c13c4303871a0c0a131c57304c72b7c13146fd91861c0a14ec573053b2b7c14e469f871a1a7a0b6cadf02db15cc0b642d98ae60b62009c0130dfb15cc37e46138ae6184e0098612962f15cc7f94b15871a42b2585c8c32249006600c8faa823b04747bb4b0780323eb2580c5731fed2bf62b98ffa95eb0e348574af3871a42c2578c8c3224d2bbe461912895db04747ba4aeb88221e12560d0d9158342fc552d0f5158126f64de84f8837b06f46874049808e012602483169003200468b44539a22114e6108ad888a3230c228d0c908a34314228d0df08a343cc228c6e708a30004228c45108a7114c552d127154b26c45524ae98c360afa3d6c53b0f592b9e5688a4485c30b846874ae59216342a3d6c7ad057d2b8e56884fc95834354469c8c311a528ce0f78d1093bb209c4eecd0713dd26de21689b7915626da183c621060d) (ReplayFast.packedGroup 6 0x2c040cbd015032f1b340cbcd17032f41ec0cbcc21032f02840cbd1f3032f117c0cbc0f1032f07240cbd1c7032f12140cbd183032f1b4c0cbc6bf032f478c0cbc6f7032f1c1c0cbc559032f244c0cbcfb1032f091c0cbca35032f3e8c0cbcd1f032f43ec0cbc2e5032f2ab40cbcb1f032f2c5c0cbcc73032f31c40cbd045032f40440cbc6af032f1a640cbc69f032f1aac0cbc291032f2bcc0cbc757032f2b4c0cbcba7032f2e6c0cbc8bd032f0ef40cbd0d1032f0ac40cbcf7f032f1bfc0cbc30b032f15e40cbc2d9032f40340cbcd09032f1b740cbc693032f098c0cbc77d032f1aa40cbc6a5032f1f840cbc25d032f0a1c0cbc281032f30cc0cbcaf5032f2c540cbcc6b032f43240cbd0c5032f065c149d0dd05274364149d0b905271bac149d0f505272dfc149d0bf05272bbc149d0d5052743c4149c8d305271714149caf105271be4149d18905270a4c152d185054b10a4152cb0b054b0c1c152c60b054b0c04152d00305492b4e1598ad385722b4e0bd8ad3833209723abc7631a1115666858559984215660788559858a15662ac87579a3a1d5e23b8757826a1d5e1e087578c921d5e03a8757971e1d5e5cd87579a121d5e43187578eae2b4e5698b6d98e22db61308b6d825a1e12569caad15a728d468f4559984215664a38559998a15665568559946a347a242c6cd090b2e04242cce3090b00d4242c6d3090b0c84242c0f1090b235c242cc21090b32e4242cc73090b3424242c763090b1df4098435f974e0d7e5688c6e83931b340e4cd17039330840e4c0a103932e040e4cce3039300d40e4c0f103932e8c0e4c91d03930b140e4c6d303930ae40e4ccc503932ab40e4ca351a3d04c612e8131940a1562074cb6d2309019e0c580679aa6063201ac6d3006b1b6401acd15006b2e0401ac0a1006b345c01ac533006b1b3401ac6bf006b36a401acd11006b1fc401acd15006b26cc01acd0b006b2dcc01acc75006b03a401ac0f1006b14dc01acc21006b261401acad3006b071401acde9006b129c01ac8ab006b061c01acd1f006b097401ac0b7006b001401ac1cf006b072401ac18d006b0fc401ac131006b174c01ac01f006b0acc01ac1d1006b344c01ac265006b019c01ac485006b00f401ac03506bf043c1af4ad398422b4e4c28ad38d462b4e2ac842e82631e64098c43d026308cc0984a35816e2b4a41ecb9b107b2f6441e41a5834a28d2212c855084b1e14212c135084b04b421249cd911232ca135c26b13992e0635f8d2496ff1b9c5bfc36f16ff242487746a395761a8e50282a9885e0a7e63e8cb8801742e400540978c9204d204ac135012b0f043a94091853e024615486a2811f023c048c6a30123025c048c0910315023e0478095812a062a5bec469116902860508d1096f7119c381493f971a24fa3b3c76716f7372c3a34b7997a22cb2482cd1f120b2f844824883965a347a403cd25100f03a444146259a2a18961a586258a2a1896230862582aa1892333c667112d143e684850f80ea143e1e0850f954e143e4038d1c81430284287cd030a1d2dde7d18b77964e402a424c65710912dce0da8b7383621e72287c6cd0a1d2dbe19284b08a1f342c287c1b30a1d2d2e2d08b4b8b1a14ea46fcd0f11bf08a446fc22711bf079c29d48338f0a20ce3308833931a20ca287cc210a1f0284287c8df0a1f26ac287cd0b0a1f343c287c0f10a1f2dbc287c1c50a1f2f44287cd1f0a1f02dc287cb4b0a1f01d4287c4150a1f11dc287cb7b0a1f04f4287c50f16e70fb45b9c18d16e70e1c40e4b4b81422d2e5b78b4b97a22d2e68f8b4b816e2d2e0788b4b96e62d2e1938b4b8cca2d2a5b9cb7316ef1dd46844b739a2e2dce0508b738da62dce6108b739a3a2dce4a38b7396de2dce5e88b739a3e2dce05b8b7397862dce5e68b7393562dce0788b73945e2dce5b98b778d7e34925b9cd1516e730845b9cc7516e730c45b9c9b316e709845b9c78d13b12dbe6878b6f81e22dbe2c08b6f81422dbe3698b6f98422dbe0e68b6f9a3a2dbe27e8b6f87b22dbe3b18d0891bf1b4c46fc0a111bf343c46fcb7911bf2f4446fcbc311bf347c46fcc2111bf03c446fcae311bf347446fcb7311bf2dec46fc8df16df34545b7c2ad16df2ddc5b7cd1316df00142e748df9a3a237e05b88df8642237e51788df91be2dbe24c8b6e96f71dd46844b798da62de60508b7998422de66598b79839a2de665d8b7998422de65828b799a3e2de63fd8b7991562de60788b79816e2de65178b799a2a2de663d8b7996e62dde3308b778f0a2dde5028b77926e0dca5b9cdd11a112db6370842896cb2e245b2ca0f0e8d23c619388d6911706dc6704889915622265828889945e222605b8d1e905f3494417c3e116e5173e68585cf908a173e07f88968143342c050c1b3014116ae68b85ab93761e72228c2ed08a33644177424f9a1e093e02b824f83fa08a2050d1c701433b44050cd0b01433e04050cd0f014303c4050cb790143242c050c20101430be4050caed01433e34050cb0701432dec050d18301431b64050c58101431b34050c6d301431afc050cda90143345c050d07b01432d6c050cd1d0143433c050d1f30143478c050cd250143117c050cc2101432ddc050c6f70143251c050d01d01431c1c050cc3101432a1c050cf050143119c050c70301433dc4050cf890143)) (q (ReplayFast.packedGroup 6 0x1dd4560c937158311944754ab595562ad66888ab598422ad64a38ab58a262ad62838ab592b22ad62168ab588422ad668f8ab5826a2ad61e08948938734443324949978e2526688894998422526684894993ea25264ba8949890625263a589498f0a25263328949938625224bacb8d164525266848949978e252656082868a273444289cc210a272b44289cab50a270814289c5131293347c4a4cd0912932f1c4a4c287129327d44a4c48312931d2c4a4c785129304d44a4c665129305044a4c3c11293252427c412d825a25d2560c4831583050437845dd928e17762ee8ac18e8a2b0633c8ac1842a120a55aca67156b13a45214aab9a222aae6108aab928e2aae4558aab80fa2aae33f8aab99662aae24b8aab894a2aae4d58aab9a3e2aae53e8a999a222a666108a999a162a6609d8a998e522a666898a9998762a661438a9992622a663c18a9996c61e12541ca67150713d4521498396b2343a028c3ad00a30a34028c28500a3014c028c09f00a3349c028c051130701544c1c983057d29f61dd8a7d89da2ad2435c74910d706dc12e47339a3e1cce399886a94e3286c4df4a65882229962948a65955a29965258a659a3e299620c881294c7298c687421b8de2086e10d8a65825e0a1a531cba505c1291e68e8a479a3e291e4fa8a478e16291e4a08a4794ae1ea251acbc7146b2f644e049d7814a275a518ccef16e9289668084fc943b250468f4a0d887e34924e6cd0f139b10844e6c7cb139b10b44e6c941139923ce60f88f3961a0fea1b8c8f306e117562ea83708def1bdc1b8421d843a204a220c5f3088311042f849eb841e349a4ebc5890741273620c8d1e8883164c22049c5894a271605b8190937f347c4dfcb1307b9066e60e819a92eb086414347a7838a1e9e5e887a78c461e9a141c28312eb16644bac86709f103ae07587a892b708bc4adc22712b701744ad4657836e1d2222fc3bb18c9094e1298d14862b291468e408981120c5213cc2e304f309e422fd0d708bf43c417e437186e2117e1e3845e823b3dc408e460d98f632d217ec62105f9044e4ba82028203162c080c6570d11023675a808d9d6e023608081128117022c046c08d0689094e411825281d34354074c6f901d31834074d0eb01d3462407449a986ea26a64f789a985fe06c24c0caa7044d100e2d385f88197032c201c403072103a6074829486070c0c50649099792242643d8909900627aa353c6a712130e44484c043168523fe48e837491e7275c692429b853604ea3adc75b1a1d06c60d883848eb723cc3ad40c981920f52472c14511cb0d2428a43119b2e0c42308c05702690bf61b682fd8c220bf68c482fd86c20bf637082fd85fa0d9a458cc7904b91bf60e286fd8b321bf65188d1e8dcf063c373c8b1145d13565d384d589aa34722d3c5a70dcf349c373c5b10dcd1bbe05b86ef8b32238a376c39f051d0d9652386ee81d303a4509430986ca0c2222dc6ed08b51bbe37e845a8c231bb4377436786ce2c2a175cb0705d5006600c861091a72c1c308411d823a3e3a465c11d1f1922f65768f8c86df0dbc577436d86da2bc2175c2eb15f918463088afc85cf0b9c580460f8c1e2c02459c9cd1a19222658488888c4b18946894897944a343230bc6b90c2d1a8e6f586a2911b04145ab483d82a62a6241bc09d1555208667b89a88cdb19b468641a5834a3432405cbd1102520265908d108ffb2b4453e45c7838a171a245c1e9091511460da8836835f114468940ab835e02aa0cbc1971a29019e0338d0c85030f1c14047b9979a23fa0e1c3c703851a9e3538d24834f0d440d347ad94e234723c4c357150506160c28d0c8eaf1df441042d388220b4a32ec3c70cbb1b4c32ec6bf0cb91c265898a648e07075450246eb958e2d7a1d7cd1d075f43441d7c3af15811b9e2d4825e8dbb437436ec91521a11b0e36b8a628cdb02dc4df423b9a4a08ee61a823b8476260230fc6e715dd0a461488af288bb1174684461d9a26187629d861d8c3a097a2becd250afb27142be460b821e187a2acc5590c17342c305c0750c17173c305c0e714390c0656283008a5f050429740018dd60006000860b921243ca2e2c5bd1a4d1566685855980e21566039855981de225a242c8b3090b0974242ceb5090b1e5475b4467940a31aa1e3c6c3078f338c69240cd9a26033618b80cd862a033606687ac810f021c68b43b981720ee645583b98ffa28ba055c0ab11190e760438d1686ff2d9c0c7430b9a220c2e436830798421d2a180cb0311310b9641382e596120b963968808818f031c1e342ab91562392152c1c5054b09f4152c60309f10a8e60e883c852703644654287978e0a1e5ec8260850314a4140c66d197501b6685806d80da2df2131cd1704c7244c1624035806a34420e4c91306d1028613080a1877a1ee201ac03501431dd468440358db200d63668035984200d60508035970200d667180359a2e00d601a81c99a26072661a81c9937607261bf81c98da6072635f81c9913e072615c81c9873a0ee201acd0b006b06cc01a41978642065e0a7819784860c6201acb81006b338c01ac035032f202c0cbc709032f3c140cbc467032f1c0c0cbc11d032f3b440cbcd0b032f242c0cbc0d9032f0a8c0cbc2ab032f3e3c0cbcb07032f1e240cbcfa9032f0bac0cbcafd032f184c0cbcacf032f) (q (ReplayFast.packedGroup 6 0x24e19080939a2e024e68a8093812605a20e5c5b70d4d05a66888169984205a61d2816998f605a60e6816982d2072e1ec81cb8566072e40181cb926e072e3c181cb8f0a072e6e88d0882d324e40b4c66102d31e0c0b4cdd11a11024e68880939842024e02880938642024e68a8093865a024e04981699a1e05a65738169948a05a61dd816982d2072e28381cb8832072e68f81cb955a072e63e81cb87b2072e5488d0882d334440b4cc2102d329140b4c8ab02d332e40b4cc7d02d30f640b4ca911a11024e68880939842024e02880938642024e68a8093812605a628e8169877605a63da8169840a05a651381699a3e05a65e38169850e05a649b81698f0a05a62418d0881270144049c3270127345c049c3210127354c049c32d01273454049c1c50127121c049cd1101273084049c9470127024c0b4c7b702d302ec0b4cd1f02d32f1c0b4caad02d331f40b4c13502d334240b4c3c102d327d40b4c16702d3286c0b2c97502c9059e4fa8167928e059e568816794e6059e10281658906195a05dcd110177289c05dca9d12b1024e09a80938782024e2c080938176024e68480938276024e68a8093838a024e24380939a22024e6108093928e024e5718093944a024e5d080939152024e5e880939786024e28680938a0e024e1f7809380c6024e0208093812605961ee816580e60596245816598fa059665c8165839605960b2816795fe019a0b2cd1502cb007c0b2c7dd02cb05940b3c16702d305a4168c3df05a31724168c2d105a7026c169448b87b2122e2ee848b92721702243cd11090f3084243c947090f22ac243c07d090f2abc243c49707bb342c1eecd1107bb30841eec13b07bb34241eec72907bb344c1eecc3b07bb120c156405180a2210a03dc92f0f0501461ee80519a2201466108051928e0146289805194fa0146028807b9a1e01ee573807b948a01ee685807b877601ee0cc807b8c6e01ee4ac807b9a3e01ee303807b89f201ee589807b996601ee65f807b890e01ee4e1848a80a33444028cc2100a3144c028ca7d00a3251c028c3dd00a32ad4028c05100f713fc03dc3bb00f7147403dc07b15370acc54dc7b51537081454dca4515372e6454dcd1f1537344454dcc2115370e1454dc27d1537039454dc49115372c4c54dcd151537089c54dccb3153732fc54dcc7b15370f0454dca8715372a6c561c12710050146688805198420146289805194fa014255acd11156b30845604a7d915629f633f8cb28a273444289cc210a27251c289c3dd0a27144c53ecd0f14fb291453ecba714fb0eec53eca7d156b1ff455ac419156b347c55acbd9156b2f1c55ac663156b343c55ac385156b11fc55ac9a70ea529f603e8a7d892e29f62528a7d9a3e2a62289c1c50a273444289c3dd0a273084289ca7d0a272aac289cd1f0a272f44289cbc70a271edc289cd090a270e14289c0e50a273454289c513156b0eec55ac2b3156b081455ac80313b3120c4ec45139a22144e68585139842144e4a38513826a144e2898ab587822ad631b8948955719b4555c0b7155712441424a7d9a2229f66108a7d928e29f603e8a7d892e29f62528a7d935629f653e8a719532347a4e1c7f913872c6c21d46078bda181a49acc3d126b24cc12e43dd9a220f7661083dd9a2e0f764a383dd95560f7655a83dd926a0f7627f83dd87760f7628e83dd80f60f7615983dd8f6a0f7610283dd948a0f765cc83dd9a1e0f7656083dd9a3e0f7613e83dd96260f7665983dd8cfa0f764c983dd87ba342213ecd1f04fb146c13ec06704fb13e413ec01504fb02a413ec9c304fb10b413ec99304fb142c13ec5f304fb09f4538c03d149701ac4ad49c39a3e270e68489c393ea270e05c89c38ae2270e39889c38396270e58689c39a1e270e1dd89c39a22270e68589c38b02270e23289c38a7e270e68a89c3926e270e49789c39272270e13089c39a26270e12e89c38012270e46f89c3836e270e1e08748926b2ad449acaab126b344449acc21126b251c49ac051126b343c49acae7126b291449ac47f126b141c49ac959126b066449ac42d126b347c49ac607126b13e449acb13126b32cc49ac67d126b0a1449ac48b1385181e68886078172181e4e485c795863422028cd1100a33084028cac100a3347c028c0510b8f12442e3cb130b8f32cc2e3c67d0b8f0a142e3cac70b8f29c468440519a22014661080519582014668f80518a360146033805189f2014600a80518172014605480519a1201464fa8051958e014628680518a0e014650d805180c601462b880518e6201460e580519a1201466888051949601466108051928e01461d680518276014609a80518b0201460068051807601461e08051903a01465038051801201461288051874a01462e380518c0e01460f880518cae01460f4805180a224d60298935926a14b232bc6610caf19e432bc3d90cad281e4a38a0792ea281e6848a078906281e2ee8a07940e1bc2563cd09158f02e4563c8d711592b1668f8ac59a122b164fa8ac59a222b165128ac591522b160cc87a98f522b165618ac582160ec2560ca7b15831244336423f847e120a55acaab156b345c55acd11156b308455acab515830eec560c07b15830acc560c2051583290c560c4191583347c560cd0915832f1c560c2871583120c560c74b15831e14560cd0b1583) (ReplayFast.packedGroup 6 0x59620c81659a3e05965568165963e0596143816598fa05966928165842a05961ec81658e0a059626081658006059609a816584b605961e08165889605964fb8744829b34740a6cd11029b30840a6ccf9029b02ec0a6cd0f029b29140a6c12d029b0c840a6cd15029b0cb40a6c8ab029b32e40a6cc7d029b0f640a6ca911a1102ee09680bb864202ee68a80bb864e02ee19680bb9a2202ee61080bb99f202ee68e80bb928e02ee1d680bb9a1602ee22380bb817605360b3814d82ca05361dd814d88de0536232814d85660536102814d8ace0536521814d944e0536270814d9a3e0536556814d963e0536143814d947e053649b814d8f3a05363c1814d8f0a05363f8814d82360536033814d829a1e6a0b2cd1502cb34740b2ccf902cb34440b2cc2102cb25640b2c50702cb347c0b2c13502cb10b40b2cbc702cb2ab40b2cd0902cb0f040b2cc7d02cb27d40b241679a22059e610816799f2059e4a381679156059e2508167892e059e557816787ba059e1dd816789da059e52182b28177344405dcc210177347405dca670177290c05dc4fb0177344405dcc21017733e405dcd1d017704b405dc32d01770c8405dc4470177345405dc13501770f0405dcd09017702ec0b3cbc702cf2ab40b3cc7d02cd02ee05d8d1e888f04b4223c321088f3454223cd11088f3084223ccf9088f3474223c947088f0144223ca25088f1474223cba1088f2f34223cbc3088f26ac223c8a9088f04d4223cd09088f0f04223c48b088f0014223c3dd088f112c223c9ff088f25d4223c9d904c104b6688812d984204b667c812d9a3a04b64a3812d888e04b6687812d95ce04b6522812d974e04b61dd812d92ba04b668f812d8cc604b63c2812d825a12f63a984bd878204d2223cd11088f3084223ccf9088f3474223cd0b088f3424223c447097b0eec25ec2b3097b081425eca43097b13b425ec46f097b119425ecac1097b347c25ecbc7097b0a1c25ec483097b1d2c25ec785097b1dd425ec93711d5111e68884479842111e67c84479a3a111e4a3844789fe111e22384bd92b212f628384bd9a3e12f621684bd826a12f61e08948888f13fc223c447097b071425ecd11097b308425eccf9097b347425ec947097b2a7425ec4bd0a9702ec2a5cd1f0a9704d42a5c3c1129113fe68884ff984213fe67c84ff9a3a13fe4a384ff89fe152e4ac854b8942152e24b8a7089ff344427fcc2109ff2a0c68e44479a22111e610844799f2111e68e844795c6111e28e844797a2111e68f84479356111e20c850687bf13e41efcb13016332cc058ccbf0163165c058c3a30d11024e02a80938bf2024e2a580938aae08d2028c0510127345c049c32706f1014668880519842014604980518162014653e805180a20f7e68e83df9a160f7e23b83df888e0f7e68783df88420f7e28383df8bba0f7e3ee83df91ae0f7e65983df997e0f7e33e83df87be13fe68a84ff92a613fe33184ff901e13fe3da84ff816613fe33084ff968a13fe381856a888f024c223c051088f160468e4337846e0cde1a78a6a80170a1c005cd2500170dc4005c89f00170854005c44f001502c604980b180a202c668e80b19a1602c623b80b181620cde4b083379a3e0cde688833798420cde2c0833794460cde6878337838a0cde21083378c960cde636833780fa0cde24b8a988163024c058c05101633474058c5810163343c058c1c501633444058cc21016302c419bc32d066f0c8419bcd15066f202419bc337088f13fc223ca911a110cde59e833785662032058c09301630144058cd1d01631604058cd0b016311dc058c5c10163343c058c42101630714058cd1101633084058c8d70163144c058cd1501631724058cd1f01632f64058cbc70163254c058c663016302f4058c7b5016302c419bc785066f198419bc39f066f2d2419bcb35066f111c19bcc9d066f19bc19bca6b066f0d5c19bc3370f39111e55d84479842111e22385c39972170e37585c384c2170e29485c39a4a170e44f85c28fbb34443eecc210fbb0cb43eec3210fbb0e943eecd150fbb20243eecc7b0fbb121c3eec3bd0fbb1a8c63244259842109633084259a1610966878425884a1f7631b87dd940a1f7663c87dd877a1f7632481348c6f0acc31bc4210c950f7e61083df90120f7e1ef863798f618de63e8637877a18de5028c648bbb342c2eecd0f0bbb34442eecba30bbb24742eecc650bbb19242eecad702690256636809584320252212c4251a15172620b85c99242172605886ee888f2aec223c271088f2154223c661088f1bac223cd25088d170668585c19a1e170668885c19746170648e85c18c9204d2289c8d70a27343c289cd110a273084289c8090a271704289cad70a25170668885c19842170615985c1840a17061de85c1850e170655785c19a3e17060c285c18cb23422289cd110a27343c289cc210a272024289c8d70a27144c2e0cd1f0b832f1c2e0c2870b830ef42e0cc6d0b8308642e0c1350b830f042e0c7530cc5144e68885139842144e4048513890e144e27f8513830a144e32c8d0889ff308427fcaaf09ff1a8c27fc3bd0565121e5488d0888cf24cc233c93508cd0f7e41f893c85a7342c169c075026905a65e8816982d219aa168cdd10f0505a624888d4812733e4049cd1701270c9c2d7405180a2024e1968093864e)))) (q (q (ReplayFast.packedGroup 6 0x342c058c74b01633424058c86301630714058c78301630484058c1e9016303bc058c0e7016333e4058ca7b01630a14058cd1f016305f4058cbc701630a1c058c20501630eec058c0b102271e9468e40b1900602c653380b1928e02c628680b1986205aa04acd11012b03c404acc21012b1d2c04acd09012b1e0c04ac121012b07a404ac0ef012b039c04accf9012b2f0c04ac373012b120c04ac3bb012b2e1c04acc6d012b30c404acd25012b19ac04ac17f012b0cb404ac321012b345404ac939012b1a8c3df40038006025668b8095864e0de2046cd11011b0cb4046c321011b0e94046c98d1a290146128854c801707542a640038016000e00180519a16014667c80519a220146028808d9842023604a808d811a02c667c80b19a2202c661084aa812b000c04acd0f012b342c04ac47705a50236511808d8fba0532040c8ab0103235c511400b8006002e685800b99f2002e688800b80a2002e610800b838a002e0b2800b9a1e002e005808194460206040808d877602360468095865a025664e80959962025634480958a26025633180959a2a02563c280958cc202563298095940a025669280959632025609a8095878202566848095891e0256033809589f202560c2809582ae02561c980959a3e02564e980958ee2025605080958282258a046c003011b0594046cd0b011b002c046ca23011b0204046cd0f011b3444046cc21011b023404ac321012b345404ac6a3090d0236001808d82ca023613e808d838a0236685808d80160236511808d810202364a8808d957602361dd808d9a1e023667c808d9a220236610808d8a260236331808d91ae023668a808d8cc2023655780948103000c040c1650103343c040c1c501033444040c2b301031084325400b8952002e001800b82ca002e13e800b838a002e685800b9a1e002e09e800b8776002e688800b9842002e67c800b8786002e4a8800b9156002e801800b9efe002e058800ba1a2002e768800ba3c6002e7d8800ba3e6002e65c800b84e2002e8c1800b92ba002e103800b8842002e250800b892e002e406800b9a3e002e87d800b8aaa002e284800b811a002e636800b97b2002e040800b875a002e0cc800b8562002e089800b864e002e190800b82f2002e0c1800ba0f6002e68a800ba086002e774800b9e0a002e404800b930a002a089c52902273444089c6630227238c089c74b02271984089c175022705ec089c25d022731f4089cc7302271674089427182ca09c66878271827a09c66888271984209c613883dd86420f7668a83dd8d460f765488d0884e3000c138c16504e3343c138c27d04e304f4138cabb04e333e4138cd1104e33084138c1c504e30eec138c3c304e32544138c51304e3198c138cd1504e3198404ac6eb012b349404ac5a5012b16b404ac3dd012b347c04ac271012b0ef404ac095050d09c6138844784be111e2aa895287bb02dc1eec0b312410f0e45583c3978e0f0e4a18aae827b071409ecd11027b0acc406408b811604f213ecd0f04fb33e413ecd1104fb308413ec5c104fb2e8c22f41658b02000a05dcd13017721c405dc0110177349c05dc107017700fc05dc5170f0d02c600180b199f202c668880b1984202c605880bb9a1e02ee52280bb877602ee21080bb8b8202ee40980bb878604d2058c581000733e4001cd1100070144001cc2100073474001c947000702ec001c165000712ac001c0b10007343c001ca4500070eec001cabf00071ff4001c50d000710b4001c95d0007347c001c60700070b54001c3df00070cb4001c32100070734001c3a500073454001c3d9000714dc001cc7b00072024001c00304fb349413ec26104fb150413ec44b04fb27dc13ec13504fb0f044ba40b1817602c667c80b19a2202c661080b19a3a02c6058827d865a09f6190827d839a09f61d2827d9a2a09f663d827d9a2a09f6688827d984209f667c827d84fa0f7663283dd87b20f7649c83dd8cc20f763c183dd9ba2342213ecd1104fb308413ec80304fb24dc13ec78304fb1e1413ecdd11a1102c605d80b199f202c668880b1984202c668e80b182ca02c625580b1928e02c668580b180a202c656080b19a3e02c61ee80b1816209f657d827d962609f6586827d855609f628d827d89f209f600a827d80ce09f649a827d888e09f61dd827d88de09f6159827d840a09f6522827d8ace09f65cc827c888f2b04223cd1f088f3474223cd09088f27d4223cd13088f2dc4223c0a9088f12ac223c947088f0eb4223cd11088f1434223c507088f286c223c135088f018c223c03d088f15c4223c3c1088f14d4223c657088f281c223c52d088f07a4223c251088f014c223c59707490f7668883dd98420f7668e83dd81760f7656081679a22059e610816799f2059e28e81679152059e2558167928e059e6848167937e059e28d816789f2059e09a81678172059e1e08ac482cb34440b2cc2102cb33e40b2c05102cb2b440b2ca6702cb08140b2c12d02cb05340b2c32d02cb0c840b2c3a502cb34540b2cc7b02cb200c0b2c93702cb1e143d9414d91ae02c2096c8ab025b12a465940bb9a2202ee61080bb99f202ee68e80bb928e02ee02880bb825a02ee19680bb864202ee68a80bb81760536687814d95ce0536522814d974e0536404814d877605360a681658ffa05962868165885a) (ReplayFast.packedGroup 6 0x22642d8089861a022607580898776022662a80898112044e3d28d1c81133444044cc21011333f4044cad101132b2c044c9ab01131434044c54101133494044c4d3011312fc044c4dd01131e5c044c56301133454044c357011326ec044c5290113178404440eb9a1603ae05880eb81e203ae68480eb861a03ae68880eb984203ae3a580eb83d203ae3d280eb81e203ae68480eb861a03ae68880eb984203ae3a580eb83d203ae67e80eb9a3a03ae33580eb822603ae68780eb950a03ae11380eb825603ae38d80eb8a1e2aca058cd110163342c058c095016304b4058c0b101d70eec075c0eb02af23240abcd0f02af24740abc649026903ae04a80eb825a03ae05880eb877603ae68880eb984203ae67e80eb9a3a03ae56880eb957e03ae4d580eb915203ae3fe80eb8a1a03ae0b280eb81d6055e48e81578276055e09a81579a12055e1e081578062055e0ab81699a3e05a64df816993ea05a627c81698a3605a605c87a882af01040abcd0f02af018c0abc0b702af2aac0abc66d02af27140abc58d02af16840abc3e302af12440abc81d02af0a3c0abc44b02af00740abc643130503ae68e80eb82ca03ae68880eb984203ae67e80eb935603ae3fe80eb877603ae45480eb957e03ae09680eb983603ae20c80eb9a3e03ae68e80eb877603ae68880eb826a03ae68480eb878203ae4df80eb93ea03ae27c80eb8e8a03ae05c80eb8ae203ae0ab80ea82cb34440b2cc2102cb33f40b2c9ab02cb0eec0b2c66b02cb05a40b2c1e902cb343c0b2c74b02cb138c1db4157841a08fa096cba1025b2e8c096cd1d025b232468740b19a2202c668580b1812a02c6058812d890204b6464812d9a1e04b648e812d8c9204d2058cd1101633084058cd0b01630254058cd1d016302c4096c91d025b343c096c47b025b22a4096cb53025b2b0468f40b1812a02c668e80b19a2202c661080b199fa02c668580b1825a02c668780b1935602c623d80b1915202c605881579a3e055e4a08d0881633444058cc21016302dc058ca7b016307a4058c0b10e9504b604a812d82ae04b6688812d984204b667e812d9a1604b64d4812d825a05964d5816588f6059645481658a0e05965a9887c825b3444096cc21025b33f4096ca81025b19c4096c827025b04b427c41578cd6055e5e881579a3e055e05b81579a22055e610815783d2055e3a5815799fa055e4d580b0829b184468540b19a2202c627c80b18eea342204ac08d012b345c04ac32706f1024e2f08d14811b33e4046cd11011b000c046c0f1011b3084046cd0b011b1d2c046c783011b3424046c1e9011b218c046c095011b0234049c32d01270c84049c1cd012732ec049cd15012724e4049cc7b0127120c049c20501271e941ed408d9a220236001808d81e20236610808d9a1602363a5808d9a120236431808d9a1e02360468093812a024e3c180938242024e0f4809381de024e67c809394f6024e08980939a3e024e05880939446024e68e8093928e024e1d68093829a024e159809387ae024e2b380939006024e311809382ae024e1d28093997e024e1d980938b2e024e57d80938826024e2158093850a024e14680938bf2024e49a8093813e024e049816589e205964ad81659a2605962a481658256059628f8165808614320abcd1102af14a40abcc7102af31ec0abcc7902af34940abcd1502af24d40abc5e10c490536688814d80060536078814d98420536685814d8e960536684814d90c60536687814d811a05360f4814d94f6053668f814d99f2053604a814d822605363c1814d81620536511814d9a3a05364fa814d928e0536077814d81ce05361dd814d952e05363fe814d8a820536031814d88560536692814d94620536618814d9a260536241814d98e205361d2814d997e05362cb814d95f60536142814d851a05363d8814d87b2053604f814d81260536085814d8a92053650b83b08163343c058ca7b0163347c058cd1101633084058cb2d01632a74058c3b30163165c058c42d01630a14058c67101633474058c075044d023604a808d9a220236001808d81e20236610808d9a1602363a5808d8f060236090808d81de0236073808d99f20236058808d82fe0236196808d864e0236190808d811a0536659814d9976053668a814d8f3a053629b814d98f60536692814d86e605361dd814d96761efa058cd0b01633444058c003016303c4058cc2101631d2c058cd090163218c058ccf90163039c058c0ef01631e0c058c095016302c40a6cd1d029b07a43d241139156044e0be81139966044e341828481633444058cd090163218c058cd0f016321cc058c121016307a4058c94701632e84058cae301632894058c51d016312ac058c8a901631ff4058c50d01631504058cd250163134c058cc1b0163178c058c95d016317a4058c8bb01631ec456240959a220256001809581e2025661080959a1602563a580959a12025643180959a1e02563c18095824202560f4809599f2025604a80b18162044e19681138642044e68a81139272044e3d281139a3a044e089814d827a0536159814d840a05362b3814d850e05365138d1e827b33e409ecd11027b308409ec95d027b0f6409ecd1f027b31f455641139842044e5338113953a044e5c68113850e044e5138d1e81633444058c003016303c4058cc210163)) (q (ReplayFast.packedGroup 6 0x9c608982718da60222134c23f04d31e14134c19b04d32474134cd0f04d31b4c134cd1104d333f4134c23f04d326ac134c50704d310b4134c16704d324dc134c93904d309a4138c32d04e31d2c138ccb304e332ec138c0f104e3061c138cc7b04e331f4138c13504e32324138c25d04e30f04138cd1d04e33424138c7b904e30984138ca0f04e32e24138cabf0e8d09a636982698226022211fcc211a21082e692820b98ea082e4d9820b99fa082e49b820b9272082e269820b89ba082e2e585428337059c0cdc19b041733f4105c20b047f26ac11fc507047f08fc134c17f04d30c9c134c43f04d30b14134c35704d3240c134c5d7072108fe089823f82ce08fe0cd808884173084688419b8dae066e35d8a0c82cf059c0cdc1b31a15059e688816782ce066e1dd819b8336082e159820b9742082e68e820b88ee342a0cdc47b1a15059e0b3819b97a2066e68f819b833625620fdc0b11a11066e0b3819b9a2a066e190819b833607ee0f4866a833700d40cdcd11033730843a541679a22059e61081668323194c344416b864205aa0b3c1670323044c0c8c191033702540cdc1b31a15064601a81918f0606463a58191824206460b381918322066e35f8d24832333f40c8cd11032306440cdc7bb033709840cdcc7103371b3465d419190e6342202dc05b00c505d61908175813e05d60a781908017347c005cafb0017002c65f40638a1a018e283806380c605d60218d2682df14a40b7c653197505ae05b816b851e05ae566828482cf044c0b3cd1502cf0c840b3cd0b02cf06cc0b3c6d30111058e3f0846a82273444089c11302c721b4684408b997e022e294808b81163442089c16302273444089cc21022705ac089cbd30227245c089ccfd022706e4089c9ab0227059c089c1750227044c0b7c4f902df05bc0cdca9f0337066c0fdc90103f71fe40fdc2ab03f7257c0fdc98d197d066e688819b9312066e4c8819b92be066e3fd8cbe82df34440b7c7f502df1fc40b7c7f702df24040b7c95f02df265c65f41139a22044e48b811397a6044e089816f984205be0b1816f82ce05be0b7819b99fa066e4d5819b8372066e05c819b816e066e480819b9a3e066e684819b91a2066e466819b833607ee1b981fb84c207ee1dd81fb970e07ee20e81fb98da07ee1058c1a82eb34440bacc2102eb03c43a5416f83f605be362816f943234920b3cd1102cf058c0b3c1b902cf05ac0b3c16702df05bc0bacd1502eb03941c2416f82c605be688816f9a2a05be072816f837205be610816f82d605be5e9816f922e05be368816f82de05d6167817591da130a0b7cd1102df00d40b7c28102df29ac4af41679a22059e610816781e21d2a0b1cd1102c7245c0b1cbd302c730840b1ccfd02c70dd40b1c2c502c7058c0b3c16702df34440b7c7f502df1fc40b7c90102df26244af41679a22059e67e81678226059e6108167922e059e163816782c6059e4d5816797a6059e162816782ce05be0b5816f89f205be336816f817205be68f816f920205be684816f966605be38b816f833605be466816f931205be4c8816f879e05be1b9816f92be05be65f816f970e05be0b9816f8ec605be51b8c6c82cf03c43a5408b82de059a042c085011505be0ba816f84d20c4a0b3ccbf02cf14a40b3cd1502cf28bc0b3c26902cf29ac3c241639a16058e68881639a2a058e67e81639842058e48b816382d6058e162816386ae058e5e9816386ea058e5b5816382c6059e3fa81678fee059e2618167945232fa0b1ccfd02c734440b1c91702c7044c0b1cc2102c734540b1c2c502c72dac0b1c9ab02c705ac0b1c35702c705bc0b1c23f02c70b1c0b1cbd302c728bc0b1c66d02c7062c0b1c26902c7052c0b1c15502c70c5c0b1c43302c7058c0b3c52902cf0e940b3c66702cf059c68e423f81e21d2a0b7cd1102df30840b7c0350e95044e36981128267182c6894113922e044e67e811386ee044e53b8113847e044e4528113826a044e6888113822604ce687813390ba04ce1e083b6822729dc089c23f022705ac089cd110227342c089c8a502273424089c8c9022704d4089c13b02273474089c0770227044c099c905026702dc099c13302df13e40b7c8e102df19941724133915604ce25982ce82273474089c8b902272294089c16b0227245c089ccfd022726ac089c50702271434089c9a902273444089ccfd022726ac089cd09022721b4089c113026719943a541139a12044e68881139a3a044e3dc811390da044e0b5811397a6044e48b811399fa044e27c81138316044e05c8113816e044e40e81139202044e68f81138e66044e139811382de044e3ec811393ea044e57d81138ec6044e378811384ba044e09981138226295a11fcc211a21083607888ce83130624106c4ef1379062624b818982aa06220c1c573058905fe33a864082fb14f4689417998e234920b5cd1102d730840b5cbd302d7245c0b5ccfd02d70cb40b5c32702d70c840b5c3a502d70b140b5cd1502d726340b5c78302d71e145b1416984ea22c20b2c0b702cb1634142415783d2055e4318226825b209c5a8412b8ece3472089cb8904c103ae55b825c8163343c058c86301631c2c53140899a1602266888089812a0226610808981620226078808981ce022607780898e9602263c180899a1202260f4808990e6) (q (ReplayFast.packedGroup 6 0x59c01bc03700db2b8c036cd1d00db044c036c09500db00d4036c74b00db07a4036cd0b00db1e94036cd1100db044c036c2e500db00dc036c09500db00d4036c74b00db218c6844037822600de67e80379a2200de099803785ca00de0b380379a1600de01b806d80da022601a80898f0602263a5808983d2022633580898502022604480cd8d7a033636580cd86d6033669280cd96f2033665980cd9976033663a80cd9a3e033647880cd9a2a033653580cd82ca033607780cd8bc203360b580cd847a033647780cd81320336499861c81130b94044cd11011301b4044c113011333f4044c0e7011304cc044c037011300d4044c74b011307a4044c66b01130a04044c7830113342c044c16701131e74044c9f301130d5c044c11901133474044ca4f01130a14044c67701132de4044ccb3011332ec044cd1f0113235c044c98d01131684044c0ef01133454044c5e1011323bc044c933019901b601b806d8226022201bcd0b006f33f401bc0e7006f0b9401bc167006f0cb401bc327006f0c8401bc79d006f27cc01bc375006f345401bc1b1006f00d401bc167006f33f401bc2e5006f039c01bcd0b006f0cb401bc327006f1e7401bc9f3006f0dd401bc321006f345401bc1b1006f00dc036ccb900db2634036c78504e100de0b380379a2200de67e803785ca00de099803781ce00de6858037865a00de6a98037864e00de3ce803793e600de1ba8037864200de68a803796f200de68f8037836200de0788037919200de68e8037950200de52480379a2600de2928037920600de299803786ae00de455803795ee00de5848037828e00de0c6803780da00de01b820d84b60836684820d88e60836189820d9ba208363b1820d8f72083609a820d926e0836419820d8a0a0836130820d80ee2d920d8c525036334440d8c78303631d2c0d8c121036326340d8c939036307a40d8ccbb036332e40d8c42f036304640d8cbcd036330440d8cc0d03632c0c0d8cabb036334740d8c26103630dcc0d8c12b1a1104ce68881339a1e04ce17281339a1604ce09981b1806a06c63a58662826733f4099c0e70267343c099c91d026727bc099c357026727cc099c3270361039e68880e785ca039e10680e7806a039e3a580e782ce039e68580e79a12039e43180e783d2039e67e80e781ce04ce57181338f4a3472073cd1101cf0b94073c16701cf0edc073c3c301cf0ec4073cd1d01cf044c073c3b301cf3454073c32101cf0834073c03501cf342c073c82701cf33f4073c78301cf1d2c073c5e101cf07a4073c66b01cf293c073c28501cf19dc073cb7901cf32cc073cd1f01cf235c073c39501cf0b4c073c0e702670e6c099c8ef026724cc09943c39a120f0e10683c3806a0f0e17283c39a220f0e431874a876f08341dbc035076f0b941dbcd11076f343c1dbcd09076f218c3a543b3841a0ece01a83b382ce0ece17283b399fa0ece1d983b79a120ede18683b79a160ede57183b79a3a0ede01a83b78e960ede0f487a487670edc1d9c20d0767059c1d9c2e50767044c1d9ccfd076734441d9cd0907670f0c1d9c3b1076734741d9cd11076700d41d9c4eb07671e0c1d9c74b076724e41d9c1e907670ecc1e7ca4f079f0cb41e7c67705090f0e68883c3806a0f0e431874a876f08341dbc035076f343c1dbc30d1a1108360b3820d9a160836172820d8226083667e820d9a22083604a820d81120836196820d8642083668a820d841a0ede68483b786260ede49b83b792720ede1d983b78ad20ede46483b780ea0ede07883b78e96055a1d9c525076734741d9ca8107671ee41d9c29f07670c041d9c26107670dcc1d9cb8902550ec668583b191920ec61e5811886031df4180429f96760a7e14f850486e703ac1b9ca0f085d03ae65c80eb955e03ae63e80ea85c32e1c4f4421f90c6087e10f82e18f461d2a106c113041b3444106c2e5041b0254106cd0f041b2e8c106cd09041b218c106c74b041b083417042a9855219e2189c2e506273444189c2d10f09051e0a383138932019a172cc211a210b4e07782d3895e28ba163c931058f216c2ec42ab850a0aae2c986ec81cf20ac073c53f01cf039c0c7427d922209f64d782c4833707a42ec416782ce066e0d98d0a82cf059c0cdc113033734440cdc19b04fb025413ecc2104fb00d413ec27d05570c9c155c6d105571b14155cd25055714dc155c66b055707a43a5427d822609f60cd827d812a09f60b3827d84fa0aae63a82ab8d7e349213ec11304fb066c13ec09504fb1b3413ec27d05573444155ccfd05573084155cc13197509f60cd827d822609f604a827d82ce09f621f827d8d7e34920cdc19b04fb11ec6854269865a09a614282698b3e14020cdc19b04d32f44134cd1f04d31b4c4ac4249864e29b211fc8f9047f0924145419b82ce066e688819b847e066e134819b84e2066e0cd827d925e1e0a138cd1104e33744684419b833609c611f87828337066c138c91d04e3343c138cd1304e309a4138c6d304e33444138ccfd04e308fc138c9ab04e3141c138c42d04e31434138c16704e324e4138c27104fb0cb413eccbb04fb31ec13ecc7504fb31f413ecd2504fb1c1413ec4c104fb342c13ec55904fb13bc13ecd0904fb347413ec13504fb22d413ec48304fb0f0413ec27304fb2e2413ec25d04fb283c13ecabf0e8d) (ReplayFast.packedGroup 6 0x16e688805b9396016e68a805b8366016e452805b8772016e294805b918e016e68f805b97c2016e02d80e19a1e038623d80e19446038668e80e1961a038650d80e181b6038633080e18f0a038612e80e1826a038668480e180ee03862f580e193ea038637880e194ae038612880e18282200a06fc28301bf09fc06fc95b0bf1036e4368d0880b7345402dcd1100b7217402dc26300b7244c02dc8a500b71e1402dc32100b70d5c02dc8ed00b7130c53540078266001e68a80078642001e6888007806e001e68580078366001e46380079a3e001e0b58007955a001e294800788f6001e07380079a1e001e6848007843e001e692800798e6001e638800780b6001e3a580078f0a001e33c800781e2001e33280079572001e13a8007826a001e09d800791b2001e0a680078362001e68e80078312001e03b800780de001e689800793ea001e05c80078b56001e1ce80079376001e4988007986a001e3ca80078de2001e07180078f1e001e0a4800781b6001e4928007925a001e49380078e22001e14c80078e1e001e228800784da001e06f8007822a001e3cb80078426001e3288007912a001e5fd8007800e03860fb85a680b7344402dc03700b7087c02dcd2500b7343c02dcd0900b7345402dc32100b711ec02dc1b300b707a402dc27100b7055c02dc48300b719cc02dc22f00b71e0c02dc05700b701bc02dc27700b7178402dc2ab00b70a0402dcd1300b716ac02dc39d00b726ec02dcc3500b7224402dc0e300b71e3c02dc10d00b7038402dc45100b705dc02dc18100b7016c28a40e19076038641c80e189b2038638680e1924a038613780e181c205460a881a18f2e06860d082a1898e2caa140cd1505030c84140c1e90503188c140c67305031eac140c59305030a34140c8e502cd087e687821f9a2a087e190821f88f6087e0d9821f9a22087e56f821f843e0a0613382818e960a063c2828181e20a063328281826a0a0646c8281829a0a060378281866e349a133cd0f04cf3424133c32104cf3444133c1e904cf055c133c67304cf188c133c06f0419087e44681a6841b260c106c95b041b164c2fc40e79a22039e01b80e79a16039e0d980e7918e039e68f80e78266039e0b580e7955a039e073820d9a4a0836638820d98e6083668a820d86420836294820d88f608360bd820d8e9608363c2820d81e20836040820d9a3a083616a820d83620836689820d906208364dd820d878a0836130820d988608363c7820d8276072e68481cb8f2a19e20d8cd1503630c840d8c47b036306cc0d8cd11036304d40d8c13b036300340d8c1030363043c0d8c0ff0363160c0d8c507036305d40d8c42b0363104c0d8cd27036308dc0d8c34714d505ee688817b90c63422073c13301cf342c073c16b01cf00dc073c1b301cf231c073cd1f01cf2ab4073c0e702f7344c0bdcd1502f720c40bdc32102f706cc0bdc8c702f7347c0bdc47b02f734440bdcadf02f705ec0d8c74b036303c40d8cd090363123c0d8c2a3036323640d8c081036334740d8c1c7036305340d8c21f036304d40d8c1b1027502060d980818102081a0e3cd1f038f2ab40e3c9f5038f1c2c0e3c9c1038f28d40e3caaf038f09440e3c9b7038f23b43b441b180de06c644681b19a4e06c611b81b1869e06c62db82a082f734440bdc8631a11039e23d80e78366039e38280e79a2a039e19080e78a52039e01b80e79a22039e30d80e78696039e16480e78c9a039e0bd80e798e6039e66380e781ce06c622081b19a3a06c63e581b198de06c61ec81b18cc206c64318d0882f734540bdc34b02f7186c0bdc38302f7080c0bdc4c102f71814165416b984234420b3c1e902cf34440b3c0a902cf099c0b3c66302cf17e40b3c5f102cf104c4ad4133806e04ce68881338266059e51381679a3e059e68581678366059e23d81679842059e58f8167955a059e41a81679a4a059e63e81678e0a059e0b3816b9a1205ae1d8816b9a3a05ae4fa816b82d605ee078817b84e205ee09a817b8f0a05ee0f7817b8cf205ee03b817b926e05ee689817b916a05ee401817b894205ee50d8a5682d700dc0b5cd0902d734440b5ca2702d7347c0b5cc2102d72c7c0b5cd2502d706cc0b5c74b02d71e0c0b5c4eb02d707a40b5c15702d724e40b5c92f02d708bc0b5cd1302d707cc0b5c44102d7200c0b5c13d02d710b433441679a16059e23d81678366059e6888167806e059e0998167944e059e68f81679842059e58f81679a4a059e3828167906a059e40481679a12059e43181678a62059e3a5816783de059e07881679572059e6898167826a059e45a81679a3a059e2508167827a059e3958167943619a2099cd0f0267342c099cd1102673084099c809026704cc0b3c16702d7344c089416781e2059e23d81678366059e6888167918e059e68f81679842059e58f81679a4a059e3828167955a059e63e8167906a059e45a816784e6059e2508167877a059e5118167907e059e68e816784ba059e09e816785aa059e43a8c6e82cb34940b2c1cb0a91051e4c681478f0a051e4318d0882673444099cc2102671d2c099c8631a11044e6888113855a198a077c1c701df0854077c17b0ed5039e23a80e78aea039e4558206819b03fc28f40898d0a0226134822e80db01942a44037806e01b60d98d0a806f33f401bc2e5006f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce03980e781de039e68980e781ce04363a5810d90620436078810d838e3422073c54701cf154c073c0e101cf3444073c55f01cf3474073c1b301cf231c073cd1f01cf0b54073c56101cf159c073cc2d01cf3424073c6ad01cf1c2c073c9f501cf1d4c073c3c501cf21fc073cbc701cf0434073c0f101cf1d8c073c0e7022702e4089ca47022726dc089c76f196d039e1cf80e78642039e0d980e7851e039e14480e781ce044e0b482a4821b151c086c553021b0384086c39f021b0c84086cd11021b157c086cd1d021b06cc086c8c7021b347c086c2d5021b1584086c9c9021b28d4086c9c1021b179c086c0e7021b141c086c463021b05e430140ef81c203be0d980ef918e03be68f80ef81de0436556810d8e9604363c2810d8a52043607881b081df308468840e78642039e0d980e79a22039e0c486ac80e7016c039c0e100e7342c039c1b300e7231c039cd1f00e701cc073cb291559038668880e190c63422039cc211a21016e67c805b9a2a016e688805b800e016e2af805b9a3a016e685805b8366016e463805b9a3e016e16a805b8ace016e031805b80b601ce03980e1955a038641a80e1963e038640480e198fa038613080e19a4a038638280e181c2039e68980e7935a039e49780e793a2039e1cb829a81c33494070cd1101c30384073c79d01cf2634073c6630f0901ce6108d1080b7016c039cd1500e7342c039c1b300e7231c039cd1f00e73444039c00700e7159c039c06300e70434039caad00e72c7c039c52900e701cc073cd13022501ce0d980739a4a01ce38280738c3601ce073807381e201ce3f88073826a01ce45a8073827601ce006807380e603be25080ef871603be00a80ef885603be209816481cf3444073c74b01cf218c684405b9a2a016e685805b8366016e463805b9a3e016e688805b800e016e2b3805b80c6016e193805b80b6039e52480e78efe039e3ce80e79a26039e69280e786ae039e48180e79842039e55680e78a52039e4c680e78722039e1cb80e78ba2039e09d80e781fe271a02dcd1100b7001c02dc56700b7342c02dc06300b706cc02dc0e700b703c402dc05b01df0f0409a405b81ce016e3f8805b81e2016e68a805b800e016e688805b8abe016e68e805b9a16016e0d9805b918e016e68f805b85aa016e2b3805b821a016e556805b906a016e404805b8a52016e63e805b84c2016e08a805b9a26016e02d80ef935a03be49780ef910e03ba08ac007022b344408ac55f022b347408acd0b022b06cc08ac8c7022b347c08ac567022b018c08acd15022b2c7c08acd25022b1c1408acd53022b186c08ac135022b22d408ac13b022b003408ac073022b128408ac38b022b286c08ac067022b10ac08ac413022b176c08ac5d1022b1a9c08ac01d022b0a2c08ac1e9022b198408acd09022b04f44a0410d98423442073cd1101cf039c086c74b021b218c68440e798423442070c1b901c30c9c53640818aa602063f58081840602062c48ac880c70eec031c47b0565016e689805b935a016e63d83c8800f3444003c00700b7308402dccf900b7342c02dc1b300b7025402dc9cb00b7288c02dcd1d00b7251c02dc05b00c7343c031c06301031d2c040c66101031e14040c08101c30384073cc3b01cf24c4073c87b01cf32cc073c1cd01cf061c49a40e19a2a038668880e1984203863c280e18cc203861d680e1914a038667c80e1939603860d980e1806e038668980e181c2039e69280e79866039e07180e79a3e039e20c80e792b2039e23780e79a12039e4f680e7800a039e0e680e78afe039e39480e7843a06ba071ca3b01c723cc12e40e19a26038668880e19a2a03862f080e1836603861a580e1857e038628f80e183f2038607f80e1938e038620c80e18856038620980e19a3e03862a480e188f2038621880e1829e038651780e1802e0c3a040c095010333e4040cd1101033084040c13d010324dc040c2b301030814040cb99010321ec040ca2d1975018e00380639a16018e0d980639a22018e04a806390da342202dc09500b733e402dcd1100b7308402dc85d00b7291402dc66100b7257402dc3d900b728ec68f400799f2001a012c3210555001e68880078266001e68a80079a16001e0d9800788f6001e46380079a3e001e0038025863a00966108025955a0096012805b9396016e23c805b9446016e283805b9a3a016e215805b8826016e4e7805b870a016e689805b8662016e199805b918a016e452805b802a016e693805b96d2016e688805b90ba016e489805b9062016e16a805b88fe0e32012cd11004b11ec012cc21004b0c74012c037004b06cc012c8c7004b347c012c385004b0d5c012c331004b0ccc012c8c5004b212c012c05b004b343c012c02500c71d2c031c0f100c71994031c13500c72da4031c8d900c701bc031c0631a4d00960d98025863a00961c280258666009619880259a220096610802583d2009613380258ce600960168025804a018e209806380c6020640584aa80b711ec02dc1b300b7135c02dcd2500b7273c02dcd1300b730d402dc31d00b70e1402dcd1100b7308402dc8c700b7347c02dc17b00b71d2c02dc0f100b7020402dc13b00b7347402dc2d500b7269c02dc1cb0f1d001e68580078366001e46380079a3e001e099800782d6001e5568007800e016e51d805b87f6) (ReplayFast.packedGroup 6 0x30e5f080c39a22030e61080c3914a030e43780c39a3a030e67c80c3948a030e1dd80c38ffa030e55f80c39436030e30380c389f2030e15e80c39626030e2a280c38876030e0ea8cbe80d30cb400340399a1600e60d980399a2200e601b8039800e00e636680398e7200e601c89588083342c020cd110083002c020c00700831b34020c1b300830254020c86d1a1100e62b38062802b31e43e8400b99f2002e685800b88f6002e034800b800e002e366800b9a22002e061800b8072002e00580158822005626880158c02005645280d6801700dc005c00700171b34005cd0b001706cc005c8c70017347c005c03900172f84005c4a90017030c005c5e5001711ec005c5070017104c005c42b001710b4005c50d001721bc005cd1d001701a4005cd110017038c005c8a500170384005c561001704d4005c13b00173424005c3c100170f44005c041001727d4005c77500171d8c005c73300171df4005c00b002b13e400ac01501cf0974073ca5701cf1f2c06f40e19a16038601c80e19a22038603480e1800e038625480e18d9a03860d980e1918e038668f80e1818603862f280e181c6038645280e197c2038623d80e18a0e038621680e190de038668e80e19a1e038648980e185aa038647480e1929e038648080e187be038609480e181c215c2071cc211a21038612b82608073030c01ccd0b007311ec01cc0690073001c01cc6cd0073344401cc03901c31344070c60101c303c406bc665112d00e60708039800e00e62cb8039818600e66858039836600e625480398d9a00e623d80398a0e00e62168039918e00e668f803990de00e668e803980d200e668880398d1200e601c80d78ace035e2b080d79a1e035e68480d781ae038e3a580e38d5a038e38580e393ea038e07880e389f2038e3a980e38e8a038e05c821a8073030c01cc007007300dc01cc597007312a401cc6cd00731a2401cc5290073038401ccd0b007306cc01cc47b0073141c01cc413007310ac01cc50d007301a401ccd11007317e401cc68f0073349401cc0e30073342401cc74b0073193401cc77500731d8c01cc77d007303c401cc3ad0073005401cc7c30073019c01cc14d0073158c01cc0390b89038e06180e3800e038e01b80e38b2e038e25480e38d9a038e34480e39a16038e0d980e388f6038e28680e38bf2038e34780e39a4a038e29480e381c2038e28380e3885a038e46380e39a3e038e43780e39a3a038e03480e39a22038e68780e385aa038e3a580e381e2038e41f80e3974e038e68480e38d5a038e4fa80e3939a038e3be80e38e16038e27c80e394ae038e62a80e38f86038e3a980e38172038e30380e38ac6038e37880e3978e1942070cc211a21035e68f80d79a3a035e2b380d79a12035e4fa80d79282035e38580d794ae035e30380d78512035e14280d781aa035e02387ea81870cb400340699a2201a606d8069800e01a601b80698b2e01a6196806983d201a625480698d9a01a6688806980d2030e68580c38366030e23d80c38a1a030e06b80c39a1e030e2b080c3850a030e14680c38bf2030e68480c39526030e06180e190b6038643980e18bfe038626680e1899e038634480e1856a193206bcd110cc501a60038069806e01a62cb8069865a01a60f48069895201a636680699a4a01a66858069836601a623d806984ca01a6264806980d2035e68780d78ac2035e14280d7851a030e04f816680d33444331405b9a22198a003cd11000f001c02dc03500b7308402dc05b00d31d2c034cd1100d321b4684405b806e016e003805b80b601a668780699a2201a63698069984201a635f80699a4a01a66d48069806a01a61e380698e9601a63c1806983d201a609080699a1601a607080699a3e01a62528069816e01a62cc806989ee01a606b8069851601a61f88069864201a601080699a2a01a64978069936601a663a8069927201a629b8069915e01a6689806983da01a63d280699a3a01a64a38069986201a61308069904601a611180698f3201a60e7806987b201a615980698ace01a62fb8069845e01a603480c380aa030e06180e383e6038e2df80e384b2094a070cd0b01c33444070c00701c31b4c070cc2101c300d4070c74b01c307a4070c05b01c31afc070cd2501c30f1c070caad01c331c4070c0e101c71e9468e40e19a2203864a380e1986203862418d0880e73084039c2b300e70814039c1e304c1016e003805b806a016e1868d08800f3444003c00700b7159c02dc05b00e7343c039c56100e73084039ccf900e73194039c3bb00e7342c039c1b300e70254039c95900e7347c039ca3b00e71584039c56500e73474039c56700e73444039ccf900e73084039cc6500e7251c039c19900e727b4684405b800e016e2b3805b9a22016e02d807390ba01ce489807380e6038615980e19842038667c80e1877603861bb80e198da03864ac80e18332038668f80e18cc2038a039c05b00e7244c039cd1100e7001c039c56700e7157c039c56100e73474039c1bd08fd016e02d8073812a01ce0d98d0a80b7001c02dc05b00e73424039c0e100e7157c039cd1d00e71584039c56700e71c2c039c75500e7278c5ad405b800e016e02d807381c201ce19080739a2201ce2af80739a3a01ce6858073836601ce46380739a3e01ce16a80738ace01ce03180738ac2)) (q (ReplayFast.packedGroup 6 0x1d8c047c95f011f042c37a405b806e016e003805b811e016e070805b808a016e68a805b9a16016e077805b8642016e46b805b9a26016e23d805b8276016e09a805b921e016e1ab805b80b6045e16f8117832e045e0368117891e342202dc00700b7342c02dc0e100b703bc02dcd1500b70c8402dc8d700b7344c02dc13b00b7043c02dc13500b70f0402dccff00b700dc02dc64d00b7213c02dc6e700b7016c08bc4211a39016e216805b86ae016e568805b974e016e1df805b86be016e096805b8e8e016e08b805b99a2016e0cf805b842a09aa022cd0b008b3444022c47b008b001c022c037008b011402dc0b700b7342402dcd1f00b7218c02dc05b0103159c040c55f01031584040cd1d01030b54061405b9206016e67f805b8c9a016e08a884e808b26cc022c903008b342c022cd11008b0384022c0ef008b344c022c47b008b04d4022c3c1008b0d5c022c007008b33fc022c037008b04a4022c567008b1584022c553008b011402dc05b01031d4c040c081025f0824097c211025f080c097c0af14810206692808185861e12022c55f008b3474022c553008b1584022c567008b3494022cd13008b03bc022cd11008b2bdc022cb05008b235c022cd1f008b0cb4022c599008b0204022c1e9008b1e14022c661008b1d4c022c98d008b0b04022c505008b32ec022c045025f229c097c5a5025f07ac097cadb0be902061458081810204be027812f80960afa094c903025333fc094c64d0253213c08accff022b13a408aca61022b19bc532408f9a16023e689808f86ae023e688808f81c2023e077808f800e023e67f808f806e023e1b4808f81c6023e04781159a2a0456190811591ae045646c811588f6045609a8115827604561e0811580da0456684811590c6045608981158ace04562b087548227342c089cd130227001c089ccff02270da4089c0e1022703bc089c0e302273454089c3210227235c089c47b022704ec089c1090227040c089c8d9022700dc089c03902273474086ccff021b1084086c5f1021b204c086c597196500e668880399a1200e64318039815200e605b80399a2a00e6190803986ae00e60778039800e00e667f8039806e00e601c810d958e0436180810d8ec604360e2810d902604362fc810d80ca0436693810d846e04362db810d80ba04362de810d9a4a04365b5810d87c2043618b810d856a0afa036c10f00db3454036ccff00db12c4036ccb900db2a84036c52900db0714036c2c900db0a24036c24500db08dc036c92300db1fac036c03100db01b42fc408f800e023e67f808f9a22023e685808f86d2023e070808f81de023e047810d81ce04362b3810d8ac2043609a810d878204363aa810d90c63422077cd1101df03c4423408f9366023e481808f9a16023e689808f81c6023e003808f99fe023e688808f86d2023e1ab808f81c2023e01b808f81ce023e326808f826a023e09d808f909e023e018808f81de023e6a9808f9a12023e1c2808f91ae023e047810d90c60436394810d8c0204360c18cb881df33fc077c84f01df26cc077cd2501df240c077c35701df0244077c72901df01f4077c60101df019c077cb6101df16dc077c5cd01df0184077caad028d039e23d8d0a81c7342c071c00701c733fc071c82701c70dd4071c327135103866108d1081bf14a406fc62f196d02160428b6e8193354c064c9a51a1102d607880b58abe02d668e80b58a8e02d600380b59a2202d619080b5816602d605a80c991ae03260e280c98b2e03262cc80c9903e032668480c98dfa03263b180c881af31ec06bcc7d118503262a680c983aa1412061cd1d018702e4061c0b70187347c061cd0901872c14061ca7301871c2c061c9f5018722b4061c75301871bc4061c74501872f1c061c12f10a502d62a380b58abe02d62b380b5864202d605980b58b3202d640f80b5943a3422034caf700d32c14034c50500d3347c034c9211a390106190837e8073344401cc5ed1391002e2f8800b8be6002e05a80c8800f01a4003c0070017342c005c86f00173474005c6cd0017002c01cc1b30073025401ccd11007300e4020cd1f00831ffc020c04101873084061c8a5018733e4061c947018712a4061c78501871d2c061c0c301af344c06bcb7501af24c406bcc3d01af30ec06bc07f01af349406bc26101af345406bca8b01af005406bc93501af10ec06bc2731059030e68880c38016030e61080c38082030e3a580c39a16030e00380c38952030e36680c38366030e04a80c38072030e68f80c38bca030e5f080c390de030e68e80c381ae030e15980c38ace030a06bc3bb01af2afc06bca1b0b8d030e68580c38186035e68880d78016035e61080d78082035e3a580d7800e035e01b80d78d9a035e0d980d7812a035e01c80d79a3e035e03480d7914a035e43780d79a3a035e67c80d78566035e10280d781ae037e68a80df9a3e037e5f080df8366037e25480df8d9a037e68880df8b2e037e29c80df82ea037e4c980df8856037e20980df9a12037e3ba80df8e66037e0c580df89f2037e0a280de81af308406bcd1d01af1ffc06bccf901af251c06bcb3301af277c06bc00901af165c06bc8df01af264c06bc3c101af342406bc9f50cad030e68580c3800e030e25480c38d9a030e00580c38366030e04a80c38072030e68f80c380d2) (ReplayFast.packedGroup 6 0x32619380c98f3a032640d80c98abe032668e80c9865a032668a80c9853e03262b380c99a3e032653980c985aa032606f847e80db0204036c03700db001c036c0e100db030c036cd0b00db344c036ccff00db00e4036cb7300db03bc036c0c900db235c036c28900db038c036cd1500db273c036c24300db1cec036c18f00db11ec036c2fb00db04d4036c06d0275038e01b80e3800e038e07080e38186038e2fc80e38512038e02a80e38be2038e03280e39a16038e67f80e38072038e5b980e381de038e07180e79a3a039e42280e7884e039e2a480e79a12039e00e80e7891e063a071c03701c7001c071c0e101c7030c071ccff01c7342c071c03901c72dcc071c0ef01c7235c071c5f901c7038c073cd2501cf31d4073ccbf01cf039c07dcb2f1a3d039e00380e79a22039e16a80e79012039e69280e798ea039e67f80e7850e039e26780e791ea039e26e80e7833e039e58c80e78cf23422071c5f101c71024071c73b01c713d427c40c98102032601b80c9800e032607080c98186032667f80c98642032619680c99a2a032640480c98cc2032606480e39a3a038e25a80e39a3e038e68480e3965a038e15480e3850e038e5c780e38d4627a2064cd0b01930384064c0ef0193001c064ccff019300e4064cb730193344c064c0370193030c064c5f101930324071c08101c71984071c32701c71e74071c32d01c70c84071cd1501c70a7c071c81b01c71cec071c74b01c72024071c42d01c70214071c91b01c7243c071cba701c711fc071c74301c7037c071c9fb1a11037e68a80df8e8e037e3a180df8326037e07580df86e6037e45580df885e037e13080df831a037e50480df9422037e63d80df9a52037e46e80df8fb61e62064c48101930efc09a4085800e0216061808599fe0216685808596e602160778085858a02160718085864e0216478808589f202160dd8085850a021647380858e46021624d8085830a021665f8085908a021609f80859a3e02165e3808597b2021668e80858442021626f88e881033444040c8631a11010668e8041965a010652d847c8073342c01cc1b3007100ee29480848073342401cc0e10073123c01cc0370073001c01cc0410073019c01ccd0b0073038401cc0ef007300e401dc47b0077030c01dc9bb0077349401dc135007700ec09d40679a22019e684806790c6019e05b80678102347a01dc0ef0077003401dc09f0077042c01dc03b00cf0414033c0fb00cf160c03340419a1601060d98040810b18bc65c407d935a01f668a807d945e01f6455807d937601f61ab807d800e01f667f807d916601f606f80848083010403ec91300fb344403ec07d0193159c064c55f01931584064cd1d019311fc0de407d80fa032602080c99226032601c80c99376032669280c9935a032668a80c99a16032607080c981de032600380c999fe032601b80c9826a032609d80c98192039e00680e7945e039e19080e7831e039e0d280e7829e039e073810b8be2042e2fc810b8062247a073c1c501cf1a0c459407d808201f6489807d807201f64d6807d9a2a01f603e80c99a16032600380c999fe032641380c986ea032618e89a880fb342c03ec03900fb26b403ecd1500fb2d9c03ec0e100fb03bc03ec321031d010600380419a220106070804181de010601c8041935a010668a8041806e010606180418cc6010602d80418be201063a580419a1201063ba804189ea28ba01cc0410073342c01cc007007333fc01cc03900fb072403ec91300fb344c03ecd1100fb038403ec0ef00fb01f4064cd1501930324073c13501cf0f04073c10b01cf00e4073c04101cf01f4073c9130225032600380c99226032667f80c99a1603260e480c9939e03261ba80c9904e032607080c981de032624080c988e6032623480c98192347203ec04100fb342c03ec00700fb33fc03ec03900fb072403ec91300fb344403ec85d00fb344c03ec0e100fb03bc03ec03700fb240c03ec9b300fb349403ec0e700fb04d403ec13b00fb0f0403ec10300fb042403ec07d0217159c085c561037901f6326807d80fa042e68f810b8f9e042e4c68aea80fb2d741ff40419a22010601c8041808201f6489807d8ac201f62b3807d837a01f62af807d9a3a11fa030cd1300c31ca4030c51f0f0901066858041800e010667f8041807201060e4804192260106689804181c20106077804181c6010603080419a2a01061908041808201f6517807d91ae01f60c7807d827601f624d807d87f601f60a5807d821e1912030c03700c3001c030c0e100c3030c030c5f900c317c4030c03900c3244c030cd0b00c3344c030c0e300c333fc030c1c900c30d5c030c0ef00c3240c030c9b300c3039c030c64d00c33494030c09100c304d4030c13b00c316dc030c8b500c300c4030c07d00c31804030c06700c30ff403040c3838a030e2cc80c38b2e220a01ccd0b007306cc01c40b58a3e1e12022c32d106500e6070803981de00e60038039808a00e668a8039864200e60bd8039807202d62b380b58abe02d62b080b59a3a02d602d80b5816e02d606180b587262b1a02dc0b50e9500e601b8039800e00e60708039808a00e668a80399a1600e60778039864200e646b80399a2600e623d8039827600e60848039820600e602d8039813e00e601c810b821a3472047cd09011f))) (q (q (ReplayFast.packedGroup 6 0x1694033c02500cf036c033c00700cf33fc033c9cb00d900964bb802480bf016c02fcd0b00bf344402fcd0900bf017c033c0db00cf019c040cd15010306cc040c007010333fc040c9cb00db3444036c8a500db28bc036c7750e95019e01b8067803e019e68780678ac2019e2f88067800e019e481806780ce01b608a864c80cf11ec685405f9a26017e1ab805f80b6017e01b805f803e017e687805f8ac2017e688805f80be019e68a80678642019e01c8067850a019e018806783d2019e0ff89e680bf017c033c01f00cf343c033c03700cf1584033c5f100cf001c033c90300cf0454326405f88f6342a02dcc211a2100e62fc8039818200c61428031851200c62008976803f038400fc039003f007c018c03100b7354c02dc0b900b7001c02dccff00b7344402dcd0b00b72dcc02dc0ef00b700dc02dc0c300b7019c02dc8d700b7198c02dcd0900b711ec02dc8cf00b704d402dc13b00b7023c02dc00d00b702dc02dc5f100b7342402dc04700b717e402dc06500b710b402dc0a900b7027c02dcd1100b720c402dc74b00b7010402dc77d00b7221c02dc1dd00b720bc02dc5b700b7042c02dc54900b7041c02dcc3b0f1d011e68f80478172011e1c9804794061a2a020c0b70083347c020c28700830984020c56b0083094465f4031803e00c6003803199fe00c66888031807200c607080318062010642e80419226010613180418082011e0dd804795ba011e0728d14808301fc4dc4031803e00c6003803199fe00c668880319a1600c601c803196e600c6070803181de00c601b8031818600c6020803180aa00c61428031851200c60238031924600c615680319a2a00c602d8031846e00c612180318bf200c603280318062017e413805f8e76017e0728a8c806311ec018c1a5006304d4018c13b006300c415740559a220156190805583de3452020cd110083218c684401f803e010668580419a260106003804199fe01066888041807201065b9804181c201060778041806e010606180419aa6010605b8041813e0106054804180ce01062f880418bf2010633180419a3e01060328041808201562a4805580be015602a806d8b6e01b602e806d8b7a01b6036808188f6020604080858a52021655680858af60216337864c810329ac3c2406d89ba01b61d6806d85821e12020c47b0275007e685801f9a26007e003801f99fe007e01c801f96e6007e070801f81de007e00f804192260106131804193de01064138041808201b60dd806d89f201b6391806d915601b63e7806d928632e2020c007008333fc020c0390083007c020c32704c5007e685801f800e007e67f801f8072007e5b9801f81c2007e077801f806e007e061801f8102007e036801f8aa6007e02d801f9a2a007e00f8041850a0106144804191c6010602380418fd60106126804180820216692808598ea02163cc808589ea2382020c0370083001c020c0e10083030c020c01f008301b4020c5530083238c020ccff0083342c020c03900832dcc020c0ef0083344c020c40900831cec020c4f509f1007e070801f8102007e003801f99fe007e685801f8072007e5b9801f80da007e02d801f9a2a007e2af801f9a3a007e196801f864e007e404801f8cc2007e3a5801f8f3a007e14f801f803e01066928041915e010663a80419606010659f80419662010621780419976010640380418a86010647a8041836e010611180418f5a01060f58260803f001c00fc039003f33fc00fc327003f1e7400fc81b003f01b400fc55f003f347400fc32d003f038400fc081003f342c00fcb73003f016c00fcd15003f198400fc29f003f1cec00fc74b003f202400fc561003f159c00fcd13003f021400fc91b003f243c00fc0c3003f03bc00fc61b003f032400fc041003f038c00fc42d003f174400fc41f003f103400fc0df003f11fc00fc1db003f347400fcd13003f1d4c00fc713003f1d1c00fc743003f037400fc193003f07ac00fc9fb003f18b400fc17f003f32cc00fccbb003f1e0400fc8ab003f31d400fc615003f063400fc3ef003f0e4400fc893003f007c073c35501cf0d4c4f540df8abe037e68e80df8ace037e5b980df81de037e06f847e81c7001c071ccff01c700e4071c32701c700dc071c06d01c7157c071cd1d01c71e74071c32d01c70384071c08101c7342c071cb7301c7016c071cd1501c71984071c29f01c7159c071c0c301c703bc071c5f501c7038c073cd0901cf233c073c9fb01cf2d343a140e38b4a038e68980e38c36038e00380e38072038e68880e399fe038e19380e38f3a038e40d80e380da038e2af80e39a3a038e19680e381c2038e04080e39a16038e5b980e380b6038e68a80e38cc2038e14f80e38f0a038e49d80e38e76038e3a580e39012038e2a980e38ac2038e2b380e3810a038e48d80e3921e038e07780e39a12038e46780e38602038e15480e38ea6038e06f80e38422038e59f80e3966e038e17780e3955e038e07580e38222038e13080e384321db2020cd0b00830384020c0ef008300e4020c007008333fc020cb730083344c020c08100830214020c90f0083246c020c06d0083016c020cd1500832024020c66100831d2c020c32700831cec020c0c90083157c020cd1d00831e74020c32d00830a7c020c5670083010423f40c9800e032668880c999fe) (ReplayFast.packedGroup 6 0x22bc020cc75008332fc020c0850083019c020c041011315dc044c5b3011301a409d40419a2201061d680418c9a010657580419862010649b8040810b3494042c1e9010b216c042c7a7010b133c042c5ff010b15ec326408180720206003808199fe020668880819a160206018808196e6020600f80819a1e020601b80818ac202066898081849e020600d8081813e02062fc80818be202060328081805e020601280818472020630d80818b6e020603480819a4e020609d808186aa0206078805b8a3e1e0a01cc47b1a1500c66858031803e00c66878031806e00c62b08031800e00c600d8031816e00c668480318be200c60238031813e00c62fc803180ca00c60178031885a00c601280319a2200c601880398072016e692805b8366016e4d9805b86ae016e689805b8036016e684805b813e016e6a9805b804a016e01b805b803e016e687805b8ac2016e685805b800e016e67f805b9a22016e02f805b80b6020668e83b080b7006c02dc0b700b7347c02dcd0900b7027c02dc02500b7007c02dcd0f00b7158402dcd0b00b7001c02dcd1100b719c402dcbc700b5017e060805f80be02060338081827601a66878069820601a62a4806992b601a62d4897680cf03c43a5405f9a2a017e688805f83d2017e42d805f84ce017e117805f899e017e081805f828a017e16d805f8a2a017e0d1805f964a0ad202dc9b300b7345402dc35700b7344c02dcad100b7015402dc0b500b72dac02dc10305e5015642d805582ae0156401866880730d5c01ccd130073343c01cc561007317e401cc5f10073019401cc61b007316dc01cc549007302d401cc51905a100c623d8d0a804b3084688401d816e0eaa00dc0070037016c00dc0c30037009400dcd150037344400dcd0b0037007c00dcd0f0037158400dc05b0037017c00dc01b003b0074018c0db0063001c018ccff00632dcc018cd090063272c03640259a22009600f80259a1e00962b0802580b6009602f80258036009600e802581b601fa00ec037003b17e400ecd0f003b001c00eccff003b344400ecd09003b0074012cd15004b0c84012c285004b00c4012c1e9004b08e4012c5b3004b1d2c012c661004b1df4417401d9a220076497801d803a0096142802583d20ab200ecd11003b0b4402a401b806e006e685801b803e006e687801b8ac2006e684801b80360076688801d80b60076003801d99fe007602f801d96e600761d8801d9a3a007639b89048037344c00dc007003733fc00dcd110037342c00dc05f00372dcc00dc05b003700dc00dc01f0037343c00dc5610037006c00ecd15003b273c00ec321003b1cec00ec039003b0a1400ec289003b00c400ec1e9003b0f2c00ec1ff003b063c00ec785003b0bec296401b9a16006e00f801b9a1e006e01b801b8ac2006e684801b8bf2006e02f801b80b6006e003801b99fe006e688801b8036007663a801d803a0096012806780ce01a601880698b6601a63a580698cc201a62a180698efa0f82033cc7500cf342c033c01f00cf343c033c03700cf1584033cd0900cf17c4033c42d00cf17e4033c00700cf33fc033cd1100cf2dcc033c32d00cf1e14033c74b00cf1984033c8af00cf32ec033c93700cf1df4033c9f900cf0f84033cb5f00cf01a4033c3b100cf150c033c1b700cf133c033c1e10255009668780258ac2009668480258bf200966888025847200962dc80258062009619680258e96009633080258efa00961f0802596be00966198ce0803b31d400ecd0f003b158400ecd09003b344c00ecd11003b07a400ec873003b216c00ecdd1003b1e9400ec089003b0a1400ec4cf003b347400ec8af003b0c9c00ec301003b1e7400ec783003b2cc400ec939003b338400ecc3316bd006e685801b803e006e687801b806e006e2b0801b9a12006e7d8801b9a26006e127801b8bf2006e003801b99fe006e688801b80be006e5b9801b80b6006e7c0801b9a4a006e11c801b9546006e124801b8062006e012801b89e2006e4bb801ba0f6006e39d801b865a006e821801b80ea006e145801b8f56006e801801ba3e6006e68e801b9da2006e180801b803600761688784803701d400dd0cf0037407400dcd130037080400dc8bd0037234c00dc61300371a7400dc69f0037404c00dc69700371aac00dc29100371bfc00dcd1d0037242c00dc2f900370c1400dcf7100373e2400dcfa90037183c00dd00f00371a3400dc6a900372a9400dc9150037000400dcf05003701bc00dc561003717e400dcd25003716dc00dc44d0037175400dc5f10037019400dd1c7003724e400dc3f50037019c00dc3550037349c00dc01d0037008400dc24b0037006c040cee901034394040cf9b01030b5c040d0f301033e8c040c16d010309ec040c2e301032c9c040d00d01031824040c61901031a94040cb1d01034314040c30301034364040d0f1010343ac040c36f01030db4040c36701031be4040c4290103462c040c45b01031bec040c69101030a54040ca130103461c040c3090103056487d40679a26019e69280678c36019e28f8067823e019e09280678122019e32680678c0a1ca202fc05b00bf001c02fc0c300bf342c02fc1b300bf00dc02fc01f00bf343c02fc56100bf17e402fc05f00cf26ec033cd2500cf3424033cd1100cf016c033c9ad00cf3454033c23900cf)) (q (ReplayFast.packedGroup 6 0x200a012cd11004b006c012cc21004b001c012ccff004b2b9c012cd1d004b342c012c0ef004b198c012c041004b244c012c1c9004b0114012c035004b00bc012cd11004b000c012c007004b006c012cc21004b030c012c321004b198c012c025008f0104023c045008f00d4023cd0b008f03bc023ccff008f0724023cd13008f244c023c3b5008f2b9c023cd1d008f347c023c7cf008f14a4023c785008f1784023c515008f1184023c155008f10dc023c5cf08490116688804598421d2a020c01b0083342c020c041008b00d4022c1b301290106688804198420106331874a804b3444012c007004b006c012cc21004b198c012ccff004b2b9c012cd1d004b342c012c0ef004b0094020c91300830724020c041008b347c022c74b008b00d4017c4d5005d0106003804199fe010601280419a22010661080418006010633180418f9e01064ce8784804b3444012c007004b006c012cc21004b000c012c663004b33fc012cd0b004b0094020c03500830254020cb730083263c3c2402f891200be324802f95ae04d2001cd1500073444001c01b00073084001cd0b0007001c001ccff0007000c017cd09005f00bc020c06700830104022cd25008b26cc022cc75008b2dcc022c4a7008b0114023cd1f008f1d2c023c661008f0aa4023c7750309011600d80459a22011600380459842011667f80458e9601163e78045806a0232020cd110083006c020cc21008300dc020c0070083343c020ca9d0083030c020c3f90083106401ccd0b0073006c01cc0370073344401cc0070073343c01cca9d0073342401ccc210073030c01cc74b007300d401cc5f900732a8c01cc4f1007301d401ccd1d0073241401cc1b3011900be001802f9a1600be00d802f806e00be688802f800e00be687802f953a00be689802f9a1200be610802f818600be68a802f99fe00be0f4802f90da00be42d802f9ba200be3d2802f845e00be68e802f83fe00be533802f900600be63d802f94fe00be68f802f816e00be134802f8f0600be557802f997600be49c802f844600be410802f88320fe2001cd110007001c001c01b00073084001cd150007342c001ccff000703bc001c02f000726cc001cb73000700e4001c0030083347c020cd0900832a44020c74b0083123c020c03500830614020c4d500831a8c244400398ea000e68880039842000e58280038f9e000e53f8003997e000e001804197b2010601a804189ce028201ccd110cc500be688802f803600be610802f800e00be67f802f95ce00be68e802f9a1600be077802f806e00be061802f9a2a00be692802f805e00e620b803987f200e62b380398aaa00e6244803995ae00e655d8039807201060128041806a01060208045922601160e4809680833444020cc2100831bbc020c003008301145b9403990c63422017cd25005f3444017cc21005f001c017ccff005f342c017cd15005f344c017cd1f005f0094017c035005f00bc01cc3fd0073217401cc9130073072401cc7cf00730cb401cc409030500be685802f9a2200be012802f803600be610802f806a00be077802f8366000a012cd11004b3084012c74b004b3444331401b8da6006a00fc1e90e95006e003801b804a006e061801b9a16006e00f801b805e006e00d8039800e00e66848031816e00c613f8031920a21da017c037005f007c017cd0f005f1584017c025005f006c017cd0b005f001c017ccff005f00c4017c039005f00bc020cd0f00831584020cd25008330d4020cb73008302dc020cd1f00833424020c5f1008310b4020cd1100830ec4020cd1d008319c4020cbc700833444020cad100830154020cc6f0083200c020c9310f0900be020802f803e00be685802f9a1e00be01b802f8ac200be00d802f804a00be018802f807200be003802f9a1200be2f8802f816e00be023802f9a3e00be04f802f8bf200be032802f805e016e216805b9a22016e11c805b9546016e4bb805b89e2016e106805b8f4a016e117805b9a3a016e338805b978e016e438805b80b6017e02f80698f1e01a60be8069820e01a60d38d1480bf2b4402fcc530cd1016e00d805b816e016e68f805b800e016e338805b978e016e67f805b9a22016e685805b96e6016e684805b813e016e012805b803e016e687805b8ac2016e034805b95a2016e02a805b80ce04ea020c47b1a1500e60038039816e00e668f8039960a00e66848039806e00e62f88039808e00e604f80399aa600e62fc803980ca00e60178039885a00e668780399a1600e667f80399a2200e61ab8039935a00e601d8039937600e668a80399a4a00e611c8039954600e62db803992ee00e610680398f4a00e61178039828a00e668e80398a2a00e6338803985ba00e65e38039834e00e62748039817600e61d683448063001c018c01b006302dc018cd1f00632c14018cd09006300dc018c01f0063343c018c561006317c4018c0470063027c018cd53006317e4018c065006300bc018c42d00630094018cd0b006333fc018cd13006300c401ccb73007300e4020c08100833494020c04100b7016c02fc06700bf04ec02fc54900bf16c4034405b9a2a016e689805b9a22016e6e8805b84ce016e081805b8692016e02f805a80833494020cb73008302dc020cd1f00833424020c09f0083354c020cd0f00831584020cd110083) (q (ReplayFast.packedGroup 6 0x1b8406fd18301bf0d8406fc88506c9037635280dd8672037682280dd8e7e2d3a06acd0d01ab2c4c52940c98ac2289a061cd1f01872c4c52f40bb86220c6205bc0b9016f343405bca6f016f1d3c05bc8810a2102564558095961202565898095812a347a05ac87900a502ae36b80ab83820e12054cb09015311ec054c1c10129028620c85fc81131324044409f8a76027e1e6809f81aa0e4204bc285012f005c14640958da61c62019cd0b00671604019c075006502460df80918356349a047cbc70c1902362b085f0811727f4045c2b10117344c045c2011a1d0226262888e81030204044c12b0113067444540858d721232040c19501030664670407f80da01fe693807f885601fe24e85f480fb000c03ecd0d00fb33f4384406d882601b62da85f480d33694034c40b00d3132428640458a120116264804480cf432436e406199fa0dd202fcae91a25016e688805b90ca18ca02ac9bb0d85011e6878047923a011e02380559a220156687805590aa0156432875a808f343c023c91d11b5011620580459a4e0116262850880831454020cd87061d00e64da8d1e806f1f0c01bc3e10a1900d649c875880630eec018c47b006311dc18a402f9a1e00be057802f8aae2d52012c3d90cd100764d68ab0803710443a54015874620a2003c96518d9000e0018007800e005601a801586163422001c0150007001c001cd1100073084001c0350007000c00dcd1100371d2c00dc783003707a400dc92f0037294453d4007804a001e6858007800e006e67f801b80360076687801d839200ba00dc0030037344400dc01b003b308400ec01d00631e14018c66100630094018c0150063001c018c03700632a74018c739006324c4018cc21006333fc018c0310073347401cc4170073204c01cc78b0073073401cc15308cd00c667f8031928e00c65688031987a00c6484878a805f000c017cd11005f006c017cc21005f0074017c785005f24c4017c2ad005f3454017c025005f019c017c015005f001c017ccff005f00dc017cae7005f227c017c913005f3474017c87b005f2224017c0b7005f0c84017c417005f32cc017c4b3005f1654017c4f9005f2274017c64b005f209c0184025803a009600a80258006009668880258036009661080259a160096003802599fe009601b8025812a00965b98025804a00be4b28784804b3084012c2b9004b251c4a2401d802a0076001801d9a22007600d801d800e007667f801d83d2007600e802590da342200eca7b003b025400ec327003b0c8400ec1b5003b292468a4015800600566888015803600566108015800e005667f80159a3e005600e80158f9e00561fe8015804a005600a802f806a00be359802f92be00be692802f926600e200acd11002b308400ac007002b030c00acd11002b006c00acc21002b000c00ac007002b33fc00ac01d002b009400ac02f002b343c00ac037002b2a7400ac5f1002b10b400ac74b002b1e1400ac01500830e9c020c4211a3900e6544803998e6281200acc21002b347c00ac7cf002b2c1400ac015007313cc01cc19308cd00be688802f984200be003802f99fe00be68f802f803a00be1fe802f8b2e00ba018c75d13dd00be012802f800e00be67f802f9a2200be610802f9a3e00be00e802f87fa00be5f0802f960a00be001802f9a1600be0e4802f805e00c601880399a2a00e601c804192f60106020804581ca0e12020cd0b0083001c020ccff00830724020c91300833444020cc2100832294020c263008310e4020c3570083022c03e40399a2200e600d8039984200e6003803999fe00e657380399a3a00e66858039803a00e60e48039922600e601280399a3e00e63e78039914a00e631b803995ae1092018cd1100633084018c0030063009403f402f864a00be03f8d14804b3444012c9f1003b344400ecc21003b0074012c025005f00d43a540258036009668580258366025200ecd1f003b344400ec007003b006c00ec025003b345400ec321003b308400ec0c3003b00bc00ecd09003b0074685402f9a1600be0d9802f9a2200be00d802f984200be331802f812a00be01a874a804b3444012c007004b006c012cc21004b000c012cd0b004b33fc012c9ad004b24bc012cb73004b0254012c0350f05000e6858003804a000e6888003800e000e001802f9a1200be017803193e200c60188039807201060d980419a1601066888041803601066108041914a010619080419a2601066878041800e010667f80418732010646b804180da01066358041893201062578041896601061d680419542010647b8041876a018201ccd110073009401cc01b0073001c01cc02f007327c401ccd090073308401cccff0073347c01cc03900831f3c020c75700831d2c020cd25008331cc020c763026100be001802f864200be688802f806e00be003802f803600be610802f818600be012802f9a2600be687802f953a00be685802f849e00be0178041816e010636d804194f6010605580418796010600f804183ce01060ef80418922010601a8041834a100a017c025005f342c017c01b005f3444017c007005f3424017c003005f0c84017cc21005f030c017cd1f005f0074017c74b005f00d4017c1b301290076688801d984200760f4801d90b600763d2801d850a007668e801d803a00be533802f978e) (ReplayFast.packedGroup 6 0x2c4c110cd1f044322ac110c6d904430614110cd1d04431064101421f927a344210ec6bb0089086e094828484332a1c27542178db20e1205fc227017f02fc15b41df9f12077e7c581df9f02077e2c78b4e831f34540c7cc75031f038c0c7c18f115d06b61a181ad835a0e120edccb503b737bc65c4189842a06265c38189972606260c481db926e076e0bc81db83b609820c4c21503132e1c0c4c18903bf34340efc21703bf257c0efcd0903bf13ac0efc1df0905085e3ba8d08842b2974632421387b213f2108c9b301d508360e2820d8b3208364338cb2818b0c1c688404d8a760136689804d86ae0136317804d9376013602680c4841310443c141cd88220732049c93b012507de68881f783ee1d2a101c51d04072b8c28341ff88ee2a3a0a8c1511a21031629d80c584be031668980c58c5e03120fbc00303ef343433241ef800607be68681ef962607be48681ef8832347a0f5c00303d734340f5c4751231078600181e19a1a07864ee8a0a83bf05e40edcc7b197d07361dd855c839709840e5c48315c106260c481cb8006345a079c5ef01e703cc0e5c3d918cd047e862811e8393131c11d41c789fa071e49f81c7984a0982086c10d1a1500d63b0803482ab055468841bd80f634420ddc529197106ce68b81b3935a1e820d8c8ab0363128c65941538006054e686815396121d02089c94d02a5035e0898d1e80d3035c689404580d201120d7c3b11a1d00d60af8034834f085c11f41a58ade343a019c0331a15068e30b8d2482cb059468b41a1858e34420cfc27d1a2d04061918100833b057c41e4199813620da0cbc0751a1503ae0758d148083010468a40bb817634520cac3bb0c7d064e0018a14823b232c08ec8110239063e68a818f836a063e3f3818f933e10f20c3cd11030f061c0c7c1c11a15062e0f4874a830f061c0c5cd15031703940c5c31b0709061e0c3818b9626062e68f818b8316063e20c818f921a063e0c781939a3a064e5d0819380c6342a0c7cb13031f347c0c7c1851a15063621d818d806a09720c5ccf503171d940c5c3790317062c0c6c723031b0ca41d2418b830e062e0c5818d8eea34220c5cd13031724bc3c141898db206260018189837206261938378830f34340c3c1b9030f34340c3c6d9030f000c0c3c32706f106160e08185882a061623b890c830718a43e441818ace2602090c74b024304843c1417f836a05fe1dd8134819f033c344417d85fe05f619a863082e732ec0b9c173196505ee672817b99fa0df20b9c17312e505e65e18179979a09820bbc599014101860308d1682eb095421e414f9a22053e519814f829e01ea0b6c7751a2105ae28e843481b7344406dcc2101b501de03b816b8ace05ae45f822682d305a40b5c0031a1905a6688816982aa3422005cd0f001701d4005c565001710840054167957e059e688816787b2059e21d8ad882cb33bc2d540db9a22036e06d874a82bb161c0aec5910bf5002e005822682ab1dd418541539a3e054e49981539296054e41e815387e61ef20a8c6650e95053e3f1814f952a23020a6cd17029b0ca4202414b984201f20a4c455029302e40a4c72d0509051e775814790823ba20a2c1f9028b2d2c0a2c53b028b0fb40a2c3f7028b0f4c4474141983e05065888cb8827b2b2c44c4133962604ce5ec8cb282632bfc5a3412f9a1604be0d5812f820604da096c2f9025b2dec096cf71025b3e24096cfa3025b11b4096c247025b2d3c096c73f1a2904ae354812b86b204ae821812b8c4e04ae1238b7681a701bc069c1bf01a702b4069c41b01a503be68780ef80ae03be0fe822881bf22f406fc2f901bf2dec06fcf7101bf3e2406fcfa901bf0bac06fd01301bf1a5c06fcfa301bf0b9c06fd00f01bf1a3406fc35b01bf0a4406fcb2701bf402c06fc62701bf0d6406fcaa501bf019c06fd0c501bf047c06fd0f501bf187c06fc01301bf0d7406fc69f01bf1bfc06fc00101bf117406fc0ef01bf3ba406fc29d01bf0b8c06fc30301bf43c406f41299b0e0a2a08fd0db023f436408fc9b1217d045e2c481178b261eaa08ac3230a9d03de0da852281eb0c8c1d040eb864603aa01acd15006b03dc01ac0f5006b18a401a411380ea044e68e81139a12044e4fa81138456044e3b981139006044e0eb8024806711dc019c415006504463978d08821f309c392410d8842043623b803282171444085cd6f0a1503b6076810b81f21de2083c3d91009041668a8105a08a041612382f681f7106424940ef85f203be5bd80ef919603be7d380ef8c1e03be80780ef8d1a03be35480ef954a03be7b880ef9f1203be7d180ef964e03be80580ef8c4e03be35280ef963a03be86280efa1b203be00c80efa02603be34b80ef8d5603be14880ef802603be34e80ef8d3e03be86480ef8d6e03be03380ef800203be22e80ef8f9a03be7758278818f031c11640eb90923452073c2f901cf2dec073c8cb01cf3e9c073c60f01cf403c073c68d01cf1aa4073caa501cf3dc4073cf8901cf3e8c073cb2701cf402c073c62701cf1a94073cb1d01cf4314073c01901cf404c073c69701cf1aac073c29101cf004c073c6af01cf1a7c073d0c901cf1adc073c06701cf0004073c3af01cf2d04073c15d0525038e4d980e399d227ba070c55301c3275c3f54061923a018206fc6e501bf188406fc2fd01bf))))) (q (q (q (ReplayFast.packedGroup 6 0x81e36382078b2e17e20fac1750cc9078619181e083df10b40f7c59703df2aa40f7c5610be107860de8d1482d711ec0b541b9957e06e619181b982e606e60b881b982ea06e668781b982ce06e668981b98a760ada0c7c175031f32cc0c7c0a903e9063618d818d98da063632f818d847e0636689818d986a0636692818d8d8a135a0c3c6cd0e39060e0ba8183832605220bfc24302ff08dc0bfc40b02ff28ac085417d80063c0a0bac0031a19057e3688a20813b154404e414f90da3422024cd150093029c024c0490741050604982ee827f0cbc1c2409d8286027604e8240827703c409d4047923a011e023813f87820782001c003027f345c09fc1b9027f000c09fcd17027f0c9c2d7413d8382025623d80948237000c08dcd0d0237123c68440e588320572018c56d0e91002e005803198423442005c13d001704fc005cd150017000c005cd0d001700c4005c6c5001706d4005ccf900170ca4005cd110017002c072ccb301cb32ec072c7ef01cb07bc072cc7b01cb1d2c072c12101cb0eec039400b9a22002e001800b9a1a002e00580e58e9603963ba8d08801704f4005cd1100170ca4005c11b0017344c005c3630017000c005cd0d001733e4005c13f00173454005c0e5001700c4005c6c50017342c005c1b5001707a4005c00b028308540a0c063028314840a0cad5028332e40a0c1bb028331f40a0c383028310ec0a0c4bb02831e0c0a0c21f0283147c0a0c25d028309cc394400b8ace002e005814197462602005c00b0283159c0a0c1c502830fe40a0c4190283347c0a0cd0902830864143400b971e002e5c6800b970e002e0058d1c823704f408dc13f0237345408dc0030237343408dc827023700c408dc6c50237276c08dc1b5023733e408dc3290237344408dc2ad023706f408dc92f02371f8c08dc7ed02371fbc08dc77b023718c408dc17502371e7c08dccb30237111408dc11b028307b40a0c215028330f40a0c261028301cc0a0cb87028104f6001813d9a1a04f609e814f82aa342209ec003027b343409ec031027b1b1409ec1b5027b33e409ec13f027b102409ecd13027b053c09ecd0f027b342c09ec15f027b01d409ecd1d027b251c09ecc3d027b015c09ec06f027b124409ec385027b345409ecd09027b05fc09ec3bb027b05ac09ecc65027b25e409ec567027b05f409eca27027b04f468f417f9a1205fe001817f9a1a05fe413817f8d8a05fe0da817f881205fe689817f870a05fe1a0817f835a05fe68a817f93b605fe67c817f92f205fe0be817f827a05fe68f817f880e05fe2cd817f808a05fe262817f849605fe029817f8f3e05fe0e2817f8b4605fe3f38cb2827b343409ec75f027b2c4c09ec13d0459057e001815f9a1a057e0a7815f9a1e057e248815f8062057e362815f836a057e67c815f827e057e204815f9a26057e68a815f844e057e2b3815f98ca057e0bf815f81e206f20a7c003029f34340a7c031029f1b140a7c1b5029f33e40a7c13f029f10240a7cd13029f34540a7c89f029d04fe018813f8d8a04fe0da813f866a04fe18d838481cb039409fc31b027d05061dd8206827f06d409fc031027f1b1409fc0e5027f0cd41c240e58006039668680e5904e039601880e58d8a03960da80e599f2039668a80e598ea0396072813f881204fe1c2813f9a2604fe350813f986a04fe544813f877604fe103813f880e04fe32d8d1e81cb3454072cc7501cb000c072cd0d01cb00c4072c6c501cb33e4072cd1501cb2784072c9db01cb209c072cd0b01cb06d4072c32901cb3444072ccbb01cb04c4072c85701cb0504072caad01cb063c072c93901cb22ac072c7e701cb0974072cd1f01cb24dc072c1ff01cb1e64072c21501cb3474072c233100500c64ed803199f200c600180319a1a00c66928031847600c607280319a2a00c663a8031894e00c6018813f865204fe688813f826204fe0a0818c8063000c018cd0d006333e4018c23b00630394018c9db00633494018cd15006331d4018c4a7006300c409fc827027f342c09fc1b5027f085c09fc36b027f061c09fcd13027f088c09fc0a9027f076c09fc183027f196c09fcbcd027f2f0c09fcd1f027f04fc0afc4a302bf057c124c15b049307fc124c2131a39088e68a822398ea088e10382239862088e56a8223844609263c681508447088c124c85704930a1c4ab420798da081e4a382078ace081e68e82078caa081a0c3cd25030f03940c3cd15030f31d40c3c23b030f06d40c3ccf9030f30d40c3ca31030f15f40c3c187049331b4124cd1d04930714124cc030493159c4a940e5836a039618d80e5842e03960728d10847f0cbc10b423b98423442116cd0d045b2c4c116c72f0fa900c6018822d98423442018c3bb006333e4018cd250063342c018c00300633434018c47700633474018c7c7006306d4018c16b006328c4018c031045b0744116cd13045b343c116c567045b1b64116c491045b289c116c077045b347c116cd09045b2c4c116c72f045b088c116c287045b049c116c7751a21088e65f8223863e088e3918384830f33e40c3ca89030f32fc0c3c3bb03dd060e36c8183830e060e65f8183863e060e3918216827f060c68a4139827204fe6b7813e8443280468440a99a1602a667e80a9844202a645580a9962602a60548d1e8443342c110c1c10443) (ReplayFast.packedGroup 6 0x23e0c7808f9a4a023e090808f9a3e023e557808f8b36023e5e6808f9346023e684808f89a6023e130808f81a6023e121808f90a2023e247808f9886023e203808f90f2023e2638796807f308468840259a2200966108025807e009618d80259a2a00966888025804a023e4978782804b05d4012c6d5004b1e4c012c561004b344c012c097004b0094047c1170f6d00960ba8025807e009618d80259a2a009668980258daa0096064802582be009668f80259626009668e802582360096012808f8d82023e1d4808f99c63492012c175004b344c012c03f004b1b54012c0c9004b1e4c012c561004b025c012c22f004b07cc012c227004b057c012cd1f004b2c4c012c31b004b3454012c08f004b2c7c012c21f004b0484012cd25004b1104012c42d004b33e4012c803004b32e4012cd0b004b31f4012411b8382342a04bcd13012f1b5404bc09702370cf408dc65f02371d9408d409782ea025e36a80978192025e68f80979626025e01f80979a4a025e6718abc811b05d4046cb09011b33fc046c783011b266465c406f82ea01be584806f99ce2af201fc561007f00fc037cb2f1a3d00fe01f806f83d2031201fc175007f158401fc6d5007f025c01fc1b5007f0a5c01fc10d007f347401fc03f00df08bc037c6ad1a2100fe0ba803f8daa00fe2b0803f812e00fe0da803f852e00fe1bc803f9a1600fe23d803f832e00fe0af803f821a00fe68e803f80de00fe064803f93ca00fe1c2803f831a00fe046803f885a00fe0d4803f841a00fe0d6803f866600fe01f82219a4a088668a8221826e088658f82219a12088662c822198b62182106c175041b014c106c1c5041b26fc68441a982ea06a623c81a998423442046c08d035303440d4cc211a21065e20981978a12065e03585f2831b015c0c6c011026d025e0ba80978006025e58980978e9e025a0afcd0b02bf003c0afc6cb02bf0ca4202412982ea04a61468220824f25b4093c6050a81044609e817481a305d4068c5970419033e19780cf8636085a05ac003016b1e0c05ac74b016b191c05ac8fb003702e400dc1e9003704a43d8400f8da2003e2cb800f8652003e007801b9a22006e068801b8222006e05a801b812e006e3d8801b9a3e006e00d80cf8946033a05ac175016b086405acd0f016b342c05ac0d1016b070405ac0b5024f209c08640b5800602d60ba80b5865202d668580b5843202d668780b5844602d600780b5877602d606880b580ea02d60e080b59a2202d608880b58b2e02d609b80b5807e02d617f80b5902a02d667c80b58e9e02d654f80b5915602d665780b5967a02d60af80b5892202d620780b5884602d2088c17502231dd468440d182ea034668880d18cca03460688111801e044662d81118222049e2cb812781a2049e10c81279a1e049e1948127845a049e0ba81279626049e0548127930e347a088c1750223003c088c3bb02230444093c827024f1b44093cd09024f05d4093cd1d024f08ec061411182ea044641381119a3a04466858111801e04461dd81118da204460688111843204466878111836a04461948111870a04462cb81119a2204461538111930e04462b0811180de044620981119a3e044662d811189220446113811190f2044625b8111832e014a068cd1d01a3165c068c17501a3000c068c21901a3343c068c00f01a333e4068cd1101a31994068c32901a32b2c068cabf01a3379c068cc2101a31244068c18d01a33454068c00b01a32064068c16910bd025e088817480df01bc04bc42b141501960ba8664801f342c007c0d1001f32bc007c219001f343c007c00f00cb159c032c56103cd003e0ba800f81a2003e657800f801e019609e81e6801f0344007c127001f05d4007c329001f165c007c6cf001f32bc007c219001f343c007c491001f1e94007cd1d001f065c007c227001f01bc007c22f001f003c032c53900cb2e84032c5f900cb019404bc05d012f349c04bcd11012f1d2c04bc9f1012d065e0d48197870a065e19d81978666065e6898197837a3452093c175024f268468440d182ea034636780d18432034668780d181a2049e6848127832e049e0da8127904e049e08681279a3a049e29c8127885a049e20c81279a3e049e397812793ea049e11581279006049e093823f8eea3442093c175024f3424093c72f024f049c11fc077047f07a411fc52f0335065e0cb8d1083cf33e463240d181a2079e68881978006065e0ba81979a12065e2cb81978652065e3ba81978e9e065e3d880c481a305d4068c0d1032f1b3c0cbc597032f08640cbc1b5032f209c0cbcd0b032f065c0f3cd1103cf079c11fcd1f047f018c0c341e782ea079e68e81e79a1e079e4c981e78cd2079e11381e7984212420cbc219032f343c0cbc561001503460ba80d18d9e034610c80d19a1e03460688197836a065e413810c81a33424068c21901a3343c068c19701a31594068c22701a305d4068c00301a30864068cd0f01a3065c068c56501a31b3c068c59701a30ca4068c1e701a33444068c77501a321a4068ca5501a31d3c068cd1f01a302e4068c41701a30a24068c5fd01a303441ea423b8e3a08ee0e08d0a84670eb4119c56704670eec119c63b18cd08b6001822d8e9e08b63d8874a84471b44111c1c1070908660ba82199a2208666108219891e342210bc1c10709)) (q (ReplayFast.packedGroup 6 0x13e481804f9a26013e692804f8d62013e05c804f83d2013e2cb804f815e013e3d8804f8516013e340804f8096013e3f5896c8097012c027c04f00bd0136688804d809a02164318d08809b3424026c04d010b3444042c0ff010b33e4042cd0b010b0114042c00f010b3084042c783010b0a54042c79d010b262c037404d9a1601360f4804d9a1e013608c804d9a3a01362cb804d9a3e0136363804d8ac201364c9804d84fa3422022ccf9008b342c022c1e9008b05a4022c00f008b3444022cd15008b0c8c022c0c1008b17fc022cdc3008b19fc022c67d008b0e84022c21b008b0a34022c277008b0294022c017008b08dc022c47b008b0214022c851008b02b4022cd09008b218c022c483008b343c022c115008b02fc022c685008b08bc022c057008b344c022c04d008b1e74022c1b5008b03dc022c04503910216688808582d2021667c80859a16021668a8085864602160608085882202162ff80859b86021633e808583d202161d08085814e021604280e1814a038613b80e18cde038600780e19a3e03860cb80e1849e03860708143923a050e4608143858a050e638814386ae068a042c0a7010b09dc042c1e9010b0a34042c923010b151c042c419010b02140a1cd1f028734940a1c197028732fc0a1cc710287230454940e18646038614680e1848a038611e80e18286038668480e180723472060cd1501830284060cc9f018314a4060c3230183342c060c1e9018305a4060c6c70183165c060c6890183086c060c01b01830a34060c23d01830384060c18f0183248c060c207018310b4060c3e701831cc4060cd1f018311ec060c95501833474060c9f70183110c060c3a101830304326418f9a2a063e191818f8b2e063e050818f8a52063e363818f8d12063e64f818f9936063e251818f9a3e063e0c78219836a08666888219852608660d782199a3a08660618d08831f34440c7c2691a11028619180a19a1602860f480a182d202862cb80a18436028614680a1802e028611e80a18d8e028607080a1852e028645580a1831e02860cb80a1812a028668f80a1835602860df80a188320286050821984320a66525810a852f33e414bcd11052f308465f4295836a0a560b6829588f6061a046cd11011b3454046c5d3011b02340de429384da3422147cc7d1971082e0d6820a851330cc69241759a2e05a2054c0a902e90a0e247817483bf2b540ba413d827a05d204ac09502e905460a8817482fb05f40ef42818e7a05d20a4c14902e906160c2817482ab05540ba4113822605d20b3c16702e903b642081748007000c076427f896e05d2061c0c302e904ce099817481ab000c06a40b7800602da06fc17d01bf037c0ba4039807205d206ec17501bb05f406e412d82ea04b60be812c81cf05d4073c17d01cd051e0a3817481ef03dc0ba4131826205d213ec9bf02e909ee384817484f305f45a7427582fa2dea138c6ad02e906760ce817484df2a1c0ba426d8cb205d2135ca6902e909a60018a5484cf18c40ba4265940205d2131c97d02e90966001899484af25fc0ba407980f205d212ac0030ea1094e4518174849f196c0ba424d892205d2125c66502e909262ef81748483000c281423f891e05d211dc00308e108ae21c8174844710ec0ba42218e4e05d2106cb0f02e907e6001879083ef0fcc0ba41f380061de20edc73502e906b6588817483532be40ba41a795fe05d20cbcb1302e9063e5848174831b1cbc0ba417b8ef605d20b6c82702e9057e3f9817482a71fb40ba413f8fde05d2093c82502e9046e40b8174822f1d840ba41118eee05d207fc77502e9027e3f28174812f1f5c0ba408f8fce05d2046c7e302e902063e9817480df000c295406580061d3a01acd11006b00d4032403f82ea00fe0b68d08806b342c01ac08f006b345401ac03f006b057c01ac03500df01bc040c08d02a501be0ba806f807e01be012806f82be01be01a806f80fa01be68f806f81a601be248806f812e01be689806f88f601be0e0806f811e01be68a806f8dae01be203806f9a1201be03780819a4a020615d80818c3602062648081898a0206688808183ee02063c18081891e020616180818e2a0206436808190f202065a5808183e602060fc80818a6a020607f8081911e02065268081834e0206093809e80df00fc037c02500df057c037c03500df023c037cd1500df33f4037c11110ad00de0bc8cba806b05d401ac097006b344c01ac47b006b070401ac08f006b00fc01ac6d7006b009401ac15f006b101401ac765006b0ea401ac2ff006b1c8c01acd25006b076c01ac06f006b22ac01ac919006b26dc01ac50d006b342401ac175006b349401acce5006b32ec01acbcd006b347401ac1db006b2c4401ac8ab006b149c01acd11006b345401ac117006b1e3401ac483006b134c01acb89006b23d401ac081006b00d401b411782ea045e692811799ca045e65d811783b6045e58881179a22045e3a681178a62045e49b81178f86045e47a8178812f023c04bcd15012f00fc04bcd11012f24bc3c1408f8dae023e04b808f9a26023e0478d0a812f0c6c04bc13f012f0704685408f82ea023e688808f807e023e0af808f8922023e18d808f8dae023e012808f8382023e23d808f8156023e202808f82f6023e26b808f85fe023e198808f80fa023e054808f859e) (q (ReplayFast.packedGroup 6 0x3e24009cfa900270b9c009d00f00271a34009c12b00272a94009cb270027402c009c62700270374009cb1d00274314009c2eb0027404c009c69700270d6c009c2910027019c009c01300c30d74030c69f00c34324030c6b700c30004030cd1500c34114030c10500c3091c030c0df02c5014613680519a1601460c080519a020146688805181fe014600b8051801e01460288061858a01866108061857201864b28782800f1044003c00704110146688805181fe01460d080519a0201466858051802e01460b68051836a01460288061802a01862088061841201860e6806191420186118806198da01860f080619a4a01860a4806188b20186545806184b601861398061926a01860d3806183e601860ec806182f232fa028c9d500a33444028c0ff00a30684028cd0100a3342c028c01700a305b4028c1b500a322ac028c4a300a31254028c49f00a336d4028c43300a3096c028c06100a30144043cd1d010f3084043c231010f3494043c4210655018613680619a1e01866858061836a0186053806180ea01860618d1c80a303fc028cd1f00a30634028c1f300a300e4028caa900a327d4028cbc500a31fa4028c77300a3071c028cc3b00a3075c028c3d900a3000c079404591560116251804584d2347a01dc17b021d00566858015801e005600a803b923a00ee5d1803b810e00ee030803b836600ee115803b9a4a00ee0da803b9a2200ee68a803b8d6a00ee01d804580c629e200acd11002b343c00ac017002b342c00acc21002b093400ac045002b349400ac6b5002901161188180802b308400ac015008b0714022c5a3008b347c022c24f008b065c022c04500a309a46844045802e011645080459a1601160da804582da01160b58045943601160288d08802b003c00ac03b002b345400aca49002b0054022cc9f008b023c2e9403b8646064200acc21002b003c00ac0ad002b32fc00ac045002b0c8c00ac689002b00ec00ac015100102b600b80ad984202b629480ad8d1202b619180ad83c202b668a80ad82f602b608b80ad98fa02b60c4825c80a303fc028c1a100a301440e540a7856e029e1748136814b3444052c86d014b03fc3a540a199f232ca04fc223024100ce0da803382da00ca04bc4a303fd01e60078079a0f601e64cd8079802601e668a8079848e01e60b480799f6201e600c8079a02601e635780798d3e01e607c80799a3e01e60fb8079a1f601e686780799a3a01e600b8079a3c601e676880799a4a01e62ea8079889a01e63298079812e01e66898079a03601e603c809f98ca027e34b809f928e027e533809f84ea027e565809f87b2027e355809f92ca027e4b5809f92de027e8c1809f823a027e0a3809f889e027e3e0809f83ae027e148809f8f3a027e7b4809f9d6e027e7d3809f81b2027e37f809f813e028612480a19ee2028630780a182fa028638080a18ee6028660980a1a01e02867d180a1943e02868e380a18d1a028659380a1a172028635480a1a016028686380a1954a028631380a1a1ba028686180a18d4a028687980a1a1b2028658e80a18c3e028687780a194b2028685f80a18dca028607486f2812f345404bc0f9012f0d2c04bc2cd012f010404bc09701430f64632408d834e0a3a042cd11010b343c042cd09010b308411f405f81fe3422027c0a5009f3454027c0eb009f0c8c027c3a1009f024c027c03f033500566028014802f003c00bc01702e9011668a8045811a292200bc045002f329c00bcd0b002f32b400bc00f002f005c027c295009f0dd4027cc13009f2cbc025c5610097343c025c23f1a11005e00b804b808a012e656804b9a3e012e025804f9a1e013e11f8d08809b11ec685404b808a012e5e8804b8646012e68a804b8cf6012e343804b8d02012e653804b9a16012e656804b993a012e007804b8ac2012e103804b88f6012e2b0804b9a22012e326804b9206012e3ce804b83ea012e07b804b8242012e34a804b850e012e0ee857a802f011400bcd0b002f32c400bccad002f071400bcd11002f342400bc0ff002f08fc00bc74b002f08b400bc783002f048400bcd0f002f07a400bc7b1002f06d400bc003002f07cc00bc1af002f347400bc6c9002f11ec00bc1ef002f005c025c1590097035c3904017808a005e65680179a22005e684801781fe005e3a5801783d2005e11f8017994e005e68580179a1e005e0e280179962005e1168017836a005e0b6801788f6005e43c80178d92005e0d780179a3a005e1468017850a005e00b804b83da012e090804b993a012e0bc804b8186012e13b804b8946012e069804b880e012e283804b87ca012e0cc804b873e012e11a804b9a2a012e3d7804b843a012e263804b91ea012e1ab804b9206012e4d9804b8196012e692804b8096097a022c045009b3444026c04d009f1d2c027c0ff1a1101366108d10808b3444022c045009b0134027c04f00bf054c02fc09f00bf017c042c1bd010b326c042c0a10ba5017e0b4805f83d2017e026805f8172017e042805f809e017e364805f82be017e022805f99f2017e685805f9a22017e689805f80be029e4b680a79842029e69280a798ea32fa042c681010b19f4142405f9a22017e02f808590c6342202fc5611a1d013e026804f808a013e67c804f9a16013e0b4804f801e013e3ce804f8efe013e524804f86ae) (ReplayFast.packedGroup 6 0x1e00380159a12005613880159a3e00566108015802a00a60a0825680230024008cd130023009c008c023002300b4008c05900233474008c029002314d4008c20f0023343c008cba7002300446844015875a00565d380158572005631e8b2e8023343c008c70b120d0036692800d8baa0036227862a80130024006cd11001b342c006cc21001b0034008cd0f0023015c008c24d0e3d00361368d0880130034004cd110013342c004c00700130164004cd1d00133084004ca310013251c004c0d100133494004cc3b00130044004cd0f0013015c004c015001300e4004cd1f00130124004c1210013114c004c1bd00130024028cd1500a323f4028c1ed00a30984028c22500a31afc028c41900a308e4028ca4300a31644028c10700a303d4028c1a71971012607f8d0880133444004cc2100130344004c0110013343c004c0150013251c004cc3b001328c4004cd250013342c004c1bd00133454004c16f001305a4004c01b00133424004c1930013120c004c00900931afc024c4190093289c024c1b1009317d4024c10b00930574024c5910093159c024c69b00930124028c1b9056500e602c80399a3a00e600380399a2200e6610803981a200e600880399a1e00e600a8039928e00e661d8039946200e66928039832e00e601c805180a2015665980558d66015602a805b83c2016e0de805b8252016e68a805b847a039202ac0ff1a1101466888051978e01462418d088073016401ccd1d0073344401ccc210073034401cc0150073251c01ccc3b0073007401ccbc70073120c684401d832e007600a801d9a220076610801d928e007661e801d9966007665f801d807200762c2801d83aa007604f801c8073003c01cc0b90073076c01cc2630073086c01cc1e10073345401cc15314910076688801d984200760ea801d84a200760b38072802b344400ac0c5002b03fc684401184da3422006cd11001b0034008cd0f00233084126400d84da3422003c059000f3474003c00d000f2e84003cd0b000f0044003c109000f03f4003cd13000f0054003cd0f000f0074003c24d000f001c01ccd010073344401cc0c3007303fc68440079a22001e684800781fe001e0038050803b308468840159a22005600680159a02005668580158022005608480159a26005648e801580c2005602c80159a3a00565d0801585720056610801592ca005612b8d088023004400ac059002b347400acd09002b02c468840119a16004602b801180220056078813880230074008c011002b06d400ac00d002b342c00ac057002b016400acd1d002b340400acba1002b030c00ac137002b0eec00ac1cd002b24fc00ac015007322ac01cc4a30073347c01ccd090073068401cc7e900710076008801d836a0076006801d9a020076685801d80ae007602c801d9a3a00765d0801d9a2600760fe801d826e00761dd801d98ce00761d6801d85de0076176801d86ae0076030801d889200760cd801d81263442008c00d00233404008c05900233474008cba10023004400ecd13003b07f400ecd11003b308400ec2b9003b1e0c00ec3ad0281004600680119a02004602c80119a3a00465d080118186001e68080079742001e00780078f3a001e6888007800e004600a8011808a3422006cd01001b3444006c059001b3474006c00d002302c4684400d801a00466928011803a004630d8011804e004601580118046004601680119a1600462a480118022015601a805580ae01560fe805593e601563ce8055895a015615b8055807e01564b3819a803b344400ec011003b005c00ecd0b003b016400ecd1d003b00b400ec029003b009c00ec023003b344c00ec01d00ab00d402ac05700ab27cc02ac79d00ab292402ac03f00ab345402acba100ab052c02acc2100ab347c02ac78300ab093402ac0ad00ab259402ac2b700ab156c02acc6f00ab07c402acabf00ab163405a401d9a160076687801d93e60076558801d803a01561ab80559a2a015618d80aa8023342c008c47b00230034008cd2500233444008c1b50023034c008c0fd0023005c008cd0b002306d4008c16d00233444008c0fb0023347c008cc2100f90036688800d80b2003668e800d9a16003623d800d819600360da800d82da0036069800d82120036008800d801a0156689805580aa016e687805b8ac208a202accf100ab342c02ac47b00ab04d402ac0f100ab247402acba500ab016c02ac05501bb0cfc06eca0b01bb10b406ec41901bb18e460d40d39a16034e02c80d39a3a034e09b80d380ae07ea065ccf10197342c065cd11019700b4065c0270197008c065c02b0197032c069c9f301a71e74069c5ab01a7343c069c35701a7344c069c05701a71524069c1fd01a700fc069c2b701a70bd4069c0930335032e67880cb9a16032e01a80cb9a1e032e48e80cb81c6032e4f780cb9a2a032e1ab80cb863602aa027c58b009d029e61080a7832e029e14380a080b3342c02cc059014f029c065cd0f019715940564097836a025e0b6809681873444061cc210187114c061c2b301870484061c21501872284061c17902e5030617a80c185de03063c480c1846604da05fc0ff1a1102b611380ad83d202b601f80c4814f09b4684408f9a0223fa043c279002501863d08061801627ba009c12d002722f4009c2f9002709d4009cf710027)))) (q (q (ReplayFast.packedGroup 6 0x11e69280478696011e06680fa8077344401dc0ff0077048401dc7bb0077149c0e5403585063422012c419004b17d4012c5b7004b01b4012c24d004b1edc012c21b004b2934012cd1d004b0224012c1ab1255002e013800b9a2a002e18d800b9086002e013800b9a2a002e685800b8382002e36c800b8636002e1c2800b866a002e692800b8076002e689800b801600961dd8025809a2a22005c0070017009c005cd150017342c005c1c100171b64005c02300170c6c005c38500170ccc005c0d10017002c012c413004b10ac012c053004b0934042400b9a16002e0e0800b8db2002e011800b804e002e68a800b8636002e1c2800b806a002e023800b9a3e002e099800b81a2002e015800b955e002e01d800b9a26002e05e800b8be2002e059800b8172002e024800b80ca002e0c9800b801600964f0802594160096012804b8782012e688804b8c6a3422024cd09009303fc68840478db2011e68580478382011e06880478056011e0038047804e011e68a8047866a011e69280478662011e199804785fe011e01180478076011e68980478636011e20c8047817a011e2f880478bea011e2b380478166011e684804783a2011e05c8047911e011e03580478b76011e284804782da011e0c9804784aa011e088882e806b001c01ac027006b345401acd0b006b070401ac6d9006b008c01ac31b006b0e1401ac335006b349401ac331006b0ccc01ac2ff006b00ec01acd13006b034401ac27b006b149c01ac0a9006b05ac01acd1f006b32cc01ac6db006b102c01ac035008f08c4023cc0d00c100d601a8047808e343a01dc6d9019d00ce35b80338dfe00ce4d890c6805b090c179402b832e00ae68f802b83be00ae20c802b947a00ae2b385f0804f342c013c02b004f345c013c02d004f00d4013cd0f004f1b64013cd11004f0704013c765004f0bfc013c033004f1e0c013c17b004f00ec013ccb9004f32cc013c84d004f344c013c027055900ee015803b9a2e00ee09e802c806700ac019cd1700671b64019c02d00670704019c76500673444019c92f0067344c019c13d109900b6685802d9a2200b6015802d806600b6016803b90ae00ee692803b806e00ee689803b925e00ee3c1803b81fe342201bcd17006f07041d440339a2200ce08b821e805b065c016cd1f005b06b4016c02b005b345c016c6d9005b0234016c25d005b00b4019c0d100671064019c5f10067159c10a402d832e00b668f802d8db200b6109802d9a3a00b60c28d0a80570234015c02d005700cc015c02b006f065c01bc1ad006f04fc01bcd1f006f1d2c01bc21f006f07a401bc25d009100ae685802b806e00ae689802b921600ae80e802b805a00ae019802b801600ae83d802ba3c600ae0b6802ba30600ae768802b9a2200ae801802b811a00ae011802b9f6200ae8f9802b997200ae659802b955e00ae42b802b838a00ae01d802b8e9600ae3c1802b824200ae10f802b83da00ae4c6802b932e00ae4ce802b80e600ae045802b80c200ae7cd802ba08600ae1ec802b8056012e12e804b84e6012e609804b9a3a012e692804b889e012e1b8804b8d7e012e073804b8f6e3dfa01dc0330077344401dc08d0077088c0154037805a00de01980379a2200de0468037837a00de1118037827e00aa019c033006f08fc6844033806e00ce6858033805a00ce0938033823600ce0da80339a2200ce6878033806a00ce0fa803382a200ce3c18033807200ce2928033833e00ce01d80338d7600ce019804b9a12012e68e804b8906012e5c4804b812a012e65c804b931a012e4cc804b8f42012e0f9804b8dc6012e110804b8dd2012e3e2804b8e8a012e6088cb28077349401dcc750077215c01dccbb00772f3410540398da6032201bcd0b006f344401bcd1f006f065c01bc27b006f32cc01bc1c5006f1b4c01bc955006f347401bc0370073343c01cc24d0073158401cc1f50073342401cc7210073264c01cc1210073087c01cc18d0073035c0f94037838a00de4aa80379a3a00de68f80379a2209c2016cd11005b342c016c08d005b00b401bc197006f06b401bcd1f006f00ec01bc74b006f1e0c01bc121006f087c01bc1e9006f097401bc049006f00e401bc525006f012c01bcd0f006f046401bc035006f347401bc79d006f0f6401bc98d006f0b8401b404b9a16012e047804b9182012e0e0804b83d6012e32782e08093342c024c03f009308fc684403f842a00fe2b3803f9a1e00fe113803f80ea00fe553803f9a3a00fe513803f928e00fe35f82888077344401dc0ff1a1100e60168039832e00e668f8039965e012a016cd11005b32e4016c02d007303fc684402b90ae00ae692802b996600ae0e2802b9a2200ae0158039842a00e655f80398ace00e668e8039831200e621083f8805b07e4016c9990f0500ae557802b996600ae688802b840a00ae0f2802b84c200ae090826e8053064c014c01b0e95009e0f68068804709946844015890a00565728d128023342c008c08302690026106803a800f33e4003cd11000f009c003c02b000f008c003c02d000f342c003c009000f344c003c549000f0044003c007002b343c00ac0ef002b015c00ac2b7002b00fc00ac19b002b024c060400780b2001e68e80078022001e01380078056001e0118007805a001e68580078012001e68980078a92) (ReplayFast.packedGroup 6 0x7e136801f9a2a007e0eb801f9a1e007e191801f902a007e68e801f93ea007e3b9801f885a007e4c9801f817a007e2ab801f8742007e610801e80473444011c161004705c4011c1f70047008c012c2691a11008e36680238016008e68b802382da008e0da80239a22008e01a802382c2008e0b8802383ee008e6848023831a008e013802384da008e0eb80239a1e008e08680239a3a008e53a802393ea1dca005c00b00470ca4011c00f00471b64011c37900470704685400b8046002e688800b8016009201ac03500731b3401cc3c7007300f4688403582c200d60b8803583ee00d601a80399a2e00e601f80398072010605080419842344201fc035007f345c01fc007007f128c01fc5a3007f344401fc03f00830d5c020c04100873454021c34700870d24021c32300871b6c021c40b0087342c021ccf900870d34021c28100873084021c1ff0087141c021cd1d008714e451e40419a2201060148d08807f344401fc03f008300a4684403f806a00fe68b803f9a2200fe2d1803f894600fe0b0803f82e200fe0fb803f82b600fe68a803f9a1600fe684803f984200fe0c6803f81fe00fe013803f84d200fe11d803f8e9600fe3c1803f81da00fe0da803f812e00fe0f4803f859a00fe020803f9a3a00fe10d803f8ca600fe1f4803f9a4a00fe283803f8a72074201acd09006b00d401fc329007f00fc021c2171a1500fe197803f9a2a00fe0148d10806b342401ac035007f0cbc01fcd15007f00a4688403d9842000a01dcc21000500e60b0803982e200e60fb8039807200ee0da803b9a2200ee1348d088073345c01ccd1100732f4401cc1c50073106401cc5f10073159c01cca5b00732f8401ccd0b0073058401cc171007307dc01cc0630073342401cc029007309a401cc0ff0073345401cc16d0073141c01cca0b00730fac01cc3c10073086c01cc1e904d500d601180359a1600d60e080339a2e0dea015c15b0057058412c402982c200a60b8802983ee00a60408027831a009e07f81f2804b338c012cd25004b00dc685400b9842002a011cd11004733e4011cc210015006e00d8023814a342200dcc211a21006604d8019813200664bb8388802b073c037400380060056687801585063422001c00100071584001c0150007008c001c24d0007009c001cd1500070344001c21b0007000c00cc27b0033347c00ccd09003308fc00cc22f0033008c00cc0270033345400cc0d10033002c00ccd170033000400cc0290033342c00cc47b00331b4c00cc1770033017400cc019003701ac00dc407003706d405b40198002006636980198046006605180198016006668b80199a2200663c180198126006601380199a2a0066068801980520066685801988f600660038019911e0066048801983be00662038019837600660218019807a0102001c0230007009c001cd1500070344001c00100073444001c01500071d2c001c01b00071e0c001c1210007342c001c03900072554001c6d300071584001cd1f00073474001c9930007065c001c003003307cc00ccd090033035c0ab40159a22092a009c6bf00270d4403f400d9a260036081800d86920bc2000cd110003092c000c001001b343c006c2831a110006000800d8016003668b800d9a2200363a5800d916e00367c0800d83c600360f4800d8f060036090800d8ace0036801800da3c6003683d800d81a20036768800d9a160036013800d9a2a0036011800d9f6200368f9800d80520036113800d830200368c1800d80ea00368e3800d9a3a0036867800d928e00365c6800d90060036053800d955e003668f800da1fa00360d3800d835a003620c800d802a003649a800d87f20036689800da03a0036692800d8dee003601f800d840200363ef800d8e0e00360a3800d8df6003606c80868003002c000cd1700033444000c00700030344000cd0b0003009c000cd150003008c000cc6d00033194000c0350003343c000c001001b344c006cc3b001b30d4006cd25001b092c006c121001b030c006c0a7001b347c006c65d001b1064006c591001b08e4006c39f00490006688800198da0006000800d92e2003612587828003002c000d07b0003009c000d0450003008c000cfb100033454000c24700030064000d0030003404c000c03500033e04000cd0f00030804000c8bd00033e9c000c60f0003342c000c90b00033b44000c12d00032c9c000d01100031a64000c6ab00030a44000d00b00031a4c000c6a900032a94000c0670003345c000cd1100030854000cc6500030934000c7a500033474000cacb0003051c000c0d9000309e4000c57900030b64000c60900031a94000cb1d0003047c000d0f50003299c000d1830003433c000c0d10003086c000c0b90003184c000c6af00031a7c000c03300030004006cc6d001b478c006d1f3001b4074006c105001b0c0c006c03b001b471c006c00d002704c4009cc310027088c009c3d900271d2c009c12100271e0c009c0b50027000c009c0a7002706d4009c02b002743f4009c6bf0027004c023c6f7008f3424023c707008f21cc59c403b9a2200ee685803b806a00ee687803b849a00ee3d2803b9a3a00ee533803b804e00ee68a803b81a200ee636803b875a00ee10a803b98ca00ee13d803b9a3e00ee684803b81fe00ee3c1803b816a00ee0da803b8076)) (q (ReplayFast.packedGroup 6 0x7613f801d80a60076016828c80230694008c0110201004e68f8013928e004e61d8013850e0072007c49f001f003c009c59700271b34009cd0f00273474009c7b700271084009c565002701d4009c38f0027288c009c0c7002703d4009c16d0971002668780098006002600080098b2e002600c8009803e002600d8009849a002600480138f4a3472004c00100133444004c74b0013165c004cd1500130c8c004c7b100131b34004c0170013347c004c23b00130024009c10d0025005e36680178832005e38e80178a72299a009c001002733e4009c74b0027165c009cd1500270c8c009c7b100271e0c009c6cd0027347c009c23b0027004c00bc1df03e5004e00080139a22004e4a380139a2a004e19180138126004e2cb8013a006004e3668013800e004e07c801384a6004e00b80139a4a004e32980138176004e28a8013846e004e121801386ae004e1a580138026008603080219a26008660b80219552008661e8078802f28c400b40099596002200dccf90037000c00dc0010037344400dc01f00371d2c00dc5970037343c00dc6cd0037008400dcd1500370c8c00dc7b100370eec00dc4770037347400dca2500371e0c00dc1210037093400dca3d0037065400dc01b00470814011cc6b0047159c011c53900471ce4011c413004710ac011cd1f0047008c012cc3d004b0a1c08940238126008e0038023844e008e0a78023801a008e092802380a6147a010c00100430eec010c47700433474010ca250043343c010c24d0043002c010c21f0043344c010c005004333e4010c1e7004331ac010c567004301dc010c53900431ce4010c42d00433424010cd1f004327d4010c19d10d5007e688826e803728f400dc4771135006668880198032006e07f8d088033000c00cc00100330064684400199f2000200cc1bf003306ac00cc1c1003306d400cc0030033343c00cc00700331b3400ccd110033036c00cc0450033093400cc783003333e400cc79d0033006400dc165003706f400dc1e10037349400dcd1500370a3400dc1830037035400dc17f1a3d006668880198f12006604980199a1e006612680199a2600663d280199a3a00664a38019875a006628f8019824600661138019834a0066108802e802f344c00bcc33002f001412e4003802e000e00180199a2e006600c801b8382342a00cc0170033000c00ccd1700331b4c00ccd11003300ec00cca770033314400ccce30033349400cc4cb003300cc00cc3a90033070c00cc0150033115c00cc4e50033344c00cc13b003325a400cc7950033099c11140178032005e00b84da8033342c00cc1c10033005c68b40159842005668b801585761d92001c0031a21002e03d8d10800b342c002c0050017008c005c0170017345c005c32910b1001600580059a3e001601180058b4600166888005800a005601380159a2e005600380159a16005600d8015802a00660da8019812e00666da801988ee006620a80199a12006613680199a1e006603a8019826e006609780198022006639480198032007e1c3801f828a007e15b801f9842093200ac00b002b344400ac01f002b008c00ac025002b009c00acd17002b342c00ac01b002b0054010c79d004327cc010c3570043343c010c075004302fc010c09d0043026c010c04f0043069c01540159a2e005668580159a3e00560148015802a00860108035835200d668f8035806a00de68480379a2a00de040824080531b3404b401b804e006e68b801b9a16006e688801b8016006e68f801b8046006e68e801b803600a60148037836a00de20c80378d9a00de0c380378a72018a014c0230053002c014cd1f0053006c014c01f0053009c014cd1700530094014cd110053168c014c01500530dd4014c02100532474014cd0f005300a401bc21b006f308412640299a2a00a66888029984200a600d8029801600a668f8029883200a601180299a2200a601380299a2e00a601280298efe00a669280298d6a00a63ce8029935a00a6685802986ea00a600f8029802a00a60108029923a00a668780299a3a00a65d0802986ae00a625180298a4200a61018029849a00a60578029834a00a61378029824628e2010cd170043347c010c4a30043342c010c0070043168c010c739004300d4010c41900431b34010c56700433454010c10b004317d4010c3f100431dfc010c06b00433494010cc21004316dc010ca3d00431c74010c09100430084014c28b0053062c02f401b9a3a006e688801b804e006e68b801b804a006e00f801b8016006e68f801b8046006e0b6801b95a2006e00a801b8052006e68a801b803600d619180358b4600d639c8035883200d63668928803705b400dc1a900372a0400dcb510037006c6844029804e00a668b802982da00a60d48029810200a61208d08804f008c013c329004f003c013cd0b004f070436f40158172005602f8014804b338c012c023004b0f1c012cd25004b33e4012cd17004b0ca4012c33d0701008e68880238006008e01d802399c6008e6928023806e342a001cc21000733e4001401f82aa342200ac01500c9006e0e982408017006c005c01f0017002c011cd17004733e4011c00300473084688401f8046007e01a801f9a12007e366801f9a22007e2cb801f82c2007e0b8801f83ee007e0c6801f8052007e07f801f804e) (q (ReplayFast.packedGroup 3 0x342c000cd0f0003000c000c001000b1b34002c24d000b165c002c019000b007c002c01b000b001c002c00b000b087c002cd13000b0014004ccf900131e94004cd1d0013251c004c01700130f64004cd1f00130674004cc6500130974004c567001301dc004c1b70013264c01840078036001e00180078002001e6888007803e001e3c180078126001e3a580078242001e2cb80078032001e6878007849a001e3668007800e002668a8009864600263d8800999f20026004800d80e2003624f800d801e00364a3800d802e00361d6800d9a3e003611d800d8a0e0036209800d88560036009800d9a260036008800d801a) (ReplayFast.packedGroup 2 0x1a22000661080018002000e1418d0880030004001cd170007000c002c6cf000b053468540038002000e68580039a22000e00180059a4a001668b8005807600161e380058382001600a826e8007338c01d40018002000e6108d108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000110000000100000000020002000000000111200000000010 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000110000000100000000020002000000000111200000000010 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000110000000100000000020002000000000111200000000010 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [4, 45, 48, 52, 56, 97, 113, 152, 184, 188, 249, 253] 0x2200000000000000110000000100000000020002000000000111200000000010 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 2 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 1) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 1 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
