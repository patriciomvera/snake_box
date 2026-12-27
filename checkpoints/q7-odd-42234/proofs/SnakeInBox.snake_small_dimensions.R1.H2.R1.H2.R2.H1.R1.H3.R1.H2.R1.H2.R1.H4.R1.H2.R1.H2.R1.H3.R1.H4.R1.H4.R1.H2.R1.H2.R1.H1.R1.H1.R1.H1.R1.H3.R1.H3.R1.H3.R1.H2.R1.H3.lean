import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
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
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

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
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11275378728) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 7315529805) (lf 68727060930637)) (node (node (lf 1450129) (lf 14228267092) (lf 1450129) (lf 1450129)) (lf 3691405331) (lf 14899789974) (lf 132507192074417)) (node (node (lf 102815008776339) (lf 131953610063926) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 69825364451407) (lf 141304358969569)) (node (lf 15235113123) (lf 15235326147) (lf 1062977070778040484) (lf 3227973))) (node (node (node (lf 565253) (lf 16107217008) (lf 565253) (lf 565253)) (lf 7315365933) (lf 6376005711) (lf 132507057823917)) (node (node (lf 83417800140907063963435012) (lf 17046683665) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 121510733373595) (lf 679987)) (node (node (lf 14832345243) (lf 125358553464916) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 140202699612319) (lf 3260675)) (node (lf 99517413531813) (lf 14295867589) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 368645) (lf 12482723847) (lf 368645) (lf 368645)) (lf 3154468903) (lf 1712209) (lf 69826572574767)) (node (node (lf 100615582834835) (lf 98967321215016) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 68725987057749) (lf 1711436586065690716)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (lf 1135011022429847708) (lf 1153045214564843680) (lf 3244303)) (node (lf 88859811084653856798556166) (lf 14027382981) (lf 16712016103) (lf 3375473))) (node (node (node (lf 385055) (lf 16643981319) (lf 385055) (lf 385055)) (lf 7583703085) (lf 1744981) (lf 140203773485231)) (node (node (lf 84122707067016) (lf 119858847760436) (lf 84122707067016) (lf 84122707067016)) (lf 8120606745) (lf 139103322218709) (lf 1720444884832075838)) (node (node (lf 1008894837687255184) (lf 16108044400) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 140200551866527) (lf 8634112179769926238370) (lf 3244331)) (node (lf 1384489) (lf 113813212455107) (lf 130307900334283) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 12214902838) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 14832738507) (lf 13429734148748914294828)) (node (node (lf 3422773267) (lf 15033573472) (lf 3422773267) (lf 3422773267)) (lf 12282405043) (lf 8120868889) (lf 141303419347121)) (node (node (lf 837756402579759250) (lf 116560715481146) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221082) (lf 123710025195727) (lf 141304224686305)) (node (lf 55528894275619) (lf 1017924579749298371) (lf 1892455) (lf 3162443))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 6375989319) (lf 139104127590573)) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (lf 103366241173668) (lf 999920078253801626) (lf 2039929)) (node (node (lf 12684861589) (lf 136353669906516) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 1843297) (lf 3449251)) (node (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 66527500755045) (lf 3490145))) (node (node (node (lf 1286289) (lf 14630469639) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 12396716465226540220432) (lf 140203907735787)) (node (node (lf 12282175639) (lf 119858042454056) (lf 12282175639) (lf 12282175639)) (lf 8120623157) (lf 68725718556701) (lf 1711436585126035516)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 8523341883) (lf 6778806339) (lf 3178773)) (node (lf 100617059377319) (lf 14027382921) (lf 132506789388457) (lf 3482023))) (node (node (node (lf 1695889) (lf 17046683655) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 121510330671253) (lf 9372026984762366017710)) (node (node (lf 50029859676187) (lf 15704948788) (lf 50029859676187) (lf 50029859676187)) (lf 8120508441) (lf 139103053717709) (lf 141304358887647)) (node (node (lf 3422855203) (lf 136355548954736) (lf 3422855203) (lf 3422855203)) (lf 1144019321196298414) (lf 13134550210374361710628) (lf 3424565)) (node (lf 3288670245) (lf 129206375243971) (lf 131407411962027) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 15033171973) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 15906513101) (lf 132507057873069)) (node (node (lf 12013707411) (lf 15436226662) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 51133398278171) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 17114603743) (lf 1157564759124345056)) (node (lf 88253503491431971867082756) (lf 11953868503918561476612) (lf 13208364209916567142438) (lf 3178833))) (node (node (node (lf 1237127) (lf 10200743943) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 53332555817045) (lf 2040040)) (node (node (lf 1302559) (lf 125358956118106) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 6510223393) (lf 3178765)) (node (lf 1368103) (lf 1630403) (lf 66528037642341) (lf 3424613))) (node (node (node (lf 1417349) (lf 15301640199) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 16174948557) (lf 132507192058063)) (node (node (lf 12282224791) (lf 15704850472) (lf 12282224791) (lf 12282224791)) (lf 3691323417) (lf 139103322218715) (lf 139104127525053)) (node (node (lf 8191210140627843104918) (lf 131956697071716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705591) (lf 15772459235) (lf 3195163)) (node (lf 127005338427555) (lf 15637979273) (lf 16712081641) (lf 3473779))) (node (node (node (lf 1433759) (lf 11274616849) (lf 1433759) (lf 1433759)) (lf 1080961229026328720) (lf 14295793812) (lf 1974385)) (node (node (lf 50031738707987) (lf 139650057355316) (lf 50031738707987) (lf 50031738707987)) (lf 94905178124558541550600218) (lf 9298154428528259072156) (lf 140754603065566)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 1441185969645944864) (lf 128108474425509) (lf 3391803)) (node (lf 792726454291169416) (lf 129207314800843) (lf 1071986469458690218) (lf 3441023)))) (node (node (node (node (lf 1597603) (lf 15435874309) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 801725406134829203) (lf 16643981329) (lf 801725406134829203) (lf 801725406134829203)) (lf 12550824083) (lf 104576584825608357357895706) (lf 1007715)) (node (node (lf 6241624093) (lf 138550948364346) (lf 6241624093) (lf 6241624093)) (lf 8389107771) (lf 14967070927) (lf 3187075)) (node (lf 125905424130211) (lf 15369543875) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 6198790635083801870468) (lf 12080021511) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 14966972615) (lf 69826572574823)) (node (node (lf 6641530511650192507012) (lf 131951596797976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642742935) (lf 68725718605909) (lf 8523833435)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (lf 139100905971869) (lf 141302345490641) (lf 3293453)) (node (lf 56628003266595) (lf 1892551) (lf 15638257893) (lf 3424615))) (node (node (node (lf 918828892453732484) (lf 1916935) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 5704933443) (lf 140203773485287)) (node (node (lf 88520954912905) (lf 139649252048936) (lf 88520954912905) (lf 88520954912905)) (lf 434201) (lf 121510733455517) (lf 139104060407996)) (node (node (lf 123705863938201) (lf 15705358438) (lf 123705863938201) (lf 123705863938201)) (lf 105015911309487) (lf 15504007363) (lf 3309861)) (node (lf 8486285992611741450374) (lf 127557309087880) (lf 9150666052579048063144) (lf 3187075))) (node (node (node (lf 401425) (lf 12214255633) (lf 401425) (lf 401425)) (lf 3959857203) (lf 1818822) (lf 13577312605488510992432)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 69825498701915) (lf 141304359002361)) (node (lf 11476983971) (lf 5033746499) (lf 130307766132901) (lf 3375425)) (node (lf 1044931881915957384) (lf 5436448843) (lf 1941613) (lf 1187973))))) (node (node (node (node (node (lf 548883) (lf 12080021509) (lf 548883) (lf 548883)) (lf 129204361732267) (lf 6241755205) (lf 68727060930605)) (node (node (lf 1712273) (lf 14630469649) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 14899789974) (lf 141303419363537)) (node (node (lf 120407194820755) (lf 136351656640566) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 69825364451359) (lf 141304358904033)) (node (lf 8338730055520019054755) (lf 13624729795) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 1122437) (lf 16643981317) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 7449747535) (lf 139104396091597)) (node (node (lf 83418980732527781374738436) (lf 17046839422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996995749) (lf 122610245001371) (lf 1666398938913718322)) (node (node (lf 10805813397) (lf 126458065109076) (lf 10805813397) (lf 10805813397)) (lf 8389107765) (lf 17114587343) (lf 3293443)) (node (lf 125905692598437) (lf 15369609413) (lf 1071983720075411622) (lf 3277151))) (node (node (node (lf 368669) (lf 12483354682) (lf 368669) (lf 368669)) (lf 4228243495) (lf 62128917192783) (lf 69826438291535)) (node (node (lf 10268893331) (lf 100066832859176) (lf 10268893331) (lf 10268893331)) (lf 855784546461073558) (lf 68725987057741) (lf 1711436586065690684)) (node (node (lf 14966595743) (lf 15705309280) (lf 14966595743) (lf 14966595743)) (lf 1135011022027194524) (lf 1153045214430625952) (lf 3260687)) (node (lf 96218610196643) (lf 15637995717) (lf 136904835915945) (lf 3408241))) (node (node (node (lf 9961593105864873607174) (lf 16644104312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7583703081) (lf 51132995624981) (lf 140203773452495)) (node (node (lf 87971199107208) (lf 123157382692916) (lf 87971199107208) (lf 87971199107208)) (lf 335897) (lf 123709890928797) (lf 1720444884831944766)) (node (node (lf 1335331) (lf 16644915320) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 1876069) (lf 3309867)) (node (lf 26940786663461) (lf 120410416455883) (lf 130307900334251) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 12483338298) (lf 1335429) (lf 1335429)) (lf 102816082649251) (lf 15906480331) (lf 132507057873125)) (node (node (lf 5570256915) (lf 15301640209) (lf 5570256915) (lf 5570256915)) (lf 12550840499) (lf 8120967193) (lf 141303419314385)) (node (node (lf 981871590655615122) (lf 119859250413626) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 140202833862875) (lf 141303956250849)) (node (lf 55528357437477) (lf 1613893) (lf 13208364209916567371846) (lf 3195211))) (node (node (node (lf 319495) (lf 17046741118) (lf 319495) (lf 319495)) (lf 11879686309) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173652) (lf 120960977551514) (lf 17181909224)) (node (node (lf 14832345237) (lf 138552693194836) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 53332690051153) (lf 3482023)) (node (lf 8412490009117514285188) (lf 1630279) (lf 57731273498665) (lf 3514795))) (node (node (node (lf 1417361) (lf 14630838362) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 15101206735) (lf 132507192090831)) (node (node (lf 100615985488019) (lf 123156577386536) (lf 100615985488019) (lf 100615985488019)) (lf 450601) (lf 105180088500219139439820828) (lf 141304224653533)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 8523341879) (lf 6778806307) (lf 3227925)) (node (lf 127005338443943) (lf 15637995657) (lf 16712016101) (lf 3359091))) (node (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 14765695172) (lf 8855513644349823500462)) (node (node (lf 32437539397651) (lf 131953475846196) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 139103053717661) (lf 141304358887615)) (node (node (lf 2886000675) (lf 138554572243056) (lf 2886000675) (lf 2886000675)) (lf 1144019321196298398) (lf 13134568226422339960868) (lf 3408183)) (node (lf 92919941079177) (lf 129207314784459) (lf 131407411765419) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 15033475168) (lf 1597575) (lf 1597575)) (lf 837765199746654370) (lf 14832738501) (lf 139104127639781)) (node (node (lf 10403111059) (lf 1917073) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 52232909905947) (lf 9445818464107209818288)) (node (node (lf 1946378261) (lf 15704997946) (lf 1946378261) (lf 1946378261)) (lf 4094124085) (lf 15101321375) (lf 1157564758855909600)) (node (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 128108608643271) (lf 3211601))) (node (node (node (lf 1368199) (lf 10201653272) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 117108525703317) (lf 125354526933016) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 68725987057755) (lf 8523849851)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 12986944728738600452128) (lf 3195149)) (node (lf 56627600613411) (lf 15503777987) (lf 62129454227497) (lf 3457381))) (node (node (node (lf 1417373) (lf 15301927012) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 16175079633) (lf 132507192058031)) (node (node (lf 6715326495144419672198) (lf 131952670539816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8120623145) (lf 123709890977949) (lf 140754468831452)) (node (node (lf 6509830175) (lf 136354743648356) (lf 6509830175) (lf 6509830175)) (lf 69823216705583) (lf 15369789635) (lf 3277083)) (node (lf 127005875298467) (lf 127557309087940) (lf 136905372803241) (lf 3506547))) (node (node (node (lf 1695903) (lf 11275477032) (lf 1695903) (lf 1695903)) (lf 1080961229026295952) (lf 120960574849172) (lf 62129856946257)) (node (node (lf 10404224882845128286226) (lf 102266795671606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124557991190806554) (lf 9298167940976408625308) (lf 140754603065534)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 4765294659) (lf 130307497681093) (lf 3440955)) (node (lf 1044931881915957412) (lf 129207314768067) (lf 1071986469458493610) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 15436128358) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 1695823) (lf 139104127639725)) (node (node (lf 1220629) (lf 16644186232) (lf 1220629) (lf 1220629)) (lf 6863008549520194945170) (lf 104576584816600607743361050) (lf 1007667)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 17114587355) (lf 3195139)) (node (lf 99517413499043) (lf 117111747289283) (lf 1071984270166999238) (lf 3359067))) (node (node (node (lf 237585) (lf 12080701492) (lf 237585) (lf 237585)) (lf 3288719399) (lf 16040714439) (lf 62129856897103)) (node (node (lf 7822122132367603810436) (lf 136349643374616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465887019174) (lf 51133398294557) (lf 8523833403)) (node (node (lf 6375858207) (lf 138553095848026) (lf 6375858207) (lf 6375858207)) (lf 851282596235411612) (lf 1153045214564942032) (lf 3326221)) (node (lf 56628540137507) (lf 13893165251) (lf 128108608659625) (lf 3457383))) (node (node (node (lf 253969) (lf 1917063) (lf 253969) (lf 253969)) (lf 16040583343) (lf 5704933395) (lf 131407411994831)) (node (node (lf 720660063086346376) (lf 100067638165556) (lf 720660063086346376) (lf 720660063086346376)) (lf 991285) (lf 139103053766861) (lf 1153060608667254972)) (node (node (lf 725166411895472272) (lf 131956831289446) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911309471) (lf 15504007331) (lf 3227943)) (node (lf 8486322021408760414342) (lf 127557309071496) (lf 131407546245347) (lf 3219847))) (node (node (node (lf 663569) (lf 12215001142) (lf 663569) (lf 663569)) (lf 3557187603) (lf 14899789974) (lf 13577312605488242360368)) (node (node (lf 102814874558611) (lf 125356540198966) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 53332690034719) (lf 141304359002353)) (node (lf 12013854883) (lf 5570617411) (lf 128108474179749) (lf 3522881)) (node (lf 1044931881915941000) (lf 5167996997) (lf 68727060930661) (lf 10200743941))))) (node (node (node (node (node (lf 548899) (lf 12080685108) (lf 548899) (lf 548899)) (lf 102815948431523) (lf 14027432139) (lf 68726792429645)) (node (node (lf 1204243) (lf 14630920282) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 8120967253) (lf 141303419347177)) (node (node (lf 120409073901723) (lf 138550679928886) (lf 120409073901723) (lf 120409073901723)) (lf 102816351084699) (lf 12913288357932668928030) (lf 141304224751857)) (node (lf 1351717) (lf 15235342531) (lf 1062975421309026468) (lf 3227975))) (node (node (node (lf 1220741) (lf 16644087928) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 5302214727) (lf 139104396091565)) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 122060556427466) (lf 1859763)) (node (node (lf 12684894365) (lf 15705210964) (lf 12684894365) (lf 12684894365)) (lf 8389107757) (lf 17114587295) (lf 3326211)) (node (lf 125906229469349) (lf 15369674949) (lf 1908841) (lf 3318163))) (node (node (node (lf 630829) (lf 14227767303) (lf 630829) (lf 630829)) (lf 7449468967) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 100615985504407) (lf 102265856147496) (lf 100615985504407) (lf 100615985504407)) (lf 450613) (lf 68725987057693) (lf 1711436586065559612)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 1859683) (lf 3293455)) (node (lf 100616656707747) (lf 13356277897) (lf 15638257833) (lf 3441009))) (node (node (node (lf 1302673) (lf 16912449543) (lf 1302673) (lf 1302673)) (lf 91882494582086001678942224) (lf 6241820741) (lf 140203773452463)) (node (node (lf 87971199090824) (lf 125356405981236) (lf 87971199090824) (lf 87971199090824)) (lf 991273) (lf 139103322218701) (lf 1720444884026638398)) (node (node (lf 2617548835) (lf 16913350780) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 13134568226422340206660) (lf 3178801)) (node (lf 2751782949) (lf 129206509478091) (lf 130307900137643) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 14228168788) (lf 1597573) (lf 1597573)) (lf 129204361715875) (lf 14027432133) (lf 139104396091627)) (node (node (lf 10134659219) (lf 15302008932) (lf 10134659219) (lf 10134659219)) (lf 12148170915) (lf 1794139) (lf 141303419314353)) (node (node (lf 981886983952629915) (lf 123157785346106) (lf 981886983952629915) (lf 981886983952629915)) (lf 846779546229620890) (lf 123710025195679) (lf 1157564759124410608)) (node (lf 55528894308389) (lf 55531042021443) (lf 13208364209916567371814) (lf 3244363))) (node (node (node (lf 581639) (lf 139271) (lf 581639) (lf 581639)) (lf 12685025453) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 99517749035156) (lf 122060489179290) (lf 17181909224)) (node (node (lf 14832607389) (lf 139652204838996) (lf 14832607389) (lf 14832607389)) (lf 103916399665325) (lf 6510338129) (lf 3547567)) (node (lf 8412526037914533249156) (lf 56630151012419) (lf 66528037642343) (lf 3375461))) (node (node (node (lf 1679505) (lf 15033171975) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 16174948559) (lf 132507192090799)) (node (node (lf 10671546515) (lf 125355600674856) (lf 10671546515) (lf 10671546515)) (lf 450585) (lf 123709890978005) (lf 141304224653501)) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 6913024035) (lf 3277077)) (node (lf 127005875314855) (lf 15638077637) (lf 136904835899561) (lf 3391859))) (node (node (node (lf 1433735) (lf 10200743953) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 120960574849172) (lf 9372026984762365821102)) (node (node (lf 50031738724379) (lf 136351522422836) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665770) (lf 8265136760400524181660) (lf 141304358756543)) (node (node (lf 3422871587) (lf 139654083887216) (lf 3422871587) (lf 3422871587)) (lf 1144019321196232862) (lf 130307766132963) (lf 3424567)) (node (lf 128104447402149) (lf 120410416439491) (lf 129207851638955) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 15301640197) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 15906480325) (lf 130307900350669)) (node (node (lf 12013723795) (lf 16107044881) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 104576584825608357357961290) (lf 9445818464106941382832)) (node (node (lf 4093878299) (lf 131953878499386) (lf 4093878299) (lf 4093878299)) (lf 4094124077) (lf 140202833862863) (lf 1157563659344281824)) (node (lf 95119098552483) (lf 13758931139) (lf 128108608643239) (lf 3244369))) (node (node (node (lf 1630343) (lf 11274616839) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579116744491030) (lf 53332555816989) (lf 8389615707)) (node (node (lf 6375612447) (lf 15705260122) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 123710025212113) (lf 3244301)) (node (lf 56628003282983) (lf 1695943) (lf 132506789404901) (lf 3359079))) (node (node (node (lf 1679517) (lf 15435874311) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 8855446076609906966672) (lf 140203907735759)) (node (node (lf 204821) (lf 136350717116456) (lf 204821) (lf 204821)) (lf 8120623129) (lf 121510733455565) (lf 140754468831420)) (node (node (lf 6509830173) (lf 138553766936676) (lf 6509830173) (lf 6509830173)) (lf 69823216705567) (lf 15369789603) (lf 3178789)) (node (lf 127005875364007) (lf 114362498449544) (lf 16175145129) (lf 3252619))) (node (node (node (lf 1695919) (lf 12080021521) (lf 1695919) (lf 1695919)) (lf 1080961228892078224) (lf 120960574849172) (lf 62129856946225)) (node (node (lf 10404368998033204142098) (lf 116560447045686) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559979) (lf 1826911) (lf 140754602934462)) (node (lf 12013838499) (lf 5033730115) (lf 130307497681061) (lf 3522875)) (node (lf 8560081976655523119240) (lf 981897982156300482) (lf 1062978719843958954) (lf 3506559)))) (node (node (node (node (lf 172037) (lf 1917061) (lf 172037) (lf 172037)) (lf 3288703013) (lf 5436465227) (lf 139104396091621)) (node (node (lf 46732801122323) (lf 16912449553) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 122610379350219) (lf 811091)) (node (node (lf 10537361557) (lf 119860995244116) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 14967070879) (lf 3219847)) (node (lf 125905692565667) (lf 125907840311491) (lf 1071984270166999206) (lf 3391835))) (node (node (node (lf 368657) (lf 12214255623) (lf 368657) (lf 368657)) (lf 4228259887) (lf 16040845519) (lf 62129856897071)) (node (node (lf 7822230220957683957892) (lf 138548666662936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465887019158) (lf 68725718605901) (lf 8255135803)) (node (node (lf 10805829787) (lf 139652607492186) (lf 10805829787) (lf 10805829787)) (lf 1135011022429913260) (lf 1013431976714698912) (lf 3162383)) (node (lf 56628540203047) (lf 15503777987) (lf 16175145191) (lf 3309933))) (node (node (node (lf 385041) (lf 16107044871) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 6107586627) (lf 131407411994799)) (node (node (lf 720660063086346376) (lf 102266661453876) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557105689) (lf 139103053766813) (lf 2089087)) (node (node (lf 1008894837821505680) (lf 136354877866086) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 140200551866551) (lf 15772442819) (lf 3309863)) (node (lf 8486322024707362447494) (lf 1663051) (lf 131407546245323) (lf 3375485))) (node (node (node (lf 1187977) (lf 12482723857) (lf 1187977) (lf 1187977)) (lf 3959873587) (lf 1818774) (lf 13577312604388730732592)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 69825498701903) (lf 141304359002337)) (node (lf 15235080355) (lf 13356277955) (lf 130307497435301) (lf 3547567)) (node (lf 1400875) (lf 7315497035) (lf 62129722662989) (lf 10201636888))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255621) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 13758980293) (lf 68726792429613)) (node (node (lf 1812111379) (lf 15033171985) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 6510256153) (lf 141303419347153)) (node (node (lf 120409073868947) (lf 139650191573046) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221098) (lf 15101321435) (lf 141304224751841)) (node (lf 55528357404707) (lf 15235375299) (lf 1062977070777794724) (lf 3342663))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 7449731147) (lf 139104127590605)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 122060556427418) (lf 1851570)) (node (node (lf 14832378013) (lf 131955623329876) (lf 14832378013) (lf 14832378013)) (lf 8389107741) (lf 9371954918371161129118) (lf 3350935)) (node (lf 125906229502117) (lf 125908377247941) (lf 62129454243941) (lf 3375457))) (node (node (node (lf 9887797121271134814212) (lf 14228185172) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 12396644407632502292496) (lf 132507192090855)) (node (node (lf 10671562903) (lf 116559507521576) (lf 10671562903) (lf 10671562903)) (lf 3691421737) (lf 68725718556749) (lf 14020088513050138345532)) (node (node (lf 12819095707) (lf 136354475212896) (lf 12819095707) (lf 12819095707)) (lf 4228341815) (lf 6913040483) (lf 3326223)) (node (lf 127004935774371) (lf 15638077639) (lf 16175145189) (lf 3457393))) (node (node (node (lf 1433745) (lf 16912539772) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 12544200348022960848916) (lf 9372026984762366017742)) (node (node (lf 1269787) (lf 126455917625396) (lf 1269787) (lf 1269787)) (lf 991257) (lf 139103322218653) (lf 14093884496544365527102)) (node (node (lf 2885984291) (lf 17047568510) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 13134568226422340206628) (lf 3277107)) (node (lf 3288670247) (lf 120410282221763) (lf 131407411962059) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 14630821978) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 14832771277) (lf 132507057873101)) (node (node (lf 10403094675) (lf 15435874321) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 52233044189211) (lf 9445818464107210014928)) (node (node (lf 981886983818403986) (lf 125356808634426) (lf 981886983818403986) (lf 981886983818403986)) (lf 855786745484361882) (lf 15101321423) (lf 1157564759124410592)) (node (lf 55528894341157) (lf 55531042086981) (lf 13208337187768711561254) (lf 3342667))) (node (node (node (lf 1122439) (lf 1187975) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 117110136283283) (lf 119856968712216) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 1810525) (lf 2097401)) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665309) (lf 6510338081) (lf 3383707)) (node (lf 8412526040113757855876) (lf 1468216364241534982) (lf 62129454243881) (lf 3391845))) (node (node (node (lf 1286277) (lf 15033491552) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 15101206733) (lf 140203907735783)) (node (node (lf 12282159251) (lf 126455112319016) (lf 12282159251) (lf 12282159251)) (lf 991287) (lf 123709890977997) (lf 141304224522429)) (node (node (lf 14966841503) (lf 15705342052) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 15504023779) (lf 3162395)) (node (lf 100617059360931) (lf 14027366537) (lf 15638241449) (lf 3424627))) (node (node (node (lf 1695879) (lf 10201735192) (lf 1695879) (lf 1695879)) (lf 797232803100295312) (lf 14765695124) (lf 9372026984762097385646)) (node (node (lf 50031738740763) (lf 138550545711156) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 140203773386943)) (node (node (lf 6644129827) (lf 138555109113976) (lf 6644129827) (lf 6644129827)) (lf 1144019320927797406) (lf 128108474425541) (lf 3359035)) (node (lf 128104984289417) (lf 129206509461699) (lf 1071986469458690250) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 15301910628) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 15906611405) (lf 130307900350637)) (node (node (lf 12013756563) (lf 16107315312) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 104576584825608357357961242) (lf 9445818463007429755056)) (node (node (lf 6241361947) (lf 136351925076026) (lf 6241361947) (lf 6241361947)) (lf 4094124061) (lf 140202833862815) (lf 3162371)) (node (lf 99517145063587) (lf 14295802051) (lf 131407143526567) (lf 3342673))) (node (node (node (lf 11342651529) (lf 11275395112) (lf 11342651529) (lf 11342651529)) (lf 8707709976289488486564) (lf 16040714443) (lf 1957999)) (node (node (lf 117110136348821) (lf 15704719384) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841239) (lf 51133398294605) (lf 8389615675)) (node (node (lf 4228112411) (lf 131956025983066) (lf 4228112411) (lf 4228112411)) (lf 139100905971885) (lf 141302345490653) (lf 3260685)) (node (lf 56628540153895) (lf 15503843527) (lf 136904835916005) (lf 3408231))) (node (node (node (lf 1679533) (lf 15436144742) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 6107603027) (lf 140203907735727)) (node (node (lf 84122774184073) (lf 138549740404776) (lf 84122774184073) (lf 84122774184073)) (lf 434217) (lf 139103053766869) (lf 140754468700348)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 15772475619) (lf 3227941)) (node (lf 6715398561535624495238) (lf 127556637982856) (lf 16712016041) (lf 3449251))) (node (node (node (lf 927837191354318982) (lf 12080783412) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 14966907031) (lf 13577312605488510992464)) (node (node (lf 102815008792731) (lf 119858981978166) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 53332690034767) (lf 140203706269886)) (node (lf 15235063971) (lf 5570601027) (lf 130307766132933) (lf 3350935)) (node (lf 1044928033423917192) (lf 1053955576194228418) (lf 1071985919098699946) (lf 3539327)))) (node (node (node (node (lf 303109) (lf 16107044869) (lf 303109) (lf 303109)) (lf 4094009381) (lf 5436465223) (lf 132507057823949)) (node (node (lf 46732801187861) (lf 16912621692) (lf 46732801187861) (lf 46732801187861)) (lf 3557187621) (lf 122610379350171) (lf 811059)) (node (node (lf 12684861595) (lf 123159530176596) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 140202699612367) (lf 3227907)) (node (lf 125906229436579) (lf 125908377182403) (lf 1044962122311188646) (lf 3490139))) (node (node (node (lf 630801) (lf 12214919222) (lf 630801) (lf 630801)) (lf 7449485359) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 1237015) (lf 139648178307096) (lf 1237015) (lf 1237015)) (lf 100617260679318) (lf 68725718605853) (lf 2072701)) (node (node (lf 10805829783) (lf 125359358771296) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913244) (lf 1153045214564941984) (lf 3211535)) (node (lf 88858040197222780681601030) (lf 15503843527) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 647185) (lf 16107233392) (lf 647185) (lf 647185)) (lf 7583703087) (lf 6107586579) (lf 140203773485263)) (node (node (lf 87971199107220) (lf 116560312827956) (lf 87971199107220) (lf 87971199107220)) (lf 8120606761) (lf 123709890928845) (lf 1720444884832075870)) (node (node (lf 1008894837821472912) (lf 138553901154406) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 140200551866543) (lf 15772442787) (lf 3195179)) (node (lf 8486322024707295297670) (lf 1486230763086635074) (lf 131407546245291) (lf 3391869))) (node (node (node (lf 1319057) (lf 12483436602) (lf 1319057) (lf 1319057)) (lf 3691405347) (lf 1622166) (lf 141303419363561)) (node (node (lf 120409073885339) (lf 15704965174) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 69825498701855) (lf 141304358969585)) (node (lf 12013887651) (lf 13624713411) (lf 1062977070778040516) (lf 3195205)) (node (lf 1342097980676988962) (lf 6241787981) (lf 62129722662957) (lf 11274616837))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x280e2fd88149403146c24149ff89661b124fec5470ad127ee14a829300351d6e3ea875a8edf1cbc3b749f9874a0f6a4fbc5b70d5527d630986d493e70ee42cf47858faa1e124f8c289057d27be38586aa93db0ee423f49eb8fda1ed24f4c41300b1279e2a3856693cb1c0435749e38c02180c02349d38812274a4eec43b13b9278610885f693bf191c2fb49dd84b601da4edc6ff0de127662ad801a935b26b44a149d7881612aa4e9c40b0da5274617d84a6939f080418549cb8aaa1a9a4d8c655135f1bec37847bb8f921eea4d6c9b1129626b44d785eb0bda083c1088889109e204c4d9807708660fbc21a84830036025435349b386c2149437b49b1936225244d789ad041e08441048889109e204c35c89b3125e0fcc1f883eb003601dc02c8107053213744db49b1935e26b410782110412222442788130d661ad44a5892f07e60fc41f5801b00ee01644d8810705320d840968308936f0c240a784a6936326bc4d6820f0422222442788130d661ad44a5892f07e6273c00d87b3820e129a395c72b0f6526be4d6820f041222244278813136226bc4a586b30d7225244978105020e03fc03b89a9134601642f784db087a12924d7c9b1135a083c1048889109e204c4db89490d6a24bc082810701fe273c4d789a900b212944e4c4170bdd26de4d689b1060a26dc4e889ad13620c144e485e90d4d27264d688891026048418189a3041e213c2f789a90dee04044e549b193ae26b44db89b1095a24bc35c894b0d6a25244e989c90d961bc24e4c9d7136e26c4256892f0d72252c35a89490daa1be437b89c9128d275e4278889136e26c4256892f0d72252c4d7836113ad27561d5847893a7274c36c85df0ded274e17f89d18db2178c35349b1936e26b41078209136224bc35c86b5129625244e989d513a2276437686d693b326dc4ebc30905220a2c47c82c511c527562ef86e90da9274e35285e30daa1bb418449d18bde1b2c37989bb85fe1a9a4d8c889109e204c25589cf12961acc4a489b109ba01624dbc9ad041e222442782fd1376252c4db89490d6a24bc25689cf8a42147c03b49b79376252c4d682f505f20cc447189b70df21a9c2f486f2939b155c35349cb8a4601da4e1c5d70d5526f62c2857f0b9a06a24d2c007031e26924ddc9ad05fa082444488130d661ae44a4892f066a270a4d8c4db095526b64448813135a26c4352830d137626f44a586b30d72252449783350666270e25589c189b601624dec9bb135a26c4352830d061e2224427881306c20d7c4d780770be626fc4a486b5125e147c25649bb935a26c4352830d061e222442788131366252c1b0835f00ee0f941f889ba936326b4444884f102626c44a589c3135e17dc4de830d06160a5c14c89c1003526f642788891362252c4e189af0bee17c44d68813137e26f44a486b5125e0fc403b835f136a0c3a4e1c9b1129626b4444884f10260d84185830f052e0a6400d89bd0bea26fc4a486b5125e148425649bf866a268a4dec88910260fcc1f489bb925e1ad44a48335066601624d8c9ad1112213c40986b30d72252449789b107e626cc18689b5852e0a6400d49b38d66252419a89b4936317d44d184dd095526b6444884f102626c408f89ad020a041c4d489b9135e252c35989b51292268c4d949b98be217dc11a840b00b126b64d8811f1112204c49789b90d6a26b24d8c889109e204c4d8810701260a6407d8101125e0c1c35c86b5129625241af89a300ee26cc2198435090526c6444884f102626a44dd810501fe26c400d8297060e26f42f885f713460fc44a480770d6626fa4ddc9bb128e204c427892f0d72252c4e1801b052e0c1c4e4c35d138f0b3c47c49c3938626ec4a38813109e26a44e38307137a27042fb49c785220a2c47c82c911c5270e49786b512921ae44a58813109e222407b8361029205144d1830713660a5c00d8383090526ee409884f1352271c14b8301003626c449789c30d721ad40a4894b137625224d8c889109e204c08280ff13560fcc4d185f712921acc4d849c79026213c4d48889060e051c4de85f10bee102c4e0801b138603fc1f8805900ee08cc4e2c2570305270e497810b0d721ad4090894b12921be436b49c19112213c1f983ef125e01dc35c89bf86be252a4dec1471112213c409825b00ee197c21b894b13661acc35c8949125e03fc4d149b9925e1ad44a489b31112204c08f8333066201644718409137126ee37c86f4937324bc35a89490d72252c36986f9136f0b6c4a349b59112204c35986b9129224bc19983eb00b126ce444884f102617d42f9855d0abe006c0838101125e1ae44d8c94b135f198432f80768e7f1cfc38ec0470e3a1cca4d6c9a312911c5e38b8006935715741f985f4935315742af801a934f001c4d2c0470e2e1f6439849a38c36186402c49a187e2267e28f84a493131a944c4499d86a21b824cdc5fb13330c8c3614997877211e24cac00700c61c6c3ed873e93271c744c8c73f00c5263e39487e2931b0e041bf85ee9317032423f4989839a167a4c3c0af08e126160cf828f054a006c1cf8470930702d42384981816a0ab24bfc1a50b0525ee4bc897b059e06944bec2e5118525ee1548979859e0b6c46d497792ee254c4ae85a712d125de4bb894d0b5a25424bbc5a90b62256a4bac025011e0474084806500b1) (ReplayFast.packedGroup 6 0x261444885b90e8d261630e872f010601fc033804900d201342c4866f130a13b4557c6fd0a81292e14786a6930b1fe441783a50d4e15fc2c289850b9e2aba30ec72f010601fc024804d0c3a224c2a88b0d09da171c5254b0d8e121502585c3490dc11d063a0806295f30fec1ef49b58c3a1a4a3d4c7ab0f51177e2ef835d10f6013402489b515f213ba584ca8f112621dc583c55116030a2c35349b58bbe0d7443d89b515f31c0458149b58bbe1cbc41787f915f21a9c4da830116012be62ef835d15f221ea581c2cf11352be63528049009a13cc397882f00961fe444989a9020e12b42f6830d06862bb4166886e8e53005c0838a968bbf1cbc02680490e522be437c87010dee13bc449872f0bbe0c1c148828b10f62bfe16288768bbf20bc3fc85e90bbe1a9c58289b495f31cbc57c87290e5e019c032804b00921bdc583830706122c0c085801515fe1a9a581c10716061a9a583c89b05220a2c43d82c910ed2c161f989ab060a12b2394c04b00921b3c394828b06852c0625683f311251ca6367804b00920d0c367831116021c04381872f00d2013402486f70e522c142784729913e12bc26688850d6a1b143f187290f621a9c58180af08e20e2c4498545112e19642a8888d12ee17ec2b24b018d9e1cbc034804d009213bc58086ff0dee2c163538b03002e041c256830f0bd60fda581c06900ce20bc3fc89d9135219aa580c6cf0e2a1cbc57ccaf90ded2bfe2f4821495db01fc03e8aec95fb1adc18e86c494431adc51049f9810601f44fc4afb86ba1bca57cc64911252bde4f587dc95eb1fb43e04af38cde17ba578c28b06112bbe03f807d05920b5443b886f15db02d4072472f8e5e2bae55c889a95cb2994362472f95ca1cbc35886af0a6e2ba62e8871095cf01fc03e8ab68e5f1cbc034806509ae13842934ae580920134288851b09de222456f889b15ca1cbc041807f00fa038c072847708d20f52572c48b10dd27862af89e0940f02fc5034adf8df21aba54dc3ab15352b6605782ae957301fc03e82cf05ce2ae443d4abb95561a9a558c18d13cd1cbe02680490e5e144428d84ec8e5f2ac44408abb11121cbc44b889315be2b62571c5e9061d2b7e24285d111352b66306808301021a5c3828ad8959f020c04086950d961a42397cab115762224026804909da1274397887b11022b64451867109ea020c03e806900ce01343fc8ad5112219bc31c8893159e22342d3854715be0ea41ea83ab08ee162c3dc87290fe21b7c37286bb068a21fc570c29105792b7e033804b003215742fb86a70522084a568c1e30cf12b3e033804b0c2615442fa86a705220a4c109472f9146220427a8ad1090a226c45188930d3219c4440807f00fa01a40338ad5112219bc31c848710de1cbc23b80e28e5f020c03e804d0ff20f541ec838b0b4a2b3c2e587b5111a0ea4397898d0f5a2b762fc856495b70ee44484ad195a22b66242889a95a32b4456bc89115ab020c03e8ad3877217041ec4ad18c721b7c3f887290f72121444d86b1159f16942e585d7111a21cc2a38acd836e163255dc53715762b2e357889a8edb1f5c3b64ac98fe22b1e3eb87b8958b17043554ac38c2617ba560c07f00fa0b8455c4abf8aae17ba55dc88115762af6167887a957701fc03e8489157321bc55bc0c901c52ad6244886e956701243fc80c9019e02ea558c04d009213cc28384f0955f012c3fc817503512ab62a888929557005400b8560955326a444949d9905e1fe42ac89d8954f153c3534aa580fe01f417380e310dd2a8e18886c4954306043534a9f84c619e254ec6370d212a6e31b858a9533134436b4a9787ee12b254ac6fb0da91dee2b086a68e5b1cb43bd498f931e1ec2549c28905512a46146828f0035264e18882a88e371f6c38d473f8e7e018a398c731008d1c6627a84f90e311cce4c987328e33129444247178e321c5a547c3230d891e263ec8788867f0dfc20383a8867b0cfc029833c951b151c4ae864712c52a2e35986c50fba1cbc3f5899c951302540694a87839a07e2542c9d307e929c61df8a709507104c1d44a818a9e160a4e0c4dd138129fe1db859a94fb16f42ce4a7b8d72298253cc1c303ed29de0e282be94eb143c539c3b5090129c6328859a94df0f0c2384a6d84620162535c0e108e20f1423f4a69806e0382533c6c114cb28143ee4a638b4a172c2e08a5c94c30d2c3714a5f93d61eb252ec81913fa205252dc5510d4d108e0d285c90aa2182c2c044218842108a3a3c3b907b11c9e03187270e8d296635285f094af041c2564a5586621b62529c107061d294628d847c8c3f187c02c4a4f8c861b7a526c14f04ae0db24fec021003e27f2525c3a50afd292631c8a478a8e162a522c5470b1d290e2a386390b4e1632520c29106ba0c2251fc5230cc61bc251ec3b90b3528ee12b807694730eac2c5442388461b7a51bc50708f91ebe3f087ae946b17443554a3387721202518c3a108d51d3e3ec874e945f175c3584a2d829e0dba515c6e308561b823a8c7db0ea128a62fd85a713cd289e1988308944b0e9c02c4a2385120af2510c3190d89287e28c83f10959287628384a694370e6c2354a198c52016250bc3bd090528563f087de942713d43714a118a2211f2507c3f30959283626684a694171cbc3f586e094131c1c3574a07875611fa502c7ed0fd5)) (q (ReplayFast.packedGroup 6 0x12925bbc51909492dd61df85a296e70fc42f74b7187e2155c32d85ee96df00dc1ec4b6d87e210fa5b5c3b508f12da601b80e496cf179425547698fae1da25b2c3a30b0d2d8e2d286b096c3052418449e38c1e184402c473393461b521abc209060d0ca6359863f0c82278c1ab873306511cf639e806293c71acc1ab832b13c52d7e114821496bb144437a432b898a0cac36243298d861b0419583290986011a1abc35709fe1b8a4f1c73313c51ce602387a50e712d6e259891c96772cec33b4b598b9a1ac25abc6b30d851c6e38d800694b3296418347818faa1e025aac20f060d1dfe3ed877e81b700dc06d4b5382f605e41834b518d6a12cc3604b4f806e0f6a3efc3110fc21f7c3614b4d844a0c1a5a5c5c50d6106ee0dd854d0b192d261088306968f0a2c1834b45873215fa5a1c3b108f12d0628d86f6967f1acc2fd86c295eb17ec59e47b595ea1ed259ec67916771b0c59cca150f8518b61d1857e8c430c3c183811f1371187e310861e8c5718ac02b862c966f073415d4b358b662a7a599c27d06a20bba598c1d305852cbe02a80530c5d2cb625384a5046a047c4e9805896570edc2cf436b8296053c23e436986d601c41b44ae78d361a7c57386e0965313ac2748058964f13942738058964b015402b833a9643032459080e316470f2c23f4b21824605740a1847c963f053c1b64b1d855a0aa409480ba96370c6448947cd8f9a1a8a58cc1990b012c5e0a5847c962b1bfc51a4a3b806628ea589c65706be1bca587c26b0cae1a5257fc3650a4a1bd2576c86300ed1f662a389588e7b1f6439e4adb86fe0fda52fc58b14be1592565c7150de12af6130867c954b0d7416149fb8df21bc24d4c6b30d8125d6131867c8f63169c2b247998fae1e6230ec3050d4d177e4c7856689e31f5c3d84049954a226c2ef8adf09e21cbc23c847d0ff220bc02480cf0c3a2af456589fa8093228c39784f1154a226c2ef8479075611f426b807f00fa019c032804b00921fe4417804d10f60dbc1a589a90e0a225c35885a512ea1a9c2a2859315b62b0c4488ae7961e1fca4bac0951512039405e828b051a25d400d8acb870612b24d4caa51595177e2ef887b15fe26a42ef8aed13b321bc166887a937b17b425649a98e5e2a9444d84790bbe21ec44f808300fe012402684af09e615043858701112e228c359834b058a21dc4d486e10fde1f843ef86c11442224c2fd887f160e22324d4c8970c722b0c44883bd1379177e552889b09e21cbc2ef84cd08fa11e457380cf156621bc3fc882f05b221dc14482ad0d621a9c4ec89a9070a15c40bb85608bbf2a9444d872f00921fe4417804d09e611f423c8ae7019e2c4c45185df017211c41be89fb0c39177e278872f154a226c23c806500921fe44178069009a1abc14485df0d4e04244d48385152d2c4e36e8ae98d5e2ba43584b1193f61a9a57bc6b30bf6292457b86c0961f1eec2c54b0d802e024c54b4aef95de11f443780c910f52c262f6830c95b71a943fc882f15861b8435d887f112626a408384ad159f17b41874ac38c7222442ab88929583025c08449fb8ff220bc4fd4abd80ca0124148829502112aa614486a6954b1cbc3fc882f157a11f40678ac110ee0a2430e4a9185221a9a4dec7f9105e2a443534985890a220230ecaa90d4d13c6397808300fe01f4024804d0c3a220427684f1130a226c244886f059e2a940728ab310f5187630e8aea936b0a6c353461d8c3a1aba3dccae710dd18763dc84e11112187444688850e5e1b3c37c87051146225c35c84f9136a11e41d58ad70f93169c5248ac90dc51ee630e888d110a1cbc041807f00920134257889f09de1ad42a087eb112e17ec36087e30fae1ee455c889b0e021f2445184790d620eac52488910b8621cc17182d710de2bb443b47eb8e162baa3e4c88d0e16225c2d38ad68c3b1cbc041807f0092013430e84ef0a821f24451870115d51f2630e8049009a13bc2788885113e1cbc25787c90e5e1b74041807f0a821c342e389f88f93020c03f85410e16225c35a89bd10fe2c2444b86b50fba1fb43f58ac306961f22561c87b0522296c44949bd869228843ee87ed0fd61f26370863911221d1e2db86b08d3b172c4fc461d8c3a1a7444b85c7159d1a763e486cf0e8e226c442872f095e26f445186b90d3a13844408457136a2b0c2e782e510e52b0e041807f00fa0f641ed83b90716224431c848910de1b843f887d70f32119c04d80e4955f020c03e85a50b5a2b6c1ec469d937a228c30e888500920134257888909da27e42d285b90d3a22424dec7c90d961cbc041807f00fa01243fc882f009a2abc27683a507aa0e941d8847d08e2023400d8555139605d42c249b5868a0194024834b069221ec43f82910612042c049847c8f931874442872f010601fc024804d095e150427689b5112e1f244fc49b5810602044da47c98b4a1f242dc88908f93020c03f854111121bc4451869d8c72020c03e86b909f21b7c3f887ef0fae1f843dc879d074a0f541d5858b0a8a1a7424a889307ba2b0a3a3c61d0e8e224a3e3c7c90f8d261638385408e8f019c02587f900d2013430985510be217bc1fa801906fe084c58089bc8c3b18744c2872f010601fc03e8067009201a402687470d96184c2a0866b09da0e942dc83da930b019c03485510a9e19aa3a3c08300fa) (ReplayFast.packedGroup 6 0xb144614c518e0a234c35d834905b2229416288c301922f345c0847f119e23341d587c8989f1e0c1d74c4d970a12aa625c905179222f261fcc3f09493106305857e896b12d46204c498872149a623c293188b157c3534c43986e11ba620c0ed092d30fe0a484aa987b07542d14c3b87ba17ba61cc1cf057530de08e808f017130d62dc8a3c970f1aec5c34c33890a24e2618c6130db1086e18f86c304360bb20c5c607031530be24588a6985b23b417288c098572f245d74c298596236a609cc130dc5309e43b800f002600443e74825904a1a9a5adc4c116b5309625984f915fa308e53286e29843248c31c8926905b0f7c3c78047105a001a3d0c5470b5615a2265c4cb0e4a1e8260fc0110f5530765d782e11826229260dc0110fa930660b3821903fd305e04d82a0982b15442c24c1389ea2f22608c0c901c1301e2ab8c06981f0e942354c0d873e11aa04fc09f0541302e36b86d50c522702604c48511c5301e2de8a3c980b152c2a4871a9807121c45e4c018aa216025ffc17904252ff616b88d897f70d1c4834bf985260a543e94bcf85ae2f3a5fbc8bb17eb2f2448147b98f7221ea5f9c55f040e17c25f8c013001e00ca5f7c2df11ad2fb62a886170b092fae2fe84450ced2fa60c6856a97cf0b5c46b4be585ae231a596c6d7165a1b4a5f1c43515b52f8626b846e97bf191c2cd4bdd85ae232a5edc487117d2f66242891c97af0a543534bd588b2116c38b4bd197a2230435782e511d92f4616b8bd097a71abc49c4bd18d5e2f3e5d888d4979b03244f64bcb911e215439f4bc9819211f25e3c1b5036626525e2c0c90579117e2e586aa88bb117c22e80ef13292f0e09684ec97831e743f786de86ab0d541a9873e977f1a9415e4bbd81e2269a442c8850026003c008879e8f1b1e341ef4bbb8d761af449e4bb9852607625dbca83176b1e743f74bb387be1c7c3c64bb185ca0b6c4604baf975e0b4c16f88da975f230416488c292171aec35c890a975b1aec5c14bab840617ca5d4c947096624e25d3c5230a4a004a5d2c42f08720f625d1c2110c412e8622284430e7d0b5616a88c305d222a216ac2d505a622925cfc06900ca149a5cec25504b2060a5cdc1d10b452e6610889e30be12e5e4f185ee972b01d421a8b938bee20341094b918d6e244a5c7c439086a0e225c6c035006211fa5c5c8b912ea22925c4c6b512692e0e5c18b8786921b8a5c2c14902112e0e53088f2909f213c4b04a8386a21b8a535c027004a0ab2524c55f10d70a3435348678cfe1a142f748638d6e1acc48d485f8aba1a9a42dc28d0d4e05dc154485785560ac414681aa90a7214c46182cd1149214e17182cb1151213e2fd894e909724fc24588b2908f210c277846a908711c4095846a907f033c15e483b8d6a1adc485483786fe0e6c414481d802a0a3c40e429b853600c401982c090670154084482f804e0094158482b806a00cc2d148298bde203431a480b82e6202a412c5510be216040bf880a9043169c467481d815e206e15682ab046206aa40bc5c10d61204e35880c9164229aa407c3f3071120362f782290bed202e11281a88317062c4f3469f84ee1a7a3fcc5a71491006e410801a8fdb20343f647e190121f823edc8290fb51f5e40987d68fab20943ea47d390561f4a3e8c81d0fa11f3e40287ce8f9b1ff43e647cb90361f2a3dfc8170f7d1eae40087aa8f4b202c3d2479f901e1e7a3bbc7f90eed00be011802e80ef09245414039804600e2009c01300ed00460088076801f003c03b401b90be006a3f6c84700351f8641f801a8fb7219c00d47d7909e006a3eac86300351f4e435801a8fa3216c00d47cf9076006a3e6c83300351f2e42b801a8f7f214c00d47ab906e006a3d2c84300351e7e425801a8eef20bc00d406d80da006a035c06b003500d601a801a806700cc00d402f805e006a037c06f003500c6018801a808f1ddc02340078eee001a031c7a500c51c8e3d287228e6f1efc39b47258f7e1c92390c7bf0e411c7e3ea871e8eaf1f543ab474b8faa1d2a3c5c7db0f151d7e3ed875e8e8b1f5c3a2479d8fc21f323cdc7e10f391dc63f087708e871fb43a1477d8fda1e6a3bac77d0ee91d9e3d5879e8d471f4c35147458f9e1a8a3a1c7cb0d451cee3e886a2850f1d9c14340638e8a018a39bc74300c5011e39d80468e6b1cd402347258e6e011a003c725000d1c8e39180068e431c84003471f8e3e001a57bc5a715ed297e2a38a5e9577025c55d4b3185262cc2513c28b144d2ac62d58ab093bf155c4ef426580f20992051c01d0145267635d899c8323007c0c84193803e064a0e0c02b038106fe01581be875f00b41d7439380420e4a1c8c0210721111e03d8446889301ec22440a1803a02824ccc6b313312e062e586b0950702045c0402980522a0a544c0311511115604184548173009405c40bb804a02ea05ec025017909be040826e84e702041394275810209d20adc07f02b5057e03f815e807300bc01c416180fe05824eec03513b9034e01880d283bb00cc0ee41d78066075a138c08104e106be01381ae82bb01fc0ae41db8066076a0efc03303bd076601981d8875300a41d441ab804e06aa0d6c027035906a601381a895b7101c56d433f80520cfa34fc69f04fe06442b34b81844609c25bfc291166d2df609684f316f7015c1a14b7987e2))) (q (q (ReplayFast.packedGroup 6 0x2c2a006c6b3151d002e0a78149061500260058009001a013c3e7800d0016002401182db0fa9013e144800d0016002401187d5059e2022011c025100a0a2c41780230d5e014402787050681008e2a488010bae008a2a4c025100a0a241658808804f15242a5871680470144011802703ee07ec12582708ffb1acc31c8b3c804b0b643fe8025058a2022012c0250046304209fc0e501c204fc0ae4a258c1a17ba505c5fb0035269e1c7838d134d27f63a187dc93d310d425549a58c0e0c9436448258c2e185402c47ff816a0aaa3fbc5d107b51dfe19b833900b11dd636a86d3066e0ce44f4476b8daa1b4c2c0812d14d91d8e07f84aa8eb30c24113830e8ea704f429e473995e20c341298b5e8a5706942c041938a8a064c2b24465966a1ebc3e144218a76150c0a1815a88070d7418343ff8ed615921c8c1a50c2e185415482ad025201621b9c6b7047b26b4486421f9112004400787d6843706244d2413b8aae2f7a08cc6b30bf6151c2d3863904361b7c09d858b14be2bdc3db8ac70042100c3d78a150f8a279c361872f0cee046410f8047084214ac3cb8446827718e4359821b0dbe169c2a385fb085204ec3e287c309e228542b286c106e6313c201877f08ca0e4209dc6b30c72086c36f8429005a1b8411e813b0b4e151c2fd872f0cee1cf439387910f0e1ce42b2872b0fca1b041ff852b088d1ce62148373075d086e31c85a70a8e1acc2fd87f10fde1fcc2788ac7142a1f1c4f3856513fa290c10d86c10d861cbc10f81650806046439c875913320642121c4af08d508f631c85a70bf6090c11e8a430f6a19e2265c14501a512462378471025a2892247c03707ad0d4e3528b928653004400980308543191c2ce4193871611aa0b7c70b146903d630689628147115c24b409d811a02e2031c7090dad018605f8ba105ae234c1a488350ffe21c418e86bb04f2028c0c988d500c21b8c1a986e1145618dc31c88d1119e05bc3f187dd0ed21dbc17682ef02721cdc03189910ea61d8c60c82a1013e027407a84570e8a30143a388cc80c31ffc438831d04f21fc43f78769142a1dc457e86c306520bb417784b9098e13242fc85fb0e4a1ce4466806111a1064e60e80a30d761b8c3f78a1515fa12e44648baf05c2045e25f88a4814720d43ff8871063a1aec13c85290eea235408b848f0fde0d4c3708a2b0c6e18e446888cf02de1f8c3ee87690ede0bb417781390e6e018c3a6876318320a84043811305b2028a0b7c557063a1aec36185f90bf623342db8824822f1ffc438831d0d7609e437187f10fde1da450a877115fa1b0c19482ed05de045c30085fb09961c9439c84910e9a1d643a2816f03260a8406a8bc68eeb1ffc43886bb0a521dd460e86e28eeb0c7413c87f10fde1da450a877115fa1b0c19482ed05de18042fd81170e4a1ce4265874d0eb212443a2816f03260a841708bc6897f141c5e444bd94161f72247c31d0d7609e450a877115fa1b0c194848f05de180408b84ca891f140c280831d0d7609e457e8329091e12f425f82ef0e3a1dd44c887f706a5305e2fd86768c131ce43044c138fba1df424a4bd18eea1fa25e3c0f101da028a5d0c0bf179e0b5c50488d696c7134429f86d30dae0494568c23506752866266846e90271b7c31c89588f43144c2878bf08ed71cac39d472f80f601e433d43538d760d4c32086e0898b189c50c431b863601fc041872f0a85118e270846e863701fc041854083d3111c0238796813f09e418d809e8383153c61a40eb899a303a05fc0bf11e2230447180eb03820d2435d81e905c6229c6098c2883d31fbc50a8a210982237c26184af0d760c6436184430fee1cb43f88ac709e221d44018c0f11ca11ac303838b0e3a07a440b88e70b56151c3d081e50b1907a61a488751072205c47386430c8a1e844c8815303d20dc2221c4c506421b12195c29318710ca618f86030d85086e52185fb15a2279a075c0bf11e21aec5e888ef03821c14475834901d613d423c83ab0772239c31c86e10fe22b1c3fc8b8111c903ae46082cb11b6238c1a482630d761b8c3fb872d05c6229c3f987c70fde1dc43f88ac709e221d441c8803102e2e045b188e711ca18e410d87c90a8e2fac5218b350cf607942ff87a106e60ca446f80eb02a60dc418b873117aa1c5c142874481d7110c0da8ba1178e0c5c075828505dd0ca643b8812843715340d9858c838330b405fc00117f9025626b846a800300045ee40618ea61d8c2a88c57030a0a8404e846301ea1d14030816f03fd000635d8c5105ae000446384c115fa1f745028349017d000616b8c510d7e2f3c35d8bd105d60d24612800111a60cf404a80bf98aa1b8a04ac8c9100221cc18e86bb04f21fc43f78769142a1dc416c8afd0d860bbc17688a5095e17e407381fd08de11ac358809b01661a341508185046e016420384aa80031aec61288350ffe21c413c80010dc628ac37084f509fe190431c847908fa1d0446888cf077a02fc3ad85570d4e02543d581630526070446182b5065228543b540018ffe21c418e82790fe21fbc3b48a150ee22bf419586c305de0bb410d84af098617ec39a87250e721d5c3a98763182e03d4000808703260a8260bc06103fe11bc0b38c1698af172c2c047bd8ba21ac2304c7bd0c1131465e78bd105ae235c6288c5589ea0b644528bc918a7) (ReplayFast.packedGroup 6 0x17c2437c1c5057520de00a80bc8fd702d45b447b9802a05c458e41658a9605942b3469d8c9e29f234bc017017101fe56486e4809b2b94370404b898226a2024c07f00920acc026888900961ee4243888108d60e5c58844c98a8e1632193c289057501fe43d807f059621ca18dc4b3032629944d4419389f229ea04dc60d0da5020e2e986b080ff21ec5178b02809b1a5c44f804d11020c6c55c889b0e021c2c34e88a3112e223408c8ad680fb0e7c41b40698426019e33785f080cb0c9c26486c4809b1fac4518697113e1acc026808300fe019c03280690092064c29e88850972115c27a8461010601fc03e80e501c6026c559847710f629843f883d50f320e2c233473f84be1cfa3fbc2bd17720b023f5c08300fe0124288853c8e3327c41b7404d8d2e227c025808300fe01f4033806500d201340248ab511360c6c29e87010e1613d428388a3112e221435984b90e32223456a85cb112219bc1ed863907321b7c1fa87ef142a1b0444985f90bdd1c6618d870b112e276456b40518d6e014234bc31b0e0e2baa2b9c3f30949064e041807f0a0e14f2025caad111a01340c98c990096227c02485730d2e222418d85110e12228c38c88968eef0ab40468b1c8d2f1fdc44d8193130915ce3fb889b03262204024808300fe1214647419380d2019c032804908de064c1c0886e83270124235404b8092012a040c1070619012e3fb889b010601fc025853d111212142458aef1101012e449804b1146155c2a88891111a046444b80810fd60c6a040c5571122012c4518551111a046444b855d0abe1ddc041808111122e7c0c9846b08de023c04684ab08fe17842f383c30d21064e3fb89851135012e3fb889b0d7e012c02686970bf22abc4488b090ae6223431985a9158622244fc887f0fc613c40c989848ae7020c03e85c70ae60f6a584c04b009a18c42a88634955f012c02685570a9e18ca34bc6970fee226c2358881090a144444449f980ce0194034851b0a222214259888890ff15742af87770d4a019c03280690d821b2435a86b70622221443f8107161212aa34bc06700ca01a428d8511110a222434b889709661ad41c587f7113615145578721111a15bc4fc89848e4317ec39085648d2f0e0402686970ade32641e1846f08fe02343bb855f11252b0e381831a8d2f020c04086910dd21a5a3fbc0490fee2204235838108de019c032806910df224c2af8777015202bc43782d9184d21de293847c8fef020c03e804d08c22ab464c88770fee225a4ecc7070e02227c08c88a290ef27640268461155a326444686af00921a94041807d00960f6c1ea85d70b260e14448871911461be4380889f11121304449855f0eee06ac43b872b0fca1b2461c8c9290ef21cc44686a5156221dc40d80a705c621ba38cc719192e1eec3f98ac299330e041d44c97810601f41ed83d50b260eac3fc889095872b0c36f88930d76325c43f4719810601fc033806500d2013427a853d111211e423e84f90e320e1444283f7094e157c049877693b32ab444686af0092019c03280690bf6227c44987070df2155c2af855d1112228c4488777158627643fc87bb0fe6008c43f8c9709ea13e43d98884992f157c2ae87770d4a019c03280690dbe1b9435c8345110a041c56784aa93b30eac23f80cf0186276264ac1070955324e4c9887699232b2437047218e561f9436042878e420a1a647c53d1111323605a846e991718541ce85ef08760e22614c5bb18512d1e1988b4699130afc53582bc990f08442fa4c7f855a0aa40948c7e990b0a2c1548c83865a0cbc02c4c81851a155415682a90b02160c094841518ff08d402c49c58abe177411989c50c4131f614b82990fc131ee107830704b617c263cc7670fe931de2aa858498eb105c096805898e70a2c3ff4c7182360422637c9a306721b5a636c4530a7531ae0e5859c98d321ec008800f00261f82633c5530aaa1f82632c28d051e2e32614c5bf0c6915ae010801f0ad527a64f484a68f9b21bc0088013001e1f323bacc2911811cfe130873e801300243ba477f80121dfa3d0c0090f410ca60048328898b0024262482580122092399c0090e650e4600483908ed700243b5449180121242596c0091659302e0048c0a97e300245f84b9980122e625d1c009174501b6004806c972f00245cb406b801201aa018c00900610a6e004829a80df00240374033801200ca01ac009006920ae004882a96530024594461f8012187a593c009164d1886004862093c700244f14b1d80122c724e0c009138101660048058937300244dc49a38012268a4dfc009137d318e09681210615318620383f498bf047c0844c5d844a084a62dc12102151f5e3f684850fad316622a83d4971b00245c64c558aae168a628c6fd0da530e619186c884370e3c1c6821a804b034415e4009804a00224f7c5d313dd30d62ab865d009d309632c86f2983b1bec3794bdf81a20b0a5e3c11900352e862528b93887a17ba09ac65f0a3e1bda099c133026a1b8a5afc2b909052cf6126827096171bdc33f86f494d7095c0ec480586620aba004c805001229aa57bc4b90d6a1b12551c6490e2928d63828a3494db083c1874a5f841e17da515c25b06dd20be107835f061d131e26386c090132a8c18448018dfa1bc22a4c50b0de9014618c86c2809f083c2f840238d76)) (q (ReplayFast.packedGroup 6 0x351c6ae803097bf0d945ef4d5d877a168a68dc24d0d25018e3698d1b00c51f4e00780130fa5356e21e814f04b600426acc0cf0905355e6a385a29aab197432d8c8e9aa71d5c39a4d5187e62eea6a7c289166d0efe1de83bf001e00d26a6c1d30ab600443318b749a070a2469845939a0628ec2c9848284e307e40fb822b04e1352e1448bca9a9301641d3c3a708d5351e2ad85590061351658e8d438176014c0d54d418b3a075453d4d3f8b8a168269ec4df08dd34ee0cf82ac9a73198c3328c8e9a6f069c63f8584974f2e9c2414d3586ba1bda662c50d198934ce05882aa9a63073415f42e1890a0b24170893f11f612fc4594d2f8972126a696c68d0d0a08da695c4a7094a03fc1f5805886af0ccc1ab4d298dfa2d72693c28918fd349617382cf1151348e17388b69a431b5436984e90efd160e0cc85829a3f065c1544d1d8dae1b4c68dc6230efd346601c83d4841b08340084d178cca1bca345c53d0d1614fa68ac30d028e042a689c3351a230ccc02c4ab38ee22aca687c10b00b2051c1998d0d840a0c1a685c2ad175d3426325864d001d341e683855d0abe1eaa683c5ef0bea09543258c1e93ff123441d89fe98eb02a42374049809231d263fc04918fd32160248c84990301246404009809200223bfc0490efd1e8602487a08653012419444c580921312412c04910491cce0248732872301241c8476b80921daa248c04909212cb60248b2c981701246054b9980922e625d1c04917452e5e0248b9680230124008400f8092003a009c04900252e9e0248ba6964301245904b2980922ca230fc0490c3d2c9e0248b268c43012431049e38092278a4e0c049138100e6024803893bb01244ee4059809201624dcc0491371268e02489a2937f01244df4c5b861a0c1c0a38c5a9a0b16f432883b7876e1682681c04913b2003c0098011006a1682680c5470b52159267fc60d0be533f602484d909aa016267dc0b519f3049c2374cf7816a339a67ac5530aaa1f52679c0490efe1b54678c233055d306e024801318352bb6024851f0a422bb2677c6f316060b0a676c415082e11ca675c049034a14ac2c1841518fd33a61a5896c990701246414ce78ffe0ab4672c23119c704b41a04ce1846a08cc1584cdf8092268c2f84c1f8092004c60f4b0980920afc2cf8b090b392ce659c867699bb10dc66dc4ad1402129466cc121192d335e23e8cd5811a034a669c35f060e095437b4b61829e2d82668c25903ad137e02484df09c6016203fc63900fe290a666c4d5095530ce1a586e4927b30cc4b986b5127930ce35986b912752f4e4b586b312d91b46368828b19992476024800f00262e32368c04918de2f4c4d184e709d61b4448e4bd380921b4463786d5066e0cc45948b27123b242448e890c977717d42f782550425247624286af122d221624388aa8da301246378ccf0d7a2f4c19b8b29164e247449786d118651e7e2f78cd30be51b460248c6f199e2eec35e8bd3066e1b443bf84090f3e1bd4379843d0cc21494442479f80920bac3cf85f50bde0954668865f19aa00423cfc04905d6157c2ae879f19a217cc12d865f001e33561b288f70596270c4644cd38abe3346129821297a7012435e8c6f199e1ccc273892f09d624742428bd2999f012426d84dd0efe1cca637c04918de1b4a666c04906621ccc36b8ccb82560aaa664c43307060fd2663c01907de0852662c04907d6016426980f9094d27ce2e289f29987033c1614cc185320a5c3e74c97828a325a65fc14f197b051c2534cbb81fe0c3265cc50f16d532de32a86f0996b033403542658296026210bc21704c90ad61a8827d056931c60a2809318e132ce08c88ea9963008c53280508f3b1e743f786e6938b01241f983eb01fe041c02c89c500d932be0288cad94ca2e1a655c40907ed32a64fe86c0994f231416388f2994b0b14651c2d7118532860a58366993f12b425281210211327602984f2993724542fd890e992f024c0844c9380921bd458486f0991f012400783289917321c4914c5d8a8e31723d8c5470f61321e4a08487116931762c585ab0b4e234a5adcb5b123e12e4497442d885a101422a4bff867e12b42528121082613ca5f8c0c708f92f2e0e482ba94d305740af812314d12ee6094834297370d8c5cd4bad8a462e7e32f86f0973719843794b9584b619aa3edc0490022004c00787da96670f5c1ec840d07512c4612681f89613052c4ee4b0384b22762577c0d108f92bae24388a893b301244ec4ad7809214945d38011001e31a40198031058520fe5ad86c080c31b740304001853a00021f0c55d07c119a614a883e8ccf012408e80588437199c03a8668803f007c10d4061853a01821f0c3e1191501f61c0807c95ab20645e54ac385d62eb2221c6b7088512d635e84b4957310f45ca488d8d6e22320c5c5ab03152ad62ad8b9a95071aec5414ab38d762cca557c55f190d2ab632c8c5488070a442014a7f84a22ffa53ec17318b9132e04984ca8f970124008800f00261f2a53dca7f147701240078013002220aa51cc8d5039a25724fcc049147527660088bf0835306a42c24985802a067c58e48a3852e1a9a44fc29106ba0aea44dc289112f032415f4893802a02e2448c289163a1ddc00a8c88911b0c74361488985be309a440c29114b521fe0b981aa90f728e41ea48738422) (ReplayFast.packedGroup 6 0x172c2e98d570af637c47068e091c52141c28c8013001e1f5e3eb87d49c531ecc6fe84a49c1b01d4129824d15b63254255806d05ee03fc1ce8e0c9c4f003c21a8c949c4b32543e84e2388de023423f4e2192b218e44b04ad9851e2b6270fc9670dc61fbc50a8e1d928625943628e1b8982249270cce0512cd385e5d78e109c2b0ac46ba84aa9c27244431c89149c23245c4b8806111d9383e48b88ed04f20bba706c23700b137fe48c897300c223ba6f8cdff0ba638241b683691aae0f0c1cc8df09c170a243bb82be9bff146c6ff4e0980e62b6c6db4e079c06381647480611225380e05f891a9c0301d41b34dff9aae15bc2e986a7094e129404b8dfc9aaf355c2e989e9020e0c043538381171937f656d837f00dd37ee14482ac9bf3241c16488f09bef146448e4df588fa11e464780cf077600d26f9c3c3072e37c623f80cf00d937be4f48d75143137a646682e31165355e6ab89e9028e378e6ba846e9aaf174c6ab833f1b6e378c2524d579aae0cfc2e984ab020e0c046f4806c9bdb0b6c6f5c2c5120537a61c086a69aaf355c19f8db71bd22ddc4194de9867e12aa6f3c9091bcb121448648338026003c41983a89bc714640098d9b801e1f426abc33f0956355c0388d9b0b822aec6dccc5f0db1366e038833f0ba612ac6ab84a51b36093412d83cd078636e4283871308fe1b6c6f0c11f192d37364b386bb122536e66ba86930baa1c2423f8c9700a6047c0d582b11b49366e37686d29aaf0cfc25584a509ea0d141c585a51b72146c6ab85c11b99355e5c8825704b60f0c1a2838b0b4a355c4924d75811e36aa6abc4f512ca213c2838d570fb2258c6ba86e30fe213c42b28d9a9aaf11fc0498d5697232e444b24db9849a096c1e686930b7a17542e886ed1b71361e3ec89670dc61fc43f784f1142a25944278d869bb7213c3614db1823225a26d1c92b090a25225f3cbe711dd36764908d9b890a24fa626c05500ae0d022e9cda3197e00446cd8c4d1b62174a626c5550af6374a2e9cd9b1b46313465f801106be27a417b86d915b6129427a80ff052e093412983450716376c6c68de10fb2363c2d28d9d0ba6259442789670dc61fc43f784f1142a1594361832311c937861d080591bbf066c11b4ddb9b3631344f482f70db2368c56d84a509ea32fc008835906be0d141c585a51bb6258c6928c8d1b9a37762ea8d989bb7366c6ecc2971b19366e6d18cbf1b3600426ebc7110d5d375624588be9b37366c6d8c55f1b8d366e0388c4d002a36c44f44c4d9b4631346cd85550af636f46e98011020a053c2548adb042217c42dc85c70cdd374e14b82571ba3082c0c14dbd86be0d840084d9b989a368c00c8345071616941d4833f081a2abc1e883c3094a053c6ad801106be2ad46cd85d11b7a373e27a8dcd9b1e1f644b3894f0dc61fc427885651b8b213c4b24d9b829e0044126835f13f2366c6dec6d905ee12aa6cdcaaf0fb20d142d28d8f12c6366c492848503e2141c0c28dbd127d366e6ad8db89b1f363c6cd4db585ca2362626c019002a36d42b783a9067e015462684a49b6b368c1e18db50af6173c2e58dc515b6371c008814f1b8e00440a584809b9702fc5d789169b93218c35d89189b8f096c12985f09b8b12940a7801113f2094c0c1828d05262ebc6e1c8d51b830b5c4764dbf91b225c416f88f09b6b00641d4833f1b6e01546da4d9b9b3625ca409ca051026259a6dec4f50ad21eb450286e31b7735d44964db98bb21a4c283870e9b6f053c0a384a89b6b005408484aa9b670d941b180109b6336ac2374daf817e246c4878911023224526d6c19b00b136ae08e8108817b03840718123017936a616c88ec9b4f239c16c88b49b4b02fc4894da38a3236861e184789b3f25bc4a4848b1179361e2b286c11b0e24826cec9671b361b8c3f884f1129e1f642b488e9031a23426cdc6b312c936665d889629b2f35dc496426f84de36563878692858f235c48282c711dd364e46c88f1058e241a6c8c1dd03051f663ec894e9b0713c46c14d8f8d66259a6c6c55b0d4d362e38986d29b1304644a04d87898224fa6c2c4851289360e2b2894e9b030cd402c4d7f81fe04a41864bc7978e1efa6bec28b0be2183c4f18cbb990632ea6bdc14b028a0c3a6bcc95f097224ca6bbc485129535d6242850712951f4e00887d28c4b0cdc31286d4900b0a2c40249e993d22b6c2554d738c9619346474d718b9233aa6b7c2850e8535b632c86f69ad71a941564d698aae196451e4d5f930602d4237841316521dfc6acc1a105612ef60768bbc9a7f0ee469f410d823e04325efc52517bd3536061809897bf148c4ec4ba7852a0a4c5c64b3186ca145c37b459982920a441878b61044e08522c9c5250a46164c0ea85990d4a0a4c6b085a28b3307541618bdf08ee2ad22c9c295001e075466143298b260ca46b44593802a35642c9836306ca0efa2c9cd59052a1bdc2cc8cc286530ca437b8d5f16623584241432986c60d943758d4d077e0ca40378559174e0ae42d143298652164a6b4c6f50de20d946af89dd09012f465e882ee9acf0a4c0354d65819212045ae86f106ca277260ec6571839358e1b18365002502e62388843017126260e482c0876717141d98988974f004c1dd8ba6876f198c1db4d61877a00d26afc0d11a71357600987d097bf2f7c1618cc31a72)))) (q (q (q (ReplayFast.packedGroup 6 0x1541d4846f0166214a749c28905260a54747c7cf0f560b7c3ea4e8d857a0aec01881cf191d0d461a888f4831b063446142d185a2315e61c8c57078630e473f89e917c23a160a48d749cff30e47174def811e2f822cac6a70b2a0b0a168cda105a217544b18a570a1a37bc52b850d0a122b6c1d484ab00ae01545c28d75002a06ac6268ce785622ec2373cac90dcd0b466d08e43043e0f441e185d51cf60b4473f8dcb191a02d4673881d01c20a340184e7f85a200a41d4833f00aa12ac5c28c97011e038273dc5190a3a11fc3348c8f06562e32717c3a9067e12ac02a8c9708fd373e4a388bb090e24a26bbcd7712e1366e1678ded11b50b4616a88d512060b4445d4d95879a14ea62bc4a50f9a0cfa61cc4d700512eae2908d9a96db003c0844a57899a00a23e6c4a51c12174e0398ada843f1f341cc85d30f9a3654419838106fe2eac10f8413071617442eb85c10b4a295c5b684af187238ba21fc509087d30e6548833306de3a4461186a696db0d144e0805901fe373c2564a579d1e3a323e6cbab18ae30e410f8413175617442e983c30752133426c846919fa0f441e685d70b8208243e68e730abe3a142f9825b1c5a10f452b806e8f9b0d7c1b08b6d02ba003c6478c1f01ba0b8c3e64c39975630e462bc56f0af6315a6c1c0110fa130e610f8413175617442e984af071616941e183a908d2135c67e85d70b82371473d8d8306ba0b1c6ab8c3911d1355e3ec8d569cf70a2c6d8819b0ef5360e6e28e7b1b1e360c1634c23851639fa5d5cbab0732308a748c253049a08da727c925091222da611c5d31756308c6cac38106fe17d46e3898d060612b40a78e4e9847087c6118bab06fa174c6ca8e6f13820ccc26887130da936562e98bab1066087c1e6838106fa0e2c23c8d951d1f0d7c28f801298472eac1cb8c229d1b12b418086a69d1323ec16488e498472eac1c0837f0ba6087c61189c11d123a2e10485f49d13308c10f84d10baa258c4928e8785ca39f624288ca9847174c5d5837f0baa308c2568303135639b64b182e511a1308e2e98bab06fe0df41e68c23043e0e041c5814f1b2a371c4c6864b002536560a78d8f0a3236540094c2386be0d84009851f0caa10fa5d5ce6d074a087c7368e43184617542e9838b0b4a0f0c2e284d7095e38bc67e8e7d04b62eac742c49d08f138be6c78e2e9cf70d6473d4c238ba6308c2b78e829067053c4194e838d4e3a0614c82971719308e10f85d31cda390c25784d71d020f0c2ec8345132e39f427a8c351b1e308a740c21f079a0f0c7218e6d09ae13342e9870f1a3639f273fc2970359392e352855f1c9539f673d836f0296053c2404e7b86b639e623c85191bef00446fb4e778a3639bc4ee86f096db147c32f8b6c9cdf146c23c4db1851636c2736c21f0ba6104c014856f078616e42e785c71c8639b426980591ce639ba73ac2050fa139ce6e382090be217d4738c3f10cdd39be5808e6595223992736ce691b8e398473683f10bea0c0c2564e6d9b8e1204735c14b191d39a64b18e67928612144924e65975e258a731c9c10666302a730c49d0bde10f43374afd922e2bf44764e5f8d4e2924147806a9c6f005c1f98e369c73134c02c45d39b42174c2b783c30a3638e272ec5190021396e28384f318ca3966095812d055d395e4748afd1225395612d86f09ca7060c0364e51921224b403088de9c9f10f40094e4d8296051c03582950131392e04c806a9c931adc2a387208ba7174c10f83c31b42053c24e85191be2323c23f45d39c92087c72185d309ae13346eb85d11c93368427a8e43043e174c26b8b91095e0d147248c239b8a308c4b24e499b42053c10f85d3099a0f3426b8e4306da1c3c68dc25b1a35391e2408e45992e12b2721c51b1b41390648282cb11ad38fe47d82cb1199366e00980111b35358e149829500dd20ce039814715b612b22e9c21f08260cfc1e180291932005c2e98833095a358c71c4e3b85c2239271cc3690d4e0adc23f4d638032005c376851f1ac61b543bf89b49067087c2098c9900520f341e1833f071620cc71c814f1c7638f628c80129c772e4425785a51b2a17442e089651b8a2e446c14d959b2a2592611c6c11846259a6cac24d04ae096c25785a50a0e168c6c18d95109d38e610f833f0052005c71bc5d3095938ce58d86c49c5f25946e28d838fb21b046abcd830fc520ce00b85d30a3612b22e9c121028e042210fcd57043e15bc6e388330ba638bc0a783991c6538d601a8a009b63320c157421f843e32fc4198e2f1b62174c1cb8e339c4e2e326d8c21f197e20cc6ab85d306b236c41e18c7508de38c666a847e9c5f20cc6ab85d31c5715cc6dbc7b30fdb00c401a8480843f20cc6ab85d3067e36dc64a84a51b6238ac377843d00261fb40378e2d1836141c242821e9c5b17442e0866e9c5717cc18184aa9b63096c4c6806c9067355c419856f1b8e174c6d8814f1bed36c66ab88330ade371c2e98573078632f45bc803109012de65bc800e9067174c6ab8833197e38246d885d3197e37da711c013001e00d46478a009c13378c2534db18ba6355c419825b131a01b41e18e229573254c4b8896f1b622572419c33f1b6e37c441984a5157210f464c80570f3d20ce19f8833095537c612d8bab0f3d355e2e98d571be238241cf8e0d93d2041c3e84e099aae) (ReplayFast.packedGroup 6 0x1f342eb85c11d3a39ec653c775017e329a2a4ca571bca30e403486d906721dfc20385490bae1a9c74f8e511ad5295e03485d114ad3b86036806f00d61f4a52bce4314ae375c0344ec385962412717c119121d295e03485c114ad2fe60ea82ba94af01a42e88de51c5e286452b8ee31c86379403485d71dca3ba471783a11432295c10f8bf91d7e1f4c7618ee11dad3b0e761832b0d4a3bae4448c889dd32364773c2d711e13b967178a19015e379452b83a11c863b8c5fc8ebf149201b43e94e2f9bca0f0c717481392ca25846ed88130fb93b8e74f89e915b601cc6ba4ee180c21dd276fc8ff1dbb0b2c4684af385a22ddc5794edb91b23b6616589069daf329c46e4ed5919e0b5c4734ed3931e1592768c2891bf61a9c728c177103538561a388fc9bcb172c0344549895630fc560433d8e021522034c069067a38542e785c71c8637947688e109bcb134426b8ed11ca202fc6f24ed189a21c4c0044e1580d216e403485c71c2932b66568a209d9f218c3624e159c860cf42578e1512ba25c44b4863912de3b3648b8e5b944229940114e159c860cf470a80689c6318e40114e158af60f0c1d285cf1c2a11e428380bf1c2f231416f88dc9c2b104c72d8da0978f0c6419188dc867b01a4721833d0da61b641e185c71bc21c4a19ec0690b8e38c419e8e4300d23b345e34d95992e129a5e3c5cf1c2e1c346ca83a512ce2e442bd8da109ea14645c18adb0fde385450a8bc69d9b087c1e18e7b1b413b2e48a806111d53b2604980309d8f02fc4864bfb97f6246a760c919121a13044844e31867a38c2753c14508f938c60398adb187d0cf603485c706792e86059846e96ef0fc45d0433d867a0fc45bb433d9c8601a476085cf1d8e0cf42bd856f1d4e38c4154420d841a394a763ce430e1a36525c9c3f117253b1616d88f09d83390c03483c3079a0e942e78ec51d820a247504ec58e1a141c29d4de18a0e3782718c28d051e397c7184ebd859e241a718c06d1c610cf619e8ebd00d215bc353828d1d8937862538de109013ace0398eb30a3a129a6cac5071b293b161478e989d871e943534ec19ca202fc6f28e1097f33afc2868eb3094d1e965fc8293052a1e9403087ce9d7f0fc428484a49ca717c45818e530cdd3af619e828907863a8275dc8ad05c6231a75bc0f900b13aae00780fd1d5e0162718cc1b1c3b0b3c6344df38a361bd26a9c8d518af0b2c4814bc797220c4470e4ab59aa60642415c26311991d4e13e8902819728ec55a882a80d301a461c80cb178e0f343698e430e2614343a984a6978f01a461c80cb043e2f1c7188eab0db238242848a191d3e04a41f580590efe0f441168231044e315c2ec8eb70426337c44486a5057a37cc75ccded11d937ce6f98c751a493ade58181f09d5738c40348c39067e3aa628384a49c6301a461c80cb078638bc3698e090a361c4a6f9c2db0f9d315e7548bc798ae01a2168c5ef04aa17d2034cda10a3a032c1688eab0b8a368472180691571099e133863912022a0c48a426792222a0c47e40698b8a14643e983c31c5e0e841e8806908de33f424e849f040634242fa806d1be61a9404c80c31a4901a628c87d31c6201a413382030be209646e5819503e11f4e00787db0f9600445e387d28387080c0e1806c80d338c402c80b3015a01a2718c55f1b9501a6034806d1d6e0a4c7184eb79d423492034c01100d138be0148e2e8387070c0c14eb5842601b2759c0710cde3a4a74ec4a507e211bc7048e9d1d6301c43374eaf8cc2080c2f84ead820601aa724c91712a625bc4ae8e4912d1359e14a8d669d570b4406585d91d530f0c2ab8b7108f227b428e8c8f1aaa17c42d1820314fd3a164c7888c9b131bdc68584a485a3032c6e2838b0b4a0b447218d89095e259c2e289651aae26a26c4c7cd1b1139fe0d082a89b4b23ec08c89009b13390c19f85c5094a141c16ac92512ca259c4b18485127e36244a242d18196087c1e18e4305a21f3452b8da512c6176473f847f171a033c06182d49cff0a346c647cd8f9a27a4742846e9a1710dc56d4595844e0aba168c5d900520ea419f805500ae12942558e9f187e2e1464b8ac1002a16540d58d0b12c5032e16883c3019630e404d86d90cfe39fc1d08be10efe04a419d8bf31b953a961a588f29d47033404c4dcb88fe22260468b8c8427157c10685f08197390c1688213082600a42348cfd14ae17541e688890196372c2f38e5f1d4d372e684806b020612b40a68ea7051e0262684c55f040e17d2065c8890e1e3a4c5f9869300d6088c115822d0be21a9472582af0196372a444c70f1a121a4c111822b04d208b42f885f30d4a0fc41578888842717541094e9b9d3e11ba74acc3f07d601c474984a7029a143404c8e9b04dd3a4e07c81031d360162109c3c3042630fc19f846f0a3a129c08e8c970901084e16882131a131934684864b1d49084e16885bd1d260f0c10f8e2f074211bc74f83f11d46084c2af85ed1d2a22240ed805904d20972749c2d107863a4c7504ac99592008a753c0bf1762245a752cc1f05ca306a109c5f11d46083410982031111084e02c8213015a01b2751c0b7015e01645f987ab05ca1f52750c47f0d4e033c2af80309d3f129474284aa9113003c60f888918353a762538e090cce023c74dcbf300d53a663ea82cf0fc13a5e6ba82ae9d2b)) (q (ReplayFast.packedGroup 6 0xc1a17ec2fd03a20dfc1c0820d095603fc61f84f5043e0e2c2d2861d072a0e5c374805906221a34145857b060d1a364928ab90fb237146c7868d0fe23bea346c4f10aca38ea30ec1d106fe0e04106839f1de90bf60e8837f0702083461f84ab05fa18721cec34b12050bf607f839d05fa1a341ca8c828d1b1a3433f821f12c61c3c5d88dd10a12004c409c1c904b90e7610f839d05160c1c1ca857b00b10e762ea839d003206b41ca88128af7080471e439d8af60e74409c51900b2004c1008d2c8fc30b3c4be46819522374230ec1d106fe12ac61f80ff043e1874145839500b2320c1838201044615bc009461d83a20dfc1c0820d1bb915be217843d0d250b7e2838e68841b30fc5bb82d10025074616f8069067a087c1c585a503a208341888681094a129c7148ef313a22b6c17e8d8d066608c42e880750ade37142eb861d02fa0aec1638d571b12363c6ed456f8ade173430e4681841a074416f8069043e2f8c64a84ab187e0bec17e868106661b4c37c87050d4e2e346c6817d04361464008825d0bae09d2340c51b00d208340e88be309560bec1888eef1b1a13d434089ad0dd3363c409461d95223642106c1d100d2087c1068e291de60a5c686420d97c630fc71282971cb9074616f8069043e187437487b3094a129c6958eed13a2041417e823103a21bdc2f386a683a317441f880690fc2157c0e8820c8fc317441f8806d1c5a17c42b787e08dd31874034821f1a0e1ba419a833300b2101c3e7cc9517191ba6340861d0a36087c0348d070dd21f3c64a8ef10fc3155c77047cf843e01a468382df086a2b3c2e080670d4d1ba610f80691a0e0b7c2b785b716ee019c52d461d80d2087c5a486d91b6e146c30e4305860a17d230ec681043e01a45a482df0dd21f3c64a84ab1dc2155c30e85f48f9f128c18485c105323b82374c681043e01a45a482df0ade16dc57984a306121b6e14c8b8c8d03174416fce0d16e201a419e821f0d0233a468382df07861b6c3e78ef1080e344c68382f918463a7236dcb7119d20b7c1e1821f00d238343408d070db62b3c36c8c951d391b6e5b88ce905be0f0c10f80691c1a1a046838b770fc232546f285ef0dd21b6c74e47e19c1a2dc467482df0786087c03486811a0e128c36c830905323a7216fc5d505be087c0348e0d0d02341c19e83cd0fc1341e55784a30a911f8668387cf8d4a2b3c64a87d50f9e00cc01882c305921f82567c6a509462b3a683cef1080e344c6838ef109463bdc1878209041e17ac02c81291d1e3a5471342df9c1a01a410f8b490baa0b7a5a4c2971691390e0838b8c85bf33a41e18e0d00d20cf416f4d0798463a3a16fc2df067e372c2374ce98d0238345b8833d00d2087c2b7857b16ee39ec2e48d071de2101c28d82f99de2128c2a48b7700ce0c3c104820f00b204a417c8e431c4d0be63ea8ce90f9d019e14c82f900da019a683cd070a3633066f284a306120a646604d07852e08445a9818285bf325461f8d070faa0b7c3e74e7b8b8e39ea77bc29905222ebc3ea4ef189560bf42fa4e7b8ade1a047068b71067a01a410f8b770a3637942518e7b0a930a5c2a44e43829a0262611c5210532041c4178e268d0338345b88069067a087c3d984a5094e34ac77683f10412390c1e186810baa308c1838e53852e33066608ce90fa9308e10481050f6627441188e6f1ca6157c77046819c860cf470680691a5608242538105094a0fc45b8821f0bb23bc41838a5918461a0411b4ef18f6627441188e8f0abe2e8c5ce80109c8701a47068d2b04121ecc10f8e43060e0a5c3f64e439c1a01a44e88a5a9c1b383419e8ddc9c1b01a410f8b711de238347218ef717c630fc77e85071b153bf627a82971b1e259477e8ddb06223976183820b1cb93bf63ee8a051df7259c77cce210dbd3bde14b8ef3040a0c1c11685d9032a0f44353817d03e13bd64b18ea91ccd3bce25284a7080e03fc02c4ef180d238342b788a29c1b38340344eef97c63892674c03100660b2416087e096e301a410f8ce916e230d4777829704220044082830e9ddf33a42ab80691cea2e32776c0691a563b9619986d89cf73a3c73ac2990d4d394616f87aa9ba3258c47482c911fd33a603489e9020e37643e841d18ab637440e88010987308140c14b4d99d2240252bc34b11f91526108830e867b01a410f828b067a1524209846919fa320c5a68db0935b15bc35347d7869623fa395ca6111fd152610f8069067a11bc05780b705160e84641805914ae0c1a19ec069043e0cf4209802919062bc40838c38867b01a410f8549192a29541c585a51ca20ea41e683c300ae1f5c2e885d70b820cf474e8aaf135a0c4421fc7d91b8a253c2b2872b0fca10fc4b249ad85160c1c0b982a8887f376c3648e1b13590cf664a8a5505160cf473a8ee1155e1f646c7821b087e1f4c10583070622259c13a8e2112b209740d881cf0b1a39043db8a151bb51f5e034821f0a92325473d87d7155e39a274ec03114023b8273dc069043e15247544e75820a14342544dd19ba200426c1c1051b053946034856f160137f6557806f1bcb17bc168866e987315ec14583a3190636c41838af10cce295e1048e748a930a2c203833f190615ec1838af11b62041c3338209040a37f2034c21f00d2390c6f28a5718721b4c36c87050e0e152459283c30752) (ReplayFast.packedGroup 6 0x2ec41f1c2310c2615440cf877f07d62eea1c8c391056a06dc2bb847b051212f40d282ad15260ce43bf84c509b616142a985551d3e22241f182bd13e232fc4fc44bd872218c423dc5cf0b8e0ad470243919866258a15ac5c7036e019c309856d098a15e407f84dd066a302c15a828b144e1ce46e9871307222aa41b743918a1a129a15ac5cf036e019c3098d98836f173c15a81b712ce34346df42b5836e3af44b8429b8a0e11ea0dbc577036e0ad42c8829b05120e4214dc1b70f4a23b415a8551097a245c4b785c70aee26743f78a15111a2bf42fc84af1b222bcc5bb83eb1d66341c6e3832b0cd20a6c746499d8f4a25742e389690c7212f401189168edb12b409088248b2306dc15a85510f4a171c25e891700c22aa447642b58f4a258a0dbc5cf0f4a240c4ae85c712d218e42d284bd122e26743f88ac70eda23540db82b5140e16423d2c5cf0f490e460d28551072216123d2c7a50c6230ca6abc0c1006134de1448585055a154c2aa8eea9a1b15445544c338b9e1f823d2c4bd0b8e30cc2a885cf175e34343d280be9a1b173c70b4c33897a171c2e78e048f4b141c23c86a707621e925e9c0b71b192d362a885850d4e202c0ba829514af26ac3ea497b863a09e417647df899a3232318c2891552154c2aa85711dd635aa2bbc57700d112f6033856d0af218c430a88250fbe2a4425e47df81fe0a2c6418e5916ce0c3225ec0670b8e17e42e78baf12ba25a44b8896f11da18e44b886b3073a12f44cc472b91de0b2448246818d022f4c359895f120a18e461946818dc61b7c5a6863914ad18c6033856d15221a042e380670aee15b44b1828b1b1e17e468686310816105c4b28967094a13d439587ef0fbe25ea686c28b00ae34da340c0670ada1a021cec39d12e1330667e84a698cf03fc1a142f98a3e32da033c06905f2319c2a88585094633046868d9100ce2704618833500b20fac64a8dfc80cf15441188e7300ce30c2686c5510b9219fc40585f09983398c3694c6792c6173c2e382f918ce362c4e083330e26302a633c4d114aa2ec260ac35b06b200425c9c6d9181613443894b07852e0c3c12e81050021020614c8080894729540d389c085f301a42e38c670aa233045838c15172637941f584a307e61f5414c8ce905f2320c1844ce99b8e053c6834cc18aa20a5c55782111aae0fac1f885f1033a016433780ff1b8e152260acd9119d21f52583cc67160e319c2a885c7182a2e4c6f283f305f2371c0a785cf1a190be65c98de507e6128c24e83eb0a920be46604c158b8e319c2a880691b2233a460a87ed03322a445d74ce98532041c69687b3095a39cc6e383eb07e20164674800e9b230fcc1c485ef087637926abcaaf0422060c1f885f104b219ba633cd571b22258c2b8828b055a173c2a98555111232241678d25014e319a533ca670dc136465808d569b1b33f42394d8787620e226abc5cf1b313446444847087cf129c25280ff07ce016267acd1119e934b608387b30eb20c242568cfd193a04b420484f29a2315542a986a50c3a00cc3d582c305a6319a686c011001e39446134ce9829633a2683c00f183533a6095809899cf32746954c7d852231f2027c64d009d32762678e3898470fc432585ee97d31d6467e4b8580d22dc6266846a96370fb400949cf80ae32723e8c5530aaa1f424d6caf1061a094c10a47cd8e3e1d82374c61d0d4d1a3616d88ee8c3b154c2aa80308af7004c08284ac887f0c8c47643a98046244a19ec34917f50b7e7668970858f0fcc5c6406980d2368210fc8c7036e23d20e8cdb1051608942bd40679d16082425083f10c3a1d64033830a8357089c2fa406983a206ac24f849d09ea104c10f838b0b4a0cf4283851b0a32147403483c30b96175c2e0847f1932323c6f282c70d4e381c14489671b9a38844a789590e561fc456384c911a206dc47f42c7858e0b7c4e042c78b4a13cc09682c680d306ac24f821f19fa0e5c034868d0eb10b7646988eb05ba22e2163c30905160a4421f82c7064623a219ec5d103a10b7e19989ce83a3074419e82de83a30e5c0e8433d83a20e040d5849d05a20e520e8c1ab043e01a419e81d107511a3630e86da8753104c34683a9135a0a64729468d893e33f430e875905321f4230ec297040a0c3a0e8c1ab043e01a468386db093e0c3c4d6820919fa00a20d5c1d1002e0dfc1c0861d0356129230ec6d9095630fc35382fb18bd06ae28d81ab09ea07441bf8381041a1f3428389671722259448983491636387a1cac5190a3a004a17ec5090a1a004a0d5c51b0a0e07441bf82fd09ea0e0410681ab043e0e2c2d2861d072e0e641ca85c30d1a0a445e5468d9b1e259c6c38b4d14ae259408c894e872b13d41c0838b0b4a259c6c78a910d4e0a2c1ca872a8c3b0dfc61f8e3c8a87386c4a143959b8a1fc4278894f11d22fa446842fd8ba206ae0e8837f0356129216acc5f1d2d06ae0e8837f002e0bf40d584ab187e36e20d5c51b03a20dfc25582fd002e2e1408d8381041a0e640d5870d079a0e5c2a18925072a171416a43959d0e258a0d5c1d105fa0dfc1c0820d073212ac00b8b8500a630fc62f8e9f003217540d58ce712c50bf60e8839503a20dfc25580ff05fa344436c42fd8a3607441bf8381041a12ac07f8c3f05fa0e5428c80130702087c02c82010b8a3994145857b9906))) (q (q (ReplayFast.packedGroup 6 0x140338ab91ae6367461c82e11b450ea62af818285c304646c2429b800a1c340338ab905360b841d487df19770b6c47247df8d1a0464210c2db11d50b8626687df143211ac05b83cd08410a6e283800500ce2ae414d82e107530b6c47342e1853600140338ab905c230e40338005157212246cd84bf05b6229a14dc00500ce2ae414d83a887cf320c15443a985ce0b3c45a84bf11f90a6e002870d00ce0f9c1d4895112aa243c31c8e5b095e0a6a638c123024a0aaa1d4c00518720f9c386806715720a6c2698d0909120ea214dc53f0a760f1c14d8c71094d31fe5a18c648753327403380050e1a32ec2a38dc91572176463f87ef19d2070c1d44d0987860cfc7234ce9915638c445c4c7f993a12bc3d78a15140e33a425f81c31c660d561678904838706843458c6506aa31fc00a855f1a122fcc0e18e70875338841d44ce99156288445e43e780ce00142ec870d197632140d08197193a0f9c3d98ee09977133c227853a9873249c08c892a986733840344c1b925a122445f4bd597aa35bc38b4bf78c1e09925d1c2e7117d2a6e14b8c38800b00144b885d51b69295e1078080949f0a5c186488d84a60c22100c201060d21be5558e749013270424e849f0feb0ccc1048e8b0d4a0c3225ec3e3097a192c3268cbf183512f623983e3016e3a7c4f1846d07d60fc425e87d50abe33a23f3c29310dd18160548d4c8987130c30289a88f53381425647858d82223476045798abe308c2bc80108c0f00642ae8d508af31934109446d8aba0fcc1c48a9b172d10662ae83f310190d563f68c65014e0ab2002c5d5000909961f58aae84930fac095805883ff0d141874133853234b4132800e822f018c1f585f481eb15741f98c23009e15ea031c28b19760162002c11700c603d408b8963022e04cc48b896f00ce018c2fc895312ba18444f1860f195e044448b88d509ea00145c2846d017d001627a891712de151c44c8861104616944948dd3128e13f427f8ddf03fe0d540024133822e258c08b896f00c617e446a806712a62574338861113c604cc5c288ed0af22ac2099c06712ba254c46a896f0492044435985f90a8e226443088230b4a24a420c8947009613046ef81ff0fc61f743f3871d158e28143d48793036a293c09944198a0e339a124c0ff022217e42a3889910c2208c2d284f5198224a4673894709fa13fc0258ddf03fe1f8c38e8ac7036a2642031c11712c60924034811711aa106403184d704de3702031c11712520924034841911aa0b5c47680630efe09bc36a8947138219fc1658bf31206181c3afc4871175181e14482ab0552029c1128a568493045c12489628af3263c4cc4249822e09246e14451820e0a646968a1f061e112628e820f001d110e2af8297174504ce4c88449026614ca20dc2991a59092608b806911aa09244c1832185c622ea178ca490fd9092608b806712a609244ae40058d66151c0028645192206d2002c9910e821e1400241ff8316181c6ee40058ebe1c740888443064213cc3f187dd094e2b1c3b780e7000a07fc1784249925225bc46a8bf70492245c65684c1128e0b2c48185070af1092646a896f1a4e1acc2a386710b4a0a2c61989470982377c20d8db900ae0fac22882490c6e192c32686df1a0e1fbc0828a1510110926387824888371304359889910c2208c1a286e30fe21fbc3fa8ac7142a1ea40da8065008e1c743cb8dd108360b2c4818e0d86b60d646834dd1932211240a985329867114c6198c831b72374428685091a0e33a4107855f0aba02043ea4e05955e041c3ea4bf789ea0b2c1718bf69bbf18144ce8ddd931e012a693c18b131e349a6e9c4f5059615e44814dd199060a2c6e887b30ae612943ea83f10abe0844027830d020a306a6e8cc9d041226ac040830d0faa12845574dab99fa34aa6c3c2071bbd1a2e2ae83f31b0d045e73681170d1618444f18bb1170b33f405b846e8d17045c5c2806905ca232c2458bb11306229225ec4a70ae60f8c2398e931b5511b62668a0d18da1a2c75f85730d0a19fc08d813d00d212f40ad821308da02a401a4c1f801e307a6dfc41f0b15106630683eb08a2136c20c4d819b6e0d5c6c0426f8efe1b6208bc2e5118e39f416782e7022e230a124c26f0d2609242f94db999060a2c6dbc309060e03fc6864d739ae6248a11ec6bb047935ce24289409867183c0348c329a4f181c1928b568af3114c51b80d11ae6349c30886850af1363647c8bc91161203e2ae880e9a4f11e423e83b50762033c10987ec836b06d432284c89a1b082402c4c338c1e0fac2678418981700b4015858e972727046954afd87d6106256ec48911650b8647282e11241281e2d2838b15ba01a243fc22510fd06ce235868500d1001600281b3075e163a4cec38f0c0a1592031c4d10e12018a3d2c13d0236056a2c8c4cd18d915e664e853a897b283422984cd18da1a2c342813d023601a40ad83d501b211b223dc0cf076200d215acd27189a2a4a0dbc2e505ce2292033c2b512e206dc2bb847b0aa2184c033858507223b1223dc2b512cd0f8e057847287230f8c25e42b5836e15dc2e382b507221544309858508f615e40cc81a3177627041f58c310da60164389811f143915e646a861317260f8c6e0447b8b9e15dc0db83910c2615442c285c7056a11ea25ec1a7138230c223dc6131726) (ReplayFast.packedGroup 6 0xfac4e44acf89b2135454bc47d1cde325c1d88a96879b25ec2668a0d159e04f41e64acf899a38224bdc04f0e29212e1b0841b00d51ea62a88c22809f171c027467f827a046c5b642f9881212b214dc6b712f506ce2538473028e35d207ac5511b8e17c453e8584809f06cc14d800501ea2bb44b1804f0d0a2c4a027c20f0cae0d7c0278acf0be503d60028b0b053600140d9835f06c2341c07a82f888db0fc460840f5800a0a6c0d9835f06c2341c342896307e203d43d441b3853600140d9867f08da3074576467f853600140d986fb0cfe2bb4377896304a633fc24e809a8cff0014236c9630df6192437841b3800a06cc3818d4c83670a6c00281b31b1a19fc5a0867f0d0a1bb42ea88d50596240c1b283631a0e39b41f8879f139e12920d9c0051ade001428d829b12c606cc342846c897b0d8c683446d8f6e01a40028649053625744a985470b4a2d045c285791bc223b442584bd08da33f43ea8a4b051e02bc6b581a11035378616c88bb179237aa0d9c91712de285451084af0365377e00880130f7d35be28d8d6e97d3127c5f44ddd86be2dac64749b588e6206c156819b19f9150e2a18964870f005c00c8387136937565b68013152d35366a68b5c85370a6c6e1c0051b1b39bc28d8c9308f935be5858d4d9cee2e1628d8b168537001428d8005170a1c0c6e88dc305362f2465dc2cf11e92e160028b850d0a01a44c18e6f08e211f469283b507622c2c6d9888898370d7c221806c97a7129c6ba8472970b17545d84afd811e11c2106c55d07e608324dec107137a0202567cacf1615212e0298bd28fbf146c378444f85ca231a1bdc0c300610a6e24282cf0a36363211dc51b0fda030c23e416b971a029c0838d4c80cf1eec3e3863d099208ec33c400582d6019c002897105361c4c4b38b1d1d89019e0b5896702d625c4762829b00ce00140b5897106f6186c4d185d91ade2e1460d437b89a201a4227826f1d89070e74f847282d7019c0b5894f02d6019c00285d90536254c0e1884b02d6019c1bd88e505b6254a1bdc29b00ce00146b785d88387253c65d8afd00a634b45c287de82d70dec4b1837b12ba00140e1829b00ce17640f08dd502d623b44b487131bba36764d184dd1a5726fc36b416b9baa00141bd896912ba070c14d80670bb207843898d2b062236740b54dd586f62574002896903860a6c03385d903c2375430d88ed0a0e2e4c6eec917062605aa6eac29b09a20dec4ae800512d2070c03385d903c201a422786d90622344c0b5437b83860dec6e9c2db05ce229a6e8cdc3115a12144584dc38916122448f4dc1894e11f40498c5e985f30bc4714d8584120202693c4db1a261b523aec25102f2077a391c10700dd0dee1bd896303860dec220c2db11d10dee0e1829b00ce00142ec81e11a4e25744b4844106223614389816b137e36720b5c6390a8e23b44308823122e1aec1a4827900461fc43f78ac70e8a1dc452187f906f6383c176808b02d60904391875d058a06fa6cecd1309b61b4a6c2c0371b0a268c0ac812901c93616268863900d2113c689891700461fc45638dc088830014693829b08821c4c69589a309ba1b5a695c6d505351106002896912ba18e403385d9006e0a6c2d284d11b0a17e44d1861b1a56245c01187f10fe613c456387c7088134ae0ac80ff1a5604bc284850d014a341c107830d052e12ac1f9806c9b0b0a6c26886d89a4f0a6c6ce8d271346049403380050bb200dc0e18ab71b35349e0028d850e26349c369829a9b831fe41d58de09b570fac6894d9d9a4e0a6c0028d850e261b5a6c2c1c3097e366a43dc0b31431110633b84410b4a151c31c8a0710f535464d186d89a4f070c14d8067000a17644e084d10c36349c6a88227045a26ac01b81f1006e366c0e280330182038c334814114d136064a28485124d3546002829b09a21c4c26e87329a4f001414d84d10e26270426e82310e65070e0e189630386257400289690c72151c14d80670bb22c743898afd1aa2245c01187f109e2281c6934d6f963a1c4c6968afc96cf03fc5b380629aa3134402a8053051636040318d2b04a60844284850d12392bf626889a300d22bf436c4d2d816205645b44afd89a231bc3bf86cd089f113c57e41c38536019c00285d903861c4c58e8d2d09ae11ac23786d706623b8a696c29b000a1c4c58e8e68999f0a245e4889b178a146428e89f8963b333c63741c38386141c6d08b708387141c63f84d11d520cfc0e18d270d4e11e455583850ac205dc58e4d278a0e31fc26884a71d521a2c1f5877f04de186c4d1866701fa0abc0cb87ec8843108449341c3897e070c684c2cf11fd070e2838c7f09a2129c75483eb0efe070c619c667055530464068daa8c0b041c14c860485370a6c002806715723b1414d8c33129600140338ab91baa0a6c619894b00ce001455c8485182224b2674cce119f930ce002806715720a6c16782e7120e12fc45f47578eae0642608cc8d016a260c6198cfc95bb04644a247df95ba2482346c0491a550f3629e83cd16e1108624488b885c308440c1429b800a019c55c85d905360b8421082e7059e0b6c45988e50fbe23ea210c42112820b3c24582db11fa22d43ef88e688431084346842112920b3c24589050fbe22f2210c119128a108408c848b059e22e448087df816a00dc60842e18536)) (q (ReplayFast.packedGroup 6 0x2e440cc89c117760fac254408b800a025c045865f0cc2341c04b8085009e00145c286f50e2a28dc06885cf1aa5022e04b896f010a154448b804f000a022c2b989a1094e12940ce80e707d6240c14d85f907a9022e0428097009e154400286f107da1c5464e8617078e3abc6834085812e258c0458097010a0014330865f1a0e05d458e8a49079a1b2c11d43cd8ae63ab4253423b800a01a432f8661198905d604b8085000a198432f8d0711da025c23e80c705b222ea045c097010a0014330865f1a0e25744a98547009e245c4b485a512de1adc2fd805106321f8c3ee80f509e21dbc514856501160d9437a8715000a198432f8d0706ca25744a9854709e2281c567805318561a9c3458d66810b025c4b18005047612941f58085094e26842b9804f0bb2025c59683cd07aa268c36680fd0faa05d408e828d032e0aba0bac097000a08ec4d081751d710f56749880d1a0d0f3600280850bc21bdc65e8dc10db105d61ea8174847702144e0861b012e001411d83c71d5e0fb4683423b810a270430d8bf309ba025c002804f0bb215743ea83cd097a23b416c823b117512f60028bd30bb10f364008b9507aa18c44768d0702ba0b641f888bb095a03046ba80da86ef27244144085812e254c027896912de17ec48b8005010a268425380e7033a240c14dc27d0d6e0c64028834717a106765658b3102eb12f437b4085812e254c027896912de17ec48b86b70b4a12bc3608e490fc61f743b7808512de254c4ae896909e228a448b86b70a8e169418c80f502ea2aa4045c8611046240c13e834705de0bb43a2816718320ddc04587cc82eb25bc4a9895d12d213c4514818507160014352855f0aba1bc437b871502ea001423e823b0eed02164b7895312ba013c4b486b70bf612bc36087e309e228a43ee876f071600144768189079a2dc4494838d16d60fb46838239010a00145a0847d0d4e0adc6f540f584be18f457a408590c2208c2af855d0dee1f541a2808505361c7c3b08c18812f025c0ce8cdd000a03d404b8bed03392c6e21b83f695db240416588d2952f06946fd419d800a03d404b8c5f033a00145a083ed152e129c252847d16361bac5764a97800a0fb45a084db09ba11f464b84ad16361bac54b4b1b968218c406782b71636272c0184c5f89a21bf4596419d812e067462f8cdd894e129421b8aec98bf025c0ce80f5000a2fb626d84dd17da2a5a5b9c33712f52bb623e8c9700aa11e41d883f6833b013c04b80f5000a0674253847d07da325c6e08b2f0db1067607a8005033a1b2c6c646eb80e638020cec0f509ba136c04b8005033a01d454b463186c61bda0cec0f509ba136c04b8005033a37541f6cb8516810f561b286f6833b03d426e800500e607bc0ce8367168107be039801707da0424256419d809e025c2ec80f5000a1bc4367807300d213744e08d630d4e2aac2b08109030205dc2568237085a10cc0f783d4812f03d402780970bb2184c2a885770b0a0e4440585f507d60674254cc31094e08c408f8058833b03d402780970bb200142a8861316e615dc2c28391101617c433089c1033a312a04bc0f5000a025c37e84d10a7e200432f86610cfe12a42ee8c50812f18c407a86eb094e12942f385dd0d4e1b6404b8aed18bd1bae00286310cc2197c07a89c10c3601a43758cc59492312e23e8c4b1943033464746eb800a36343188d9b01ea001437589c10c3601a426e8c2b0d4e0a4c14a8c4b8d161fb2615c6a50bce391415e4aeb91f22bac47a4c1191ca151c4734b95963a2e5437b89a106c60d944fc8c8f13e118c600280f50c6237445e48d9b17a72c746d0868b08fa2d045248ca100620a3c04986a7094e12b42f089c10d9e06847484b9593821b3c4bdc1a1152518c626b84a71c1215cc25280f907d6268c7494159989a0fda07ac15912f603d476f863117611db625f8e4e836701cc038866a82eb13340d940f5800a03d4330876d02b215445ca817481eb00143b681590aa225ec2bb86f701ea134c5d885730d4e129c04b8a4905123a625cac65f07e20f1c64e84a496e7197c5b94acf993a3314252476d959e013c1e6876d18222e544bd815908fa2c3467a86a71ba231fc6154b0d81262c342568409094d2b3e1e6804f0eda3044335807102b215dc0028acf17a530461e6800517db10ec66e476d82b20f3400286610cbe05d62bb85510d1611f43538c8f028a033401884ad02ea17742c2460787e615cc3b686069723068c5f6497b8b9e05621e6c04f0799243e1da8e6e901b084c755806c879b2b2c00243c787e2203207ac82501e9093e3ef81f183e21bd20acc1591b8507c612d8b8508fa277466e8c8e82b30f340ac892b09120b3c625415992f60f345b58c111722001402785d90fb238140ac86f70c6e19ac12782591cde16941d583cb0b1607c43db81850f5e28544b08a291bb60c644874159800a2e14737847d1bc227e41e583c7049a0d8c0ac81f11b36068464e4e0592460b3c47e8489097e22d2608c00516d630443308de188fa323c0688d4d818e349264dc9b9044e0d02611c2cf11f530460028b6b18221bda60ec1410296038a608c04f0bb200146d0868b170a11f473789f9191e0f2c12683631a4a366c11d819703e10566253853d192e05642654b0b8d821b1418c8c9a95db3a9c2534a0b801e004450587be9393) (q (ReplayFast.packedGroup 6 0x1afc4fd84c118fa13cc2ae855f1dc211440838a1f0fa6364c52b89bd16fa1eca52bc107143e13d428e8681001e0c4452b47d386b20d6c3e944f39a1e112435f84f315e6228c7704bdb846206ba579cc7d1a1e112435f89fb15e60ec45ed85f908f21eac60144f3853213ca601cd9309ea300a63ec4490d7e318638889c289e711440838a1f09e6147463e800e89e7041c50f847d0f6613cc5be8c6118f6323a340c6bf0d662b943404bdb8d7e27ec1f98af30bf231842b984ab09ea0e5407f820f0bee096c6c883070522300c5ed4d91846a0d0a63ec20f1b8e020411a89d698071afc02587dd140a1a0253bc0c914ed11266878a2f089227ec72087ab180520261188c7a8f570a445e480c9178a146460a8c8888931eac6c686a51012041c6c88a1f061a11244de48098abe15745c647ab9b1a1a9c4048299052e31f416587aa960b2c146c6cd9d198d2c166c68b050d4a15742af8b8d020e364404089bd0612083c28e836e9b231b3c68983eb19292c1658286a69b1b0a44548885f0abe347c3348107019e0d6c50f8d8593f20afa68fc03100660afa582c29705322e34404c3f31012268c3658762901308344048b049a1f343c388845e9a1f347c2a886131a26343c36c4c6998d23a2a6bec3f1095535961ae87e69ac70a0438f4d3b854e0c3269bce210dc92fde145855f042234dc6be864b002204141868bf71905349e08389bd1a4e12b269bc64d041e35f25b3cc01002236f4661471985160cc45b38d8506ae00cc036806b00621c625b3c9c114aa18645b34885910a248a697c9c900b1349e1f58c8293af18d442d89d695e70fcc5798d9105a239845ff4d1f8aa218541f582d11bca2bcc73083e1095a041c6fe40638c2a018a251c5510c26128c68ec58500d21602687c9c104123a2c7398c6989420c2a552cc01026a330c3e549d993b2004c6478c6918fa2a9267ac759042933ce14882ba8a43148466ec3610de911962328ab095572aac5eb4cdb85ae234266cc25f0cf1331e69386d2998b0d8466147bf8f7e330c1ea8c0198020a64083882e998704142a4884a8f7f0d7c6de836100261efa425c0710a42212c2bdc3f30af53006330820f1802157465ec3f30bed320628f813507e2197c4cf84ad139e216c18185f298c3273c42d4c5f8dc61b7c1a28637088513ce0388105094e12b42048b7d139e13cc186812b0266317c1fb80190429317e1f9821100d531666d28904910b22144964c538d6e1aec4b94bb78d7609f45db424b834a2cb40efc1fb03ee092c0ef4c418aa23102254c5a709522cd2097c0fd025d312e2a8860b1b8d2dbe2298b6e831f17fc0c789e6821f00540874577802a15da2c9c3630b2516660a785988feb186c3fa4c2b8aba392a612c457185528ee14a8cc28b4719643ef8557184a28fc37885250b451c263848625164e34722d1c9f90b4628ec12985f71b8e102c6644b6796ce0162099c1070265176601785d8821f343c087469f8ad61a7a2bbc2950aed03d62d380f480cf169c03349ad851626b23e9c0130fa5164e33285928b3301c42cc49c58bca271256bc05719e51ce62918ad68a9b0a2c39c41b98a9a06e2505c013141506d62d581b483a3015c0e84c3988d23b8a615c6b51a5d306e28d8cda974313645d04c018cc2306a5f6ce370ae52f4e1468d1e97a314446b24b998abe2e6219ec2eb06792b762838adc972b0a3469d4b9180ea331a5c2c6dd1b912d961bf8c60809308d40244b638c2630020dcc63d037216323d4c60b0f512d363668b650efd11ee23e847b08f12ce624388b8966306945494b2d833e320258ec2d114fa17d258dc6eb0ded2b264b9896b159e2b243fc4add88fa11e43808c92957722cc243893e93f7252449f894115ba252a442cc39124115c6047811d017507c604286b082b302fc44240858ae2056404286f903e227ea2e6cabb0b992bd64728b351181173600b8b1b095915c604285cb0ae115de0678c88878f15dc1e34571810a05642b885cd0e0e2d8a2e6c0850bae17342b88ca6956723143bac2cb11e517360ac847d019e022c23c8383086600d414986a70abe17322b8c0850bae05642b8847d011611e41c184330b9b0fdc02a84db1b2915b646582cb11f10f1e2e6856d155105661e38159010a175c76a43c7810a172c1e345e181ce2aca1e3c15906a202141e385d71c8238fc3ba8ed70bc217ec02887e309e22ac462943c786560f1a3dfc00f0f7d0cae23e80cf01a211e41da83b1191e1fb41b1832a8bc3234c16b88ea878f17840ac8351163a37fc1e38af51dd12c76765896c95eb046403088e4959f25ac31c8972930b01cc758485b882e18d2406c06b00de01b46ea45d9806a01bc62c457186a217622b6c5710ada34da400c62b00d22dc46eb4159810a172c0ac47cd851a26120acc0850bae11f423c8c7f01160ed41d886a70f6a157c0ac885a8f6b222440d45e18bae02122ecc47907620ed463f847d1b4208ec52486a70116312c0ed88890bce17b41b4825d04ea12f6115822d055d12a63da8acc87db2ce436043c7878e246a1eac00f1bbd0f1e717891486a31744042423b94920a2476886a719121574444419d86a2242204bc4d71659021604b808512c505d651b808b894a33642564085810a15dc04b85510116184c2c2839102ea23541658b4d120505d62a886130b0a) (ReplayFast.packedGroup 6 0x2c4608184ac88db197c1f889e108d92b4626b861b1dc92a9616181b11489088e2f982230d2127661ae89d8941709b40d081fa93b30acc1488d350eb2195c32a810513b127a65978ad093872fbc477484b820611223efc6590de2006c26b87148fb725ac2d889548faf15642ad806a8ccb199456540978dfa025a372c0af0655006e00d86c98a36265a30ec9e908d5181604583f70892015464b41cb83961682195c28b1b620cb4112830c858f198c58d401b8036146c195420b85ae22920f8c6a50711006e00d86f903e2082c1638c0102b21b9423687da858f006c37c8965041707c400d86ff0df2146c23e84790c3a0eac3ef80bd16d60b1c1d8824f145e18146478dc50fda253c1af820b052e2d04183863706221f441fb84a5095e1f5c36447df980205642368c8e8a3f13c4514446d8a3e197c1f8846d095a157439147bf82ba048c67c46e580e6212a0f8c51b03e114862d987208953330467e8c42878f1bac1b389f916210e160548470849f323405a8ce9130601a4358401b938637cc00d8b39049e0e14378865f078d0e1628f83c680372ce412781591802363429086e505161a9c42f8a5b0a8a0e143798135154a18dc4ec87db001e307c3df8a0b0952006a1c2c7df0c6e197c1c2424f8a36093a59ccb3900e601d428f86f50de2277473c4b3996721b943358bab0de10e1e1b386ef028e12b41c3844896731f7c12d8df2960f19746354af59a8a206a572c3f3193d2b7632e85f683df12b4252812103dd2b0e638815c94cf299c3584abb8d662b9436f4ab390fe0c3254cc439087a166a533c5c10061299667a830e93a3094412a859c8d5714dc355486f841218442f842f9820e0be43d947d180aa2dea394c3f10cb62782102c20506190be617c87288f9710444fc89dd0b3904ce1ca81328cdb096c3364033806600d42cf47ab802600443f645df89b6344c4e084dd1346082463444658d4e2e4c4e8841b8c361b62208c59f1606166a1eac3a31a250e161b0835f1b7a276400983d5001e1f2c3ed8c1f0036151c2fd84a8830337143ec83850d9100c60c08add00610f1e1b0835f184e0b144ec43858bbe253a10fc6370099086e21983d2830300c428381f108fa11e4208816f03020a2c3538385076a28bc10f821b0f923b7414586a71492349c770421b8d4e296c58687d0830300c428381f1082211e41e38577076a0ec420d821b10de00d414b86a7030205f43d58345145e11923d5c297160e0c1c187822d18cd106e20d82c50f910f1e2838479078e0b1c1d8847b017a1eac01a47d38fa622f252fc5af153d02061ca8081052e01b2232c9671b8a388423286b30dc21fbc3f98a150f8e2d5c1918af511d511964af895512d623bc23288d694a709dc5da47d78fae1f8a14cc29914a5281e18889d78d661b8c5328b56809b1acc02648a38aa2082441285f4911b1acc53347d3916a22e408c88b288370a4442f81591dc2041c20d84ad07e21f4a3e4c90718b223f23d5c29914b515ee2a1810508361524035454380e201cc2bd44118e0e134454c8cc71a26104429d40318062146c0f88e6f08fa0eac1da83b119261be437f861d191e0d7c6008b41083618dc3f68297078e334c6e28311145e253c4ac8c5d0f6e28544b285430d911b966b786aa8c3b01cc4d98361198606ca2bbc8e711e223bc65988e489e70154029863488a303246c28bc4881b09ac0e481f887af0b1447940318f7a00c21e3c55511450e56446830c858f11f423c80c3076218744518b8c84eb15741f983950c9a297a133cbff08fa1a2c1bd421f85161a9c3d58577112205dc68f85531da221fc2b88d3a82b30a5c62240bd88f211f422883b509e500c65178031017a236417188be817b28bc05e8b81006209d40f8851d09ea329c576815915661aec1a48e3f0f920eac23f80d319aa2a2400a881a833b0f641eb840d08a9056646782e3116900c651780bd1db628bc05e827503e213d45c08ca70d622bb40ac87f1158e13c41338edf149200c203fc19d1242087c03f4267919e0b2c47e40319c7e1fe42a3803082b3099c5618ea50dc900c61d5847f018600c4503880e817b375c13a8159145e02f4703828911220b1c35385771da205dc6a140bd81921ac459180bc852b0a544f842c7878e1ac205ecccf019215dc05e429593f2288a0acca2f04ea07c428c82c704763b1c13a8a2f03e2147457982951d7609d40f8851d15e628bc14a8519058e08ec0ac4295819211fc14a85770762073c01942c78aa2184c3538bd71bca0a4c1634295857e0b043528293052a0db4129825b197a01b2279c4cb089312b465584a684eb375c2248b8110de11245c089d704ea2df427a851d01a611fc1d584f28faf2b1c3eb44f392ce13cc3f88ac71576248c49087f9124d2aee55d8c870ff22ce44a24b7d88fa114426580d3095a129c0398caa84eb112410d8a2f04ea2df45794bcb82fa0b0a5bec35919e609445a38b0599b623a213aca91052211e41c28b8d02fa06041da8c15160e0c1c116827495e7146428e8df694af0a441ac8bca93af112451787ab1dbd26f616282cb11811f5e62e895889e71f5c69b445188f211f41c184cb09591126224828b1492296c353885f0e323b8422881071a4e287c28e87d3001e28ac107808119060cb41f589d70be511266878449160a2212224cd0f0892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c03480eb1a16195c32a84ad011619fc06e83c5183503ae28d80cb16f6135405c846901ae2c6c28d80cb16f6135405c846901ae006c034804f01d620cc37b40eb872e1814224846909aa33f426c815d1582375406e859504d20f3c34840d78516320c15540b996f633f426c80cb003601a402780d70c3e02e206bc0eb01962dec26a84d90a36006c034804f0212035c32b82d481af0a2426a84d900d218c437b83651baa035c55580af043626d206bc0d7193d0426065898303dd03ae065898316f633f428d806913b202f206dc7570ec1032e06583a1072e146c034801b01d630e40af8d0b0cae195425284ad011619fc26c8b6d1b320424419880d01b607bc6b381c50585057e07580cb0742146c0af84d9058e07bc31886f7106609aa163c0cb02be13640758c390a36006c37b883302ba039401b8d9881d7032c1cb851b00d203ac68586570caa12b417c8d8281d7032c28d8d3502be1364234810301d637745a0415f8a3618bc065410990963752065c15f08d6135426c81090196146c03481ef058e1bdc16ac65515de3752163c10908d6057c0f784d509b2032c28d836504d72dac6ea421b839a0eda0f7c51b0179057e28d8bc90212032c28d801b00d2013c0af86551b3200dc1ed8683070e1bd20afc46b09aa136408480cb0a36006c034804f02be36642478b41028e06565be84ac82bf01a46ea80d7070a327a097c2150805042628d801b00d2013c0978109020a0d8408184ad0dea2df434183d2825f0be408380d70959042628d80cb16d61eaa081c3610ded035e226821a819701a428d807500e2195c23584d9019618c406b8017161a11246ba80eb817a057406f40d7803601a4027865708d601c428d80cb193e13640848b7d0c62366424780d31401032e034865706be2d02027c5bd009d02e60d38586812f0d8c0e78293058501be135881280d301bc2858a0d00d2023c50c406980d201bc28584cd094a0fac00d80eb012e28342b989a1019611bc16a80b91a0e35d46dc835d1c39032e034806f0a1628340758097099a26842b980b901960e2c0f7806b197e35b4037850b012e01a426689a1198a006c07582f1188e25e2065cb7100dd02e6038866107ee01b42af82c680df01a405c83a50742032c28d8195051e02bc09780d702be0f3403781031d4501be0078b790cbe01bc67e43cd81720e84065819500d2146c097858282bf057c31a412f802a135c1e6812e832b02e4065839700d2065416aca4900d5065605c80cb0a360b540348397032a0f0e64780111c690b56034839707420f0c0ca83a500e23004330806d04260a3431a823504660b541578469094d0f0e26b826f0efe268c5c680b7051a0aaa0afc23504662b62097c0af09ae09bc3bf8c7502be04bc4d140cb8a36032c034801b07862dac23e80cd0866003a06bcc0101ad0f0e28d80cb09ae37bc25340cb80d2146c065819588da1732065c01b01720e9428d80cb07420e5c1c58069078612a4662806b010a157c623859705e211e435383c502f606545d742f192d2254c4b785fb05e106560ca81f68b2f3adc66044a98786146c05c839700d2006c3f6843300210f0e28d84d7094e3a9c28d84d7094e02e41d080690786014c5d084a887870164568810881970e5c03487df1ada155c32c89a1197e1f2c1e180ca85e325a4476891712a625bc4ae8e850f6102e605c898705e116560248cf085e302e428d80690d160bc222ac955148e257a05cc51b08d6165405c8b6b194211f206bc46d198a003a05cc0b90a3611ac2ca80690fbe135c26a85970b9a115406b45cd80e60fc464f459780d211b45b38cc50bb1165603484d70b07006c219c6611595035e042847107b6035c23e43f780e2300408443679bda25e447642c780aa014c414863507e63ad206cc5cf0b0502460488b8c80d30b1c266850b141a03ac04b84a50c560d9c56d806900e6112c219853d07b2046c0ad80d914310d9e5b882c797de0fdc28d8afd058e0e941d0859517fe342c0d985cd193d0b1e1d283a10b2a006c1638acb0512342c35384a509b2165a163c01b074a0e842ca8665072e0d9c26c85d3058e2b6a2e9c4ad0ba6040c3eb886b00d5174e25682c716d90d9e6c4883306cd165661c84d7094e12942e985948b2f006c56586650cc615642cb84490c0a0b0c0a38b6c98072df423c4bff80362b2a5f7c01b12c62bf41d2838b07ee146c00d8bef17fe12bc36487d912ee300c5658aab0366342c64f4c039b8a25947448ed31cad2ffe57e851b0c5f18bc2524bef95fa0fdc5d5cc3917c12bf623583f70a361b240428afd085a12841e98b7d88660e0c2244afd8a3612b457e83f70a36006c364846b09ae327c0d98aca8dcb067c63b43f796fa146c372839707422eac1fb8cfd08d20cac6d8810703361fb21fbc3a1072e006c25283f7086e2b2a5d5c6e507420e5c28d84d7094a2dac1fb46e596fa11ac67e84d517de2eac08386e497df066c6424bab96fa0a2c2358cfd065a2f5c5d5851b16d635725ebc35f0401176600985d896fb006c5be896297570d84082875896fb2dec26b851b003625e41ae87150de92dee28d84a508d618be5b58ada8b2b09bc597862f158209bc3bf8cf086a7331468341ef991e2842037cbf300ea0fc40f7806f0be60d4c0578a7d0b292ce62b984a5094e0fac07c89e31d25) (ReplayFast.packedGroup 6 0x1b5c30285df0c33135c533460586621b5436b841705160054665873300b215340478ad68bbf0cc436a86d7082e0a2c62d8229199601620a0c28b066231cc15482ab14ce02c405385df044a01640a086d5082e1b5a0a0c28b06620aac0588c7314ce029c2ef82a902e6089437c81410c0a01c410a89a3171a157402c80730e0a0fa42f7866f16961d1c43f46058516042c1ca836f15e1177e14583310bbd050638386b1028217a60648b228bcf0a2c19882a90556207443f80b70bbf34545a345d985160cc45e98e7f0556033405780b70c3215340858071028e08545a345d3974a06722e6c28b06621b5436b89f5098a18a40908e59033e26b22e1c5fb16a1165e358814101920f2c240459589f22e1a10dc511043516461988b3087b3114c2ea83d88023004448e458380a6082466f457988d612741c44541945e1abc37687f68a571c4456242f188e2104c2374035806e031c06182f10069146e1448cea8a1711dc0a6841085f32cbc17c43cd85120a345448d61079905061448ab7178a050456144e599a2167a0adc53b0a82049c0ad41ab809204b42ae841306fe06ac02c44c7873e11cc0248584897b220c00788a08953147423c448f91fa241c31c84f90d721b7a236c05309dd0c5e2ab8b0081970c5c065446992e613e449d44659036023457a444d82422aca224c30d060e051c515433d97f60cf4752443390860162216c75917720c221fbcc830742260a1e7c8f909f223da1e6c14d08f10f1e740830887870e541b743c180463a9437043b78d7224d2102c297040908760d3805883c707344f9416593ce19e40b2821d03c62ad21d2c0491a410e1e2e186ac870b1ffc05a86cf06a71dfc18ac3a108e90be620b84ec800b003c00242f18032065c5968a7900220ed459942d5832e07140fb42c78a9e16e42bf40e5816e33ec072426989ca1dfa0bdcb4b006105d62a88966819b0a2c1558c85016e08cc02c40bd992611e2035c17b0d4a2cac2ce865d0bba30fc008402f8aa220942c281a7033e2eec2048058803736ec007c0cd003605d4007801b04d200bc481806b1a0e29440638085859a22ea035c02f00d61bf416389030036142c03886610dee0b2c46a80bd010a0b341e38037117502f6017806b00360b2c46a850b0b8a02f2163c02f003630041a9402f803601ac285802f173e00bc007c06b0a162d7410d800f029628da017c01b005e05d61f882c700d6142c0ba42c787e2197c035850b13c2339c25684190e4500be00d802f04d301ac285808b14a20344007408b8cc218c2017c01b0d9201ac37e82690a160214528808b07e60b3c6a68c8f0cc22d044fc824d12fa25e469281f903e6030c0cb802e853316ec295426998022d9c6628e2284cf0d7437a42238c02131a10dce5516b9006e4b1806b00361db46844135859e2402036c8f50596231a035c01b14ce01ac14c806d07e20ed460d406d853201ac111806d0a36341c09a8a011836031c0a583f31176086c5a041359a0e04d45f883b11176086e10d8da8826b341c58b8b4080d7088c036851b00d604d414c826906a504d6035822300da006c14c83530cbe0fc450f81351902278407f81070606099c3ea42998446258a035c22300da146c035896284d7041422442698cbe1ea4565426793c626aa111c90f0a3601b4007801b17e2374210dce5f1492179c58887ec801f003c3d541ef8dee2a8c37a40d78c7a035a081c17903ad01ae0f78d070a860d84035810283df197c0f786f080d704142a4821b00d617a414c421b8bbe11920f7c3f1133e2e4c36582090be506f62ad881a82bf06942c34109844a085206bc1bd0991031614480c5057901b603680cd8036299a036c06d0a36035c1b180cd003601b4494894712de130428d80d706be245c51087dd0ede0c6435b825b15961bc41a28071120609f417782cd01ce22ec253810917da057c6258029010a315c46a803704ce0f6c34385788213300c25640d78dea1bdc32b871480db042428d807100ea035c31883630cc22c0c51d8c9f00da0e0c23c40d783de19845a080d70aa2184c6e340d78a36035c0668947021207bc10d8085003624a423e808b085a0cfc1ed8c5711aa00dc3af421b8cc22d0412b83b9155907be06689628213033408441cb997612144e3415f8aae02f43428dc680db01d4302809700d9033628d80cd02be198431881ef0436072c244848508fa030c458421b8a3619843188a4912f107be00d8cba839701c4572806c82bf006c73340cd819a12146008942821330044b140eb806e092a06bc657135d033600d8c011249032e18a871c8173014448440698b8a072a027c6d713d21b4a00dc0690036142c38185908037035c67e80690172192426c89e317e6106428d801b00d6033423e401b8172006c034804f0a36032c06b864919fa13644f180eb17e6106400787ec81d711341f8822281af02e44d080cb0a3601a43248b3916f215cc1e140cb8a36006c034804f0172192403880cb09b233f44f1841904d215e4348847908fa0f0468840cb8a36129c05c8c0100e2378a05ec07100ea35b42ab87ca8173032c28d801b00d2013c5bd84d919fa135405c83a5072e11a406b80bd05122aa42ca84bd01d6193c68586550ac2022c6d98bca81d701a431886f70d2220cc2268dd4817b146c05e851b01962dec26a80b908d2)) (q (ReplayFast.packedGroup 6 0x42031c55100c6045a083ce2b07e212b4090810700b20f845c6486b8022196c53d48578d4a0afc0be8c8881830304644483381ca01622a0c0b51bf5050651788d30282215a1fbc28b07ee1ffa147c00f15d105062a081410d7e0a3c2cbc29101922f14644835d182a29d45744541851e21ac4b68aed106623ac4f282890192226c2cb8541039e3222435c141122a018447586dd0d7e0a3c3588ae915da0324144889b057a29d464481cf163e0a5424083cb183905064b58a2f11a6212c47586af02821be438387d710af0b2c480484b945e20ce16b88d282bb0324148898b02ba0f2c358481d8dae0ccc4df8b290da51b5e36b84eb0e651c8e19c885682bb0af407180e1183a02cc0ae428f8b8227b414780c38186351a2cdc0b5027d0f8e1a583b78646275a147c59b14790a36352828d051d0256533809517560f8c1db41b38366003c6c78dcd01560ede5178b0483671b6c1db866b0e4606ca335cb8912c906ce36d80ab11d228d41db86f901260b1447f409385220d7413386f3087a06cc3358cef04aa100c18783350126042a1dbc3b712cd204e12b81dc901b1924402c5110de11f4e3e988be8ffb180c19287fc8417201410588a6900b0b6417188c08fef018445545178a4632da17cc65f0cc20042027c04f05f2145a3f6c1c713e51c8e37c8722851f0a241478d6109c9145e36a8b250a2d1f7e499845712451ba649884571241026604c8b8c8db7244c35e89348b3717041dc8997087a138a272c4e50b3507a620e81e88c9b2eb45cd8aff002118a64a580231219174e2e984788b9b31e424b40c181821ba228bc6d317861b5228ac515066e0ce426285168a2b1bf428a4517964e3142017c5cd0c2631bc4fa8009025a00ba28ac6d50dae18a4593417f8a2a05fa10ec21d055105fe28b8010810302041ca817f0db5192e325864d00211f5e1448bc5113629342cb47d58e0e1b4a3e5cc130d8119de2d3863b1b7e19da3d9c6e1009a1fbc25c8a15126e2cfc49840bb80e602ea3d5c28b06191ea632d8b748eef0a2c3d489cd0eed1ea614587a90555102e2f885f708160fd23d4c28b072a023c42f815917191dde14582a9055621fc183830d028e0044047811d0216146411d8cd68edb294c530476b882611c23b0c35914d91d7e039807506d912de2a3838d071e008456384570d72290c31c87f90e8a302c36f816d0fde1e6c0518495011210945d9429f82da169c2a384b7097605944d3829f0ad105962d3818f0bfe059214fc16d053e2ad2134cc6f04d207b23abc30d060e051c1b74723947e1c8c3a3c36106be0042391ca3f0dea345c29280108e3319842ef43cd879a11bc6068705815a2e32365c211149d1b262598c1316a119b61cb83d285bf0b7c4b745a18ab20ef4285c4790a1e138e23f850b08f10f3626f8d4881a702dc271846e811b07ac1dc847f08f20534283850f0a2202340088d4701a60f342088c3d0b7a19743368bf883d737446e7408d811a17141dc847f08f2053400b828f002a19bc3da408d877211e423f814d002e02342d08093019e0a3c33784f508222ccc2a2855700721b2c0f586c88d970ee423f828f0eed1b2669f843d1a7200443368255061e244c692892912e224e44818457176d168633785bd0c6a104459985a1007207ac6b5466f8a9e16e4208ca990821198e2dd8662879b0f3433746578aae102c66486568d5b255c49f84f912611a0e2b588148cff1974008466f851a358423f466591ee12c447c46638a9e33aa32bc5dd0b35194e3238c0681f303e4255465194e20042327c1cd0b7e0a8231ac6530ca20042241c7a109050a862ab82a08c6316fc0eb462f92aa16cc46b43d9806e0f62315c457195118662388605882604b42774035876200d2125c77d0fb900ce01b85cf034a33ac596824b15020a3c1cc80328bcf00dc5e480c9156e050c53445df8a4a148c00841c399fa070a123c6df048e1b8a2ecc0110a2a2e7a2bec5510c261b4c2bf84130ed515d648088fb0b4e23f2276c6f312e108a61b2801083db1b5c2738732819b105423540ab819a176405540bb80ea0dba055c5750bbe02ec37c814105160cc42f38571011a0e54055836f16c211f2055c3310282177c38380bb07c602ac06685e7011a00542b88229051616244f8823b055207b435840cd86620a2c2be83e3017600542ef870714b60334114c28b06620c344d68053045102ae2ef870702820a2c35380ab0afa153c64540ab851602ec35383e3002a177c3838141066217642f3857101560c3411489ad0aae322a114c057045213b452a45e785160cc415545d98aea02ec1f185df0df21c1c1458331015e2b64517836b1da221fc1b7830d00ea024c43b457d81760cc40578ad9034e2ca423743e38176005c00a85df0df2299c30c87b3192a0f8c38c8be28aeb02ec1458331144e033604782aa8177177c38286f902820a2c198860514aa03342ba82ab017615c4597830d072a2bc42f18a9106de2d8458b45758aea181452a86290c260cc406681410ae21f344d645758516181452a88050aea1a9a066c60514aa033426280b7100a15f423a40cd819a181452a828b0662176402c80b70555176620a80950bb2179a30fc46b08de105433340cd8c0a29541988057019918160a0828b0662186462d8605165208941544605999602ec15545df8662) (ReplayFast.packedGroup 6 0x25943ec8e210bae16944b3894f12b2234400789e5126a250c2e187e309e2159c558818511d21d846fd85d711a20b8c59088b68ec3175c76f470d959e257a37ac6f517ee0d145098e2a8e0f0a440648bc51912215c1088c1514e6356c21a85f68e031c041ca84a7095610d40084701820a26da248c5c5150d0e7e26381a7092211c4155839f18c9131e15684c7056119fe2a484430e52041433f46f59b722fdc1f5860f09aa12ac1068e428cdf0a2415544c78d4a131c63241a980ae189c0d440c793da031c33784788ddf1bc4379835f0bbd1b6e243819c8daf1a5c4498dca8cc30a4c330411d823a18a2334c5571d05199e12d8e6a8b1f17ec02842d58aae2a42121c7af142a1594360838b0485055e4278667109e1afc33485d50b1e2494242894309120b5445b403587620ed401b803501c2038c0538157032e29e400842d5909e0b3c16d88ff11d200dc16a845316de0f6c1be80a71aae0382336c3b10cd91a462898aee8b1f213c35f866905ce0b6c2ea88b711d21fac01b80b519f6282c09f84df191909162c782450b151a2e26f8c6c8d03143c4cb46778a1e144c008453b805214ea206c1cd1a0a042c2de8b371a62052c0088635049a103403483c90d21030e23f8479018e030c208466991a2371417286678f7a258a314c629028a0052314cec9028a005a30acb0905750d3e281834f0dc504961c381248a7f0a244e643d7949202ba1c3c81717020e1a05ec511017a28421d2c6d7074a31ba1c3c911145e2314314877483db2e9c52d40fd8baa2c3a056c0b3015a185436d40b3923204cc007883a815b02b448d86fd0da2237407e83d6815b242c26880ad0db202cc46e826f07d63aa2059c29d164a199a056c0ad1412245a056c0ad01fa246c485860d0166242424484bf115502b647980ad024b0b3c48b40ad9346186c593870703da1b44094812511ba14fc056891b12160b5c50c88c5070e00c229fc369100a1bbc29f46678d76242c5c284d104de23743ea82db122d02ce35d86dd1b9a242c5c280b3121a199c26b8be11d3e0fac16d826f11b9199e4d1887b05ce22aa059c90b170a1aec36e8dcd09ae14a4354848b17c222ac05989a31b15198644d8bc903921e82314c91303c2162416b823b11b9174e01c8539958a2b4c2e083b90ba614e423c461783462c9a30ac00f1b9903f637e80fd173605fc37a460791f616c448045e5872e11aa2ecc5590ab622220b2c6f90de50116022816483031afc0c045b78d661eca2d6c6dd0d01024e00780928ae7151c33b452b974e3a821dbcc650f690a4e1498a76831f169c0c743b3851234ca06bc5a701ad0d2e1488760863b0a245e242fd8cb22afa085c3b3174d02be0578b8c81f703ec5c6410182022e32067c0cf171902960528b8c815302a45c640a7814e2e32047c08f1719005e00b810a802b0054085427185122f14064889b06c62f7c23e41c78a221c520e0c6df170e384a0cec141117106667408a5a820f177c66e801081fb2e6c1b285d8815b1c0437a86f30cc205fa035ca4b10be2e32031c5af12e9000600085510d4e31941cc868a800309c4025800f00c601ac4868001017d01ae0ce88251742003c025860b00c60004701810709163842000c617033a33f4000804b0c2a184c2a88c29015a01ac0cc81c70306179474d40ad8c2e012c0ce80fd19fa20945c680ad08dd0676031819d0382373c138c61300c6003c30580010e2227da0e0c19d0002184c305806300960704007852b001e38420e0c19d0002184c30b86151852070413886b112dd09c6007827102f625c2138c5f90c26012c007813300c6182c3c287dd140a185430b8c2903c216242a88a2f122e00dc17e8a83120628e4583827085fb13d45f881c3960e21aa0e0ca2f11d90676031804b1bce018c35481eb0c2a185c3098001001e018c05f8c290c1600dc0e083b90cb60672000c00f0c26182c031804b0c2e000417e8d811ae6365c6d181330bf218e42d68bc70d862cec3ee8a050dbe14b43144001801e182c031804b038625b44b4891511d628bc00041c38c2e070c17eccfd181d070e00786130c16018c0258617006224a44b78971122e25744a38e1111da18e4260831d1576013454584f5068a240c30386690fce2e32099cc5310c62462031c0630c2e327400788250c26182c28384a702361c3429f41078fee229a07ec3f3073e070a031c617193a209403180fd1439018e30b8c9d0aa2018c5c6857307e60bf41e680310b6e274456e406380c6185c64e86150aa2199c50c80310b6e01ac35340638c2e327450e404b809621dc533404b820e141c007810709ea209430a85f9110621dc031894712e224a402586b30fba28141a5829109ea03fc3718345026636dc0968d7c8697003c4b8839d0dc5018e3058063020e13d4441887706960b6c604434b801e17e449388df125a1acc1db832316ae1f7450286df0c72248c48f800f125a122c456834b179a23d21dbc00f125a0edc46f4877904a03fc30b88769107184c41280ff0c2e25244b78485125621de67e84ab07e61794740830d1afe1242099c0ff05221d840088b6106b604b418785e501f1041e41280ff020e1b2c09684a6820f209407f8a0f1d02185c3098e2b020e2e34024812b0265018e41280ff0c2e018c2f284ad104a03fc30a8c8305160e545b08117943e))) (q (q (ReplayFast.packedGroup 6 0x2ce25180b287fb31941fe45218c5211fa06fc0a706f6037a1fec0a7055500b663280b50a4100ae015802c818718d46a040af8b8a0ee4061402b8056205c42a402b805a00ac357402d90c200b405743518a1e2f22016c02d1792262c1d883b5174e2f140a789f911361672016c2e7106100ae0158861005a02be167883c805b02bc432802d107200ac43082e705ca20c441a86611abe21342428844815f00ac35f802d1072218417382e5059e20c441a883d0cc20c745e486ed0e1d00b601582db10c100ae01582d706a100ae1fe8b8110a200ac01688390b5a2174385884d10b202bc52285ab06a328bc41a40af90d216243dd87f3015e21045c3859509ea21241a886b0815f0a2c51a88650d6616240ac86a70aba02bc42484f903261b8c41e8345019e288a057c0310dea390c05784d5065633f22d6c3fd10d22e04428802b023218e452188650f7602ac3f9802310810ff65c08851005600b400786f913ca1bfc4248865109a21742d385c30fc62b1c52242219372084464d4009834a00242c3411580761ad42598b510d8a125424b822107fa0454304459d85b620e22cbc5b90a9e0ee451e83d30862138a2bec27f1ac512f614481cd1a9e340c58485d90555128e41d86bd127505ee1b083091692217c08040f78422082408080f707d201620a1c07100e61ed43ab405b999220a201dc05b113200ec0bd40c78772031a03dc0fb00b101e60c8856880bf19842f3405b807621c402d82e7059e21b42f3887880bb02d44c081a11a79016e01d887105ce0b3c16d886d10f2198443a403b8076165a01fc55d160100f65e48ab702861efa01dc079113a00ec56f88a08077128c02d805d007a017c01d803f0afa2b5403c889d146a225431c85af0e5e1f0450287c5158e151c5218acd036221e42d680ab064e21f41a286bb0dc101e63de889500b6017401e805f007600fc2be8ad500f2279403d40798f7a225402d805d007a017c01d803f0afa2b5403c807b9142046425140798f7a225402d805d007a017c01d803f0afa2b542d788870dba12f403c807b0b3a19f43e18a150b86128a2cec5fb09472e04445439196c6167425183908b5b0b5c43a457d8afa0b9435888988b2f0b9444c457d85ca170444c454b81a23552290c39708e112fe057846e885333f400d43a587e63a02174c86110462652169c5510c9217c20bdca2f10e10306144889b14d62f12041c00f010607a400780c1010625c40028c9d099a24b424488bf097e37e401b81a1006a077c00c8b328107003c041817b09ae133463087d482f7003c0bd87d485630e5c34b84708107003c04187d48547068414482ad0347217c0574175945e1f52060c0c1001e10a2060c00f018223c45fe81751a3a068c67e817b05b625c20bac00f02e9030600783a5172a0ac40d381a5138232743ea88d903d225c416982e90a42152c2be8907117e012415184130afe153c06042b19ad60ac40248d1c874b003c1d2897116b21f521d2c12b001e1aa42cb819f034e069402c8c9d11b2105c20981e905d2148445f83a50afd165e007859705521a942148d1c8b2f003c0248d1d0aa615540538ba28afb003c2a58c83009233946b58d1c8a970aac1588289034a241c16988d88a4316d400244bb8b7e001222ac37507bd10a6000896683d307a44b8894b0916121445f892d08520e5c7628c65191a0fdc67b442993063b121c9c37507250e962a980a683d307a43898d77125a0e944b3441f875e1094214849487f3152c111c2830e8507a67628970836b173c2be41779a561b4a07cc12d025203e41f98098826f390c2558dab0e0103a66eb88170a521ecc5c087d5006222140bb83f9026e1b7c3f887ef0fe62b1c50a879b0f8e07a44138865113a235c4aa893b12be18bc22a8263153e06d433d85fd0bfe107c22387910f261cf438e84bb01d2028a0f4c06504461ab44458931129a233440a882b0dd212e42d787fd0cf607a424a4137910a1c3431c87df1af2233c4998819111e21544a685fb026e1ab21fcc8850faa00c40a0893712d612e4656838707f2166c3bb8311047616b21fcc96b0faa32b41c3814115760c443bb896082ef05dc1a6c8d305c606720dac1b50c8a0d34648417789ea2e0444287d5006214a43d98c7f02ee165c6bc88cf126620644478855129a16cc28185010bf61ab43f187e50fba1e643e3877d153e25d4320873d13221e44223838f07f230943ef85208b2f2e0444287d5006218e408c8931119a12e42cb82cb0f91165e72d8387006211ec2cb87b9064e0d142db888d06221ddc6e241779702257c720847b0f960e1c2cb889102ee2c023e5c95513aa2b22356c1190bf635e44d441378f961f743be84970bf626a43ee8a050fc61e6436f86e3048e18fc09b89910f1614841fd838d07bd14862908467010e3012234c9fb0d5a1f9c27c8469023224ca3f3c93709f225122cec55116c6184c58e857f16ca0e8c1cc807514fa16723eacb8111b21f54773451f8a3e170a3eac81711b23b6411d89668a3f147c3f1439f816a0e7a2cfc0a908dd16762f885f5086e0fd2272c59f02f21392224c30708921d5c12b859c8f6b0c1c1ad835900211ece533893c8f43029c04c4785815e0aaa3bac54f15211d8651788d08b371ac42cd85c11c41166e4b38adf0ec10396072859a8ec325842e58dc50b82) (ReplayFast.packedGroup 6 0x21e00f8b81124100fe2ad8559014e06f2013c0110a1e056a00fcb81003e05bc51780268057076c0ee881304b2110a013c8170d7e118400f802113ca05d42bb884b05ae1322010c9e501d1007e01581810db62e0401584c100c6003c39884570d6a007c36287e30f3200740138a2f0302205c043803e803b008400e8466807f130435a86c50fca1f1c2968e3f0bf615e44ba813e803f007c0138a2f0056018c00787310302205c04386bf06320e1c5c081110b8617ec2bc87e50f8e121c2968c17007e2e2a013c02b090e058440b801f010e00ac031800f0e621fec45488b5014222cc013828b14b622da0b0c01f004e00ac0c08817010e018c00787310d7e1ac45c081110b8617ec3f187e509e21f1c5318a2f007e2cd409fc8c30142233a01fc637007e166a050c54702c1009e0158181003e0a74031800f0e621ad42608387090e009c2fd86030c021ac40508b811615028622b87e30fba13c43cc877d14c6125424b84b501e218bc304874d0f0202841c98466804f018c0078731070e1ad422b802b0982118441f87dd0efa125c07780f1096a1f943e387e30f3213c43648487003e0a7435885a514c604fc0b48111004e1c7c33e4169898204fc1fd844508ce0fb433e80a1047e1d2c370413f883a109c1f64111810e0442013c02b0a62018c007873108ae1ad4364841d088a0e1c2608461107e1f743be849701de03c425a87e309e2121c2b5813f0b6a1e2401384550e4104fe031800f0e621ad40158461107e1f8c278856b0fd21cb43cc801f053a205c043845709820c7c09f87490142119c1ba816913ce1c7c70a837082d3061c37f878c827f15ac01387210ace0dd40c386f482232e045178e3e803f2e04043881702d2007c16288fc803f00ac031800f0e62021c40b81690302082c35a84c108c2151c0c685d7033a09dc13d85751202147c390818515d6007c01b811103be20dc09f419d80c6003c39886b508ae00ac2608487195217ec0ce420b858a23ea0c6c08700c6003c39884570056130436d85470d6a17ec28f818d1951060658a806282d3205c0438063001e1cc401588db11ce200c60888e502c22c5447541618d6a115c26085c30bf6169c28f87e30fca32a43908169158e1f1c0338281071a0e3c003870d0ae61e3c37484fb07be1b22043c08700c605842c985de82c3018c1948086823b003c08e408780c62c5403180871702003c01584c108c228bc10586b1112216940c2811d04760602043c6b101922c8459180e080c71ef4043400d89f2115c260800d06461f8c3ee8abb0f3228143be8247069e125424b84270dd21d443c5806308ce0dd457c40878d7e375a031c087022603ca015cb810d62175c2e08063005623e411d89428057118435885c100621cc422b893f12822d6c01540638d62170449f8161128100ae3de89450b4e151c2fd837310221b043908ca90fc61f941c6838f04fe0a0401584f1158e1f1c37a87950ae61d5422380630cfa098434f41618f7a25142fd837311c605843f1899a82c3238c2788ab1145e232a091c12302c11cde5048182875307141d44047888e011c3cb45cb9c860d2c08b44f3829e27e2249ca971911102e1fa85f28307124c35841038e1a313a06fc251020500fe00789b305162b0c01f80190abe084422189e1081617c440983e509e636b40c1403f807e037a249c5d711ae124c761417182e20762249c9650b82175c2e5823b09251cd61ae84428927175c5f343a580e20d84532422b8826101c252420587a211d20fcc11f0c51047618883190cde0e1c1ae8a41023a288a0a2c05105361f8c24987448237135c6a880ff0ec60e94380410f89d22ca426b8d13021e081206ec0dd0236026209ec03701c9038e09e814501c507de0fb822b03f11cc651788c9170224d416582d7102e23dc11d88e08443157c110470b823e0d2a074ca2f0d5e1c2c074463f86b62b821f3c63f0dd10eee1c183bb1bc907c60f88e80837f1b843ad81be834f069c1f3472f8d620e841e88832870b1abc01683848c3b2e9c16145b38a462daa236c05708d916ae14487fe85df032c17742019d2208022bcc5790b6620822bcc8d30b56256a263c0b5034a131a114c363045112a62af85f484d7166c4b141958aa61554053414d890a12244a18661116d03e61d8857880e701cc082807115e60654254407380e6150c1f9855d187e33f41048e8b046a002a039c10500e63304740836b0eb101ce0398e81029e05345f480f9187d01ce740807304d6053c5f481050c39063613b818c81f30414184875907d6152407c805885d30afc15e81b105d118f631e8cd8875308441d4419b974e066c0d08d5719111c9e2d687428e4b1bfc37042e9868a0ba2373c951146a25522bec6ad0b691326467811911990ba637384c8805700ac2be403b80760ba2022c03b0089032e01d80ca853f00ac01d829e8e3f00ac01d873e8e3b00ac5ea471b805600ec5de40278056009a00fc02b0076007a38bc02b1809001e01580068e1b00ac38d445d805600ec22e46ff80561c7a37ac02b0e2d1ba6015803b13211b86015803b0e811ab601d802b0e791a5e015803b0e4d18d6015803b0e6d18be01d8724808f00ec023460980761cd22dbc03b0e3916d601d8730850f00ac14345ad8ea6245a2cec5d507a5128e2fb84350815070e2e285570385)) (q (ReplayFast.packedGroup 6 0x11ca039c0bb086a276a01cc15900720074039885f0aba0bfc1b580930bee0dfc1c183ef08d611e43a38527010f14dc35740739d023a0c08785ed061a01cc40e8d130d9e101c23540739d023a0c08785ed061a01cc01c80870fa20d7c2ef8cc908f1043e087836106be16cc008411b8df22072087c10f1d063a0400e80bb010e1fd4594811b0022052c61587051346354417a85f28237094c1ca89bf0be5021e00e80bb1d06155c0cc8e8100e600e4081811b06d6021a08dce81003a02a42cf809908da052c0d683c28207040c0c1410f803a0dac04940738516217c00e815916020f5c04c814b00e6024c08782f50555043e3d585f319da320a049c2f9145501ce2f687ab19061024203847280730074007807306de00e412987ab19060fac666403982b2046c0c1800f007212ac1f981991d06155c049810380c205bc2bb409382b2046c1474039801e056408d84cd15d10076148801d007201cc049885f188e172a049c039012a00740078b810d6217444004039852200e41ae810314ae359415e809314ca18a4029811f025d024e049803906ba0a4408182bd003a35944f2885f1d922224520861908dd024e01c835d02062dfc00e86f9103a024a081c03906ba0074148817d021e06bc37c816502062ca440e843d02920ccc5eb8010835f043c0be803906ba2794148846d035e04b40d68327144618a4187825103b2273453241af86ba0a442018a41024218a4161825103b2273410a41ad825a0d0a0bec01d0522043c353817d019e0e04235417d80720576148835d0579043e01c835d15c200e41ae8291113e05e40fc8b52807300e40ae82d50e6e0a4408786a70ab2033c23e847f0b3231220aec03903061cdc0878b81003a0a4435380ab146a28bc0d6834f00a605f42b0815d056105f6199861b041208dc1008272821f0a444e58dd9145e05f400e82910072060c08780ab0e6e05d409f81af128613e412141af837a2f6c20d81ae848705f401c8183015605d409f86b9146a0a541218bdb037a0e4c13588d0837b157c0de42438fe61f1c00e8291021e02ac36c82430c36157c0d781bc87270a4419a82f70c520b0a14acc5f1df109ae0be8039030602ac135855f0d962f6c0de426b8072060c05582d711d1090e00e8291021e0e4a0bec29102fa1a9a0d3c183146a15e4373894d0b5e2332031c29110be056406740398072018a0adc2f7013104465ee88e2807300e4088877505aa253a088c0610222056c44088e882b700740ad84df079a067c1d38c8482b70a4402b81a68223018401c88e5145e08ec4a740398ac6007435f813f02ea1ae41488691152215140b78039145e32e40ad84510ba615e201cc691028228bc65c8039002214e41ac81110aee0c9c14a8251047d056e34881750ac61afc35486710bf6090c5178cb90f86114401c85390992044459a8577047609aa00ec01d0306007c0ad802111be205c088426785ae237a0adc01d15d200740c1801f145e0d74133815b1d75099e00f8be482071be4133401d97021afc39b8a35145e299c09f8817073e06cc2cd87d9012605d44a184f90742058c49284b112b2115c36f87f10fde1e6456387450f36007405184950112253c2bc8a47084a0de408143a1902e0e7c04986bf0e6e28bc533847b152216642b083b10a4e0e044c5842f1a310e7e5338a9102b2157423d80cf0a560ed431f86bf0e6e004429386f917350e4e51a859b0db217e44b0895914be1d82049ca350df2024a1bac387122d0dce0ba8970869f2ca409b432998f617d42f88757086e1ed2191c26d046d0c7e2e28d6885c30a2415f87b919110ae62af8872843b0a243bf83b304390a9e0e9881b142e029a0cac5550a9e06546ab849282d3192437d81690de509ee31a87a284ef2d0c1bd4261880634d412cc20f0bbd043e275810e849f047c00a414982920e92123c209164d04de2f28136848b179425f423f85221ed40fcc1f9061d03de12d814f087a004203dc20f041203dc00883e5172201ea105c2830e39077e50d84be83bb0a9c237413f83be04fc398893905ce077445741df8e6224e40ef82e51191077e398892f12722f6409f8731125e24e409e820a827f077c47040338b9e069409f851b006503ae2e780ea8417122c45741e583f20c1a0efc73105b624e20eec73112720b9416788c90cc223da0dec29705c1067615c8b08826f11ac23783a10e0a016208dc81d09ae046c740813680d73194035418d8a8e291412281be830f28bc461818705c622a208dc4d702361b341064187830e063446d41878d62061c05a824f073e23dc47d881711fa1744016838512020ab448287c9030a279428f88f8831b28bc65141878d5e2e0447d88f5003e241451a89010e6e23e437c8907102e23f401885750a8e23dc33283cf091e28bc3f888c309e22b1c25b856903ca290a0c0c56f136105a61b0835f0022195430689b1086a17cc17a86d4820f145c589810682c3232400788d882b70c7446f413f832a35aa088c0610e6d03a65fb8e2a8143344c618861716c5021e008852708fa3354265846f08e218141ca406182de28bc050808713ca05d40308387053a32e40ac8ca505221a4423d885f00221144295834b186e11bc53786aa814328bc4ac89e502ea2e040ab89990fc613c44a78ab111a1021e4f2801f0d7e021c2b1816f1109) (ReplayFast.packedGroup 6 0x12b400781331d0203dc187820f15e501fe007813307e6283c255807f0017002c20c407f803a25bc64e8cfd1b45002e21e855d04123a2c11a830b0016096c0094005801e04cc07f84a100fe390c2ae8073000a2e5c1bb4005803a003c099807f1c861574250810512de0014009825b05a2105c0248db71b720256148872a800b0074007813300fe390c039896f020a192c3ed896b0c6e25542ae84a101fe1a6432d843b12be0014407838b08260164745822f046617e42b287ad0f5e27ac3e1858d0cf206c40f381f311ad01fe00e84a1001e04cc08280ff12e61a644b782970422157c4f084a90c9617e420b8049000225ac02c8db712aa1f6c1198a9b13ba06c44fc87290862257c0028a430f6e1ebc2b2838b07a501ce08280ff07e6157402588a305a201641f0801080df003c0998e431c560fcc036892b08ee0e5c407406d803a003c4b9896f090a3aa411e4061803a24f409982910976157404c870f0256278c347404f841e0d64037403d803a258a018c98308261ffc4c08d5f19063392010c1cd0216153c30a401f803a36a445d401d80da00740c38a2f137900760368021003a0e1c51780bf007a118440b8031003e060c3de806d0042007437c845f0c9a013a01ec061007a205c491403d80c2205c01e806d1b4d018603f8a2f00da01cc2c48b81003a060c5e383870d6e1ef403080211b5e003c09f84b313fe1f8c56385b3045200f46f482dd0a8e169c390838b108611c415886d7013a2e9c1d58aa4807b008435885e9007901ce5178adf00e501fe517806d17ca237a039c01d070e008405f806d812a01b41c2807e80db025440b8b810d5e01b43ec8061004200741c38031027e02ac00f845703061be40ba84f9176e01ca066c00f027d02565c0881700da256440b806d0fb206cc030801d070e025409f80e508c2007c2588457030628d42cd80cd051228bc17081a708ca058c3dc8327068a052c56f86b106da05d411c84f903821e743f887ef050a2b9c278879b14c6028c24a80ef06f21094392409580da0084007809515d1039640b806d0fb206cc0308021003a12340668a2f01561abc35885a50ba2039437c81831b8a12cc08e86c70fc613c46f485670aca06141c58a93189a211a072c06d0b36123440b87d903660184010801d02ea13e40e087f1158e16342c581b1075627c4193875f0296149c23c40ab924a01b603680ab019b28bc42940ab902e28bc5c0823a80fb0a940d1406d80fa01b435786f900ff02d4358802101ca007401683d10ffe0ab4672847480db01f440b8b81145e1abc37c8183003e08ec036407d970228bc00e838702ea1aec010881700c21abc3eb807d0e22061c19e8141070a09f4018813f09f22e0c3f787710f36021c4d1807f0962115c24a8bb707ba15146f285ef0bea10f463f80aa80ff01fc49140ab83fa21fc4c982ec810f014c0588722807f1a9401f407d804228d4574406180c2008451782e311950186517806080e71f5c0c340618042232c0398021003a018445886af0df21f5c2b64061945e0182039c2d711c5018601088b10306007c48f856d00c2008408840618d62008400e80e5016a15043378ce504090086030802116961cdc00f86bf13ca27bc5ac888480431cdc00f8061118e099c03087370d7e0082030c16f145e1cdc35f89e502ea00745c08061102e0d3426482cb05c6061c3e982890a821ffc05a8ce504621cbc23a40619702205c39b86bf13ca01842bb403982e6042200eca2f0072234400e82cb030d016e2ab820f186a195c56e40398072016c0c1801f003a061c1658a2f118d016e51780ab003a26f40c3403980b600e40ac8073026e03ec06640738236056402d803900e60164178807d010e03367408ae31d05021e039805910be0e6c1f480cc80fb023c42f855d07d20c12039c11b02b200e4104807308d611bc03e86a51d020dfc74540738072046c09783330412015c03987590d4a3a0474589ab070613bc043847880e700e408d812f06660cb4104805702b2016c17d885f14b601cc334810109de0be4081412f84120c1c18586a51d023a2c4d583830a41046e02d85db0bba1a9c7418397019b0ec40f8405b80b6082408d86a51d0204bc0668059026f0e5c42140cd882e0332097c5ef131a0fa4219411b8072110c02d8209026e00e408d830900b608240968059082611c402d803904122ca408d885f07ae10b208dc05b0072110c42f820901f6023c02c876b0072110c42f808f08dd016e01c844300b601cc3528cbd1d0101ce42f8e43061d016e01c844300e6016c03ec85f011e0c3a02dc05b0d4a3a042fb837f08d5016e039803918c601f402c811b046a268c4f18825060e0c2c352862900b611fa08dc44314b217c46418d130d4a1574047842c80e711bc039807d882e10242f94073807211bc631805900e63a0c66f886f00fa11c2039c03900b2074435285570aa20d5c23784ef13ca040a01cc01d00720c04181814710be0564721808f01f6024c23780730236268c27480bb081501ce01c830302b20c0442f808f003a051c049846f01f6390c03980bb13ca13bc1f28ced0be501ce00e803906060c0442f81591c86023c07d8147012601cc0c186a70aae296c17b81870e8e05d408785f30bf233b402c8233055e040c2bb846907c501ce4f185f300e6043e1fa8b650812)))) (q (q (q (ReplayFast.packedGroup 6 0x7aa015c649005613d403f402b803a19240368001009600ac4b7800f1752041c145807500ff1bdc5b5874680eb003c09f85df00e6083c41783110be6039c36283dd0496126202dc01d00b601bc03a831d036e0c8446a4075803a30b400e8bce80df1f84035c01d1aa5016e00e805b00ea00ac32480710426012c007835f1b8e37c42ae8b6507ea10242028d1b0dda11f4235837b03d5016e32485df0dee016c1da8b170021016e2ef847880a300ac324800f00a20ae461a89b30bbe0efc02d8d350c622ab2028c02b05fa19242ab85f1001e014453f825102f2015c664813b0b7e075c2ef8b5f0ded01462ab869c8057003c308802b00a2168c3428657054229fc4ef4051803a00ac308860f0bf201b4025801b00021924007813f00de01ac03f896f12a6257402885470fba004c62b872711aa115c03d813d125101fe007807f019211fc66485f714fe0ed41d882290c3901fe0e5807b005a1a9a035c01d00da012c6cf800f027e006c02585f900560204030864d0d0e1a24342806f00a21f8c278807f003a122c45a88b30b52151c172856703d6229416d81850cda07cc61781c500d5020600e894705ce22c203fcaa9003d01be00e89e30096157c2ae806f0e0a02940f5406f80fe19342af855d00de15742af86a513c6012c04c8121010211bc005408193c61a942ae855f0c9201fc37986f10bbe093423f80dd07920f2c34a407f8c9200ac2af855d010201fc29186f70dd6033c23e4081996a149423e407f80221a1c34486850aba157c30789e30096006c324807f06c6033c5df405180a22d44486407f802215742af807f0dda01bc23e407f8bc615742af825d03b60204382807f024211ba040c01d19322d3c0f5407f8abe15743528705013201be1bd80608057278c324800f1366041c03786850d121a1c02d85b30e8e00440158443041e1a942ae80fb061d00ae32489b3001e1d1c00886f7041e097425185f700560e0c1bf859c80b7155c02d865080f700741b340738bbe1bb45aa406f9a6a098438585de80db183454a86fb013601b430681690c92003c096833b045a089c0c08cdf0aba2a1467f406d8c1a1bec0b486490c4a1b54637877f0de610243cf403180623232030c01d1a4a0214481404b8e06203200dc6490aa2006c02586f71376192402586f71896182c2a8801b14fa171c2c0404b8c1619242a885ef001e148c5b285c71881006e30582d28027032423f83b5076208a45d38bc4800b004c1ae8291001e0014038801b0586025c12881d5060e0c3c3bd811f002d006e002807506ba003c11f8251113d0016148800f06ba057400d8aa10009006e532801b03c9004e0ae8013019e154c548401b94ca08540298628800b35ec00240138522272a005c01d03d50016183824f061d0006000866b001e363a000c005003a000409f86b512de02cc1458094800b000409f86b5127a001405982f906c2002c0128904801700740054005800224f40598013003600142ae82590be100160028013000202cc49e8e81105e177a002c01d0026000409f86b5003600144b780b3127a012c2ae808f0a46177c288820f0be6043c6d1404b8be201ec2f74013803a000409f86b5127a02cc69a80128037007400080b3127a012c00d8d35038e2bea025c60f000204fc35a80b3127a006c159829106ba34d4025804f0e71012e00e896f1386320c130401b803a000409f86b500272414005c2cf12dd001600e8001027e1ad44b780b3127a1cd41aa4001801e04cc005810500263a0472182110abe00042fb8621057227141f88c1506dd000600781330016004c7218211000a128400084a8800b0074007813300160414325800500263a0472186b303d201842af80ff00de3afc2ee8011094a2e7412d823316920d0c0ee801a800b002c00781330026390c740810501fe0014036804b00dd01b60058005001e04cc082864b0026390c74080ff00de17742528d5b0cfe2d2411a861f00d901be2af826516ee016400888091739018600e83730d6625ba000c001001e04cc00581050c96004c7218e81091a0014024885b0d662d24119837301260ea417281608027004c03f40198aba10646974013801e004c1b9848d0016127c10682e502c20b3c0308ec5120e08d44bd40138d6600740078133001601cc4b780ff000a08344f180191c5601bc1f9855d020a018402b8209083210f407b8013160636e456e82c10aee0b243e4406d803a003c55c801b110a1acc036407f801e04cc005810500c2106432583f3094a00143598373132e020c6da406187e6157400781330016041407f805900c21294115841713920e2432583bd0775018600e800f0266002c07f805900e60fcc2ae8105093e08344f18415171e004c1078add15720184359806d01f224aa030c55d00b2083420a80f90035002e007813300c20fcc507807f09561acc1b98429141e0fcc0054061801e04cc740806101020c2418686cb04121c0408b809d829e052c25682490131018600780ab0d660dcc762801d001e02ac3598373013a04cc246832d19060cbc1f5822105ca0b9c16787cf02c222fc4838c9d081e27246ab806103d102ae00e809d001e04cc740896f05ce0b6c16788bd11de241405587a1001e04cc04e80cf015727842a483f11829027600781331d0202741f885eb061e199c07b847c813b) (ReplayFast.packedGroup 6 0x58468941f982e61b620f4c17903f1062618e8188839f08d40f440b784f6141200fc01f016e073c119c06505ae0b6404b810d821a016a0e7c0b7003e04420aac47908fa0ef40aa837a8347058409f80a983460414325401f8466007c06484e108d6262c1be8ba70d220d4400884630152073c15f401f816e374c00f423581fe131205ec6fd017908ce05b807a84630a2c0bd82f90b05077e34d86a1093504de0ef8058816f04dc118823305121dfc2d582ab055202dc02c81a1036d08c61198235012e0b8c02d8541016a16ac118877f16520c5211ac23316e62ca41448235016e04dc02c423586a60aaa119c0611abe01ba117c3371ab108ae27d86e8845305ac0d6415f8b92057a113c5d503e5088e352855f0aba1e12110c4b90c55068e07f821f1732068a10fc1650aba17ba0c0c5e1027d05f61688011030206b2029c16b00a605f210bc64107cd082e2ab865b0415084610885ee842b17bc437821182c20162107c00f007908362a386391781082e0b585ee840b03fc0d3417d82de05ac0be81ac840305840d641ff81fe04fa0fcc173035907de0d28e0a83cb173c0f2847f02022d1406741f1845234a20f7c2230e3907ae3f187dd04161d120b7c16f02ea01620f4c17314a9079e2438094818f031c00541e58aaa2c620eec27708f903ae03d80eb00dd050e350869b09f2173436f40398f560e5401c407180e200e40a141898662289c2b882aa813f023c374803b0b6e062404f4169830605a400841db85120c740de889b01922c7c15341558ab63a0a0a9c15502a615f20ecc2ed05e6032c07786e883af107c38d82ef0f0506e66238148807f156c2ac82891aae34c401f410f875e1e0c3c3870d03721a5a083c065020e043a0eac5cf0b0d041e083806483a315fc2c285cf1015053e22b89fd15ed00fe2a7803e804316f414481d1057e0aec682814f0296153c2ac85d900220edc1558359081a00843118c4c83a3156c0e98614838f19e4200867a8043193c010840d19c2016431983390979070633b8b6b002106f644d82570639010e33b8bc88083010c02041478aa6051a029c053114506ce24684ee802b123400a4017891a005a0d7c48d07e904fe255813e835b129409f41a7894e04fa0d1ce43027d067624e813e8333135409f419589b204fa0c5c4dd027d061e250813e81ff03fc09f4105820a04fa0c2c4db027d060e28e813e8303143409f417d8a1204fa0bcc507027d05d6269813e82e7134409f416f899e04fa0b5c3f1027d05a628c813e82cb0fcc09f416187d604fa022c5a7096d0106020804482bb32ec0364159984600aa0a7c2b70339015e02b832a829319dc6fa414798ca06520a0c297075104ee2ab87a881b3155406c4135826a020209bc4e9146104ce2ad87ec825b181c04141218a9e0a6208ecd090079046e691803c822f1b440004109806e17140844115978a13cc44b411185b6043e17388a7176204362f3807a821712b409f4109839a042c24881f7167a2cda083c07b17620b9c45388e9020703245e4898b0cee07244c4889704a6096c3528ba7070617da080c5530aaa033a00ec01d03d103ee00e85ac8077007401d40f9803a0b7a046c01d011903de00e84ec81e700740f740e9803a3832072c01d18ad037600e839c816700746f640ab803a2ae2052c01d1cd9027600e8e10813700745464097803a235204ac01d128d023e00e8822810b00743894083803a240a040c01d12d101f600e896e80eb007438a406d803a24a2032c01d11d9016e00e88ba809700744ae402b803a254a00cc01d12ed003600e800f000219c44a3896f12520dcc26081eb0ca62574006891705be32b41a48319144210ac32284f50a5e13fc3ee87e90d5a2f243b7872d0eca16b462b8371042e0bb2006c01d1252251c329895d001e07ac4b784c106e600043388019027e115c27c802b001a1fbc50a879b151e1b1424b88ed0622039c1458af116c20e54293836f0872262a006c01d128e04fc27c82eb03261b8c4818345063a0034476402b803a0dcc015819317e900ae00e837309f2115c17584c110461fc43f78a150f362a3c3628065022a125c4768311064a130c2a380e705162bc42da8745072a1d3c0448bc901e604c41b74019803a251c4b789290982003c1b98001005610fc36287dd140a012c5e48019073a087a025c4f515e609d462f86e3041e390c74081fe80570a2c5fb802b04ea05aa015cbf705160064074864b139e00aa00cc05b00da38ac00c804b139e06b450783c680db157c15c8b9904220a5c43780ff0d1a0c32025ce2b0032273c0d68a0f1d02012a02dc28b01d22fdc4e78019095a0fac6dc8c830095006607f80191c85012e50f8395141e0274008402b8af604142a1809c803726944c7818a801f01d4015801b001e016c025806c80eb0074015801b06cd00ae00e800f00b6012c01583670096016c007802b00db3494028c13d039500ae015807f009f007403a402b80560b6c471402b89160b6c2f388a6801f003c03d8013003d006e02d86491a6a013c2ef400f803a003c025806d0036254c02d8051027e00ac03e407f9492003c144885f019e0f5c04c82bd0556051c086407d803a25bc5d4800100fe04f452488bb048a0b342368ce312060a24549807d055501fe00e891714421f744ae85471252115c39380758bce)) (q (ReplayFast.packedGroup 6 0x2434005804f017e008c5e44049803a005402280470012007c48480490016013c05f8a4901810126327853f017d011e30680a9008e06140d1404786960a446898309061a0d6c104801100b205ac0c581fe808b002400f81ca80831834054833114aa1eac0c581851a1900be00e80150c1a002432385570416289410f85f102c231943bf826f031606740c381f9042a081c112820306d20abc00880a71112048c0a84023837a05a200ec009003e021400a8047012a01b400e86130aa200bc4fa86d300ca008c689848713a6104c162805b155e06a42f38082804700540048085003a00bc02381b50139007602380a30096012400f806d0102002404a808f003a00ac00c802300ee1ae425884570dbe08343f887ef0fe6050c04484f10f322b1c022879b0f8e290c3fc8467092a2fac020816d01da044c1bc882c80ef011c0048015010a02840328077013a0b640864077802a002404280768047028c00c80470056012c024801f00da02040048095002a021400e84f509f213f427f80a100ca008c1ba809f015a062c10240ad9a26005400480850e65027e0c282008047151c35d8349004609e418987f10fde1fcc3a284f10ed22b1c3b887c708b2116c0c78a4305da2fac120809e8147002400f80c7008e02b42c480a2815b011c00f806d001200540f3805b062e02bc0ed806e8093011c0408009003a18e402480a380ca02cc0254093979a016a024c015008e0204004801d0c72012c2ab8637003e01b404a808518de045c05084af08ae13e404987ef0f3612540f383dd00b617bc2fb89a3009204ac09383b316d2037c12440938142020431c804b032614fc04140478012021400a8047005e0442023c009008e044203bc177031606146898732808f01dc00c80150012021400e801f022e028402384f9091612146108921124622b416788f50512032417440478012007c023407780ee121404940a198de062c0c2877f0e65024e00f80150aae0b3c47a81e3089d01de004801f123e122417282cf1162232c08488f8802b005401e4047859e0b9447c804f1195005600f8e6700130024023801500ee1c24081806480ef00f400ac047002a014e0298bb0808f0024384807a802f01ec675806e802b1c24004c0470012005c01e855115520054548809c802b184c2a88aa903da173c05080768013011c00b8009002a15445548bb0802b002400a8e190012005c0238289154e06dc048c21d0182189c1d186e48013005c023800900a501de5b181e500ee2c741d883b5164a06ba029cdd300730324149803713162f240708a750762024408a401780de01ec023803300c1005602380170c2615440518235015a261400a8a910125005605080530c2600546188b2709ce04ba00ac5511a260cd41d181a9002a152200bc047007202c400b8bb08163011c01c85911ba601c61488bc506b2010a01cc047007201ec038806e80ef1b6430b85808073011c2dc85970b420e8c7408d13007101c61458331003e173c01981a5055615c451387ab072a02ec51680770eba00440fa814b09020f1406c854d0b0d00e62dc83b90a9e01a427284488013173c54b81a5166204a45a684c50011005e14883310b220aac15481b7016200e40cf807107fa005c0e740a18aa2184c2e7862d014102b62a886130b0617c459381d107aa30c2051c0470aa2184c11a85b9058e2d8c1d183991a260284740880b0651011e294801f029a090c051808f06e60204036802b015a0acc11c804b0c72151c081806503d2062435c845706ea008c3f887f309e22b1c3a287c7148606c4020889b0476011a081c2d905ae016c0818096815b028c015801f00da02041b9814d00f6018403781c7015e268c0258173047e18e42a386b908ae03ec5da83c0808f0a1422b863900461fc45638a430ff21fcc3e387ef0f3613c414f804680f3151c356810f0eaa0e3403c40a3846e053400f821705ca0b9c16781bf048a07a40518db5020622fa051c21108ae08e40ef8547048614a431c8189015a093401187f10fde1fcc2788ac70e8a1e6c3e38a5d014509364628103115509166e981031761077e12288b4837f0b3c172814d042e08dc1218529003e241c03d806100de23d440381c7015e268c47e81730c72151c35c8457047e0f0447987f10fde1fcc2788ac70e8a1e6c3e380a38ff2290c142829f0082011e07680470a0603bc05140ed8d7214042128494808f0a1414181bf021e097c1bc804701da077a11fc28b0662295411f82a8848f05e423c41e982f207a423e8165188e033a11cc239048e197433b424b82f211f2124c3b918a9091e11c854b1465091608188ce8473155c11c418983120d6c1ac81c084730ee461e8238846f04d416d82e505ce08dc47542438b4a00641dc85570a1508fe0d08b26847b155c0f1423b85c6016a0e3c0611a5a01ba059c2d901660b5c11d805a808f071c023423b8212025a11cc677132d08de45c866111a505360528441007901a61dc89970266171428986770b4211fc0348e811d92033c12a8a2b061d029601e801f124a02940a6811c83130a2c0c4423585160cc452a8247065105ce0b981e902c209ba0f6c1e902ca07b2023c0470cf5085e17282e7059e2334459810311f502b635d80ac8423231c08188ac83f3268c108417d8e2e085a029c5510c26014c0b981f902fa) (ReplayFast.packedGroup 6 0x1f8200ac04d00b2078401080cd009e017c09a81590bf60144294802d01721f8c3f287dd09e22b1c3e38683015e14440ae81dd08ae058c00a8085059e23f2042c0e70bf628a42a387b10ae626741c680d700e71d543c88191088e2af2016c02d004d01460288026809f009c026802101fa0142010c021020e1f82010c027009e01840108b31152e04a4039822d034a02a42e780f503f60f140f24021809e01840108085047a046a042c2e7017d017e167812c809f02bc013804d00420b3c01980b2809b017c0134021809e009c144804d004206dc5e281bd0ebe2c7c0648a17014d0136026804f867a3af402787e100c2016404280610fc200d601383d90baa00d2042c02700ba131c05a8c8d1306319469e837d08f209b46ac84f50a2614dc29a80b1140d013e02781ca80b30b3c042404f804e018409e87e0809b013c02681b70087009c0de8042809b009c027804d05ce198403c404d804e041402782890cc201342e480f91662069454b87cd03ee040405080a902520724241805902be0f14505404d804e013c33080eb0216009c027866101d604140678ba303c20acc17388ab116622b41a483190a8e12e40268ecf019632b432187e3050613d42818ac713aa0632067c0270cc2033c08d410b8b52042617388b281d70b9c45a40d3804e0a2434880d301d60aa4039826d044e07140e48148809f013c083c027036e06f418e8b1f1791013e0278105804e0a2404c811b006300c401340b981720152081ca030d05029e013831d1136074c4fc80a71c9900460578010808b171402240b9897202e2010c027039a008207fcc8d004d03f6013870308a617541ec803701fa0f6c1be8a0b02fe1a2c29d40f99ae2009a076c55101d903d601381a503a903ce0a380ed9552009a016c02d00b9033e03280cf003e05d44f140cf8d22091c125864b076a0ec410980ce816317e40ab864b0d2502b60568485016103ae01381a1032e137c09b401d804e00742a04099804e0a2442f86a7188e0f5c11180cf0546026408f807281cf0a7401340d18a9e078a04dc075017502462a3858f01361f72045c03d0a222844068808b037101ee326803c80cb05e45e44053897201543ee877d0121009e03d80e700a6009c032405381ce014c03d40e7822208ca070c35b0049037e006803c81b7065402c40878272021a05dcbad0dde1d1c38c80ba800300040f540d98002088206bc00103dd032e000814e8007000c0d9400d80060032063c0010289030600083f8817f000c3e940bd800603e205dc00301e502ce00187c88163000c44240ad800627ea055c00101e902a600182b4814b000c05540a380063712050c0031899027e0008ca8813b0004390409b80021d0a048c001092d021e0008494810b000c482407d800601f203ac00300e901e600188bc80ef0004176407380060d0202ac0010d81012600086c2808f066430781a2808b1a041dc84e2808305942fb402f8ca600f2013c1030079008e07f89e30151007e0bc84530a7a1e940d3400180060002008c557002217141dc8183082100760de8171113500260b48008802b04944794011826628cc0e184cb196a059408540098452069c08280108007000c00f80150012002c083804700f5002600a81110007002400f80030a2a002c0198023012203aa001c01f0012009c00e802b0012033400f806d08ae023c14e8083014a003c0178081012a12c4024804b0032151c020837501f61af41a382cb0e861a8c39d87450f5a1e9c3bc87670f761dcc06b80550bfa17fc02281bb148e01cc00183ad06f201e427d849480e71af40eb40458c7619d433981530a660dc4065804480ab151c22b86bd0e8a1dcc39d87bb0e861f043d683ff0ace15cc1c781d9183208640b380da8083007c00480410149012600f8009014a00bc00586590aae02bc12480df010e337a022c4f704550076004801f003a009e01382710015009e00486fd1a522f440f8821b06ca112c013401d803e002400e802f03950106017800b06620a2c0bd82f90dde01cc66981dd0022157c36589e107ca08c4619402f8dfa09a2011c0330b720a34553401d803e399c00ac0bd0013007c0048015003a008c04a806d00ca121c0244023803a0024088401d802a0a24004801f0016013c0648bcd10ae1a9a00ac07b0082007400a802305d600ba011c023003a00543068009003e015402086bd039602541b9806d0056020c27c84b10b2a115c5db80450fdd01560e5809506e601b4015808300ca064c27c84b10d72115c3f7876d008b1e6c2a2809b18761252020c023002a002400f8045012a0dcc036808306ea13e425886b908ae064c198828b0fde1e6c24b81e701ce016c51386cb072a28b41b7814b09020ec43d0402f8b8e0e42011c009004600bc020806505b2012602d804785ae179c04b4041803a005401780470c1a0a240208055030a058404f813f0d4e05a464b8df1177d0106011801d002a00bc29f804700120a2400f806d0c1a1dfc137818b03ce016402d897b0192215c154819b02ca2c72017c07b0046020c06e8373003a0054306802f00820dd435d806f00c201240c281610db20c4403b86e303021fba03bc4f5013d0126050860d0efe09bc0c5805904da08bc0d08d8705520c8c05386a50eba059443381f280470124242801d002a01140238009003e))) (q (q (ReplayFast.packedGroup 5 0xc22680a88013000400e80df0002002200ec001003e025c11d801f003a010c037401f800200a4011804b0056009c02d802d003a0004229801f0baa12bc0b780bd0c2209b454e402d80160004036837306ea0c642a380cb0972115c57b8285050602f465687e30c861914281879900760e3406a846680530004005802700da00741ba8319009600ac2a3803901f6032c0bc84530baa0f6401b83db06fa0cfc01481ac804f008c00e802701a60182013c07900ba03fc69e80b908e206ac060401d8002008c0068027012e08ec0008097003a0392013c0cf01320182011c00100790026004803c802b0004047400b800201f2002c05f0d4e11bc2ae80c88003000400281b68013017c0238023010a0e5405a80090412036a000c00500c200540008a5700be038400281c10015005600a8005023500862658056801f003c04d4015800a0004009c06100be005454880630aba009c15e80c902b50016002803f00b10016000800500e21f84019803f0fc202bc027804d007e0144032815d000a00b428881dd059e058c22b8021003201543f184f100261f743be87e50f8e2b1c09a86dd000a14a400082eb11f623f42a380671a0215cc04f838d017e0224612805307ba02dc098811d05f22782032c4b902b900b6010802c80a300fc3f08021014617e4002800100a2144401b81dd0572197c17c874701c61522028c021005a00fe01f8004809f0014000817902aa00840028065019a00b616780b2800b01445e6804f000a00b43f0404f8066001601080750002013c05680bb000a072a056c0210159013e000805f0062007402740278446009a06bc423004d033e09e8026806700cc01340c987ae009a062c97f004d030e331802681833564013405d80ba009a05fc0e7050d02e66328026816b1eac01340b18242009a02bc057004d02a66d88026814f352c01340a19306009a046cd4f004d0216641802680ff29240134079816a009a039c289004d017e145802680a3072c027c02700020a2c01887e0805b03cc013402180421f84016803f80e20002016c0210fc2009c000804d009e16f401f802c809f00043838e66809b009c1fb8000805b030c1ad80c48043009c000828b0042179c028402180ba00d200ac027032e0502009c103103d0006013801300c20a240008a5b0235000601380e7005a004c0db81e1004203340848015009a10842d885fb0172002c04687e30fca1f7429482e701d613c456387c70ff622ac4568547133a28a43d8857308ae0e34060800100e50136013801300c2008403f811a805b004c1738078802b0084007811b0027008400980270066008400a80138026) (ReplayFast.packedGroup 4 0xc11e8010800b00240058003000217e42fd80b10055000e000803d0002003403580030aa2173c062839901721a9a001c003002a00040058009001a020c025802b014a00642fd8547019a001403684b901b2027402a828104fe0e341c787e30fca1f740038ac70f8e019c3be878f0ae600ec1ef800b0972115c0438c24800b000401e800100060294009805f001a003c002885f00fe284426f80c906f60082009c0030002002c0048015014a033401585fb00320034041804b06ea03ec2c78319068e0a6c04887e30fca1f7405584f1158e1f1c3b789e70ae601dc0b3845c801b000400680030002004c04b801b0116029200dc00300120054000800b04c60294066804b005604642fd8019012a01d425985c300361f943f487c70e5a297c31e89750c6e18ec22280f715f6054c1a2837506320dc2009c00300020294009801d00e607041b28024803b0d8c05340138006000403a807b01490036076803c8013000c0008080800700040178001041e000401e800301ae03b403740038002000c02d800d0012000c00e80610d22295c0e040098002000c02d8009001b0b8c04b40098002000c00e802300260032001c001003a000c004809700e20392004c003003a017c02e80348007000400e805f0012008c006807901fe02840188413010a)) (q (ReplayFast.packedGroup 2 0x16ec1b980050aae012465887dd0c6e1dbc03b81fd008202e400b4007801600040018373000e0014004800d01060c6c0348094801f011404a400d8006073409d800c801300041ba800700560dcc002800f010603ec0058009002a32c414d8caf01de03c40be80c6801f08f4001400d80060004074808c800f) (q (ReplayFast.packedGroup 1 0x24a002c003063e000c003800500be030a002c00b0002000c00380d101060dcc002855700120c6c007400980060004005800706ea0c6406880fb01ba) (ReplayFast.packedGroup 0 0x1180030002001404b806f05c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h53 h58 h59 h64 h96 h100 h105 h107 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3906,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R u6 Z1921 6),Z2767⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3994,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1232 57),(R (R (R u107 Z2221 107) u108 108) u123 123),Z2892⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1466,Z2396,Z3296⟩,⟨(R u65 Z837 65),(R u65 Z1676 65),(R Z2589 u122 122),Z3635⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3932,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u7 Z1967 7),Z2792⟩,⟨⟨Z442,Z4013,Z442,Z442⟩,(R Z1294 u58 58),Z2311,(R u57 Z2928 57)⟩,⟨⟨(R u70 Z668 70),Z4116,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2424,Z3323⟩,⟨Z882,(R u100 Z1730 100),(R Z2645 u123 123),Z3746⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3951,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1122 7),Z2011,Z2815⟩,⟨⟨Z503,Z4032,Z503,Z503⟩,(R (R Z1373 u92 92) u123 123),Z2341,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4141,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1531 u96 96),(R Z2486 u108 108),Z3385⟩,⟨Z921,(R u100 Z1826 100),(R u100 Z2681 100),Z3826⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3973,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1178 32),Z2117,Z2847⟩,⟨⟨(R (R Z577 u92 92) u108 108),Z4054,(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,(R u28 Z1391 28),Z2367,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z791 u96 96),(R Z4158 u53 53),(R Z791 u96 96),(R Z791 u96 96)⟩,Z1576,Z2537,Z3521⟩,⟨Z951,Z1879,Z2732,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,(R u70 Z1940 70),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z385 1),Z4000,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1246 121),(R u44 Z2239 44),Z2900⟩,⟨⟨(R Z627 u69 69),Z4079,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1477 u125 125),Z2410,Z3304⟩,⟨Z854,(R Z1687 u105 105),Z2594,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3936,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u7 Z1976 7),Z2797⟩,⟨⟨Z451,Z4017,Z451,Z451⟩,(R (R Z1317 u92 92) u122 122),(R Z2326 u125 125),Z3052⟩,⟨⟨(R u70 Z676 70),Z4120,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2435,Z3333⟩,⟨Z892,Z1744,Z2649,Z3762⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3961,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R Z2034 u36 36),Z2834⟩,⟨⟨(R u107 Z510 107),Z4039,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u28 Z1379 28),Z2348,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4145,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1538 32),(R u57 Z2496 57),Z3412⟩,⟨Z929,(R u100 Z1832 100),Z2686,Z3830⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3977,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1193,Z2161,Z2854⟩,⟨⟨Z584,(R Z4058 u53 53),Z584,Z584⟩,(R u28 Z1395 28),Z2372,Z3245⟩,⟨⟨(R u1 Z800 1),Z4162,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1582 u96 96),(R Z2565 u58 58),Z3566⟩,⟨(R u28 Z962 28),Z1884,Z2739,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R u70 Z1947 70),Z2783⟩,⟨⟨(R u65 Z402 65),Z4004,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1255 121),Z2283,Z2908⟩,⟨⟨Z633,Z4084,Z633,Z633⟩,Z1481,(R u107 Z2414 107),(R Z3314 u96 96)⟩,⟨Z866,(R Z1715 u36 36),(R Z2619 u59 59),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u71 Z1994 71),Z2803⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R (R Z1321 u92 92) u122 122),Z2330,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z686,Z4133,Z686,Z686⟩,Z1514,(R u44 Z2453 44),Z3372⟩,⟨Z898,(R u107 (R u100 Z1774 100) 107),Z2658,Z3778⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3965,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),(R u100 Z2049 100),Z2838⟩,⟨⟨(R u107 Z519 107),(R Z4043 u53 53),(R u107 Z519 107),(R u107 Z519 107)⟩,(R u28 Z1383 28),Z2358,Z3204⟩,⟨⟨Z735,Z4149,Z735,Z735⟩,Z1547,(R u121 Z2519 121),Z3443⟩,⟨Z937,(R u100 Z1841 100),(R u100 Z2690 100),Z3839⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3981,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1213 u96 96),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2859⟩,⟨⟨Z599,Z4062,Z599,Z599⟩,Z1452,Z2380,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4166,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1611 32) u64 64),Z2571,Z3591⟩,⟨(R Z998 u92 92),Z1892,(R Z2748 u125 125),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3927,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),Z1952,Z2787⟩,⟨⟨(R Z417 u105 105),Z4009,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1261 121),Z2300,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z653 6),Z4088,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1485 32),(R u107 Z2419 107),Z3318⟩,⟨Z875,(R u100 Z1722 100),Z2639,Z3710⟩⟩,⟨⟨⟨Z188,Z3947,Z188,Z188⟩,Z1110,(R u71 Z2002 71),Z2811⟩,⟨⟨Z468,Z4028,Z468,Z468⟩,Z1365,Z2335,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z701 7),Z4137,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1526,Z2469,Z3378⟩,⟨Z911,(R u107 (R u100 Z1780 100) 107),(R u100 Z2676 100),Z3787⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3969 u53 53),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u57 Z2072 57),Z2843⟩,⟨⟨Z564,Z4047,Z564,Z564⟩,(R u32 (R u28 Z1387 28) 32),Z2362,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z778,(R Z4153 u53 53),Z778,Z778⟩,Z1571,(R u121 Z2528 121),Z3495⟩,⟨Z947,(R (R u100 Z1850 100) u108 108),Z2695,Z3866⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3985,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1223 57),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R Z2881 u64 64)⟩,⟨⟨Z610,Z4069,Z610,Z610⟩,Z1459,Z2385,Z3291⟩,⟨(R u65 Z830 65),(R u1 Z1653 1),Z2580,Z3614⟩,⟨(R Z1002 u92 92),(R u6 Z1909 6),Z2753,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,(R u6 Z1923 6),Z2768⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3997,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2893⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,Z1468,Z2398,Z3298⟩,⟨Z840,(R u65 Z1679 65),(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3933,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u7 Z1968 7),Z2793⟩,⟨⟨Z443,Z4014,Z443,Z443⟩,Z1300,Z2317,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z670 70),Z4117,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1494 32),(R u107 Z2425 107),Z3325⟩,⟨Z884,(R u100 Z1731 100),(R Z2646 u123 123),Z3754⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3952,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),Z2019,Z2823⟩,⟨⟨(R u107 Z504 107),Z4033,(R u107 Z504 107),(R u107 Z504 107)⟩,(R Z1374 u123 123),Z2343,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),(R Z4142 u53 53),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1533 u96 96),(R Z2487 u108 108),Z3386⟩,⟨Z925,(R u100 Z1828 100),Z2682,Z3827⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3974,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1181 32),Z2124,Z2849⟩,⟨⟨(R (R Z578 u92 92) u108 108),Z4055,(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,(R u32 (R u28 Z1392 28) 32),Z2368,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z792,(R Z4159 u53 53),Z792,Z792⟩,Z1578,Z2541,Z3524⟩,⟨Z952,Z1880,Z2733,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3912,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1041,(R u70 Z1941 70),Z2780⟩,⟨⟨(R u1 Z386 1),Z4001,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1249 121),(R u44 Z2242 44),Z2902⟩,⟨⟨(R Z628 u69 69),Z4081,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),Z2411,Z3307⟩,⟨Z858,Z1693,(R Z2615 u59 59),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),(R u7 Z1978 7),Z2800⟩,⟨⟨Z453,Z4018,Z453,Z453⟩,(R (R Z1318 u92 92) u122 122),(R (R Z2327 u105 105) u125 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4121,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2437,Z3335⟩,⟨Z894,Z1746,Z2651,Z3763⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3962,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u100 Z2042 100),Z2835⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R u32 (R u28 Z1380 28) 32),Z2351,Z3198⟩,⟨⟨(R u71 Z729 71),Z4146,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1541 32),(R u57 Z2497 57),Z3415⟩,⟨Z931,(R u100 Z1835 100),(R u100 Z2687 100),Z3833⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3978,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2855⟩,⟨⟨Z586,Z4059,Z586,Z586⟩,Z1428,Z2374,Z3246⟩,⟨⟨(R u1 Z804 1),Z4163,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1583 u96 96),(R Z2567 u58 58),Z3574⟩,⟨Z980,Z1886,Z2742,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3924,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1051 u69 69),(R u70 Z1949 70),Z2784⟩,⟨⟨(R u65 Z405 65),(R Z4006 u53 53),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1257 121),Z2289,Z2909⟩,⟨⟨(R u6 Z638 6),(R Z4085 u53 53),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1482 32),(R u107 Z2415 107),(R Z3315 u96 96)⟩,⟨Z868,(R Z1716 u36 36),Z2623,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u71 Z1997 71),Z2804⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,Z1322,Z2332,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z694 7),Z4134,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,(R Z2459 u64 64),Z3373⟩,⟨Z902,(R u100 Z1775 100),Z2660,Z3780⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3966,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u100 Z2054 100),Z2839⟩,⟨⟨Z521,Z4044,Z521,Z521⟩,(R u28 Z1384 28),Z2359,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u32 Z749 32),Z4150,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1549,(R u121 Z2522 121),Z3446⟩,⟨Z939,(R (R u100 Z1846 100) u108 108),Z2691,Z3840⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3982,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1214 u96 96),(R (R Z2168 u105 105) u122 122),Z2862⟩,⟨⟨(R Z601 u5 5),Z4063,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1454,Z2381,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1644 1),Z2573,Z3593⟩,⟨(R Z999 u92 92),Z1895,(R Z2750 u125 125),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3928,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),Z1958,Z2788⟩,⟨⟨Z421,Z4010,Z421,Z421⟩,Z1263,Z2301,(R u57 Z2925 57)⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R u107 Z2420 107),Z3319⟩,⟨Z876,Z1724,(R Z2641 u123 123),Z3733⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3948,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),(R u71 Z2003 71),Z2812⟩,⟨⟨Z469,Z4029,Z469,Z469⟩,(R (R Z1370 u92 92) u123 123),Z2336,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z706 7),Z4138,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1528 u96 96),(R Z2482 u108 108),Z3380⟩,⟨Z913,(R u107 Z1783 107),Z2677,Z3789⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3970 u53 53),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R u57 Z2074 57),Z2844⟩,⟨⟨(R Z574 u92 92),Z4048,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 (R u28 Z1388 28) 32),Z2363,(R Z3210 u122 122)⟩,⟨⟨(R Z786 u96 96),Z4154,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1572,(R u121 Z2529 121),Z3501⟩,⟨Z948,(R (R u100 Z1851 100) u108 108),Z2727,Z3868⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3986,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R (R u107 (R Z2218 u105 105) 107) u108 108),(R Z2884 u64 64)⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,Z1460,Z2386,Z3292⟩,⟨(R u65 Z832 65),(R u1 Z1655 1),Z2583,Z3619⟩,⟨(R Z1003 u92 92),(R u6 Z1912 6),Z2764,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3908,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1035,(R u70 Z1935 70),Z2770⟩,⟨⟨Z368,Z3998,Z368,Z368⟩,(R u57 Z1235 57),(R u44 Z2235 44),Z2896⟩,⟨⟨Z622,Z4075,Z622,Z622⟩,Z1471,(R Z2407 u43 43),Z3301⟩,⟨Z845,(R u65 Z1682 65),(R Z2592 u122 122),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3934,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1971 7),Z2794⟩,⟨⟨Z448,Z4015,Z448,Z448⟩,Z1303,(R (R Z2323 u105 105) u125 125),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z673 70),(R Z4118 u53 53),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1496 32),(R u107 Z2427 107),Z3327⟩,⟨Z886,(R u100 Z1733 100),Z2647,Z3756⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3957,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1129 7),Z2025,Z2824⟩,⟨⟨Z506,Z4034,Z506,Z506⟩,(R u32 (R u28 Z1376 28) 32),Z2345,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4143,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2488,Z3388⟩,⟨Z926,(R u100 Z1829 100),(R u100 Z2683 100),Z3828⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3975,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1186,(R u44 Z2128 44),Z2850⟩,⟨⟨(R (R Z579 u92 92) u108 108),Z4056,(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,(R u32 (R u28 Z1393 28) 32),Z2369,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),(R Z4160 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,(R Z2562 u58 58),Z3545⟩,⟨(R u28 Z953 28),Z1881,Z2736,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1043,(R u70 Z1944 70),Z2781⟩,⟨⟨(R u65 Z396 65),Z4002,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1251 121),Z2276,Z2903⟩,⟨⟨(R Z630 u69 69),Z4082,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1479 u125 125),Z2412,(R Z3312 u96 96)⟩,⟨Z860,Z1701,(R Z2616 u59 59),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3939,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),(R u71 Z1988 71),Z2801⟩,⟨⟨Z454,Z4021,Z454,Z454⟩,(R (R Z1319 u92 92) u122 122),(R (R Z2328 u105 105) u125 125),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z4122,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1512,(R u44 Z2440 44),Z3339⟩,⟨Z895,Z1758,Z2652,Z3775⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3963,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u100 Z2043 100),Z2836⟩,⟨⟨(R u107 Z513 107),Z4041,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u32 (R u28 Z1381 28) 32),Z2356,Z3199⟩,⟨⟨(R u71 Z730 71),Z4147,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),(R u57 Z2503 57),Z3417⟩,⟨Z933,(R u100 Z1837 100),Z2688,Z3835⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3979,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,(R (R Z2165 u105 105) u108 108),Z2856⟩,⟨⟨Z590,Z4060,Z590,Z590⟩,Z1450,Z2377,Z3247⟩,⟨⟨(R u1 Z806 1),Z4164,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1584 u96 96),Z2568,Z3575⟩,⟨Z981,Z1889,Z2745,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3925,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),(R u70 Z1950 70),Z2785⟩,⟨⟨(R u65 Z408 65),Z4007,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),Z2297,Z2910⟩,⟨⟨(R u6 Z641 6),Z4086,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1483 32),Z2416,(R Z3316 u96 96)⟩,⟨Z872,(R u100 Z1720 100),Z2624,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u71 Z1999 71),Z2805⟩,⟨⟨Z463,Z4026,Z463,Z463⟩,(R Z1348 u59 59),Z2333,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z695 7),(R Z4135 u53 53),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,Z2463,Z3375⟩,⟨Z905,(R u107 (R u100 Z1777 100) 107),Z2674,Z3784⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3967,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2061,Z2840⟩,⟨⟨(R u44 (R u28 Z543 28) 44),Z4045,(R u44 (R u28 Z543 28) 44),(R u44 (R u28 Z543 28) 44)⟩,(R u28 Z1385 28),Z2360,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u32 Z755 32),Z4151,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1550,(R u121 Z2523 121),Z3488⟩,⟨Z942,(R (R u100 Z1847 100) u108 108),(R u100 Z2692 100),Z3854⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3983,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1215 u96 96),(R (R Z2169 u108 108) u122 122),Z2863⟩,⟨⟨(R Z602 u5 5),Z4066,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1456,Z2382,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z826 65),(R u1 Z1647 1),Z2574,Z3596⟩,⟨Z1000,(R Z1900 u69 69),(R Z2751 u125 125),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3930 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),(R u7 Z1962 7),Z2790⟩,⟨⟨Z431,Z4011,Z431,Z431⟩,Z1269,Z2304,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z664 70),Z4114,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R u107 Z2421 107),Z3320⟩,⟨Z878,Z1725,(R Z2642 u123 123),Z3735⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3949,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R u71 Z2004 71),Z2813⟩,⟨⟨Z472,Z4030,Z472,Z472⟩,(R (R Z1371 u92 92) u123 123),Z2337,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z714 71),Z4139,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1529 u96 96),(R Z2483 u108 108),Z3382⟩,⟨Z916,(R u107 Z1786 107),(R u100 Z2679 100),Z3816⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3971,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,(R u57 Z2081 57),Z2845⟩,⟨⟨(R Z575 u108 108),Z4049,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u28 Z1389 28),Z2365,Z3211⟩,⟨⟨(R Z789 u96 96),Z4155,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1573,(R u121 Z2531 121),Z3505⟩,⟨Z949,Z1852,Z2729,Z3873⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3987,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1229 57),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R Z2885 u64 64)⟩,⟨⟨Z613,Z4071,Z613,Z613⟩,Z1462,Z2390,Z3293⟩,⟨(R u65 Z834 65),(R u65 Z1670 65),Z2586,Z3620⟩,⟨Z1004,(R u6 Z1915 6),Z2765,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1037,(R u70 Z1938 70),Z2771⟩,⟨⟨(R u1 Z373 1),Z3999,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1237,(R u44 Z2236 44),Z2899⟩,⟨⟨Z625,Z4076,Z625,Z625⟩,(R Z1476 u125 125),(R u107 Z2409 107),Z3302⟩,⟨Z852,(R u65 Z1685 65),(R Z2593 u122 122),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3935,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u7 Z1974 7),Z2796⟩,⟨⟨Z450,Z4016,Z450,Z450⟩,Z1312,(R (R Z2325 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4119,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1497 32),Z2432,Z3328⟩,⟨Z889,Z1736,Z2648,Z3758⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3958,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R Z2033 u36 36),Z2833⟩,⟨⟨(R u107 Z507 107),Z4037,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u28 Z1377 28),Z2346,(R Z3182 u64 64)⟩,⟨⟨(R u71 Z726 71),Z4144,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1535 32),(R u57 Z2490 57),Z3390⟩,⟨Z928,(R u100 Z1831 100),(R u100 Z2685 100),Z3829⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3976,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1190,(R Z2142 u58 58),Z2853⟩,⟨⟨Z580,Z4057,Z580,Z580⟩,(R u32 (R u28 Z1394 28) 32),Z2371,(R Z3237 u59 59)⟩,⟨⟨(R u1 Z798 1),(R Z4161 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1581 u96 96),(R Z2563 u58 58),Z3559⟩,⟨(R u28 Z956 28),Z1883,Z2738,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,(R u70 Z1946 70),Z2782⟩,⟨⟨(R u65 Z399 65),Z4003,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1252 121),Z2280,Z2906⟩,⟨⟨(R Z631 u69 69),Z4083,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1480 u125 125),(R u107 Z2413 107),(R Z3313 u96 96)⟩,⟨Z863,Z1710,(R Z2618 u59 59),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3942,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),(R u71 Z1993 71),Z2802⟩,⟨⟨Z457,Z4023,Z457,Z457⟩,(R Z1320 u122 122),Z2329,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z682,Z4132,Z682,Z682⟩,Z1513,(R u44 Z2442 44),Z3341⟩,⟨Z897,(R (R Z1768 u36 36) u43 43),Z2654,Z3776⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3964,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),(R u100 Z2048 100),Z2837⟩,⟨⟨(R u107 Z516 107),Z4042,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u32 (R u28 Z1382 28) 32),Z2357,Z3200⟩,⟨⟨(R u71 Z732 71),(R Z4148 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),(R u121 Z2516 121),Z3441⟩,⟨Z935,(R u100 Z1838 100),(R u100 Z2689 100),Z3837⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3980,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1210 u96 96),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2857⟩,⟨⟨Z596,Z4061,Z596,Z596⟩,Z1451,Z2379,Z3257⟩,⟨⟨(R u1 Z811 1),Z4165,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1585 u96 96),Z2570,Z3589⟩,⟨Z996,Z1890,(R Z2747 u125 125),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R u70 Z1951 70),Z2786⟩,⟨⟨(R u65 Z411 65),Z4008,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),Z2299,Z2911⟩,⟨⟨(R u6 Z642 6),Z4087,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1484 32),Z2418,Z3317⟩,⟨Z873,(R u100 Z1721 100),Z2633,Z3696⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3946,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1105,(R u71 Z2000 71),Z2806⟩,⟨⟨Z466,(R Z4027 u53 53),Z466,Z466⟩,Z1360,Z2334,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z700 7),Z4136,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1525,Z2464,Z3376⟩,⟨Z907,(R u100 Z1778 100),Z2675,Z3786⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3968,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u57 Z2070 57),Z2841⟩,⟨⟨Z555,Z4046,Z555,Z555⟩,(R u32 (R u28 Z1386 28) 32),Z2361,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,Z1553,(R u121 Z2525 121),Z3491⟩,⟨Z945,(R (R u100 Z1849 100) u108 108),(R u100 Z2693 100),Z3861⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3984,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1220 57),(R u107 Z2214 107),(R Z2880 u64 64)⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,Z1457,Z2384,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z828 65),(R u1 Z1649 1),Z2579,Z3613⟩,⟨(R Z1001 u92 92),(R Z1901 u69 69),(R Z2752 u125 125),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3931,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z2791⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,(R u28 Z1271 28),Z2306,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z667 70),Z4115,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,Z2422,Z3321⟩,⟨Z880,Z1727,(R Z2644 u123 123),Z3739⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3950,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),Z2005,Z2814⟩,⟨⟨Z474,Z4031,Z474,Z474⟩,(R (R Z1372 u92 92) u123 123),Z2339,Z3158⟩,⟨⟨(R u71 Z717 71),Z4140,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1530 u96 96),(R Z2484 u108 108),Z3384⟩,⟨Z919,(R u107 Z1789 107),Z2680,Z3823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3972,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1172 32),(R u57 Z2083 57),Z2846⟩,⟨⟨(R (R Z576 u92 92) u108 108),Z4052,(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,(R u28 Z1390 28),Z2366,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z790 u96 96),Z4156,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1575,(R u121 Z2532 121),Z3519⟩,⟨Z950,(R (R Z1875 u5 5) u53 53),Z2730,Z3874⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3988,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1231 57),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2890⟩,⟨⟨Z616,(R Z4072 u53 53),Z616,Z616⟩,Z1465,Z2392,Z3295⟩,⟨(R u65 Z835 65),(R u65 Z1673 65),(R Z2588 u122 122),Z3633⟩,⟨(R (R Z1027 u5 5) u53 53),(R u6 Z1920 6),Z2766,Z3905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
