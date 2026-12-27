import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2469377 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227925) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 138553766936676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 97926681079912863791333380) (lf 69825364418591)) (node (node (lf 385031) (lf 3285391) (lf 385031) (lf 385031)) (lf 129204361715875) (lf 8560262142083443753096) (lf 132506789404901)) (node (node (lf 1677910035) (lf 1916935) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 101553901283135817486237712) (lf 9298240007367613317292)) (node (node (lf 6241361941) (lf 136350717116456) (lf 6241361941) (lf 6241361941)) (lf 16980074677) (lf 1117012018962432152) (lf 16712016089))) (node (node (node (lf 873787397950718084) (lf 3195173) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 139654889193596) (lf 2751782947) (lf 2751782947)) (lf 8412670172896167501956) (lf 6376005665)) (node (node (lf 1187857) (lf 12080021509) (lf 1187857) (lf 1187857)) (lf 1450157) (lf 5436448843) (lf 136905372803273)) (node (node (lf 13745439023113) (lf 12482723857) (lf 13745439023113) (lf 13745439023113)) (lf 4228276263) (lf 6107586627) (lf 140203907735783)) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 120960977551514) (lf 69826438225983))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 127007486189767) (lf 55531981545509)) (node (node (lf 3025491222364862709779) (lf 1916933) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819243183) (lf 14832738501) (lf 129758144315562)) (node (node (lf 119309428007061) (lf 16107044881) (lf 119309428007061) (lf 119309428007061)) (lf 31339638497305) (lf 118761551593620) (lf 62129789829200)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 12819308721) (lf 8389369885) (lf 17249067249))) (node (node (node (lf 630813) (lf 3342675) (lf 630813) (lf 630813)) (lf 8560118009301034123428) (lf 114912455614661) (lf 1892455)) (node (node (lf 83418980732527781374738436) (lf 12080021511) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702701) (lf 14966989007) (lf 139104127639781)) (node (node (lf 102814874558611) (lf 126454038577176) (lf 102814874558611) (lf 102814874558611)) (lf 34638576115739) (lf 14967038103) (lf 9445818464106941382832)) (node (node (lf 11208532131) (lf 15705227350) (lf 11208532131) (lf 11208532131)) (lf 6644359235) (lf 1826911) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 136354877866086) (lf 99517413499043) (lf 99517413499043)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 5838675991) (lf 16643981319) (lf 5838675991) (lf 5838675991)) (lf 29140480991253) (lf 132505178579145) (lf 62129856897071)) (node (node (lf 14832345243) (lf 109963242962996) (lf 14832345243) (lf 14832345243)) (lf 1482909) (lf 423388948615282762) (lf 136904835801273))) (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (lf 6912548903) (lf 47834058006599) (lf 51683221176352)) (node (node (lf 663569) (lf 13422362629) (lf 663569) (lf 663569)) (lf 1941677) (lf 6241787981) (lf 9150666052579048063176)) (node (node (lf 252219172996694036) (lf 14227767313) (lf 252219172996694036) (lf 252219172996694036)) (lf 34088618967078) (lf 51132995624981) (lf 140203907735727)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 12819325103) (lf 6241869901) (lf 69826371108926))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 8486430125394151096454) (lf 55531914428452)) (node (node (lf 84672462880915) (lf 16643981317) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 1695823) (lf 62129722662989)) (node (node (lf 7969822186296669536392) (lf 16912449553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622761) (lf 52232641470535) (lf 132507192107241)) (node (node (lf 10625473221738958618640) (lf 117661971955796) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 2105529) (lf 121510733455565) (lf 17249018097))) (node (node (node (lf 1417361) (lf 3318163) (lf 1417361) (lf 1417361)) (lf 8560118009301034107016) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 117108257235091) (lf 13422362631) (lf 117108257235091) (lf 117108257235091)) (lf 16174686383) (lf 16040714443) (lf 139104127639725)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 279255615845777434) (lf 136903762043093) (lf 679987)) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (lf 111063963566275) (lf 6376087583) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 16644915320) (lf 125905692598437) (lf 125905692598437)) (lf 117111747322053) (lf 140202699579551)) (node (node (lf 1695889) (lf 1106053) (lf 1695889) (lf 1695889)) (lf 7315234859) (lf 129207314784459) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 17046683655) (lf 87421443301523) (lf 87421443301523)) (lf 29140413874196) (lf 1080978823225868432) (lf 69826438291503)) (node (node (lf 14832345237) (lf 125356405981236) (lf 14832345237) (lf 14832345237)) (lf 16980025517) (lf 423388398255423514) (lf 1024108))) (node (node (node (lf 1351813) (lf 3244331) (lf 1351813) (lf 1351813)) (lf 88859811084653856798556166) (lf 56630687948871) (lf 6778806339)) (node (node (lf 1712273) (lf 14362001413) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 7315628109) (lf 9150666052579047833768)) (node (node (lf 88520954929301) (lf 14630469649) (lf 88520954929301) (lf 88520954929301)) (lf 34088216215574) (lf 46734747664404) (lf 140203773485263)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 17114325151) (lf 68725718605909) (lf 141304358756543))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (lf 252227970163589128) (lf 1646665) (lf 128108474179749)) (node (node (lf 29139004465171) (lf 17046683653) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715651750) (lf 7449747535) (lf 68726792429645)) (node (node (lf 32437539397651) (lf 92369177608216) (lf 32437539397651) (lf 32437539397651)) (lf 136901614280873) (lf 51682885648454) (lf 141303419347177)) (node (node (lf 1335331) (lf 15705210964) (lf 1335331) (lf 1335331)) (lf 1153025970560958624) (lf 139103053766813) (lf 3195139))) (node (node (node (lf 1417373) (lf 3178861) (lf 1417373) (lf 1417373)) (lf 1342104577880981547) (lf 119310502109321) (lf 60480052314150)) (node (node (lf 99516339658901) (lf 14362001415) (lf 99516339658901) (lf 99516339658901)) (lf 16174686377) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 981871590655615122) (lf 109962437656616) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 136903762043033) (lf 2040023)) (node (node (lf 55528357404707) (lf 131956025983066) (lf 55528357404707) (lf 55528357404707)) (lf 46734412128323) (lf 8523604047) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3244321) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 138554572243056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7822338331541218279556) (lf 1144036915530023070)) (node (node (lf 1433759) (lf 10200743941) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 963857191877664902) (lf 11274616849) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148056213) (lf 5704933395) (lf 132507192090855)) (node (node (lf 2214846487) (lf 136351522422836) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 122610245001371) (lf 17249050845))) (node (node (node (lf 188423) (lf 3309873) (lf 188423) (lf 188423)) (lf 783718705347707014) (lf 113812943986883) (lf 13060754226330580041762)) (node (node (lf 5570207763) (lf 15301640197) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 15906480331) (lf 131407411765419)) (node (node (lf 119307280507017) (lf 15435874321) (lf 119307280507017) (lf 119307280507017)) (lf 8120639541) (lf 119311307415701) (lf 9372022478413690945710)) (node (node (lf 12819095703) (lf 119860189937736) (lf 12819095703) (lf 12819095703)) (lf 1564857) (lf 6241820749) (lf 140203773386943))) (node (node (node (lf 237585) (lf 3178833) (lf 237585) (lf 237585)) (lf 128105521160359) (lf 43985364631620) (lf 1062977070777794724)) (node (node (lf 46731190542357) (lf 1187975) (lf 46731190542357) (lf 46731190542357)) (lf 11215841098488869093392) (lf 7449731143) (lf 132507057873125)) (node (node (lf 10404224882845128286226) (lf 116558433779736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622809) (lf 14967054551) (lf 9445818464107210014928)) (node (node (lf 6644080675) (lf 139652204838996) (lf 6644080675) (lf 6644080675)) (lf 5570601027) (lf 995415378645057692) (lf 3326211))) (node (node (node (lf 253969) (lf 3342701) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 7969930299079227113608) (lf 16040911015)) (node (node (lf 6641530511650192507012) (lf 15301640199) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 5436448841) (lf 9298240007368016167116)) (node (node (lf 1946378261) (lf 125355600674856) (lf 1946378261) (lf 1946378261)) (lf 1532061) (lf 136903761928345) (lf 139654621610198)) (node (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (lf 55530505183301) (lf 52232909938719) (lf 3293455))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 139653278580836) (lf 95119098552483) (lf 95119098552483)) (lf 97926681115943859833552900) (lf 105785658223678075989245982)) (node (node (lf 647175) (lf 3309935) (lf 647175) (lf 647175)) (lf 129205167055019) (lf 1663051) (lf 136904835916005)) (node (node (lf 47830433718291) (lf 1917063) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 114912858317001) (lf 1957999)) (node (node (lf 10805813403) (lf 138549740404776) (lf 10805813403) (lf 10805813403)) (lf 16980074669) (lf 1117012018828214424) (lf 16712016057))) (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (lf 56627600613411) (lf 1630279) (lf 6241787937)) (node (node (lf 139273) (lf 12080685108) (lf 139273) (lf 139273)) (lf 15906250925) (lf 5167996997) (lf 136905372803241)) (node (node (lf 18143619768329) (lf 12483436602) (lf 18143619768329) (lf 18143619768329)) (lf 4228276247) (lf 6107586579) (lf 132507192058063)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 8523341871) (lf 122060489179290) (lf 8523726942))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (lf 26940786663461) (lf 127008023060679) (lf 59930162274341)) (node (node (lf 10134659219) (lf 1917061) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 15906480325) (lf 130857655943338)) (node (node (lf 6789122479188201341064) (lf 16107315312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279119913) (lf 120960574849172) (lf 62129789829168)) (node (node (lf 2214846493) (lf 136352864600136) (lf 2214846493) (lf 2214846493)) (lf 17248542905) (lf 68725718556749) (lf 141304224751857))) (node (node (node (lf 630829) (lf 3277149) (lf 630829) (lf 630829)) (lf 8560081976655523119240) (lf 128106595147973) (lf 61029808365639)) (node (node (lf 83418980840616371454885892) (lf 12080701492) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849709) (lf 16040730831) (lf 130307900350669)) (node (node (lf 120407060603027) (lf 15704719384) (lf 120407060603027) (lf 120407060603027)) (lf 34088820293674) (lf 14430036119) (lf 9445818463007429755056)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (lf 13356277955) (lf 6376087639) (lf 3326217)))) (node (node (node (node (lf 548899) (lf 3277079) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 138553901154406) (lf 125905692565667) (lf 125905692565667)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944578930204834) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 5838659603) (lf 16644104312) (lf 5838659603) (lf 5838659603)) (lf 30789882757156) (lf 941365585509941392) (lf 69826572574799)) (node (node (lf 10805813397) (lf 116560312827956) (lf 10805813397) (lf 10805813397)) (lf 2072757) (lf 3468402267056396386330) (lf 1153058409375531192))) (node (node (node (lf 565253) (lf 3309863) (lf 565253) (lf 565253)) (lf 56628003266595) (lf 56630151028807) (lf 6308888608)) (node (node (lf 1187977) (lf 13422862408) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 252215324504653832) (lf 14228267092) (lf 252215324504653832) (lf 252215324504653832)) (lf 34088618967062) (lf 46734814781461) (lf 140203773485287)) (node (node (lf 10805829787) (lf 15704997946) (lf 10805829787) (lf 10805829787)) (lf 12819325087) (lf 8389369947) (lf 17249067247))) (node (node (node (lf 79790579942186610048679940) (lf 3162439) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 2066251531580122365960) (lf 8486466154191170060422) (lf 59380406452260)) (node (node (lf 1220629) (lf 16644087928) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 5436465227) (lf 62129722662957)) (node (node (lf 7969822190145161576584) (lf 16912621692) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622745) (lf 52232641470487) (lf 141303419363561)) (node (node (lf 10805829785) (lf 119860995244116) (lf 10805829785) (lf 10805829785)) (lf 1450145) (lf 139103053766869) (lf 1157564759124410608))) (node (node (node (lf 1679505) (lf 3195235) (lf 1679505) (lf 1679505)) (lf 1400875) (lf 119311039013061) (lf 60480052543558)) (node (node (lf 99516339626131) (lf 13422878792) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 14966972615) (lf 139104396091621)) (node (node (lf 120409073901723) (lf 139648178307096) (lf 120409073901723) (lf 120409073901723)) (lf 12819325099) (lf 119311441764505) (lf 6577340466)) (node (node (lf 24741763391523) (lf 125358956118106) (lf 24741763391523) (lf 24741763391523)) (lf 1613893) (lf 6376054863) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 16913350780) (lf 125906229469349) (lf 125906229469349)) (lf 125907840344261) (lf 1144036915530088654)) (node (node (lf 1302663) (lf 1187845) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 118207768879251) (lf 17046757502) (lf 118207768879251) (lf 118207768879251)) (lf 30789882642452) (lf 5839167571) (lf 13503521126143398363182)) (node (node (lf 1810589) (lf 126455917625396) (lf 1810589) (lf 1810589)) (lf 16980025501) (lf 122610379350219) (lf 1024092))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (lf 96218610196643) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 14027432139) (lf 9150666052578913616040)) (node (node (lf 119307280507029) (lf 14630920282) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 50583239688212) (lf 140203773485231)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 140200551866543) (lf 51133398294557) (lf 17114718431))) (node (node (node (lf 6198790635083801870468) (lf 3195211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 252227970163572744) (lf 44535120453701) (lf 130307497435301)) (node (node (lf 46731190509587) (lf 17046741118) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 5302214727) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 98966247473176) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 51682885648406) (lf 132507057856689)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 139103053717709) (lf 3219847))) (node (node (node (lf 1679517) (lf 3195245) (lf 1679517) (lf 1679517)) (lf 96218878664867) (lf 128106595131529) (lf 16040927463)) (node (node (lf 117108525703317) (lf 14362402902) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 1712209) (lf 139104396091565)) (node (node (lf 981886983818403986) (lf 116559507521576) (lf 981886983818403986) (lf 981886983818403986)) (lf 104466155389082) (lf 136903762026697) (lf 2089191)) (node (node (lf 55528894275619) (lf 136354072559706) (lf 55528894275619) (lf 55528894275619)) (lf 55530505150531) (lf 8523603999) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3277089) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 139654083887216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412634141899923931268) (lf 1144036915261587614)) (node (node (lf 1695903) (lf 10201636888) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 963857191810515078) (lf 11275477032) (lf 963857191810515078) (lf 963857191810515078)) (lf 101167217803412) (lf 6107619411) (lf 140203907735787)) (node (node (lf 4228128799) (lf 138550545711156) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 122060556427466) (lf 16980484317))) (node (node (node (lf 319495) (lf 3211583) (lf 319495) (lf 319495)) (lf 1035920284480454790) (lf 118210990497987) (lf 1876069)) (node (node (lf 1812127763) (lf 15301910628) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 14027432133) (lf 130857723322570)) (node (node (lf 119309428007063) (lf 15436226662) (lf 119309428007063) (lf 119309428007063)) (lf 3825541145) (lf 121510330671253) (lf 1974385)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 1564849) (lf 8389369941) (lf 1153061708313116862))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (lf 128104984289445) (lf 40136872591368) (lf 127558718357668)) (node (node (lf 46732801155093) (lf 10201653272) (lf 46732801155093) (lf 46732801155093)) (lf 11216124826914795126800) (lf 7449862223) (lf 139104396091627)) (node (node (lf 10404368998033204142098) (lf 117657945423896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 14564384967) (lf 9445818464107210014896)) (node (node (lf 2886000675) (lf 119861129461846) (lf 2886000675) (lf 2886000675)) (lf 6644342851) (lf 1135028616763703452) (lf 3350935))) (node (node (node (lf 385041) (lf 3162479) (lf 385041) (lf 385041)) (lf 129204227498147) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 7822122132367603810436) (lf 15301927012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187603) (lf 62127843418185) (lf 9298240007368016167084)) (node (node (lf 6241361947) (lf 126455112319016) (lf 6241361947) (lf 6241361947)) (lf 2072763) (lf 1117012018962530504) (lf 2039929)) (node (node (lf 55528894341157) (lf 15705342052) (lf 55528894341157) (lf 55528894341157)) (lf 55531042054213) (lf 69825364451407) (lf 3326223))))) (node (node (node (node (node (lf 548871) (lf 3162391) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 15705358438) (lf 99517145063587) (lf 99517145063587)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 385055) (lf 3342703) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 1486230763086635074) (lf 128108608659657)) (node (node (lf 2080579607) (lf 16107044871) (lf 2080579607) (lf 2080579607)) (lf 3959840787) (lf 132505178595533) (lf 69826572574823)) (node (node (lf 10537361557) (lf 139649252048936) (lf 10537361557) (lf 10537361557)) (lf 16980074653) (lf 1794139) (lf 16711884985))) (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (lf 3154452519) (lf 47833655337027) (lf 6308986960)) (node (node (lf 270353) (lf 12482723845) (lf 270353) (lf 270353)) (lf 1417381) (lf 7315497035) (lf 132506789159081)) (node (node (lf 31338296188951) (lf 13422362641) (lf 31338296188951) (lf 31338296188951)) (lf 3422871575) (lf 102157552558725185994768402) (lf 132507192058031)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 8523341855) (lf 1810525) (lf 8523726910))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (lf 22542605918217) (lf 127008023044291) (lf 59380406698052)) (node (node (lf 10403094675) (lf 16107044869) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 15906611405) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 16643981329) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119897) (lf 990910679573102740) (lf 62129789599792)) (node (node (lf 2214846489) (lf 138551887888456) (lf 2214846489) (lf 2214846489)) (lf 12819243169) (lf 68725718556701) (lf 17249050873))) (node (node (node (lf 9887797121271134814212) (lf 3342685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118005452542083208) (lf 119311039013063) (lf 61029808365607)) (node (node (lf 86321931657363) (lf 12482723847) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 13893198023) (lf 130307900350637)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (lf 34088820293658) (lf 999917878962077846) (lf 811091)) (node (node (lf 11476983971) (lf 136353804124246) (lf 11476983971) (lf 11476983971)) (lf 13624713411) (lf 6376087631) (lf 3178765)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162395) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 139653412798566) (lf 125906229436579) (lf 125906229436579)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 1302673) (lf 1105925) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 5838725143) (lf 16912449543) (lf 5838725143) (lf 5838725143)) (lf 30789882757140) (lf 1080978823360118928) (lf 69826572574767)) (node (node (lf 1319069) (lf 117659824472116) (lf 1319069) (lf 1319069)) (lf 2072749) (lf 423388948615282714) (lf 2072701))) (node (node (node (lf 1122437) (lf 3162411) (lf 1122437) (lf 1122437)) (lf 6912532515) (lf 56630687899719) (lf 6174670880)) (node (node (lf 1319057) (lf 14227767301) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 6241755205) (lf 8855486620552901755048)) (node (node (lf 252219172996694024) (lf 14362001425) (lf 252219172996694024) (lf 252219172996694024)) (lf 30789681332246) (lf 50583239802948) (lf 131407411994831)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 17114325179) (lf 6241869853) (lf 17249067231))) (node (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 252227970163589156) (lf 8486466157489772093574) (lf 130307766132933)) (node (node (lf 29138736029715) (lf 16912449541) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 5436465223) (lf 68727060930637)) (node (node (lf 7969822190145161560200) (lf 17046683665) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622837) (lf 47834326425623) (lf 132507192074417)) (node (node (lf 10805813401) (lf 125358553464916) (lf 10805813401) (lf 10805813401)) (lf 2105521) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 1286277) (lf 3228003) (lf 1286277) (lf 1286277)) (lf 32438613270563) (lf 128107132035269) (lf 60480052543526)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 16040714439) (lf 132507057823949)) (node (node (lf 120409073868947) (lf 98967321215016) (lf 120409073868947) (lf 120409073868947)) (lf 12819325083) (lf 136903762043081) (lf 2089209)) (node (node (lf 29139809902627) (lf 126458467762266) (lf 29139809902627) (lf 29139809902627)) (lf 46734143692867) (lf 8523604055) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 17047568510) (lf 125906229502117) (lf 125906229502117)) (lf 125908377215173) (lf 1004422578034032798)) (node (node (lf 1433735) (lf 1089553) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 118208171548823) (lf 10200743953) (lf 118208171548823) (lf 118208171548823)) (lf 12416622757) (lf 6107603027) (lf 13503584177088541343790)) (node (node (lf 1302559) (lf 15704948788) (lf 1302559) (lf 1302559)) (lf 1135009372759752860) (lf 122610379350171) (lf 141304224653533))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 1543675923) (lf 14630469637) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 13758980293) (lf 131407546245323)) (node (node (lf 88520954929289) (lf 15301640209) (lf 88520954929289) (lf 88520954929289)) (lf 3825639465) (lf 121510599237829) (lf 8855513644349823500462)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 140200551866527) (lf 68725718605901) (lf 17114718399))) (node (node (node (lf 7379382255801213173892) (lf 3244363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318121824421) (lf 40136939708425) (lf 129757943210180)) (node (node (lf 46732801122323) (lf 1187847) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688745) (lf 7449731147) (lf 13429734148748914294828)) (node (node (lf 50031738740763) (lf 102264782405656) (lf 50031738740763) (lf 50031738740763)) (lf 12416524441) (lf 47834259308566) (lf 141303419347153)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 139103053717661) (lf 3227907))) (node (node (node (lf 1679533) (lf 3244397) (lf 1679533) (lf 1679533)) (lf 102816082665643) (lf 128107668971721) (lf 15638257831)) (node (node (lf 117110136316053) (lf 14630469639) (lf 117110136316053) (lf 117110136316053)) (lf 434227) (lf 5436465225) (lf 139104127590605)) (node (node (lf 1286173) (lf 117659019165736) (lf 1286173) (lf 1286173)) (lf 1532085) (lf 119311307448473) (lf 2089175)) (node (node (lf 29140078370853) (lf 138553095848026) (lf 29140078370853) (lf 29140078370853)) (lf 55531042021443) (lf 52232909938767) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3326241) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 138555109113976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8412670170696942895236) (lf 6376104017)) (node (node (lf 1695919) (lf 11274616837) (lf 1695919) (lf 1695919)) (lf 1417387) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 1253401) (lf 12080021521) (lf 1253401) (lf 1253401)) (lf 3825623063) (lf 5839151171) (lf 132507192090831)) (node (node (lf 6375612447) (lf 139650057355316) (lf 6375612447) (lf 6375612447)) (lf 8523341883) (lf 122060556427418) (lf 140754468831452))) (node (node (node (lf 581639) (lf 3277119) (lf 581639) (lf 581639)) (lf 1035923583082487942) (lf 127007083520195) (lf 59930162520133)) (node (node (lf 5570224147) (lf 15435874309) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 14832771277) (lf 130857723322538)) (node (node (lf 88520954912905) (lf 1916945) (lf 88520954912905) (lf 88520954912905)) (lf 8120639529) (lf 120960776315076) (lf 62129856946257)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 1564833) (lf 6241820701) (lf 141304359002353))) (node (node (node (lf 630801) (lf 3162451) (lf 630801) (lf 630801)) (lf 128104447385737) (lf 43985364631560) (lf 129757741613220)) (node (node (lf 46732801187861) (lf 11274616839) (lf 46732801187861) (lf 46732801187861)) (lf 11216124826914660876304) (lf 14027448523) (lf 132507057873101)) (node (node (lf 102815008792731) (lf 119856968712216) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424494424216) (lf 14564384919) (lf 8892402629997261095088)) (node (node (lf 6644129827) (lf 125358687682646) (lf 6644129827) (lf 6644129827)) (lf 5033746499) (lf 1135028616763637916) (lf 3178761))) (node (node (node (lf 647185) (lf 3211631) (lf 647185) (lf 647185)) (lf 129205167038635) (lf 8560262138234951729288) (lf 15503777959)) (node (node (lf 7822230220957683957892) (lf 15435874311) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 483379) (lf 7583965261) (lf 9298240007368015970476)) (node (node (lf 2214830101) (lf 15704850472) (lf 2214830101) (lf 2214830101)) (lf 12550840493) (lf 977398781112287384) (lf 17249018089)) (node (node (lf 88253503491431971867082756) (lf 131956697071716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 55531042086981) (lf 69825364451359) (lf 3178773))))) (node (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 131956831289446) (lf 125905424130211) (lf 125905424130211)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 47830836387863) (lf 16107233392) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 132505178595529) (lf 62129856897103)) (node (node (lf 1286299) (lf 102266661453876) (lf 1286299) (lf 1286299)) (lf 1482925) (lf 51133398278171) (lf 141303956185305))) (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (lf 56628003282983) (lf 56629748359235) (lf 6308986912)) (node (node (lf 401425) (lf 12483338298) (lf 401425) (lf 401425)) (lf 15906218149) (lf 5436448837) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 13422960712) (lf 18143619751945) (lf 18143619751945)) (lf 4228177943) (lf 1744981) (lf 140203907735759)) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (lf 11732696719070832476190) (lf 6241869909) (lf 8523595838))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 7896134315035445444742) (lf 59380406698020)) (node (node (lf 10403111059) (lf 16107217008) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 8707854109071898132676) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 16644186232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 1761367) (lf 62129655382064)) (node (node (lf 2214830105) (lf 139651399532616) (lf 2214830105) (lf 2214830105)) (lf 1515697) (lf 105181121517887267174711324) (lf 17249050865))) (node (node (node (lf 1286289) (lf 3162463) (lf 1286289) (lf 1286289)) (lf 8560118009301034123400) (lf 114912455614601) (lf 56631493189671)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 14966972619) (lf 139104127639757)) (node (node (lf 102815008776339) (lf 136349643374616) (lf 102815008776339) (lf 102815008776339)) (lf 32438948806682) (lf 119311441764553) (lf 811059)) (node (node (lf 93469629776035) (lf 138552827412566) (lf 93469629776035) (lf 93469629776035)) (lf 13624729795) (lf 8523604059) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 16108044400) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182403) (lf 140202699579599)) (node (node (lf 1433745) (lf 1089543) (lf 1433745) (lf 1433745)) (lf 3020251173) (lf 129206375243971) (lf 136904835915977)) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 252230719546621972) (lf 1080978823360086160) (lf 69826438291535)) (node (node (lf 1286293) (lf 119858847760436) (lf 1286293) (lf 1286293)) (lf 2072733) (lf 423388948615217178) (lf 8389492828))) (node (node (node (lf 1220741) (lf 3195179) (lf 1220741) (lf 1220741)) (lf 6912598055) (lf 56630687883331) (lf 6913040483)) (node (node (lf 1450129) (lf 14228168788) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 7315497029) (lf 9150634525732254580904)) (node (node (lf 252219172996677640) (lf 14362484822) (lf 252219172996677640) (lf 252219172996677640)) (lf 34088618868758) (lf 50583239802900) (lf 131407411994799)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (lf 17114325167) (lf 51133398294605) (lf 17249067199))) (node (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 252224121671548936) (lf 8486466157489704943750) (lf 130307766132901)) (node (node (lf 46730922074131) (lf 16912523388) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 6376005711) (lf 68727060930605)) (node (node (lf 1269787) (lf 17046839422) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 52232641372183) (lf 141303419363537)) (node (node (lf 725166411895472272) (lf 126458065109076) (lf 725166411895472272) (lf 725166411895472272)) (lf 2105505) (lf 139103053766861) (lf 3187075))) (node (node (node (lf 1679493) (lf 3309923) (lf 1679493) (lf 1679493)) (lf 1342097980676988962) (lf 128107668906181) (lf 56631426072614)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 16174686381) (lf 16040845519) (lf 132507057823917)) (node (node (lf 837756402579759250) (lf 102265856147496) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550758555) (lf 119311441666201) (lf 2040039)) (node (node (lf 55528088969251) (lf 15705260122) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 6376054815) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 136355548954736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377247941) (lf 1144036915530088606)) (node (node (lf 1695879) (lf 1187973) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 711652314142883974) (lf 10201735192) (lf 711652314142883974) (lf 711652314142883974)) (lf 12416622741) (lf 5704933443) (lf 13503584176538181550126)) (node (node (lf 2214846491) (lf 131953475846196) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 121510733373595) (lf 17249050861))) (node (node (node (lf 73735) (lf 3211569) (lf 73735) (lf 73735)) (lf 127005338443943) (lf 98531217821735768159698950) (lf 6913024035)) (node (node (lf 1812111379) (lf 14630821978) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 14832738507) (lf 130307900137643)) (node (node (lf 119307817394327) (lf 15302008932) (lf 119307817394327) (lf 119307817394327)) (lf 3825639449) (lf 121510599237781) (lf 9372026984762097385646)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 1144019321196232862) (lf 68725718605853) (lf 17114587327))) (node (node (node (lf 7379454313395251101828) (lf 3260747) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289447) (lf 44535120453641) (lf 129757943210148)) (node (node (lf 29139004497941) (lf 1105937) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 6375989319) (lf 13429788193594314162220)) (node (node (lf 50031738707987) (lf 109961363914776) (lf 50031738707987) (lf 50031738707987)) (lf 16711622825) (lf 51682885550102) (lf 141303419314353)) (node (node (lf 3422855203) (lf 138552693194836) (lf 3422855203) (lf 3422855203)) (lf 5033730115) (lf 1135028616763703500) (lf 3260675))) (node (node (node (lf 918828892453732484) (lf 3309933) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361732267) (lf 8560262142083443769540) (lf 16040911047)) (node (node (lf 117110136348821) (lf 14630838362) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 7583965263) (lf 139104127590573)) (node (node (lf 2214830107) (lf 119858042454056) (lf 2214830107) (lf 2214830107)) (lf 1532077) (lf 136903762026649) (lf 1892567)) (node (node (lf 55528357437477) (lf 139652607492186) (lf 55528357437477) (lf 55528357437477)) (lf 46734412161093) (lf 69825364451415) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3178789) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 8412670172895966150788) (lf 6376103969)) (node (node (lf 927837191354318982) (lf 11275378728) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 1679437) (lf 128108474212521)) (node (node (lf 18143619768341) (lf 12080783412) (lf 18143619768341) (lf 18143619768341)) (lf 4228325399) (lf 5839151123) (lf 132507192090799)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 999920078253801626) (lf 2089087))) (node (node (node (lf 1122439) (lf 3309887) (lf 1122439) (lf 1122439)) (lf 1035923583015338118) (lf 118211393167559) (lf 59930162520101)) (node (node (lf 5570256915) (lf 15436128358) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 119307817394325) (lf 1917073) (lf 119307817394325) (lf 119307817394325)) (lf 8120639513) (lf 120960776315028) (lf 62129856716849)) (node (node (lf 8191210140627843104918) (lf 15705112648) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2105535) (lf 8389369933) (lf 17249067261))) (node (node (node (lf 368669) (lf 3277139) (lf 368669) (lf 368669)) (lf 6789194545579406164104) (lf 43985364615176) (lf 1062977070777794724)) (node (node (lf 83417800140907063963435012) (lf 11275395112) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 14027448519) (lf 132507057873069)) (node (node (lf 120407194837147) (lf 125354526933016) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 14967038151) (lf 9445818464107209818288)) (node (node (lf 3615787041520735256611) (lf 126458199326806) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 5570617411) (lf 1135028616360984732) (lf 3211529))) (node (node (node (lf 253959) (lf 3244399) (lf 253959) (lf 253959)) (lf 102816082649251) (lf 8560262142083443769480) (lf 1071984270166769830)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 417827) (lf 7583965257) (lf 9298226494919463764140)) (node (node (lf 6241394717) (lf 131952670539816) (lf 6241394717) (lf 6241394717)) (lf 12550840477) (lf 1117012018962530456) (lf 17249018073)) (node (node (lf 88255274378863047984037892) (lf 136354743648356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926090784102505085681668) (lf 69825364418639) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p2469377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e8e0658ba2974b1ef45ba4ba387d615025ccc1f914fd1f3603580670f9a2e6430385d897331f3c2f0806b00ce253c2ec85931732250c49f86db016202bc5d18b9f0ebd2e8e5d186db0e961aea5d1c6db016202bc3e38762974302c405787610f2a1d725cccb990f992e7e38187a29733253c2f08b98973b1b143224b9b88662a46548808a97332e5c3bb893a972f1c143d14b9581b60c3a5c9c69b0d4e24dc48d8b918c5e2e3e114866c971b13fc3124b8985ea1daa5bec6db0e7129ae36d893e8f9f01ac03385de8f9b0244046861b125624bc28985e10b4a024404688d9112e18545be85930b2a1db42bf8b8914d6154c5b680ff01961f3406481d100411f36183811d0a26235444985530aa214b45b680b507aa00343e687cf0ffa037c5c5c17d0c4d2e2608e85130bc2169446c889714d6154c5b680ff0196032401081d1171129ae2898a6b0aa12e2648f851311aa224c05085530aa214b45b680b5021a0f5406e800d0f9a1f3c40a81c90c4d04ee0a0813b01912e1e2898b3096eb2dd449f4b858296245a5bec92b125e2df428985e10b4a2e1452d8916970b02b4055814501962db25c1c3970f4d2e06211847896fb24ac2f08b7c96ff1dbc49d4b7d81fe24bc5bdc5130aa52de62898a5a96ef0bd41864b75816202bc38d86db0ebd2dce381875c96e3144c2964b6f8e0619aa5b6c5130a5d2dae0e2862a96d312742d14b678f7a1e725b2c5ed0f452d8e2dd852e96c302bc056808f011a0f443b683b696bf042448b4b5d89fe1d1a5adc42d0cdd2d661ce8b5786f6248a5aac5a50a852d4e1fc864496a314745234b4f81ea0c6a5a6c2290cdd2d2e29885bd1693145c28c8a40968f235444980a1019e036452047d191161f42526ca4d01152d160848554968704241964b4189fe1d0259fc2f506552cf606b830c9677235444980a10202041451a4b3388462ccc3224b398bc2167259bc7e500c92cd62898b2e946328c43f34b3387d611ea523c7cf148d2cc62168550965f036c2974b2d81b60c32595c3fb0c892ca604587130ff221a44414b2787ca12d420f4abb8f8e2aac3788aba95570e3c5554b25897e12ec32a4b2389821062590c4c1083d2c7e58e86f50dee2c7a379cb1d0de61bc458fc38f00ed2c763ce8b1b871a294a58cc9e90ad22762529c5d114a52c5e27484dd0ec12c5639385070ec12c4e114824e962308cc1324b0f8d8a1952586c3e30a792c2e2f1862696130e745654a8d805600945464b07854a01da582c8ad16072b044584b01858a08fa57fc6890d2a2bd257ec1c1029520f63fb888110792bee10986990cad2b4e216866a954f133c56948679112219a544c02b004a2a9a3fdc02b004e2a223edc08b0fb61fea57cc4ff0c552bde28d85e30b192bd645e8aa511712bce3b4853095e31bb403b4aef8db21d72576c70f0f450496084812495d7105432a4ae98de21d8a556c6f115592b9e3828ae58c5e19aa571c42d15c318bc3374adf958222b256ec62f0e0a19b256dc2cb013d2b66211866a824b04944584ad78be218ac569c4d10f452ab63798076824b0494569833f15592b56208853c901b22244064ad3804e00940974ad18f4e136c3d24acf8116056c3f9880f9116203a092c10902492b363638a7e959717b43d34ac98aa213643d14ac78e161e8a562c3190cb92b06015802715812b0e20b80769583144c2984abf8c0a125c2d14abd8dee01da544c5bb0a650496544812511612abe2f087a2824b0494014802706461dd4468839d114a0dd45574abb8ba61e72543c02b004e2a1a55cc5e10f4d2ade014802715670bd41874a89951204945594ab58bce1e9a559c32905ea0bf4450837511492a260848a8895630d5c1788266955f0c3c4504aab871a01da544ca89024a0c941938aaa955b1dc44644aab9162227410f8029004e1ddc3ba88bd11a22a9445c8aa9118a0bc434c830f11420d24109826095531c143d24aa58c5e2a92553c4ff08bd2a9601580290c912a8e2d58792954310ac3354a9f8c5e192254ec7cf105a09ba414c88710512a6e3df879c95330bdc54bc029004e0c3a54ac41509012a4e218855109b619aa548c7f5151f221c4274a8d885a116a545c51b0bea10c42a84a89821208a4458877711792a1e28a8530950b0bdc1854a8385ea0cd41874a8187f6192253fc62f0c8d29f636686cf00c929ee20b8a7987120e1c03b4a6d896e29b23e9c1d90fe21fcc3e787d3103e1f440ff8631001929de32d865709861bbc03b4a758cb6195c261841894e70a143614a7182ca05b40b58a71004209e413f80770912027a538c16502d61234249807704ea027a537c4b90b4129b625c879c94d714b421183eb07d129a6086810b1469299e0f4865c94cb032c1874a6382da1672530c1090655297e1fd852c94bb08a41944a5b8212154a52cc4c50d75295e306860b013d295606a852e947f00340fd8a3e94a7173c03b4a51870a1b9a527c6bd0d860aa425c8076949b1fcc525c06514931f4c3f34a478f9a0032522c4990d81290e06e8a41801a28fe03287cd11121f92373c6e90dce01da51ec4971477182c2cd4a39873a1e9251bc49307d128d6116822f1467003404587d111161fca518c7d3145f1fcc0454a2d87ca1aea515c0ef0a8128a6102831a944f03d42a04a258426196a511c02f018a06140b7808d00ed) (q (ReplayFast.packedGroup 6 0x275a64fc37b13ad32763828c9499371cec64cc78d0f95325e0f2823e992b18bc32387430cda07a41698c93843e097a648c3391315323e3b889c8991b06ac0c181ce990b32143354c8b87d613cc23c4c898d3e1952643c51b139532163b28554990717b42ab842319020704096862b008e13cc23f4c81925622bc1e887c706f20ddc4eb879100ee1b1463fc5090eb931f6209865498f70dcc0c38a4e98f3022c5f287dc95e31b143a346fb8dde2bc237cc6f900ea1bea63bc2d901162f9441a484b9112212a63ac6470c9618c41ff4c7385fa31c61ce836498df172c636c59d0b360aa40c38a6d00ed31ae216855698d304242ab4c678b821e4a632c3a50c021e9a631c5d50ba601da630c5eb0c56317e266855081f70c6c0c780fa94eb29d4019865a98bb12fc2854c5b8c5e2caa62cc5150ed5315e229862498ab081c32b4adb80862b6a629c3fb137d314617387290ec1313e01780330a8131364d0899f134a145452f4c4b8ad214fa624c90b013d311e3b6877513c9311638d89d0987f18bc5024c13830e16825f2c8890fe12f561f2849c977300bc0c78aac976300bc019854297071a2c5f24a6b909e2ee243dc88910f5213e49b8a6b0f12128461985cb1256144c2a380b101561694296884f07d60fec48b857f124e11e42118b44909f24ec61984a10b9624ac28985a50a5a0fec1fa852f109e17b45bec773129d213e08e88d5014215442a986250c4e13340cc817d086a213c4438819039129ae61984a10b9624ac289893711aa028444985a50c5e29ac29683f516f929ae21184a10b961e2461985470b4a2e0c2bd857f0cc224ac28980b1015a02ac5d8894f0bda14b42a983eb01fe11ec29780cb02860d5453586aa9763251c33080b1015e02b405587bf17da14bc5d2852d01960fac23d86ab06aa0f440a1838b072e03fc59f891e970724dc495862f0a26235405088930a5a0fac1fa8bdb16fb2a4c5ea47898eda1e225bac3fb08b11f3e36586468f131dbc49d87891286253c3828b6518651e263c487c316ea12843c485cb12561f0c619876f1276253c5be85ed0d422e1c49347899826250c61985a50f9e2ec43c487870eda253c2f68b829763252c3e48bb08f9f2e8460989430b4a30cc3b787cf187e1a5405880af18761d74621c70316c930fe4a58547126e24ec3178c41124e10b461f866a98831a846124c3f8e0602c40578c3f175e1d7261fc703016202bc5d7877d0ebd30f61f5864497b702c40558423085a2f6a61bc62f17a5304e2d28c330ede24ec4a587cf187a30dc3c786c7182624da61bcc370f1e1b1c49b869b0d3a249c48d842d045219c261bc78f0d8a1b1c61b4c3d8e0a2e8261dc6d9127d2bbe05880af0e322bba60fc573183d30e62f68b8c986730cc5dc4c35816202bc3628c34986724bc3ba8c33128629ae4a787c716b2253c53587a4986f195449b4c35927e1c643af4c33894230cc2e58bb898671f3c3bb87751276253c3828c3196b21e92617c7030d792f9e1fd853297570ccc19f8b848feb0e5c3d244a180ce01ac2ec84a1126602c405680ab0b4a2f9c4a187f5125e146c2f18b8d0f36249c48b85510aa6108c07f8baa8feb16944998be712861fd460ec775129d2f465e8830e8feb179c60e86610eee24bc28d85e7171a235405087a30e1a1c2c31387a70336022c3fa8887109e15442c483dd086930b60fc830e984b02c405588d9012211fc2408407089d2f9e5f387c718492f9e612893317ce2dd44a74be78bce2f9a5d0c76d129d2df605880af011e02445d08b7d0ec529ae05880af14d530ae28d8c298c5e1daa613c771125d3096033806b0bb9308e2d28bc09843051448b4be5816202bc3628be50eb9307e34d8a94983b2e5c49d4c1b8a362cc260cc51b0bc6154254ac0b101562a5260bc5e7171930563828c0298270fac20a8927182310b4607c4ff08b130363b787369817146c2f18b3098130244035801f03c6126c3604c078d2e2baa602c6950ec5300e2f387a29803084c5ffc6870cb52ff62168ae497f71b8449f4bf98d0e19525fbc3270ce12fd61958a6906512fce3fa808a97e310b42aa4bef8d0219525f6c33917c30e2c48f44a19266019c03585d90bba12842b58575125e249c28d85e317c2253c2a88beb885a2fa63b9893a97c315ac49785e30aea249c2d28be10bc61f1c5f3c0b1015e1e8c535c70314d61d7a5f2c719127d1286250894f122e1e6c3ba892e8f37146c2f18a5a894316942508567124e179c3cd4be38d32246a3cdc0b1015e16945c687a312861c0c3e3879a8943245c4978acb0bce1e8c15d851b11aa02843138625038a2a9c04587f31116214c2c4855109420f742424be1971a250a3cdc79b0ebd2f7e1ce87a697bb00740b68b6897b711e44934bd98d8a2f5e2d2878e97ab19bc534855497a71b1c3224bd183f2246a5e7c51b14b51f362d287cd179b1e4c4a54bab975605125e5c7b30d752f2607f80c895c708a45714bc784520cb25e2c6c5175b1d7c38d893e8f9b2eb43e68091011a172c30a4bc38122023430d4bb1816202bc5d84bc18d8e1e3a5dfc62f16992ef61ba892297771cdc35d4bad8eea2eb45dcc94b176f16943c94bb58ad62ece07a814c970702bc0568b8307a12ec63b18baf8d8a1e3a5d6c7cd012202342e58618975714ec23c4ba985ea0c2a5d3c42316dd) (ReplayFast.packedGroup 6 0x24a445684ff0e821d1414a8b0105b220dc44587e7193e2cf453e48458fca0dec4eb87910d8a21144e982f107a2070462287bb0ebe1784279862a908b19644da8c4313aa0dec4eb87910d8a0dd44c582f506720c2c0f48377125622bc1bc80770eea1b1c4e489cd13a232ac35d84b50cb91fce3c88c6705ea336449488ad11da21143d287a3074617c43f9484585ea33644e98121108a134426c845d024e0c32422c2f519b6319c49488ad11da1fce04587f311161f9c42247e59886275464d89d30f8227643e389d719b224a445688ed0fca1e943d183a30be2022c3f9888b0fce0dd44c582f50672319c3c888458f2616fc03287f1852e0c2a3f2cc4313aa326c4e987c113b21f1c4eb8659136a33641788929115a23b41ba898b05ea0ce466d8c6702421e443c9830d061616fc311829700ca1f943f5888911021fc440d808b03921364093845c8243319c17a833919b61c0c66c8241125222b44768ad701161fcc3f8888b11121f9c42287dd0f221b1466e89cd0d321d74279862b0c5a1e842df8cdf06560c34090804a99bf117422f83d50805337636886d300c9336e15d82b9065133661d28cd78be61e9a64dc3c9193528c65188a7c99ab0e8c5264cd383020c3265fca5b0ed20cb264dcc9f193632fc32c89b511de24ac45787bf13ae1dd427f89c919561dcc4e7842d08ba11644e8804707d631ec1418285047e099c1698b5d0d8a1b1c32a89cc997f32fc64f4a7191de24ac457862b0c5a17842f385a51396166c2ce8a7118f532fe65f8c9b9886326a3f6c06510d21fb2668c5f7199f146c2a84cc98eca191265fcc4313aa1cec32c89b511de24ac45784ff0eea27246558773139e1aa4216837508b211744e8898b07d6011c63d82f506720a0c142823f197e0b4c12d8b5d198f1b1432e4cbf994a097a655c929115a23b438189d10e56273c21686710cd632143b286350aa217ac5344c978b56272a621c92b115e1dc464b8cab0eda276465f89d306f20ddc03b82f11392310c660c75b097e1d8265fc76d13b21dc44e4876f196a273a65bc3eb08b132b60d883d099571dc44e48659136a1a7434886a3139a273c4e9842d0eda2b9c4ec4c978ee233044e44b3385ea042419b832c8fa716fc3c74659966619644e982f10d4a325a32cc7d306660d244c582f50cb132661ef866a992f24ac4578cac991f18bc4e6465986f6275c3c886c7139a1a7c32c47d18fa20032641c7030f761dd43b985e11392273c084832d0cd2155a599c3c90fa5292616c8065149220da423c887108d2c0615782ad06511f4e49588af0fa61a7c1ba898b05ea320c4ac833716661f4c641869f160224ac45783d106f20ddc03b84130caa196c64681cf0dc6081c1b980990511320e3e9837513160bd434f8b01125622bc0288ccd13aa0ce46418b3385d60de403b8413194a196a52bc0cb06191f4e58089cd191e1f4c4ac810914ae275419f8b3305e232644e94c9591162112599c3d106ea07044c58cb705ea0c2c664832c94af1f4c5808c8f11de24ac457876f0eda1a9c4e789d914ae0bc465f4a5787a20dd41bc8377191a073c1b98099195e325c13047d3939a323c2288241125222b44768051198e0b4c17882e513a632ac52b8c950ee627642f687430e8e1c2c38684f309fa2ccc086810b01161fcc445884518ea07a413283750cfa262c23d81fb07d61f4c3224b338aa6155c3b28b32992b273c477892b115e325438189d118f629fc14281e9047e099252bcc8f0a8e2c0466689cd198e0bc44e98cab05ca0b4c4ea835f0d26273c3bc837513160bd419c87430f3e23bc49488ed12561c0c3dd85e114ae272c28d85530aa20434334883d0651331e5808ccd13aa01444e68c8f06be24a4476837513160bd46634ccd8d4e332e2bc878a999307a46494cc786720c2c0f4826904be1a4c352821f139e274c1968add065218bc086883d0cd92c061e68b0099871c0c3d08cc2998b03140c280fc9987155c211867e995f078c10d4ca180a2050a580cc8f1986275458089cd0d3e0dd44c582f5067232bc4ac8109194132be34f8051190732941344b01991e330c4ea854716022564084833f198a27643bc8693195e274c2bf8b650e06320a662c7c10f7e32064e98ca313ad2c066478cc30a8e014458087790d26099c33c8caf1902274a580c8ef125622bc3e087bf0ee61eac4e989d7139e1b1c53f81e904be274463d82851601330e6478cc18ede1db43e489cf13b232fe65a89d2997b01442bc814a99772b7419387a8997316ac3c74cb7808e01444ac8109067e04b2640c3cf190132d63828b64991f27246478cb38eee273a647c9c9191e1a7c1ba87711316275417a83390cb132c611686370cd9196649588af06f61962657c37b0e761f2a32cc9d706f20ddc185807703d2104c3c886c50cb120f63838709011620f41d34c8f925622bc4e68c8f1932274c17886a5195b0dec1bc837713ae01dc28487910d8a1d8a64ccca3193d323e4e48c8f19321dd44ec8cad13a60bc44e987c713ae24ac4578379079e0ddc3c98077190216942d589d10e06272c55784910b3532b64e6862f15ba087c1e689cd04c207a43238cab8d8e327a64cc775193132a61bd87ca99331a9464c4ca780a20f3c0a54ca583d20c2a650c32d043e0f346504ca38d8e1e42650c30b03d2098264cc37b1932))) (q (ReplayFast.packedGroup 6 0x7240bb858c8997067c0ac84cb057634d64078a2e9a67237444e89190f4e0e841cf8d318b4e1dac297858d0b1218c43198625016e132c5194d2f8c4e2b5c2dc8a4c9a5b0cf419c896c9a5334a4695c5e70bda276a694c9e90bc627da693c2fd0651349613b86be9a4716ac4f94d2189c213ac23f4d1f850a31ea68ec8c91212251450b89670c4e18940e381c51a3713f427b8a4c9a3311ac237875c9a2f2f7c4f44d15867e0cf44a84d138b5627da688c6fb00ee105c32e4d0f85920b340f34d0d935e2f7c50f4d0b94621aea684c09d09ce1b0c14f82869a0f13ac27383e89a0b06ec08c4d0397be26aa680c4eb089d33fe2d589ee99fb06dc0b74cef99de283a67dc96b130a271c27f804908b933e65018985177e283267bc4ef0e6e33d604c861a8c2f00c4017831a8c27185c04d861299e7025c049861a99e306ec08d40578156015a677c6c713f533b62d589ea99d7006c162828700d20052674c10912b923de2a081910a791f363e685c911ed339e2d5886a99cb0f94205890691e7006c4794caf80e605ba489c62f0452243e3b5866f1217153419649078d760a7c38049038d7a23fe32e88e783c6239a47dc1f9150923de2c985cd053e01da479c0ef04330c6c152821891df103c475c49907d10a7e35d829f0d85239e14d821691c728b420b849b0d75231e0fb8a7e8043231c01048df9166238a46dc8af11bd233e46788da91b3232c46c48d791a6235a446c8c31119222e455888a9113228c44448879136221a440c8bf110121ce45d887290df227c437486d914e21b2435c8b710d5027e44b809e90d3225c4344861912a218201fc02d007d00d644780349083008c4204891806232ba02bc02d00ad014e016805280ab00b402a404d81460132025c0a30095013e051804e809b00dc026404b806e012a027c037009d027e448809e8033006404f4017802e027a00ac015013d0086483802091c723cc01048df91de008246dc90f00412366485802091af244c010488d92060082445c8eb004122264718020910f236c010488191fe0082439c8fb004121be46f802090db239c010486b91ee0082434c8d90041218646b8020812b0254010409381260082022c0450041010e0218020807f00fc0104035806a0082420c88d0041025e04b802080830104010406590820192006c84100192076420881c8fc721043f1408b90d2022a3f5c8810fd51f6644087d88faf22043eb48579102215a42ec88710b91f5644387d49047221c4114809910e2022400c88710011f8644387e08c73222c31c485f911621ca429c88b10a520be445882e9043222c41047ff91161ffa3fbc8890fed20b6444882c900b2224402463990d618e242ec86d0c711fe643786388a4b217c29247f790ba14923f7c8610a49022e3fc808a8fd71fdc04540658fde01923f4c7e900c91f663f58064801b1f6400647d78fae00323eac7d5001929ee0198a7a907b1c1441e4a69807229a251ac03b14691bce3e386f2988315cc6204ccd86b6333265ec35b1979338e19c8ab6821f00e408742db814e0b6a16ec0a705b9072605281c881c3009c07040e3804e038a16cc0a705b10806014820083fb00a40fe41ff805207fa118c03b046110ce01e8432886f00f421b4435807a10d2200c02b08010ffe01583fe880700ac201404d804a0132025c025009514060548500809f009402740df804e037a657c29b195d31760588c5c95df1a045774b2380662c8a590c0331641143e058850e889f01142274447808a111a225c04508951136022844c88930114224441d8066107202bc03f00ad144605885108a1702c4285450d8162143207cc02f01f103f601780fc85e702bc1794053807e014a02ac03f00a9073e05681ce822f010408b41198082046211ec043047908e602182388237010408d44198066106210ec031043908ee021823a847f010c11f441f8066107a20dc033083510860198420843700c410d42198062086210bc031042d32360568c8c998b00bc6624bd5896a2f52593c033164d326e028814a824304841d689d911de24ac1d483ab013e0e5c3d2870319362742670c4970b35337624b86ba99370e5c56587a71392179c64d4cd589de13843b04cab8eb6138c3b14c9f892e1cb435d4c9b9396125c55f83710d85321624b84f0990717cc63b4c45866e2982621c3a30f4929c6028814c908b084432b47f3843e330a3f3c6e30d7612d432a46598a362722090cc9f0fce274c1788c4313aa19644da812106aa25641a4898b06661fcc4224a318dba1b7c03b47e78cb226d409083550692262c19982410fce327c4228929115a23b4385870d14621e423f2c1810f25048662189d5108a1f9432c89b5125222b4476892b115e29c44e982f107a20dd41bd837906ee07044c589d700ee0bd419c812106161e4424f829719b2319c3d28ad719a92f965f2808a94e3310c4ea8659136a21143f28929115a23b427f837513160bd419c8a710e821d141698b0107a20dec0e089d70c5617c45184a718cb226d427f88450fca24a445688ed0e061c3438589d114e20b4c3a38c9f146333646338a3094e30f440e08a70908b19644da89d9108a0d544ac834913160ccc3f282f5190623bc49588af00aa09043f389d305e21dd44e48109065a087c18581e904c61a344e78a7d885a32123f3c2f512b2) (q (ReplayFast.packedGroup 6 0x7a432e88578dc22852002cd6f094a34cc6ce80050bce17cc2f889cb116a23d449889f510ae27ac6d78a2f17e62f9440a8d531afe3614597852d0a5e037452584a71b2936162de85b9149535fe1a18d5b85ee356a6a9c9cb11ea22d41a185170a321f540f68a84800b35fc3d1800510ae27ac6c289f490af1dec6a9452b861e128e3b2852b0c9100163d3839f0742134c28a85a71b5634dc2c4852d0a5e189c00280830946037442b4d7f9a66275c3d18d7f1a7627326d9c5a9149535fe3818d7f13a136c63828a389b5f0e7c6c287a49b5b07b40fa8b489b57169c28a8b2e9b5316945c64da78a2e14645234da58b7236226d1c5150b4e297a699c2f7130625cc4bb85e70f461c0c69989791afe25f2699c5e70a2a34ca6ccc5230fa935be6cc8bdf0bce35ba6d0c649145e12bc5254d9f8dae019443c4d9d97be179c3b889f2886f0f5421b4d9b927223f45264ba383f22e8a6cccd5d14412e8e3248ba3061d365e290876a9b2b07243164d93844e088c5194d9189e618926c7cbe5108536362b5853c9b1716a46c4c4f90c49360e0f486569ae3196c32a82a7042d2c96592850a9ab707d41854c579096210a408ca0f09fe26fa252cd29094a20446b8863b1a52356c468891113d227644fb8c571339356e6948d83139224b447889db131a14542d3852f0b1a1e9c06d81551ab5360e6948d831b0f263c60189950e0635fa6c1cd830f4636163818d7f13dd360e28d87a70f460e841cf87031afe2744480893d1b03169c5978d369aff1b8435d879d14da35f60c985d89af7144c2a84d758b4e14ba6b8cbdf144135b61ac878a9ad70cd452e485d873a0caa408c527094a18ec694885d13ea266c4f389831442146c17b88110ed521766b5885d1ab9359e20a89c690bb35c442e8d74916f246c6b3485d9a5235b431d88b70a4e20463d3839f07421e8c3b285510aa6134c01e83e10cc613644088bf303da21726bcc2d50e89358649b84cb13f51296309835f1ac212926b8c8b31ae135b66b688b69aef0e841cf8a4c9adb0bdc499c51b0ed522de45b89331ad935d648d889f1acd35ce4658947099628426b0cd611166279c6b8c92f099627826b7c8b7126627d46b6c4cb13dd35ae48f88a3099626526b4c1571481359e265897c9ac335846b38acb1441359e5658d5c9acb20043f44811834a134c01e839f0f4613643f58803103635942c6862702a620426b2c2f70b5a0c4454280b5068203826b0cd61073a28826b1c4b1166d35861ce8d5d91a6253c2658a149aab13fc22e481183920d0454244d38152029431544cb9abe174c55544a5894a0e5c26584d31342229447289a7130e26944d185a70a2a178c29683fb07ea14bc06e80d50b1a20442c444d389a6353c3b68d431aa6178c4f28d3b12e9353e4ee85e313d535264998019002a005c43544d38eda134c4e688b911f226444ee89eb18af0bdc62b44d39a92134c4f289751a762632269c5131a9e263c2a884d30aa5354e4bb8d3b13e5353e17b85130ed618bc3b98a091a7625ea626c401001a2122229c3e1099a14bc29680d508a6129c6ae4a8785fa1daa265c4cb1899134e54385a70a5e162429680b507ba128c1fd803d09a5352e17b876a989b34a43d389b2899734a426587a713b1132e69484cb0f4e27a2265c4cb0f4e27da265c4cb0f4e280a265cd550f4e2672252c4cb0eda34a425289a1114a23944d38987134a268c2d38515189a14b45b6858d0b1211441fa80dd01aa204269acd3502b120462a885531a9e067c3b5815905f21f544084177833202ec0bb8158894b34a4252898b13222284470898f131a169c28a852d0b1a16241fd83fd07ea055c2a884d389a6353c3b583031a95353e31786331aa5129617b8d291a9e27344b989c913ae07e44e5851b11da22b4457892b0ed618bc318863313a2357c2d2858d0b12055c3ea88550aa2134c6a9848507f212943254d5f8f3a0e3c3734d4f85ee34a46a788b911f227744f58c578b4e146c3b5852d16da16241ed80d50946154462b84d31abb1004421884b148e18dc21a4d5b873e34da62bcc570aa135464048bf29a9f353c6948d551aa135660e48d578fb2206a6aac5a70a2a0bdc3b58a870a5a2db42c4862f0c6218cc1fd80d51aa6154242bc1c9090a215c40d4d53807a134c21a800d10a1354628a82f70ed618bc3b789de9a9f25dc6a6c33511f534fe2dc8d3d87fa14b2265c4cb1a7a27544ff89f3135e266428a82f70ee630a45044d3d89961eec3818d3f1a7a25bc4d38773172226a269ecd3d139a35264e589c91316146c17b87730ed618bc4e74d3d9a7a25b44c8898d0ee634b44c98d4585fa244a69ec2f71a7a14546a2851505ee169c6a488b911f21dcc4fc876b0c6e18d45b6852d0b122a2c31280d5094e352e24287d510a9352617b8d3b0ee630a44bd4d4783f20c2a6a2c9dd0ee61dac31789de9a7f132c6a08d3f134a178c4d14d3f9a7e350e4c785e3131934fe17b8d3e9a83272c2f189c89a7f1eec69e85150ed634fc2f189dc9a7f18bc2f189e10e56277a69ec9eb13b6144c3b587730c5e27b2265cd3d1a5234fc4d088e51242261c4d289a30b4e14546018b6d0b1a16242a987a70c4a037406a84ca9a7f34f46948bde9a7b287c50189851366267469dc1f906862a1269cc815039134de28a85a70c4a189c55387eb1036) (ReplayFast.packedGroup 6 0x18b42998d931b7937f63bb8992800b00146fe8e231c5f344c3c94e239bfa001471783351c45325e2dd8c969c4737f40028e231c5f2a8c4bb4e239bfa00141ce8aa31c3f22d44988e1e9a73134c06c862717ca05f469c4dfb926222d46fd4e09939e1c144e94dfd9bfa261419a8dfd130a16140028e2f1c11067e0cf80bb02b53826633894d11a21e4c2df8d5b0fda20cc54281ed05ee0d941b18e231c1138de3c982f7061a032c6ad89d911f6280c633894d11a216942df85430fd210544008365138e382405b819f032e0384024812c9c5f37f400289850b0a1e4c63385bf1c5d38d627a842908b938ce0d2819b025938c60d485eb145d38be4a688d105ee2a146ad81ed0fda20cc712836703423822715c79318ce16942df89d911f6280c17b894d122223445428d5b061a07b43f487ed01962004419854307d610544e38e2901c23834024845b07c20f7c3b54e29816e0d9c712c2b304dd37f66fe8005073a38947158e290f4d38b600b886e9c5317b44ba8d2d1c5138ae3d385f10be6319c46e889d12320ad63c987910b7e0ad2714c77113010ad617b8a8506c61e9414b82b49c4b0cd47124e27802e2362712ce130f4e378e17b85ed152e378c3b8892c9bc7319c17b8de300720caa709c5850f2616947098e1f19c62322711c08504dd378e2f885f30f2616fc6ad8a4b145e1e9417b8de29acb35940704e21925222b42c289d50686387e17b879318ce0d943d385bf0be638226c4c5bf1b110a3e0ea828f04dd387605a851f0aa5386e5258a2f0be203645538e198b7e35643154025804e0094092812a9c2f12442854e15882a197a709c2f7125223ec49a80a301520c34065854307d61054708c45f124937ee3c985bf18ce0e7c1d082f7150a356c70481ed0fda37ec1b34e01873e0e847004e0f882a14f2706ca851ab607b45204e019ab6292c51785f11c01382e207853c9c130bdc6ad830d0fb202dc703c81302b53816003800b0a49380640b8e01145d380e2f88e01954e07243154dff8336189a6fecdf9000937ee419826e9bf316ec3c94ac98bfe2b226e8c4d90aa122de2ff8aec81b317c46e84005800a22dc06c4d318b961e746988c6c9bef265c38289929beb1e9c6f9c5ed0ee226326f2c2b91a4d034e5f28a2f1b0a37b4297852d07fa0fd459b80d30fa10fc6114899281b337944cd40cf97ca28bc6c280cf1bda14ba067c0d9019e2cdc1f887d09be318cc31887d09bcb247c4518b1b132937562f68b7a984f1a5c3ad48b7800a22dc6138983144237546f289689bdf36145978ded8a2e14643e84de581b60d044a4890d05ee1614187839d0fad37760f282869bab260c19a8585130623344a4890d023a37546e1cd5b18de07b43eb8ddd07420e7c3d08d2e984f22dc0028c271b85378628989e89b87253c469838f163a1b9c50a4c279b86378461383431bc9379e30e84589bcb251c465838f163a1b9c5084de18b0a370c6f388fb1bc237946eac39d049534be6ea81c91a5d092e17b830f01b603546ad8c6f152e1e943d385f30be237a46ed8be5145e1f7440a8835166e203c6c281c902b618b41b484f909fa076c02682db049537ae05180a704a509b613683669bd30ac415c824c856b0ad45264de785ee161401481f903da07d46378de11bca37743eb87a107420e7c6978dd50392036c6ed8aa715da18942dc8dad0fda1fe63b5853107b61fe26f2c88f11aa2c7c47c47d78f4e17c42f987a518de07b401482f70fae07d401482f71b0a28bc6f1c2b506c5378644a80a1163e24d23ebca550fae145c2968ddf87b61daa3ebc7d70faa204c5f9815b056a0da26eecc6f0f461e942f985f1073e376e5f28bf3145e2cdc6c283f10faa295628c8a5487e3145c1f8852c9bb30bdc18680d5121225146a8c32b19b635440874dd78a5a0fac32e4dd5902a205c5f28d851ba32a9c3124c2797be17b46e88c271b9e0e3c373877113c1374e3b889e29ba31e741c6878914a6373e3b888b29b9b1dc44ee4a9d953a2cda6e5c7430e820b5468d4dc98ee225d26e3c27b0d79370e44f891b163625f2637c2f701ba0c3245bc00518de22dc6e18a209b8b006400a80429b872f7c6e0c5ed05ee28e43d089e7130628741a18329045236ea6dfc04904a136f609382509b771ddc5054db98db234ca6dbc6e50cb936d6024845e9a671a0432b48b7916e34ca6d7c6c91b4313f43a04d6183f218bc5cc87111b4122de45b8d61068635ca6b0c8b70b961e745d888fb1ac22fec58f4d618b962ec46b04d9d83f2192a698c38f155629b426185a11a62150a45bc5cb176222da637c00518de28846cacbdf0bda1dc44f34d87943236c45054d6f94321c14505486580ca21942e34c6f86be31bc4a7836113b131be6378d32959f0ad45674c6d98da1e72699c8af1256274458dcb1b1abd31be1af83610ee234ca1b0c5cb0f3a0aa45d88c6f06c21b8437a8077030e063c2d085431aa7139c5ea4d33925e2d6456543618b961e741548bb118de0d840c7807714da1684698c0c519f90d8615485cb176214fc2a185730986106c03b83e5182500166b78005133a262c45088e1123a266c4c783611b0e26421b0c5a70a2a179c2c687a702aa0e7c1b08d308b5f18d431b8a32894b16bc69e40059ade12940028985144227644fb85150b4e1dc450f83430a5a23ec5018a8507d6)))) (q (q (ReplayFast.packedGroup 6 0x2832122c8650102287c4c28343144239b412288fb91f6280a122c081130a0d0c50d8e7313ee09142d28b8d138e234c4a78c63129a234417b8e290a3636046e08552848b02044c28e73068635fc1224e75882a39a2122c08113ee25ac50d898505ee39d44f4856b0a7e14f470780cb07d6271c18784ff08be09141944e759436253448888d105ee146c6c0876b0aa615441f08d570b520c3470e8e0c9ce70d0c4a788d305ee172c5558e71861a105c737c0cb0a8539b60408985143e39b469d8a029cdb020450f89850686286c51082f7000a37643cb8a67061538a64f48e29142939a62b3853c90cb020450f89850686286c0028a21129a244417b8865035223ec185830d140607a40658e6907d610544e384ff08be11646ec8249048a135c3a282bb0fd6202c196854f1cd702d40874e698a861e5432e4dd987d610546ec89c69ccf18bc5064e29882a159c6db854114cb07a45324d678ad614fa432c081130a0d0c48888d105ee23ec1868a03019621945c689c7082a359c4b585750a81359e6bf83430fae189c31281c5024e346c15b8cfb855e0942432c081130a0d0c17b830b03da23ec501830d1afe149c4a688d1034633ec43285a90fd21fb440088331c520382432c5271442253c4a688d111a6219424f8aaa99f726141a181a305ee0c34065830b03d235fc510894d1222234408e80cd1ace16a470685210ed6285431a83e10dc2195c506868519f5359e2d28527129a234443284ad0952150c6da8d669b93172c29f4dbb895a36720eec1dd04dd02066dd8081073a2b2c6e44e658cae197434d84189cc70d045964e61925216ec6e14e5f882a15026f1c51d0aa136ee0408dbb17be0e7419a8de285af0b5c36787429cbb13e422c4d1b8152346a72dc7ed03f21b5643b86d49cb3134c69c862a9b77020400287c517be17b44f387c914320e743d287051b75395e6f6876a9c430f8421a4e1f89fe1d1257ec62b01fe2bf26fdc77713cd35560e28a4c856b35542cd408181020ad44c083351bf5384e36c86549bf737ec6fc89d49bf726047098aa313e50ad669680811bf6237444e8919073a1e9c56885f318ce0ad26fdc0811bf237ec1ce8aa31c42272a6fdc08117be179c7098dfb1c3d384e293839d1c25395627b84849ca71974728c8e70d81393647386569c9316f406e8b6c9c87114427f80570af62bf43154e0183320caa6ecc4ff1b6936062d68d809b831694631828d1aaf189c3128199039213f46ab4db389fe2e340bf862a9b03054c2c6408181022f7a6aac1b70b4134e60e487eb103534de31584a90c4d2a9e0248aa69a5f12b43124d1d830a031407c408181023702638c4ff159f1d043a2829505b102062f38081000a0e743d28acf1a521f1c4f88705049510de024845d086e117a567c5e105ee172c2ce814f06c91fe601e80371aaa23a231cc39d04db08a4693424b8eee27b20d1c2f719a5020e17b830d06ca0d8c06a81a3159d0206002826d01021e9c1d0839f0106246446e897712e614546c040838f4e0e7c1d087a304960d0404189d7115a24a447689d513961f1c6bf89d30e161f5c6fa8a4b1a3616a431240839b5634744f985bd0b72020a125c7a70f46092c4eb88ad125223b44ea89cb06861f1c4e9870b1bea35fc31c85ad1b6518e647687a7073e0e8417b8d390619092e3d3824b0b4e16f42dc88b511ea24c44f983431c01092e3d3839f0742092c4f98909128a34da125c4d31a5d02062f385f30be222d447a893112ee27d44e589f3010235fc722824b073e37d43f58d8510361f1c0e489f11a3618b2136c26d0c722f7a041c0db06821e9c1cf83a105ee35fc54c830f09a607e40f68e490fda020c5768dad0ff118e62d282f70bc216740a78c7084db00145ef82f70be617c42f6826d1232227446e898112e634b41ce8a3914aa35446938cdb01b62cbc517830f03a637b2136c5f10be6161417b8639068209b449488ed13aa35fc1ce8a390fae0cac6938cdb02020884517880f105e056c721426d8b0a370c0408a1d073a09b451c40818be217cc724839f010118e62f685f10be60bdc6ec892911da27541a1839d147235441958d2719b6001c00480b5017a08a4517830f0ed607e431c4dd99b8617b42f885f30b0a39341ce83351bb228e2726c2f7073a092c01c803b0661092e1a18a99049534761a087a7073e0e847268a1d0f8e356c08e8d1c9c9f07b41874e4d9b8603647244e4b8dc219723ebc2f7167909b63e38a170e1a17842c28dc3010223244658947121217cc2f88a2f04da24241a080db1b8628bc46482f7061e07b46f7408181b60d042f885f305ee392404087d7061d09b617b828d14a62cbc2ce8ded029e09b2724c0db06820bdc6bf8a99061e07b40678039006e04aa723c26b0d7934be3d3839f07420d0c6bf8e45153234bc3138625121a07243e38817120a13f45254dc381520294316424b8686370c1254e45868631ba721c26f06d138fe3c8829106c535e63868d789beb0e841cf8a2e800b00144ce8df51c7d2a9e55384d908b9390636988c690bb0bf442e4e3f800a37f66fe899c9c7b15d47074dfd93322f7c4b685ed131a34b41ce8d27045237f271dc5e717bd38e6259850a9c47247c00a8019002e22226fac39d1be936f62dd8a2f17ca022c0678a4b106a220c003800b0d9a12ac25782db0e26) (q (ReplayFast.packedGroup 6 0x50c2a9855106aa042c437837b0616229c0f68f289def00441bd8ef69deb004400780130716222417a85e1112a223c01680130022008c00780310ee61dd444088b306520cac10f822f045208b4086810b1dc6227c2a8835504be184428e82e5013e132451a406f80da00bc01680130022003c018806f11120bd477a87bb072e0ebc1d8876d0eea23643b988b30236185c440823f06520cac1148109113e226c1aa825f078a050a465c76d11953bd6008800f00261efc6ffc8a3119d2ec62f78dfe918704342a948a3802600440078df90f26236c2d28bb080df00bc018831b00de0ee43dd406d80da228c0098011001e1db446c8775116600bc0098011001e00c43b98617063622041a4834b06ea21bc44388a70e5708a4084817385fa0cb2037c02f00620f2418d406d80260044007806d0eea237a036c8c31dea0044009800f0eda236419c82f5076206543818895111e01b4011806f0e5622bc3d581730b4a17645978a550c1a226c0e58773110232c47968f27037d3cb665881cb032a2254447802f005a004c0088023001e06cc0b58143114e0d5443782290ce2349c794c3991dc505ce0088013001e0ec404d806d1bf2233c3ce837b061a036c44d81cb1e523cac43581730bc6154c07f87b3037d3cae306859a9e53004c03786b509391cae3b681950e06313c3958895004632c4794889b0aea22ac73e842d0bd6155433586710c6a29a2794c0110026003c46c854706720bd444a888f004604740848a5b0b023abc19685550bd611441148ee317ca03343ee804f02553c9e07f8eaf1dc61552792cbe51cf53bd638188c3032a1d9444a80130022008c00787730eea2204459851f0a3a19ac3368431146918460098011001e18343088f249187230c77a461786660ce430b88a29e4b21ac28d88b299af0e8466b4f23868a2cb2790cb010e893c7e38585ff0f5112a625384a916e13c763858f1b8be21e8a78cc5ff158d3c5e11b82e505a13c562f18b8c9e2728bc788c3a319b61e92787c2830d793c3628d85131e1721ac46d8f098b96150a783c63d0f1d190632085308c7b1dac31e852c9e0b071c3164f0383f2191a780c2f104d13bfe6d3881f03f93bf63188633148d3bee114824c9df308a443748c38e66230a77bcd0911853bd604f873111853bce33781071b253bc636380209ddf29540fd81f301ba3bb61fe83f514813bae27385a08e5722fc39588c29dd31b9437180769dcf08a431a832d02161f52772c42d16893b8e217843114653b861c8839300ed2c1e3ce865703262c1a76fc383070a318c03b84c30f393b761b085cb0f3a0e0c1c284c300ed3b6e4ec8ed98b762dc276bc77113d21dbc50682f506660d641ab896b130a04245e34ed58b7614b2769c0db0a613b461f1844e9d9f17ac6344ecd946a14742aa4ecb83f22a7a764c29d06e53b1e10986569d8b191c761c767061528fe0f98a3e9d831b4c3c84ebd8c660be43b54eb98c5e1c1475c866a9d7700f475d4eb98e0a1e8c26b8ebd007a1e9475c81a90c5e1b1c74687db10a2191426b83d50bda10ca75fc77112893af638286c716813aee5258eb29d730adc56e4eb78ed60cac19486350202041451a4eb58366045a759c4d71d6306a45174eaf86560adc19644258a3a10942aa4ead819a0bec1864ac38a7e15040c98ac29d5710447344ea9802e00640204ea78bf62bb2752c3eb0a792fbe20b8bee9c2302a40518e109d471bac3ce4ea18db628422c6c5150b193a7e177875e9d3b0b6c12641d983b207fa179c2a105e53a6e36387409d3312c436ac7ed0da93a5e23183e308353a567428a2e9d270f9c27284469d231e8c3828a049d1f032c2984e8d8152029c3a24e8b873e3a2638687a4957b1bd455e4e879bd607e449a4e859be21daa741c03d00721552740c7dd0099094e129824f055a0b6a73fc06510b539f62168e778cd61d942a84df39bb209144ce8df31ced39ee7368c67166e39e62df86cd0f1d39de1228bdf1339355627f8b8d1b1218ac2e08d549ce7319c6c48b369cdb1b3c3c84e6384a2093c14982da9c9b22143894e4582460942002c245000a266c3e28dd89c6f0bf41958d5101760d92715c637044619b2706c6e10d0a393435e4dfd8a7a379e1f284b5083537661228dfc91f716741f0cd1d0a8509160028081130a091419a898511f60f843cbcdf913b10f864c283e1143e1f2450d83e1143e0bdc18680cb0f2616943cb85770a8637644b547978b4a14fa1f0c793068637e42d58e2b1c6d0916040800514421f140408985143e0d0c47d8081144209143cb8a1f07c2276242bc4fd095e1d021f0ca21130a391442b8343129e253448888d111a60bdc555830b061a127c0f480d51b5a383432e876b07c20fac209852d1bce271a3cbc081000a1f1c3cb4e43945a1062714c5150a591e5e4c28a1f13b238a47228d7f0686253c46982f706be286c7218e630b4a169c4fb8797071a2aac50a84910d821aec2cd85a1059206dc3028017050d398e4a688d11aae189c31284fd0fb2206c0e4819b0655390e50d8985143e2764714896b0686253c46982f713d22dec07f8a150dc22aac1e4830b1c8607a44e384130cb938a617b8e62848b020451080050f8e0912432c4251bc509160408a21130a287c1a18865048a23ec0408a1f130a0d0c17b8e731a520ca41148dc18eee) (ReplayFast.packedGroup 6 0x40e49b81030b4a213c5d8894a944719842a38c250d2e10544a18bdb03af1c1473b41038bda24dc2a3879f0122023430d8103122e3e443178ea50c923e340f4862f0cc2151c05780ab03e607e448d81d7085a249c61286a512862b741aa8c9283af235405088930aa2155c3378e770a3e147415c870f15961f540d28bf2820724dc3cf8547011a024430d8f910a7e3a9408e862f11aa0284047808d112602443228649052e040c6a481d712962d9475c8c670da222dc565871100ca292c42d8a2f034a313c63585010c55075e034806b0b3a288c1c08d1c820718bc46a80a11126146c77a8f0b18061dac2a882bb020e040c0eb8ee29f23023c04680911256144c2a88bdb07d62c9c29685a71f1f166c6a44bb191aa02844498c670f1e2d9445b8acb0da61b443888bb114993e3648f8f8b81ea14fa7c4c23504c53e1e3248767061d3e1623f8ed109011036371840d0d7613b41f44f8385e21d6a7c0c38f0dcd242e3b4890a9eff0a143604f798636063c7bc4f7d86fa0dfc03b4f7b8636195c32d818f09863de615480769eef0aec2f68dd50a2606942a884d916513dd63ed88849ee717b43d1855109b210d27b8c5ab0bce163a7b7c2830e661af2744c2af1d113db61b98193053a01da779ce770aa2155c38787650a3a147c7794f6b898a064c03b4d998a42366269ac5910b1206840bd8d349ed31e741c28aac9ecf0e4c3734b538da22d4a7b2cc670b7e39b45244f638f8e0bc43b14f61805600a43254f5f91a60bfc3ea4eeb9dd61672443c917002e006400a88869ebb0bd46144f5b89fa16e479f4f59831e03e27abcf5506520cac114810912c13d564ef826d13453b762378b229bc70f546f1400f801e3b7276fc00f1dbd29e60078a789dc3003c7704ea9801e3aa255ec00f15793ba60078ee88997003c2654b07801e2c1a561c00f158531b60078c6c9637003c58d4b1d801e2c726e2c00f1b8934c60078d309a23003c6884d5f801e357a68fc00f1a3d0256007809499e7003c6794d0b801e342a3e6c00f0f99024e00780928083003c0204097801e025a021c00f00850116007804498c7003c63146fb801e1bea63dc00f18f528c60078a3081f7003c07d4aad801e2ab255dc00f15752c7e0078b1e9557003c55546f3801e1bca529c00f14a529de0078a7680ef003c03b4a4f801e293a373c00f0dcd29460078a509ddf3bbc5b64f538986106a7a8c0f30b013d3e2fb87a29e9b15d407c4f4b8aea05127a4c4b509353d1e0c3816e8bb306442ec853b0a6e11e27a2c29b050d3ac62678eb09e870da47a0c1db04613cfe2f68624947f0ff41fa8a3e9e7b1c6433f4f3b8aaa135c2a94f39844e37a43364f3783e60be41874f35821204a2794c0db1e513cce351878a9e631cbc7874ef780923bda797c5b70f2517f62fe87a69e5b3ae40104f0b8a363c2a794c1f9185a1d9c5404f2787de18c43244f0d89e611ea785c5f70aa53be63ee804a9def109c22d4ef58bee1e9a72bc6070b3938de28d85e30aa537fe27687ba9b9f144c3b54d638a261552699c6350c6e1f52678c59b198f13bc35d4c4f833606743d34bff85f61daa469c3010a321daa45fc5b10f2522ee2b585409167208c0ff48af89ae19aa455c8290461229e14183b306e517fe2ff84290aa1228e31887d4913f036c616489b84522cca44bc5ed16f122563e486a10f15223e2dd878e8fe7197432fc6c50f210ee60fc806d86722ea2019c3a50656069c3d340318da23674017c4ad0f1d003e451800e80470e94082832a80271fcc1964011998e1e3a007c02300260044007802d86f6233a011c06d114e228c1dc802311a6004c008800f11b2233c1c5888906720e7444a888f1596335c3d28ad11c6d008e0098011001e233c011802f11b5008e469800f0022004c46788d9067e0e2c444839d05fa00cc01880db065200b401188bb0dd634cc32f88810d323be2016c0130022003c46c888911a60e74019803100422aa444b8df3117e2ffc45d4023861e087c44a888f005a004c0088023001e00c40e981fb03f2227c17882630d4a1a34455888107f618bc29885330c8a31bc6d38d62912f036c19f839d05fa22544478023061e2f7c3d28ad106560ca40e981a719b604045178df11cad00be4698033005e004c008800f17be179c79443b9801e004400988a3119e01b4469838b11120ee444b833719e2237c6d588db0ad2313a44bc3b9114e0bf444d8dcf1166146c6ff43b9801e004400988a3119e0e2c44487c5114e0bf444b886b06c222bc1dc83371136373c77a88b28773003c00880131146233c3e2889710d60d8445788a705fa0ee46e78ef58a2637fe01980130022003c018876f0f02196c4408c2911750ee6008800f002601b446988b3110e0ee4678c8a711970e7417e8a60916700bc016800f06b21dc430bc14d0c2305240e5811a87731dc446f409f8b861e3a037c3b9063501b60078011002637fc0368617119501b6008800f002601bc3ba88b30bc201b44438109006600bc0098011001e296c5bd8f0a80db004400780130716222403785e100da00cc0178ef50ee61dd444088b319e23bdc308809f05563c347934f0b8a363c2a794cf0910d53c9e17a8895111e008c2a98551021a042c77186370ed51846008800f00260e2c44482f50bc22254447802f005a008c0ca81cb0c22))) (q (q (ReplayFast.packedGroup 6 0xc3c06e80d509461dac6f88807102e043c0e48eaf15ae28ba7bbc89f128e0244047808d179a388c19c82f5015e02b4055806d03d207e448d825f043e0cb407f8a5702852d7e49585ed16f62b2c19185130bda23540508acb0f461dac3178b5f1eed3e56048808f011a2f34711889f128e0ce47ca8091011e02345e68e23113e251c05780ad01560bd403681e903f2246c12f821f065a03fc7d781429f2b227c4a38091011e02345e68e2306aa0ee448d4bcd927e2f343818a3917792f365e685a51ee20e2c32f894a9ee31aec35e8fcb17be2ef25e6c38b17993a960b7859c9993053c047808d0122120c7b88fc71a9131066fc894a972718bc322489f8ede2e4c493889f125624ec3b8892f0bda10b462085771d49311617a8c4498832e4c31d889f12561dc4497879f0122023430d862f0f12023c035853d08360f942cd8d490a363d743b5891f05fa2ef2612c01d01f12e4e44f892b0ede24ec62089430e0a1dc449d857317263092620c77118812dfe664852c913f2dfc047808d01223e544a5838b1c463f34199835706b2227a7e6cf9516c3252c3e2837b16c13e567ca808f011a024475c89430f923f34199834d06ae0d64711889f9236245c17a889e9f9b02bc05687f507a13e5631780b1015e1c0c38289430f921d7c3b086c50d423e527e5c08f011a02442f085e71a923f1c2ce4fc9896212ac3164fc789323ee27e2c62f0cd93f0e3658b369f831ddc4974fbf8f0214f27dec0af015609a40f082669f7709a413381e104353ee604680671f72006c142816e9f73023c034886902da0a1a7dbc3e708913ed636d879c9f671c343a24fb18d8a299a7d7c0cb061a03d448f4fad8a3617dc5984fab9cde0c32672c40f19c93ea600d816e9f4f1e9c7d2c1a50aa53e8e38187f49f4317143c94f9f8b860fdc2964f9d8ee204aa7cdca350cdd3e662c4878f09061b1435d4c3b987624da7cbc70d1885041e08386010aa5374626d8dd0961f0fac5874f959656249a596c7a30e0624fc35e849916593e4e3bb877512762e5c4a74f91899e136c3a04f8f8932166a7c6c70d145d3a16027812e96bf144c2a988d501421e8c3d3870d0e1606945af4b2d850a21a2579c345165a036c5794e7f818e1672250c5cb0941393e5b8892a9c87200406f4c938da21e3a3f2c7e50625308613881de97f7150c062859c97c703a42c04bd182fa2f1673f8500970b17842f18f8e958f16c43c74a9582da1682535c0b1015e2f123d4c5a50a5d04ae05680ab011a2f6a081c103127629ac5c2868112861a1c48d812b01fe2a5449388d5015a02ac0508893021204340858917029605140658bd10bda219456387a914652f4619e8bd08f530e8c38687a897a3023c046809105fe0d2c7278e22970b04ac07f80ad0156023c0468091126e17b43d38b850ed20c7c0848917029605141a5835501962f447114b85926e17b454a892702561e9c3d182bb034a235405085ff16bf28bc46a8893161b042c1918e8494d72a544938103127604ac2a3809116be24dc53585ed170a24ac3d1870317c62c342234be381fe02b4055808f00d619fc29e841b0212007c48b823906aa052a5c2c0ff015a02ac28983fb19252d7e54a8103127604ac5c2894b17c617b43d187030cbe151c048893f17f6195432b840f088e19fc0f088690a7e03a45af4bfb80d6390c32a4be3970a252c54a8927016202bc2d2878f0d8a17b43d187030eba30e44a14bab87d619525c2cbfb025603fc5c2808f011a024432a865707d607a45f18e23184224ac5d58cc381960c4a610c0ad0156144c29880cb01b630825f1c6570caa0fac07f80ad015608345f1892b0a26324e29880cb028a2d7a5f1c40f10d203bc5d5c53f1b9212825c2c0ad01562eaa095c12b020624ec2a385ed0aa6155c3d187a717c6330c10f890a82572a54493810312762e143408943025637544958c390a7904ae09585ed0aa530e62d28c38825717b4081893b170a144c495840f0c9a1a044a18687152a249c3d18703127e1af40958da90a7d04ae48d80cb1926245c1a380490255324e3cf80f501d237cc434828512452e1654a806b126e29ac2f687a30e06154c5bd8765125624fc29e83eb08362e745164a95820624ec46a80b10156224c2288a95126e17b464986930d16246c4a18b850aae154c3d184230eca147c28e870b08f210d41f5884d0c9207bc3e84b85820624ec54a8c930d26246c05680ab01fe3e34199834717093e3607f893b0d16250c349891b0bda24dc46a80b1015a02ac050808f011a224c0488109122e0514065810d02163e341f58de308f2108c2a885130f4624ac386870b01ea28bc7118f370fa13e36065808f011a02447c68531125603d471181f91f0d3e3646a80a111261d9428e87a30c921c3438581ef1465324e54a85ed126e151c05880ab00d611fc240842307c6107c5f185510aae1da407f8c931d4b31a448b4c93815a02ac047808d012205140a580cb01ea388c18781f906aa246a5f1c0ad01560234199833f122e2f6e0a5814d0186046a54ac103127602c40558685152a11fc49584231447144c2f68550820702c405585ed02062ec44938a231256144c2a8842308fe1a5c5cb89429763235405880af0142224c2168b310aae39dc3b2851f0a3a1c0c382870f0f4e19bc4a1893f034a1b646c98be30eb9) (ReplayFast.packedGroup 6 0x1d9c31b8dd11bd21c54773887e96b304a449b8b4f8bda2ec2589c129126e30744a186950d32251c48d833d183a250c61d8129126e1a0449d86991236151c6198b59123e19740f48b130452093c3ba894f169e1d9c194839d17792d3e49f8129126e1974106808f00d219b4337870308ae1af435d82871f9618945a7838112952c4e0948937187619740f4891700922c4a5accc1d16b1310600d80f896b304a449b89431876151c61982f516b224ac32e8a650a852d66094893712861a0449d8699123608a417a83290a8e30cc6208c3b15362d644a74c3b825230ea7dec791129530767e086c51f7a252c49f86cf0d9a13fc7de894b183a3f3639d85471866023c04680910f3e3e342f085e71a92166c7e586bd0eee1cda7c6cf1d11aa02844498c670c561e8c5258c4f1f193ef639d8547186604a449b808f01221e3454d893f1f7a0e2c1bd873712461a1c0024fc189fe1e443a0894b0e0624fc7dec129126e023c03486e10d7a19740f1837b050d3ebe2b784809f130cf448d4f4381b60cdc1864f1384ce3ef411f4ec58be22bb2742c06d1c4535b619c830c97cf03d45bbc34f0635128e09489370d0e02bc05582071f1109163e48d6c82532f9c122894f02521efc2514ad995b211e2251c4a31946252a5a7c5a50b7624ac535c0f50a85128e2518942909f0a1435e44a3848a253c3e081298252252c53587908253251c25189270122023c046838b1c4604a448d863b109e1e743628b4e825304a448b835516ed37be2ba853e96ef0244047808d0716388c19c8def01960244047808d16ee388a73fc01b01f937be048808f011a18ec4278129122e02b40558ca1029a03fc2ba856f125624bc5bd8e370bc2352473f811a97c30d3c2ba80f514e1128e4a3863b109e1e7436284a312362f845a7c33903f23b12251c63b109e251c3ce86c50252245c047808d01223a144958b4f1c460ce4251893b0c5e19141f582f51f5e150a5a7ce85125609144a7863b109e1e743628129122e0d3c5a781e91bde191a742c245129e18ec427879d0d8a2cac6f7c62f17d129ae122894f0d8e29ac4a14b4b8d8e2e62094cb4b129609144a7812912861f04535879097db2f945d2c4311d9d2d2e0948943048a2e944a74129894624ec3178b4b12961b1c32283eb048a253c5f38947067e2f042d285bb1256150c0658775125e0424094861f0c46296c2ab87410cd2242a5a5cb4b128e2f9e1228ba096972fb41c58245129e18ec4278def0122023c0468e231696128c49d862f0c8a0fac31d884f179b150c5c1c0cb16ed2d2e047808d012224ac5a587031706388c5f384a312763f143178b2b0e821d0c27b82ad17992f9e06d8af3170b190c1894b8396961c0c122894f0c76213c1838def094624ec317866b08463f14495877b023a02c40558a7f165619143a08743113e249c1f583f509ee0a4c12181fd08f2207c2bf884b0a8e10ca5a5c92b094624ec3bd8245129e18bc08e80b101562e0c5a5891f17ce2e14122894f0c76213c6f7c6c515352f9e251893b0ef618ec39d862f015e02ac0478069124e1aa45958a8109fe0fec49f86c503d236d435e891b070237741314b4b9256128c49d862f11aa028444980db1e6e37bc4938b2b07f62f9c36486cb169537be251893b17061dec122894f0c5e047405880ab1bde2e1632283eb170937be3bd8245129e18ec08e80b101561b1449f86bb164e2e1623c87750afd2e0e49584a30c76213c5c28b82979b128c49d80db1e6e23540508893173229fc0fd8def019e1f7c0e28e84970b091460e4b83925e144c211808f011a0244497844f0aa20f9c5c24b7d85ea0cb259dc1050259228e7dc859c913f18cc0e986468e2f3dd438b44a396fa0916048808f011a2f34711889f128e128c48b83451676246c0fc8f131e8624ec048808f011a2f347118b3b123607e446a80a1112609144a58c671d8200c475e87e911461d9c17d8f030faa1b1c79389431706249a451c8930142227c4a38091011e02345e68e230946245c1a2824512963b046338b3b123600c43f48ebd03f22354187876b019a228a122c091011e02345e68e230f3e2cec1228b569e870244047808d179a388c3cf8b3b048a248c7a18f9586f6252a7a1cf430122023c0468bcd1c462cec48d8b9903f22a7c257862f0946245c46a80a11126319c7608eb91d7a1dac59b806505f6291c42d83d51e4e19ac3878d610a0207142f9862a9e870244047808d179a388c59d891b03f2227c4a384a3122e0d14789c76906152cee44f89471e260244047808d179a388c17b8f430c5e1dac7ca84a3122e0d143eb8cd711aa02841ce8bdf14720cac69385e719b62cec51783d9101e20bc324819f051e0da27a1c89f128e3c4c7ca84a3122e0244047808d179a388c1a287d719ae0bdc12088d501420e745ef8a390656349c2f38cdb145e2fcc4078829033e3d0a7cac5f117bd3c4e251891712463c4c2f88aed0f4624ec26c8c691f813c4e44f89470122023c0468bcd1c46128c48b837b12963b0463380a111263e543688a4b1e253f1e38887a5056e3f12789c34511aa02847894f9598ce0d1446a80a111261e3c2df8a4b1e270bd40118f129eef07ec1854b5f89ee1c2c3a044a38122023c0468bcd1c463e545af82f51256047444f894711aa0284449833919b23ddc1aa891b03f2)) (q (ReplayFast.packedGroup 6 0x388c1a1868512760bd4114832d065206943cf88d50142224c3c886cf0f121b3441e8e2b171e19c431a8c6700ca1fa452588511dce20ec2198089074d1e26048808f011a03ec71182f7000a249c09489370f2637e418685a51256032c2adc4150a8512862508129126e0014493869712860244047808d01f6388c1a186851276235405780ad015602840348067112608a417a832d065203fc1cb81a507a21efc186830b12960e5406580b503ea07b43c8835f02861b3441e8917171e2cf431a8a40894304a449b8005124e1a5c4a180fb0d0a24ec120877b129e376438289230fea02bc0568ca907a10926048808f011a03ec71188d50142224c29885330ed216e42de8dad061d03ee124894701f63e2407d8333000a249c0948937015e02ac109869f04d109260948937000a249c3b8892f0716252c095c69b048d03ee0948937000a249c05680ab04921a7c34b86851236250c49d80fb0f1224ac1c5894b045204ac48b856f0696052c1ba80ff02e6248a095c7910d9e1b342dd812b1c562e3c3b28635168e14ba095c7910d9e16ec46a80a111261c1c384873d0c4a18b40ce81c71b7903ee0948937000a249c0478069125e1284381893f17621af407d84150cba08341ba828681f724bc2508703049204a449b8005124e1a5c4a18685127624fc5d886bd0e121c1c34f891b11aa0284449892b0a2608a407d834b122e296c08485ef0aaa0cb45f9842f0cc63d7a07dc129126e0014493808f00d20dd4143820d01f61974237812a894309240948937000a249c342893b0d3e246c46a80a1112638ac1148b8f0ce21d9c7738431065a0ca40d28bf307322ef2124c249125e0e2c123894a80d704a449b8005124e10541f5806700d612842ef4249825224dc05880af0f1224ac2ad83eb0eee24ec61d8ec7123608a449f82490eba0e2c381894b0cda16ec3b2852c84931dd43bb8547186609244a1455b800a249c05880ab0ab51e262a38c33000a249c0948e75126d15861ce8d268ab712042ad847a849321fc7c942478f221b140028927025224dc32a8247082a24aa123c129126e040e3c885bb0d8a2eac5b840fb8036083407d4005987600140948937016202bc08186950f921d8a081c93f02060014123824900d6114420c8091011e158439b8789025224dc04887710d7a238c5e188a28ac31dbc00242499876040c1238005011e024412487c90ac1092612380050206023c04882490ac324fc6068a2c849304a449b80b1015e3012123c76d000b040c1f58005048e250c27f84590eea2fac4974247848e252c3c886c5000a02c40578248848f1584002cc3b000a247c1c5894b127e253c1238943025224dc577893b1626246c5ac8b4f18652d660948937048e250c577893b000a247c5ac8b830f461c0c7b84b838c3a1e4a5acc005123e040c1f58451015a02ac047808d012201ac22c8db5085610b448b892f06962d5c6a48b590bc2166c1f28bb508312d6646a80a10f4618ac6338711189e34e25abc5e7094716ac3124247800a247c27f838b12961e4436686cf127e3e342f68fcd125d001618382471296158461d80050946250a002c94b025224dc05880af0f8e1d8c34c800516ad128e4a58561129e30ec0478069127e2d6438187050d7a24ec1bd8923050e128c0024b59929615844a58c31129d158608183eb094230ec54d44a18b4a30cc2508e4e848f251c05880af0f221b142b08247128609263e08bac848f1e44362810307d6024403584ff127e116412387030d7a1aec516849b1f721dcc49d842d125e30cc72b424789fe040c1f5879108b2117c36786cd0142224c1238b8d0b8216ec73987ed0fb2292c3a288251072200c3ef8b5905b20d0c6da824906160c4c17d80e0848f1e4436786cd09fe1d1463384ff02060fac22c84d708be235405088930fda2cdc525882510721f7c5ac8be51d660b640d38343048e0cba5acc2d5055a012c1a28be90252235444984270cda1d9c31b81ff148e21a6066830e8ac31e4446a80a11126253c6338561128613fc36686cf1e3a3e3459b85f317ca3a247d94561928e253c3c886c5060e040c0948937016202bc047808d01222c4c04089230ac21c0c6048b650f46300c3c98763186a30cc2f08d490b76194439c859d1256166c664816d081e08f40f388688ac30c1c4a3894f0102248c48d83430f221b140818129126e02c4057809100d61d74340893b16b224bc619893f0d7a1aec5168cc9050a126c434859d0ac22e0c0644c098f221b1409489370e962e8632b8b2d83d201b2589c94f0f221b140818129126e02c4057808f011a024434c875d0e062d943d18c03186617846a4859b0b3a0f9432b820710d205b451c892294d72f542cd487f811e02444a7873703af1af47e586ba8207040c094893718761952081c129126e2c4c4978103128e1a54341894312762e8421685ed03ad040e589892f08a204a449b808f011a01a4048877b10fe1a1c3408943183a193c49f8773129e17b4081857b0b0230e45358e23042e020400d89231efe2cb46044c1d8252307449b4c3b976224fa43fc129126e21fc60ec93f0cba2ec609489370d8a1b847de487f90fe04a449b877b08a21ac410981e90122023c0468e8490ff2c4c497893b085a04a449b873b0d3230ec48d833d16b219740f4822911aa224c33786710eca) (ReplayFast.packedGroup 6 0x16ba7fcca3506513cb679688729fef01dc7fac4911a15031e0d980c702353fce50585b113d93ef600b8fbc9fe30bc43468266928f2a0452a8533128e14b27f7ceeb17aa16827f6c5cb0f3a1b8455e8187031e3fae77585a117aa150a7f4c40508f63f9e25983e896b308145ac4fe5898229e27f1c6991ab50c16182876a9fc31a1c1038a749fbf1d04587cb0f08b13f763ef804a9fb715ac7c54fd982fa091a7ebc0f5117535a60a98d689fab2c9c23d4dcb98ce39b46e54fd38ace30127e8ca9b1f9f0e3c55e4fcd8a8223dc07c4fcb85ca097a7e0c4990d75111622280449f7b005400c88d69f73208c3f44fb78e421f043dd4fb3893230ca7cec019002a005c46f4f958fba013a7c9c4c500ed3e361a38049049d3e26106831a9f030854758865c9efb10fc2b24d758a2a35d27bdc59d0b3605947bcc49100ed3dc62e98e4e9627169c5894f6d840e196a7b5c7c509953da63ce86f18de2393a7b3c70b0bf61e8a140c281002d3d7e1bc8f4586ee01da799c3851e270e0c03b4ee98d8e32e2754c7bd1d513b8e21685f713712ca63d28ad116513b86199831b1a593b7e38e871f00293b5e0748dee800b00147c04eb5800a3daa759c0051ed93ac60028f789d5300147b44e85800a3dea007c005001d395e0028ede9c9f00147704abd800a2af2716c0051dd1132e00284ca960f00145834ac3800a2b0a636c00518d90d8600283609637001458d4b1d800a2c72698c0051a6134460028d109abf00146af4d1f800a347a685c0051a15005e0028016802b001400a4019800a0062631c00518c51bee00286fa98f7001463d4a31800a28c25dcc00517712ab60028aac9577001455d4b1f800a2c7a555c00515551bce00286f294a700145294a7b800a29ea53bc00514ed014e002805280ab001402a4077800a01da527c005149d1b9e00286e694a300145284e278a2e146451a4ddd888219fa6edc9f51dea28826ecc00500d2005400c8017008a19fa6e2c0050b9a172403b4dbd863608140204dad800a00647134d9b819a0c32624c0050c1618346244d93800a318c37e4d5b800a084c763865b09863de26abcb4d0ece0cb269cc0051ef929e60028a789a13001437386bc9993001400c8e2c9953062451f4c3b885613d422e4c3983f2192261ac5c90b4130ce36086bb05920a1a618c005002e005400c886c983f1ed435d4c1d858e0a1a607c0050b9e3b82606c0051ece1e72604c0050f8a2c6a602c005082a383c32a865b11ee13141538076892b0d5c3e48f328513007c24a828897df081c6874a3f836628fa5f5c1bd17d1228e35288a297d306d42ce44fb845208b40fe43f989f60fe422c457f80a215fa5e1c513150d2ef66c8876086b70d6c5384bb589ba38e25d8c39d05fa0cc25d6cdf3130d2eae75c899696c31b1462d4b59846a09925a7c7a70f46162415d84d516512d1e1f18b20967b0bf44c34b138bc61892577c9a703f225ba56dc5a30b3606240b74a4380e2177a520c9ad0d8e269a51fc0c702dd253e1fd8c0e9297001400a8ea8928f145c0f98a42928724ec2d1859b031224fe25e85de92771374259850c926f2c9c2d1859b031224be26085de9257144c7ae4927800a005c00c8015119d248e227891f88fa11fc25d841e92371b1435d8cee922f07a456648d580a209a2451c05104cd224e1668069800a01a2229c76508a51e26120878881030c1c04045db800a061403b45d78bae01cc2ed487f89a6355a41dc7671ebd1e263cf8df2894300a451f4487807a3b8a040c79f0101103601d8d928493121c2064247814a34e20eec8bd1b35075e3768bee825713bc684412981523ac207dc03d1d6502c63b68ed6815f0a440ee40ad858a3772055c4e51f6d02860f18f448123031c75a408f800a005c00a80191101023607480c880d7001456d4069802e3712033c9d7144237544f340058122023c04680fb1c4601a40028337122d00160348333000a249c03389470af23e72034c091011e023407d8e23025224dc002892700ce251c60f892b0d3601ac1ac891705ea01a44a587910d8a195c0f48b9480d3019c4a3806906f6248c3b680fb1be501ae033894716c204a449b8005124e1dc4095892e80d3019c4a383570ede01a2033c005124e04a449b806712361a7c035892b18760282035c091011e023407d8e23067204a449b8005124e019c48d869f0122023c04680fb1c4602bc055806b03d209a432d835507d62bcc48b40898bc22f7a035c091011e023407d8ba91c4501a60948937000a249c34f80af0156023c7894067811201ac4a587910d8a02844958091011e023407d8e23068609040028927025224dc05880ad015601a403386570caa085c1f5801b01fa092412380db125e245c2b7847f0ac60512050c005124e04a4575893680d702241bd89230482028461d8129126e19540358a9a814303ec3bd8dd88113024404780fb04821dec0028927025224dc34b8685128624ec044894f0e6e376438289231f2a1e445b286c5127e30cc0eb87a2811312840948937000a249c048808f011a03ec71183430d0a24ec120877b11aa02b405580a111260d7411482f5065a0ca407f81a50112252c1bd89231ab60e64036830d03da032c05a81451e9615bc495892f01ba376c2898ee30bd61542044c129126e0014493869712860244047808d01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x42ce4938015011e42c60108c3710e542be03582c717d611b4260871b145a107c6e290ad8f823a7a802c0c901252fae2608bea859f1dd4163806b059e06f42c9908f076d0b3e163806b09823a5c167846f0aca06e4801d05d076d0b3e26084211bce173429a90a8858f0b1c2f082cf20092fae6f38beb08350b1e03582c709823a5c2e68535059e400c855d0a90aca2f540dc9094a153159451f85a2859f1edc16750a1803241ae00b906a859f01ac167909b803a0f945f442cf858e01ac6e285cb0982106c23682cf2136169485087b0a14b1dcc61f50a18f821c9c74f509b8f5e2f5400a8be88f5f026c0da8bd50b450b3e03582c708da172c16782c10f5e1d7c836508b93fe28745e98a16858f01ac5938b21003a0b1c84585a2a12b02741db508b8f6e401a82ccb21164e2fae00e8be9858e168a3d8ca1306e3418c3c7436d8f1e284a163c189036a05ba035c39700d60b1c850837120ba1ec42078beb17d20db4844809721450db61b6859c9f4719cc39b4be98f6e42921b5c383070a0dac03b84b50d811ec6163837120ba428403583970f622fa40de90891f4610248454fa397d206f4163905d0f6201ac1cb90810d7613bc00c90a297d31ec4163837120ba428403583971f1e298c2cd8be9012e235c84086850d2e023c55480208f630eb485043718f6241645f590a11f46425484482c700d60e5c1b8840721150dc66f385a106e21b023d8d05917d642847d1909521120b1c03583eb0f621ee43058a2d0d7640dc2488de70ee611bc047879d10e618bc4938873213614fa853d01f14353e8e85082c700d63e3c5318f7b04fa429c35e8fa311ad429e16390a1214b3dec13e87b50d79416685082c700d60e5c5939059152a166c85286bb0f7213bc00c908aa14b0b3c5168094a1432fac163905d21420eda851c015211542865f582c700d61edc82e859d19c205bc0388c1d0d7a1ed41db509f802a006446d8607213d33866708014a13f3b6446f5091a102424420c509d9f1e236c04b8f9d0a260fac76a509b8032005432486450d8e0084352886f03f2388c07b90999d3e01da84bc59b0b3a379c804904aa12b41741634ffb93fe287c50e8ffb1411424e19f895e995f2c9c65785a0a12301d4619508f859e1aea163c2c706da3fba846cfef02da2232845cab911ad41d653190750b35422600a84e7152940ee54a888c858f40ec1635087940a1c145075085942641e63c9906f8b762742163c2c720f241ba09cc13904bd420e4d982fd20c1420625a83e508313b864d78a1f01022662163c2c7072e3b8420b8fef029e29e482382f513293b8683c8651072e0fac3b987750eda1edc2cd859d096a0f940a7900908321a7c5088a131dc229e47aa8ed9134241244c54f559eaa25d283fc9a301022632012c025113141f682089a320f7296c4aa507981362f5482c5077a0aa265281ccdf313652a6654c88a4858f01ac1cb82c71fde05b483a859b075a40e283acbd507ca025a163cbeb058e41be1db900720dd41ce3bb86a895df2bbc4c3507186722672837c09d14d5111e1f18446858f1edc163506da0ae284a81bc46d0976142a163c2c71fde06d4804859b096a0f9481b500b802a0082163c06b058e41b4593900aa0db2c9c82c8a3b20d932be00c8015195e107a836c01920d7005444650698f8e1d7a1dfc187147d0b1e593859b058e1edc04c809d072e0efc30d5009818a41421dfc5e10eee1e9c2f0900914350b1e16082cf058e0efc3af505799de1e427fdceb9142d0b2e82f8a14858f11b425d842080d73fec5f5801720ba01ac7fd8bd50b362fac00b83b3200d01ae7fd8beb002e0b1c03582cb0ca2079a165d05d01320b2c00f801b1fde05bc8288073206f412c20d42cb9ff6007c82b90370ca24194165801702d606f42cf8bd509220a1420c86bd0d0a1a5c39b42cb8596419e13f81e6a0cb0ecc1da8016a06f415c7fd8b27206e166a831ccef142540de0de8017076640da82dceb9141d415e7fd905b0ca2415c5ea905d002e06f482e8be9002d417e3d387a5203a1c14810505d859e0b1c35e5057a0ae417c0de905ca0c3261450f899d0686261452e8a0ca0bf167c0af905d802e01ac16381e6a0b7007c20f8b2700e6415e82b9059837a06d42cf5057803605bc2d05055810226aa829d04d1be626cc4d389a91d7226b2828c18502dd413e34e9042a09b37cc4d84b5b93d228345ad89c69ff73fec04d801b1e8e3baa825c46f0a7d412617b8364a08f0d944d5418b8292052c0c580fca08b274c28989e2a08737cc4d55019a03227a2820c9a30a26268281fc78f207b16ec4e6503b877e1e7281cc5e11ffd40de2f08f7f200940d64fd8c3f206719244ca903183f225f21e1c3c307821d7a61ccc39133940be3248a009873261461c8a02a05b1a74808502ba012283a814ca011416260c765899aa04f28842f689e6a04b408475c90238bda2772810c5ed13bd407e4c28a03141a2d2c4ce501d943617b44f1501b885a278280cc9c713b2405e5c38a0ca02b281c21689c0987f30fc4fd5013813a404611e81e69db73b6c4f4500f8bda2782806c5ed13c9400e1cb8fff20062782805d0070b3540267488a14a00f1784802c3971ffd400e2f68a14a003284c4e88ed913c13ffe3d38a149ffb0bd452e4ffb86da3baa75bc4bb083116be75b876b0746) (q (ReplayFast.packedGroup 6 0x43f455451218406079a88fc355029143ae04c87371b9143062cd84970a7e425c87590bb81321cda85cc28b06da1acc65786a9126e1044236846307d61dd485d85a51b8a447485c819521821c0c53c8793140223344a489e71416266c31786491f8a07a40f9821f045e19ac24380b3012609ec0f3511d8e66439e13b86bca1770db42ce859b0d6632bc14586a908de24dc208806b0a7e425c87585db018a06ac35c809304061eac0f3825784b2095c1e84caf8d26327c54f8de7083643dc35d8c3500e61cbc0db90e88d670db414586ab153e1acc6e286ab0ce64302359c36d05161acc355846f153e1ddc20883eb21761dcc657853f01de03dc3398cf31b8e01da85dc36d05161acc355846f153e104429f867321d532be8268df31482269c577864a953f327c590841f164e01d436082b5050230ca1b6c28b20c632bc54f85a506d92a7e54f90bb220a439a887d0ff0f492a7e54f90d18b4a1ec254fd0bb153e11bc3b986a8a177418c1f5841d0d2630fc3d88a130c8a40f2657c28b195e1aac7ffc7771ffe2852856c4e917a93ffe8078ffe995f0a2c85d4a9fa1ce3fbc29f860d20110a2e1f590ad0516130454f841a85370a6c35e428ba15a0a2c1f58caf056a12446f38a9fa1a21a2c53c8a9e995f0a2c65790d10d4a01cc03a84b521ee33f62d08cfd003630ca872c367136532be856828b21ca1c0c38f871d1f7a32bc5579096a1cb0a2c872868b08de42b488784110d7a446e29f9109092e445c8868277002a3ef40478c3110de23646f98f8b1a2a18e288cc39d14b9445e14086bca22b027430d5113837603226e4c15f02d2372403b51118c121de2887cb270d752a7e6f98a9ea21b01dc14380ed012944262cd910b0b4143966f386af0e321aea856c28b0e3643942608b211b8a106c23690aca1cb0a2c38d806b147a439423687c10f763a7c3af860d05d21af400b8286953f269c5778a9f135143ae2ce90970bb603146e4cdc701252cf64f38a0b16622712479c22d148e39ca3abc2f516790a2e47990f121f244242378dc9083e01d459385a100e633f400d828b0d1643ac352806b04761de40db860521d21e743a587569b933fbc6e4910b836e4022884c8f3220f2aec20e48f391e643ac882c5e12207340c50a5101867a25f27ffd0ff1ffd43f61ce89b091e743ac87b868b0d4a43dc239846f126e439c29d8a151422440482190fd069618460a688f30c2143f65088c3f21f9440650a841108c611bc2b280ff220229e4696510190ba26aa87fc39d135543ee87d8a14a1fb34544d582fd073a2f7c42e876b0a963d5287dcc73135543e62cd90e7164d43de6f3841b21eb13042cd50f383f2266a875d0eb16ce43c62e58b20a1d74394236806b0f8243ac876872921df0ba43af50ed8c16183485050eb8f821dd43528473126e1eec20887290e4e1d348738bd50b9a14ec2d180c714f243a40d583d11e960d72874c01502dd439e2cd909701362f523abc75705a143963b98de70836107435780730976130461a8a3b1e56166c0b780150e520b9c871c7ad0ebd438600b888ca1bf1a54350841aa1bb168c0c485dea1b727445b889e0a1b30ce44c850d786ee371286ac27d0d81434e4ec8b7113d12f4e5018a1b17a62882868c6990d4a106a3d7c1bd0f5d418613e86730d790b2e5028ffd12f905164ce82f520c101ae03582cb1b8a0ddc0a250cf81221592866c60b0e623212865cc3f2193418c32289faa1771dcc3554edd84fa1ee638d86bc859701ac16581448893417413e86bd0d82125c39b42cb89820b3c163c38314a5051603584c1058e1944165905d0f7242ec76e84490d061a7434d8e6500ae14ec1db81b9035e1dc40378145217f37cc4b789871352268c44d8954a177007c5f4812b037a0062224c7b90596417422481bd076d41fe83f89e8a12b164c35d84ef0e6d3b7629a8edc88931ee416582c720ba194403585a5072e42ec20a853b0a6a172c84a83b7037206bc03790c90d0e1a642248565217e417c4d950bf8f2642fa864c0571be605144d7896f1366261c68a82f514ba2b2c4d490c78eee268a85dcb231dba118c34283b7037215943bc47b9859601ac85d85930f721aea85dc06b05962fa482e85a52176172c1d88c1f092e43163c98926a1871c6c860c29d0d7942ee16582c700d6417426083b11f46177c0c485a3092e005c857c015124e427e6fc88daa00f0cf452e4be9803a12645f44b1f8f8a2c7a165d09f200e0b2a84fc7b70595426e04a909e859701ac84d82caa1072854841907f01022dc44c5509581364252165c2cb00d642ae2e5908f8b4a41663c98a12a007268c084895485970b1c328806b09820e5c5918edd1cca118c342869f0d2e400c82c85d121560b2a841c9a1208214b282cc4c120b206442ef5059872e01bc83b9082a00b26844ec80811315400e5f58fa38f7e2c7a5f5c4c1059f064c2ef42c7858e01ac1678593211e06f45f583b70f721f325f5cb21003e04ac00c42cf859e0b1c0358beb20b214ec20390af21763714801809b013206e40da8fa32009422e4ff8a090c5e422a85fc9e7217b2c245104fa39f46371a85dc6a10d161de2857c06b058e2fac82c84071b8a172c23684c11d2e169485783b1075e42e2859c017216542e685d8731002e42e285dcc851b8e42e64938015216f21cc85acbc10041) (ReplayFast.packedGroup 6 0x327e6d8899297d701ac09c8beb1b8a169464f8f2d0e364162796c7c11d3e1eec2709036993f04e41458beb082a1dd41f585a50f2629aa09cc28b0272327c8a191490d0e3cb28a4c1392286327c3799118a287450c64f8aab096a19cc35d5143851604e464f913f22861a645e99147882e2aaa8a1d13f0de61ac2206c40d0cdd44fe2098aaa993f04e41458c9f227e1a0434c8a11142a450650289ab1eca25f289fcc9f02720a2c8a0913f142a450c2f08d02a28742042cd43c7878e0c6a8a0d1412285451619c8994a287285453d9076a2831a1c88c513f8d0a446289ec34512c544ce4d68081132d446e4d885bb1341446650a90eba10e443a872c1bb21c940368068a1ea1cb06cc2cf4de19bc22762848d12b0f45327e09c828b0ca2327c34086992122105c67890eb22321af488b90e50b3a33c430d91190d7a156488d51198e3e3b7c00b808f18623ef46648f6511b143ae1459091082e04e464f86810d321a5c32890eb1b9244442ce50eb813208f415a87030d7243ac2ce85e10c1244fa875c16903ce024a872d1371a2209dc87450918516327c34b908121221aec360871d056a0a0280dc0f30a7d33c624b8cf09ecb0bf419e9118998f125c6634db58bda268a6cdd0eb2011327e09c828b07d6366c3428687193e3d9420b8a791be6413477088a511ca24844cf896f130e26cc4d684ff00da1e440fa879318ce36d466c8f970962386a7b2d081056a44ca75dc2a10729366e09c828b0ca20fac80d86b117a6105c75d85e11a1a178453c85851c22450c29f8d9b0d7a09ac14e807702ea3d9489588d120e2381e3ab89b3143628844ce90e51c0e02dc1864f65a2821d5c3d18a971eca26cc50d8a2121ca02dc7034d9b8bc21d5c2c2870319ee13bc89e856b0e6e224c02a82ab05ca097c19987a3152e3d944d98a1b144226744b58e7b01ae2a146cd882d051e381a8a1c7570196063c1ca829d0d7a1c0c7b291418f4641c27b2c7a3061a267275dca790482166c2ce8497029e43ac0c3900921d20e5429f82ab05ca0a3414e87790d7a15ac381889300aa097c1998757152e38448a087931d761e8c50d89c71eca387a8a0c9b1144243f41b24ebb8f221e4c25891410f4a06a42e085f1166e3aec0ee8be5007619c28a0ca1b1eca18743a2513f8f4628344f48e7d138d2f4e840841921221aec36082c900e6006c5e9809b0e6d406e09c901b05150efe2ce83bf0ac944f604d90eb0c12167280dc4150d3e104c53c90051bf2413209cc28b1f4604e2408ca05137e204480d8458a27716742d0860b17a944e61b3909d86c63cae0d0815a9c4b277c52d89609acb1d1414a874099d70d9c71283648d67057c03b4257a26a1e4a09cc06b0272183414586b30ee602643288f2b0b3a12d40d581691b92024c35c87ab03ce095c8084a6b9432282c4f38c1113891ace306809b14d511ce00a8163223a01da09dc71b0f7504e61458473082a105c3288d65147a42743b987750d6204ec00a8733223a1acc17286bd00ee14fc6758163027104ee1458473082a359484e87750ee628f41f58f470b3a1ecc88b802111be222c60888808273160409d81390191381e73687910f260d9c1b184b107361f647034a97952e228284ec4731aca28f481b828b0ca21c6c88b86bd213a16743d6875f05de0ba4143509d8e361af488b9137227234426b2c28b08e6105420b85270ca20fac7f790090a7e42743b987750d62160408e8b770eae2844708899514260ce4671818700ee05bc14680b30f221e4c18684b10302359284ec28b08e63fbc328806b213a182c81b87ad0f661d7c89d816305d2438289dcd1105c643a284ec59b0f8244c284dc42d169934161f5900088e70a2c1f587750ee6421451e913308de11cc34f8413179642742f087b30b32445c84d8015223a01dc53c8757031e032407f8d05039a2f6c199913b13ae2dec4f3513b81fe37e45e3c9cf178e25ca84eca3d2266104c2ce909d0f56445c35e913700ee44e688e90e8a26f01c40b18095050d44d62dd89c8a13b28f43ba806b0f761ccc00a8017213a249a5e5cbcb0b3544ce84090910592005a84dc60b2136233a898cbd5215a182c3dd512f8c92191436591039f7207f21b6c531030214b2145c36d21e20a2c04d82b517aa42e62488aaa99fb042c2434a9f93d227645bc896a851742e41b6828b153e1aa467e84111555030e061804099fb43c45938cfd0b352a7e85c836d21e2327c54f90970eee1dcc30d50b986da43c487c828b2172440c2f0902aa25b421c3d151038f5a1e7285cc36d21e243e42f0877322053cb61c59042995f0d2418d4bd382de0a04277859e8d670b2424891170d7a09dc88642c98d760b24360446d9472269a1b6c36d05160fac3598caf217217842368f2d17a644ae858870517be26b2858cbdf13513cb63d18bd29ccf00547964bd39406399c5e94f2d924e023c00b8f2d1f7911b6145836d0d6632bc35490b908c611b48668cfd0c1a42c42d28dc5218b164c8628d258e663492858c28b06da1acc65786a908de118c23690cd2172183467e841107d614fc858807707d6447485951299ada2642893cd6d132d42c607690b10e66449688b8094a163249c0478017216133f6590841f164e01cc03a8cfca1730a2c1b686b3195e42e43548937082211bc86085a50f26448e50c8a0b1442))) (q (ReplayFast.packedGroup 6 0xfac21087750f62436a210d0370ad22c9c10e84c1083e01ac87685a30ba20074210846f1d2e16941f590d3215205bc04d90830d1e436a841d0370ad22c9c10e84c1083e01ac87685d121a63a5c210846f2152294c2d287b108421a941f58e4f210543b681b856900d624da86ec1890b4515a610e84c11556434c2b483e5206e01ac10e84c121b9438e1148972a1bf1c6c51650d3843a13047af50758466448282cc0450082159281bc21d0b9637142d290370f62416281bc21d09823d7c09c5029853a1b023d8c29d148901ae869806b0c0e08743d88a5307064412035c21d00d6434c2d283eb21b51ec610e84c1059e01ae8699075043a169420785cb0f62434c10e806b1b8a441430590ed206e1ca4814406b80d608742cac5951d923712869d075043a164c5168cc705921c0c83080190c1a437c2f085a507d61e8c86950dfa0ea0874522829d1b8941d610e8595098201ac7598138a0cf26c44f38bc313ad41863028609003140464e68dcf13b93d1e4df897d1f1a258a10ec21d07ca007480885a1056a3d1a5a1cb4312b140ee4c581f912e53c4e2058f12a0230dec808502d82122df2814c2e321c5404610e83e50ca24042809c71310f639ca808cf5f08164212687c9bf13a228145c389e08ca30ad467882c9003109e61729034843b09e409c915b07d6418410e859b0b3a41d48b684b517aa0dbc3b78383054a437c04e902d21ee1a9c82b9028843b09e48a882790eda04e413c90611aa6168481d836f056a087483686510d061a74808877122290876830813922b609e481d8d530b420dbc15a86950d461a2486f80750976087480987c91a1d418609c9067096a3d7a13cc06b027209e48309067096a419c2cc837304fa459a883cbe518ce2cda877d1591fee2e7c7de5089a0ce16648b485e106e609f41418077031e43bc8899088a1df22040108b9711ad419e2d0836f0d81418613c81390ceb0ddc7bd4279a0ce09e433a90ef0d4a441a81ac23305a119d683390ef04f21a9489d8139206a354c2d082b50bc219d483081d100d60fac1b782f1142a4574302801704662e7c168515d94261e4470889fb0da6240450288c113c226fc6358865166239cc05e8a46a06b419c33a827922b60fac87b86a5206944ee8308279027201ac89d816b20ce43bc3528de71476005c394827f04660b9c16850ef84f2456c818508d8e521f048775067827209e433a837b187e0fac8644279a0ce1bcc33a865120c2419c34c813904f2354c2d0837702ca344484242798b3645b45ea82792025419e09c90610cea42341bd865107d645741bb916d1aa6168415a816500ee105c8b790670c0a40028b7c2330ef21814034516d8b36167425a816500ed423609c90610ca219d489d816b211a166c30587ad20ce005c3ce823322bb1ac420a9084a11b44ec0b284b51e8941868468138a077354c81d46758cea04e403590610ce6347a830c67502721dcc03590610bc2457425a859922d70dcc14e916786f201da8aeca9522ce1aea830c675027241847bd46758cea45748ad868d2061457633a813906f641b233ac1390ca245747f7841702d605b40b280770cea45ac13c81e6a2d7025c8b5515d82720fac1bd915ca2d719d4833888ca06328444ca89fb206201b2879d0f313052fae5f589d2a2d30a141b951678e061e8c46b5165821231aa8b1c4111a7145862dd8bc09a1f005c8338d0f057e1d7a859c095012e024c859515f9f8e29328aec7772001419e8338016a2b70dd409c51598e363fda878d087155e166a815cf7f012e1a3e35d82c90e6d04e6347856921e2454409c4cf385fa26aa347c1390ede04e4347856919e61a8486f8de7205533d604e8cf4a29f0bf48a74cf382721a3c2b48cf31bce106c815c4c122b140965098a0f204a40aa8acc781229b442429f4e67812a025c0498e6699e704e4353914d0ad2414c09c868f19e614ec6cdcd9b1b892e465058a011432260c3828b909b370a946cd50c19d72269a679c46f0d1e14fc8aa868f082204e4237853f01ee01dc0778569229a43043b88cf319ee371a347c1390ad2107434786a1164245345938bbb20d945463be879c97a7421c51c456982721a6c34e86830d2a19448a68bd30ad214ec6cd877120fd327e0408c9f132d41fe81c907f1be6267c4b789a9135a10b4114904f8e0a19c26cdc783063515a65e9841702721a6c34e86830d2a45348a8904f1b3615dc2b490be9b3714fc3b88d9aa2af2e3c4b64d9b99e2366c2ce80570c3606c40dd90bf06b2052a8aad1091fde2f548a9c09b2011454653d8bd2a29f0cec5304bbb859233c45dd4bd382721a6c3418695229a2c8c5e9869b16461a74821869b210219441a69109063545363b68138a2870a2c4e750c7a26a279a5f5c5bb14310a2e2dd8a0a82730a2c09c8beb0b962c8c342869f0d2e431c2e585a507d6303c81c9133200a37cc4b789a90e0a14b43b28b8ea18f0a2c7d18bea98ef1c245f24beb98ee0a2c5f5868102721a1434384c10b4a29e46f99039133e26b45c685ed218d31de3b98beb97d604e4260828b18ee1a642d28a792285452e3c989b0a29328e44d74c7797d604e42d2828b22922c8c3588dc504820a343c989b1121a25245108a0b143227143828b8d09fe17c42f987451d1631da8a4c4c1082a0b3a8a1c79320993cb64d48b971359) (q (ReplayFast.packedGroup 6 0x4614382870d12f6273c19e85c3006607728c2c97f200e281a8c1c2fd22f545fe31a866a973726a44d6896f22e21c145c78767173545ce64f90f101f645bc35890eb1f63084c32e8d6f8dc629e264fd0f101f635bc228869f22661d5c6968c9f1737239449089a912de1c145c782291f2e00cc3d18635065a19c42a784d7173539be3c88fb1150935be07d917321e239bc3ab839d0f4a35bc3c886c522f539be87887571cdd2fde16c874494fb10b45fb8a7c9cdf03ec8788987067226a44d687050f461784358917322de45fc4d08e6f0cba36dc3718dc5222a46062ed85429cdf07a4108830f1b8a39ba8bfd0f1130e26c48bf86c5111d45fe8b78b2d0cb945ce87880fb21d50f8688a8dc507c1220619c898881f743c48b7869922e61b6407d89b3130a220432e8215041a30cc248849900ee235c0b180eb019203fc50f8a0d05fa45f6114833d065922064d986990db245bc4ce82f70cba287c4c2899d0686329207dd1730db21a64878916f01f6197410a820d1866124424c8077110226044d788d902c603ac06480ff14121de417e82290226259c5e4c33b065922068b780fb22e61b6432e821521e2083434b86990ef207a46198499092201dc8be888110de0bf41ce816301d6032407f81131a2a0caa440c33d1866124403b849903d245f48bf888110ba058c0758bc8a2ff30cc2488077093207a431c917ca2cf03dc8b3517d933e26a44b7886d22e2058c075822901921de4089824f0092255207dd0f122e61b6407d8999135e0bdc1ce917a9d33060474c517b86c61e94617c26b185d03ee87891730db21a648b780faa2f30bdc1b1517797e633ee31b8ee69207089c67d40fb920603ec4d44903920628e207dc7571a5a2a5c472892112de261c1148a5d065a0e8c07d89038e06240a07dc7a30cda38ac33880fb0c6a1f4405a8a6794ce0c3a8b9ca1521e21a648b95175893e01da8b9d141142145c619e896ea2df193420f50f1828a43c48b6c6e31ebd456e84387a4a1e305148ad8a1506ee1bf425c84c521e14576262859aa2b705143768f5ea22b37142ce508986ea01ac32e8699028a0a943e0821711ce0eb40f0837302d6445400b860b2111445639482e905a136b61cb83b3076a15a60478dad199215a471150a3938a10b44f350898e4e1eea224c6990e96239c35e42cb858e1e720a2c37b059605142248cc70d1e1264844839720ba06f400b90a2a113331c34784990b261244844444980d60514165865d1e9a1124815915d0922082c88a444982da3b2453185a308924174248849700ee456c00a515d80d63d3404b809520561cdc24886bd04fa44568ae8f7a9e9b12641f486bb09da1a3a165ca15028a3d34165806b0cba051484387f52229459e6e28542a22b08347648215211e3a5e2ce859b02ca3a5a877c43b07d10b2e0a290871e9a1fd41654aaf8b3a166c0b2848d00ed0b2e5088aaf21de0b2c0f4820722ce0dcc0b6816500ee45b488a8a12a2db01b4444516786de16742d184b71d6544562469111976e166a877caaf00d6084432e4ec982da298c76485a31b8a064c25b85de9e9b17848964aaf828a2abc84387f4955f0b2c03581450d620a9410b801b11ce0dcc0c390851b8a0dfe2a18f4d0a790b2e035865c828b01ac34c869705961034787837f1f7a28344e3816b028a17840de860922d227a42168e7716621c0c6f086bd0f9a09f432e90fb042d05162068f0f1f7a05ac0a2865d042a08342ce85a30922126403b8eb322b6235a0a2c40d1e1e3ef40b5814522d22aba0a2c39702892abe81b865c86ff4454165869900d62abc32e821522221784787840d06fe43ba557c8ff0d7a1c0c557511585963c3c206869900d644548a8816b22ce197410a820d0b3a168c6e2849109323acc2ef88d922b706e48ad51678cba239c36082a509223dec152915d832601da8a8c0151b59445616586970d3201ac88a865d03d2085410687791e1e10347bd91511416260c4e2892702d608a42d18f8d092212644b48077012604548adc19101912fc62898bf0a22b44541654f0f8e3e3c3a8a8cbb71ef5445634c806b0cba239c360911389223d7a81bc2a5042d103624b871d0d750b2e50a82cb0d2e1a6481b85e1140a1e9c576893d118226fc4f0897d10ca10b4635840d166140de165806b210a284c5db85590a790b2e50a86970d320b2c81b50fb8a7a150c07a8580a06f281449e88c1137e27844be8acb0bda10b445b8c6b16622194206c1a50eca147c2064f478e222f92165d08500d60b2c81b9113222a16742cd85431e8e43ea81bc16d206e298a89dc5c91a714456889859d0b36150c32e8215041a176c2468880a2273714882c2150cb93d1e34b908500d60b2c7eb8699137e25f44b1822914ce3e32165ca110d2e421434c873b00d62814696897d132a0b2c1148cd907463d1c2b5908f0a793d1e4be89bf120224f44b18f47009207d461d825105b72f9441a82daa1f7197410a820d0bb6123446c50ed83da434e17c822303bd420e2498018948701d452150378b4612dc69c4ffd9592077274bc077091a22323d8c889110223644378569867a3ff2210c34d043101ae20f877300d508762d1816b214104e600c816b0b4501ae035821d0982434c09c83e50b46062403b87b107ca168c0a790fa883f40dc2b4821d0982107c8768a530b4a) (ReplayFast.packedGroup 6 0x46666338aed0f460194525871110b628bc2809107989e18a2642c06b0bc237cc80689af1bca32148cc8ec911b2444c7bf423d83ee03ec03586af220e46ac4d7823d17bd2dae0328a4b10b62daa8d6c70f086219aa5b5ca2f0a022daa11ec5e1201a159c6f28e690a823714077905904f608246e381e70e3e08f28d5cff51a71441e0fb8a1d01f627fc504898113aa0dd44d7910715da39043179185128a242446491870f4d441e0fb8a0901f627fc4c08a1d13aa18bc7209185128a242446485f10be6089c883519987520eac8a84c858e3a141c21f8c849d3b3dfc0b688d8913b1e4450041f781f622748cc8e9d03ee37cc4d390510d5d46a66e28f7aa33303ec74e81f720961aba877cbdf134d412e7fa8a789bcb1264877489d83ee2aec07d86af1d3a07dc7fa889d0dbe28c46b08df31bca3d7c4d44de581f61abc6b08df30d8a18bc7af89871e0625ba6b0cdc522ce03dc825489d9ac203ec3578e9d03ee3fd444e8de51be641444d44de59a7242c244ec0fb0e761abc74e81f71fea35840358de5130622746f9905112dd227648c88dd113a1144633802f1f8e2bb48c7828d2317459c03b4de581f61cec3578e9d03ee3fd46b0918b0e7611448cc9051209a089c317919b154a37928c5c4510c5e2a948cd82270f4e34e487e84d31bcb39040178aed18ce463a6b0c0fb0d5e3a740fb8ff50bc2358481085671bca1b7c6e291150bb614fa6f2c0fb0d5e3a740fb8ff51ac225ec81085670be617c450588bd11fa24e40359051135237cc6338a2711ee14f44b080770b4a0d1c146878f0da207746bb8de50f4941467af8ff58dba124428484110b92131a6b0ce9d03ee17846b086df1b8a44542ed862f083e150a6b0c06b01f61abc0fb8d61130617b44ba85670be617c448c88dd113a00bc7e38a2f18ce292c47b828d00ed3e06190876a9ac301ac31780fb0d5e3a740fb8f5f1f0218bc8cd8aa50f4a3fd46f9904d2332261c7208c670be635827fac7a50e0618bc2f08ff50b4a1e4c51385e1204e25a42b3834723153fd62ce8f8f0892150c6e4905083ef03ec35781f71fea27e43798a0b139e22f447e893908a21cec1458c67111e1e8c3d380d90da21b4c15d918e9feb1bcc7fa51a7802a33228d2c4910a12131a7fac0fb232607dc07d86af08a21cec7fa889d11ba24644b9898318ce00bc4478fc715da1b4c8c74ff583ee134c0fb80fb0d5e114439d8ff511da275c456802f18ce39041138aed231d465e5768d770f4d461e6338d769feb07dc3d187031d3a461c0398ff4a30f07dc3d38df9230e3d7c82651879a7243f284ccfa11aed3bee518909883ef1bcc0fb8e61939e282c6f4c28b0f2509366f487a5055e0adc12641f783ee231e4b98df9130507de8cb80fb0d5e0cf40fb42958a0218b20fbc4511cc225244eb9187118e07dc14a8efa9cc33984720802f044e18bc8cd8aa5231317c42f99106a30f089c317919b154a17b42f885f32312461c5f951a38e062e3a113c2270e223f128d0c4b10c89467e05380a3045209428cec27d00ed00be368802f1725466e01e803b0cdd466648e83431d0d465e07d86f3232546565298f7aa32746445004c438e22310a8c8d03d0f25463624884c6a30f2a3c8c34e9d81f61abc39d89fb12fa3a748c68abb142628143d1871115da2304480893d08a23904633918f192716fc649518f80ca292c42d8a2f0a022e76627862a883f0fac5ce841ea31b1bcc8424e9d940a03ec4fd8c3f0d5e1bcc509897d1d3a0cf42f085ed13c225f47c0897d0ace462e114866f065e108c07f85649f031e845c74e9d867a27447e38e411182240449e873b1f022b442f99189011607bc11188391d3946262f980d29f0339047c051878016088c219866ea30b0ff436886449f0327444608901127a1e847c0517389ae15241ef84329987330c2a151418a8615d468e50f190920ffa869c5bb18ce29543f687e910661f5413890d29f031e8c3358e2b0f4a135c0d480d29ac31c3c6b04e07868639ba0f6c43b0089051603a8f8081f707b407d916f1c0e1b840a2865d153a43c481c4e0783da2852224c0ef0a8507b68b780fb03da1b8432e84491c0e43c61038211217230ca703d16f01f607b4370865d07161b8447390b90d81327e0368986953b0a943708a9c973728e44d641ed83da11248754b39867e254a224c0fb028a2af42e8816503da1b8459c912c83db03ec8b786eb028a07b4224865d042a2a761068c330922393a224ca1101f61bac0a28699228107b607d86eb028a1a648b790430dd61974224879d054a294a07dcb9b144243c44d9916f01f628547d88a1f133a41c473740fba1e22e6c4d982fd01f6287c5108a1b141a2444468894d0b0a261450a833d14ba0e6c1cc81ed153a1c1c79245c58b8a170c59b4a9d941a08a419e89b305fa0cb45c78cb10c6a286c48888d1129a39ec523810112d60d2c64f41ed943626cc5108985067a39b450682fd14ba0e64468894d133a1e4c3c88a8503461b340f68a9d1c0d361e24c8f4d1f1e168c0c48e2c97372e6c50480fb142e1c148789148993f45bc3279184944f15d45134b9b993e43c407d916f22e6114434f8d871735193e32786e31d61461632e9185042a083424b8c32a30b1a3c8c1c49114f1361e8758d87147244ac26d87a105fa38fc8c186c51c5a1b943c7817522ce)))) (q (q (ReplayFast.packedGroup 6 0x34c61c8a1514c63e3c7af88d70dba46da61cc0d31872435c4ec4c398b4a034c1ba835f144203ec5068a1f20e2251e501862f230a267448888d1129a3b044a389c70d4a261461c81f907ea3ce48694bb98b963ed43ce8aad1772061c7f5452b8a561daa750c349041e097a43bcbdf1341034e37980d290e317b44db423d835643a20fbc649095e1b5a069c23d01a607dc35280fb13f6281450987a30f4e2bb4388893d120223044df8ec110e108f606980fb10ee08f48774df58eca3696534866e90ef08f406990b10f4e43f4576862f23362a9426987a7005e3a7476083a51d4121d624c8ba702ca17342d0423d847a034c3d187031ebe1b742488c3506de1afa438c8751ce5217e05480a3125a10b422e423d81a603ec0fb86a504821cec42f8871047a43bc438862f10ee233448689c513ae46d44d8899b15020a5c77f487790ee2bb46d288ed125222b44d0898b05ee00bc3c98ec10f4e37d46bb882f030205ec18881f319d536963178aed07f62a04014802f165638448cd87a70da6369484c898690ef22a44748925133e26d40178ec11f42465a438c939117a26f44fc89cf14163b047d087a30f4e0aec4388b3710f61c4c26c84d116e921c65a987651f3d08f6352823d137628044e687a30f4e1c0c1cb8d1f170e277455f887309320a7c35d86c3050641848dc423d8d4a090439d862f1bd223344868949138a275c8da899b07f62a040fd81f3047a12c436b887110ee369c8734de99bf204826d2cfa103e62cdc6d3876b06130c242984875874a2f9242fc0d301f607dc352873b10ea37a44868949141628044e289d7236a26c43178aed15020a5c3d38df510be369436b4de981f646447bc8de9139d3de643a80d30c5e2bb40178aa523361e9c2698df913423a76760918690eb0df406987a30e0646aa069c0d31422034c50e85e110ea46cc74e8dc5222a3e3c2cd849100ee057c0b188d90cbe397274eca09051a26bc4a2890911921e4c2df8e9c9e8f08bc7e24b6186fa46a243ac0d310ea26bc4ea8a1d03ee1a944e180fb13fe28244a28909119218bc8c28c5b0da63a7243ac0d313aa28740fb86a5138603ec4ff8a09128a24244648875133218bc8c285bb0c5e3b044a3c3fb128d2d26299852d01ba2d2243ac0d313aa07dc35289c301f627fc5048b6101a621d274ec5f10be6319c8c38b371e8e1e9243ac5e1235e34e42488e9d0b45034e07d80d313f6034c50980d3127a24044608a0503a700bc7e38ec12311034e2f081f70d4a03ec06986c50dbe28c40e98875207e28020e9c0d314621b7c36285e101f607dc35281d310eb371488a859b030a0fbe6f3854283a71e448da40d381a6178407d83ef1f66074c43a8dc51ef2445243ac1d310e93de62cd849100ee057c0b18e5d10e5074e1f7806b01a617840fb86a504821cec8c08f79119a243450589c513ae26c43178a81236a0a5c0e983071dff0bdc0f9823d0ed6369c25888710dad074e4eb89c5141618bc54091b5052e0fec4d88949121a233439d81d31a7e0db46cf41d38ed23bfc0e981d51f8a1e841b151819b8a44542cd849123013de606983ef1f6617843c985a51ef2222472e81950be2319c2dd85bf139e23b449488ad1f8e47065f291bf9d822cda7bcc59d0b36058c7bc51bda306166a72ec40d1cba005a873c36d0fd93ece00f8fb29cbb1c7c88b43ef81f61cec14683ef117224d45008c670f261e442df86d490eb03ec8c943ef80e20a3403580d303ee1a9443a8a0b138a18bc2f685f10be62e9c752899b21ce233c05989b105ee252448688cd21fa28e419c83291aa21c443eb8669146a28bc1f78e5d1495439e6e3870321fa1e925d3c49907d22e9c68548758bc2034c43a806b03ee2edc2ce8ea51dbe03142a14edf8b3a3e3c176807100ea01ac0b78dc9036a06ac3a583d106aa3d642a14ea1914a23944908ea1135121d6038828d01a617840fb86a50482290c43a88cd121a252450589c513ae409c4d8862f150217b42f885f30b3a166c0a78a3f015615942c190fd023a0bf451c88d306d235443b581d506723bfa43aca431f1e01c48de88750b3a05a476f90e719c146f66e387030f2628e488d4ea580ea29e243ac0931d4908f6466890d141627144eb899b0c5e0fec540852d03e6146428b87d51b4e2dfc43a87dd0a661b5c06d823ca377126414f4b7781ce2dda069c5e101f607dc35280d30d8a1b7c8d491b9236a28028dcc6c50f1e16947bd51b59416271462d89d681a7178407d91af01a628043c985a514c616742cd91b510e546de2488f7e81a746cc06951b582d6125c64251b38bc246c61bb91a8a33300bc750cc6722bd034e73081f70d4a1784750837501a63dea444c5bb11b5034e317919b154a17848d79199050a064c2ef84910b4605b444488db1116218446785f10be62a047e38ec103e6034a8ccc1932332177a8d7c499081a3c3c09c51ab9a7201cc7fb519989221b02750c0751ebd32167878016847b012c255845e83ef07dc11e8ea103ee28440fb823d0d8a260407d89ff14121abc36f8a31190a35845cc8998990b2874362888f13a908f637981f7142207dc11e8ee101f61abc8288c849f83347c7e088d8990b07dc11e8a1d01f627fc504862f1302251448488c90d5e114439d89d5190a16ec8c28e4123312afe0b68ec9157e0dcc30482830029) (q (ReplayFast.packedGroup 6 0x434c1df83fd1326258450386c516be1f8c4e786e702ea23f449c870d15fa1d94318810713be159c0c7853e820f3dcc0838a9095fb264c5af88bd11fa191c20f864503f639a42a190211a3a1674775861b032a346c69781dc8fc70bd479140d781f6034c35586a908a2434c1df80cf0d8a090464e8995141e42642938afd00c2258c5c98ae7068a071c06b83d5025e0ffc02787e3109142663178afd230e16f44e84e919a3a14fa64ec0fb01a61aac354845103a6434c06786c504821b9c0ba8c9d1d222bf6382862f154a29fc5c98e8d0e82215c8cd8ae703f613dc03283d5109221441ff8afd08653a4606980fb0d521aac12081d321a60efc06786c50dce05d464e862f08a20ff420f8b931d22063c2a14e918d8a25943238345120a2504373817513a63ab42504c9d8c5e265c6fb891d1142191c3a18daf15ba0a4c44f910287fb09042d285cb14a61ba461f918707fa264a067c3bf21a603ec06986a900d6327461f9189140a11444ca8a0f019e150c68e859d0bc23a42067cadd23362a944b189d1068a426406d8f37210e3a34748915b1e3a18742f982b71aca033a8c4c0d3193a03ec61f83bf21a6074c35484510b4a172c5029187a30e265284ccaa523362b9c84c8962a30f283c552919b15ce258c4e89099868a036c5978f371bda3a44426917287fb25841a288bd11fa24e42d285cb14a6273c14680db165e3cdc2998ded1b4e0ff43ef8b37009e071c0974c9d993a074c0698aab09222eea271c93b0a1a138c35d4c9d95b2074a641c2c503ca08fa57eca7f0942042c6ea43bf81f6034c35586a903a60efc5028a0711fa24e41aa811d08a22bf423a857508de15bc4e7902113be144c2a98c8301fe327437381cd1942032c29883f51e3a417c3d18f73034a426264ed18d1555320e45e85a50b96294c4e7828d23112bf61aa805115b20dec555838f092216848848a3f02912b662e78aaa877f03ec06986ab06aa1aa40289187077e1b1464e43bfa25e461c382862f01f6034c35586a903a60efc56c8575154a3a3456e8ae7232e27846ea91ad085e29a256cc0d301f61aac35481d3230e44bc1df806b06aa0144641853d13a22b644f084f30bda2bf46ea4c83a30e03ec06986ab0d52074c0288c82877f01442b78c8306f62b9c74884230bc20efa641c7050c5e09042d285cf14a60a34746919b15ba2b64279850d0e8a189426482ad1905465e5b289c8a31f28e44d151898bda37545b6862702fa21fa897c0fb01a61aa489781d2a30f03ec06986a903a6283c897caab000a173c248806b098e140c34750ef8aea14f2873c5cf0f392b663178705083e2b62869c38b03a542663868a90a0a31224246844e981f143423c4c0d981e30326bbc20f00ed074e0e980fb01a635da782cbf71435379614f91a89aef286c5018bf7994628820e9c0fb03a6034c3558a0113fa27e438288f9126a22e41208e6d18ce1e8c78e85f31f2e2afe0458d1b10722fda0e9c0fb01a61aa422881d3157e328c5058b81a04e2e5a55fc941118a241450c8a07203a278c317802f18ce3b048d68fc7231d074e07d80d30d561aa45c081d320a2114455f890d1292282c4cd862f0e0a17c42f982f51f8a08bc5f98a8f15ce45cc3b54abf9d7217c42f98bc10b7e17047608f9703b9074e5038a1903a6281c3178a19120a23144a0802f083e3b0463387a3225a1e9c5768d770e0637941cb8abf1359074e48288c51282074a5c0cb811e0a41466518fcb972e282a782c451128223144828a19140e3c144b2802f18ce3b047e38aed16d53c16503862f083e37e47eb89d2970311445c08f051f96328c5054fcb860e151c22882410c5e1c1475c88cd121a25244b485f10be6107c6d78ae715ba28e47e589b113ae159c1be904b9b8a14f27e5c62f196208bc0678bf300be2a3c89783f508653c164a088c5120a286450389650be217cc0178ec11f8e2f9442c8b370a0217047824b8180a23fac4a3862f0ade17847e5841f15ce250c5c04feb9fae3f967f290609f97281c3178a19083e3f5c6fc887497f708cc7e54abf9a3e2afc7334b3f86722cfa5d3c33f12c92d6e14281e6928f281c4fc8a0b0517273c1458bc090eb274c75c89d683b7278c75c89e681a71bcc5fd85e101f6034c5018a0d0c5e287c48888d1129a161451089470d4a271c20f8df913b221d44d98c67174e267417b8ec10ed639cc406882d1fd627a45ad8c6b10ca147c0cf8a4703b60d9a7f5c99d0b0a18143048fbd055641c417b8a85061a07cc14780b919d63cac8bc4ba7940618bc81f8a150a8603dc5188ba690eb280c506862f1442271c6fc89d90bc22444468894d10ea27a45ad8b3110ca147c76088f29dbf08b45234875940618bc30286091f7a0ea450a88750e3e2afc68f88d6987302e40704ba7a1f6150c224860901ee2e9a4a3c0d3144203ec3578947136637cc8258796928f03ec35780d3130a28844a390511429251e1af80fb01a6283450f89d90b760dd44ce8343128d2e9e5d38e5d11ad2fee37980fb01a6280c506862f144230e47f59099083e434c3c887930d8a28542d2918117f63b7a869c0fb01a6280c506862f083e3fac50a8387230142660698feb187226cc07d86af1be6412e8258a14a0c315d47c5503f870e37127f5c0d31f3f1e5c5104f79867e25aa77fcb37060b369c1828a469873) (ReplayFast.packedGroup 6 0xed4764809285971ef416542a1a1121bbc37d8165222901be1638697019e01bc2f0860b0c1a181c1ca86eb0f7a2d9c52985cf0542142c3a6875e872b033c03782c70d2e181c306860b0bc21a648b790dd072a343c60fc71b0db2385c60f86bd222e3a7c2b4d08d050d0e5618a8a130c0e183430591030ad21e4c2d285430a7a16040a0813f01e60f4417783948e9b1c0c3948f9d002a023c00b80191cfa222a2b4c397075e15a218ac6070e361b6435e87cd21f623fa037c2c722de033c03786eb16ce294c11ec2a50cb901be16386970d3245bc067806f0eea43743dd87490e9a1c6c32e8fc114261eec39387290479060e0d5818321d108f60f4912f07120c543c983d10b4a08f42ce512f8eae34b43c9830b225d3f06509865d07e22edc2ce85430a7a402468e81ab1f810fc610a8dc521f501be163916f019e35845099149019e0b1c1f883b1075e2edc2ce859b2012420c0378215041a1e4c4448163002a122403b5187896e168a8b3c9a121c6349a8accf55067a25d21f8c69922de0e5c3ab8d2d0f26446c737832907e225b25a1c9cf21c62d0a6b0c71b0db235828a4c0cf058e45bc82e85cd0df6423c38d8d60a26f446c737912f8b76262a86ec7c1019d41762ce8543036a40226b0d05d0e971af4181c0a10cb90b1e0678d61058e358418180cf0e96434e6248b7514213f060a083d096eb3c3c5188165114d1d2e18180cf1ac2434c7648b750ea21d2c7e08a10a1a70c0c0678d6107660ed48a890af942240ce24b8bd121ba28f26f2c4971bc9307636d8c1c9ac30c0c4d78a0913fe18bc067877513ca358417e8eff9b9e27526b0c303019e1f046b08b751892284406787c10e520ba43e690af146244748ac4d618606033c1d883af22a231246b08bd11421390628f85ef14692f46518840c96eb1eec3a9c71b14210c0e3a9830313f523ce4e889e1178626aa181c6f3019e0c0c1d688f30eea1d4c3e08c3f0e76281449e88c113a227845098f2320022dd48c285130a5e0fec3528a9312fa39046a285e10c4e2f4431243038de623cc06787750ea630fc49e8901118227444f08a131e4640044d591850a261e3c1fa8c671e0e1b4c1818efe921f0cf411482fd121d3ce617e876b0a3a147c5348a350bde31aa6a2d1a30f7523ce3a980cf0f822ee4509877513c228144fd8527187e1cec3cf841f11e61abc2288d4506ea28144be8e41118224f44ca9033068607e478187e51e721b44525806510fa21241ff83d907aa2a4c38a866a9a8b25f44fd89ab1a7626545138963068e3512479c0cf0f822ee43a98c3f13f61dd44f0841f1426281435289bf085a2ff45a9866f0e06440c4ca90d3075a23cc3dd50d394262304480893d1356319c8695103a07e43ea869c2f71d821dac59b8edf8a3a147c76f485f9272217c49250c5821a121a754c017003221ca2b4c0150ad10b1e1638ea896eb27ec50289d1137e2784687842d07f62dd430e90da91e7178447950c3978e26ea479c4d3187e27ec5028a13120223044df89e1085a3b044328b310cde147c47943258cde0c943b54f23a0de284a77dc775019d2f1e4fc89cd170e27725b4c9a91346267c8208b3096bf43a400c8b688ea7033c38d8b5f178e1d443a986db1462033c74881750eea1b1479185e10c16064c77d83af215e134c3c8890d141628044eb899b13ce2dec08583bea15f033c3ba818f0a8614fc23785810d5e073484bc35507a13c8e74887bb075e064c51e8efb8f22249a6b0c5cd1ac13b761d98d1f012935862ce815f17d3425c6094bc79ac2033c38d87c11d2239745e3806b16be385c5f48651147a3b743528efb211a11d429e4efb802a30c47118cc91a7621ca76ec0cf0f821c6c3578c1f05e21d7a609cedd0b392fa606787c11c2e1c6c7488e5d157616942e68dc51df6307c3528507218a3a443dd8397075e2fa46094edda012150a5e3c0cf0e362f1c35287c105e21d7c70b8c1f983e182c2854e1780e63c8a60fc71b0f76307c2068e16983b3b748614bcb94162e1c4eb4651893219425e3cb5f019e1abc6b086f317961f048ac8fb30e363a4472e87750d7a307414391370f76423404a85e109e6063c06480ff0eae34b431290c716f62f1a5e5c71b0f823a4472e8e9f0a0e01d403885df1796447424c90ae9ac3033c6b0837922b1430e5298b669dbb01c438d829d1a11358676e80ce982700543d84b5f96be430c51886df0b9a42646b08de71825430e0678b5f00d642641c39158a13301c48b34f2380ea4562775cd6100ed2d7e5af8d2f871228c2606c01500323e7404788db170e222a5afc0cf0e362d7c3e08d2f0d4a0bc43af8c0d00e628f42854e91876218343dd4d2f80d62d7c35791a514f13036861915896bf033c5af87bd18193276089804096bf033c0c98a4322b1033e067912f14292bf60798dee95b301441aa856f03150ab63848fc5055a1d0a548c7d7166d074e06a84a081f71b245a440d3a212150a067c0fb019e27ec07d80d303a6033c56c89f913fa1c143d185e12172166a1dfc62f077d0ff6555849122110efe53f84a10c89033e0678a0901a6285c38281d306f64522083c9e501af144c6a540cf81ae281486980d713260efc4b080d301f61aac354845103a6033c1fe87e3139e041c3d185e1204216742b38e90820f074c06b80d3019e03ec35586a908a2))) (q (q (ReplayFast.packedGroup 6 0x33c3df8b1c8927026c00e849302de168a606c59d054a2fd60c3807696eb034455f80ce9637450429e4abf8f7e2c6a522c4ad23411fce4c8862f13251cd604d80990e691ed63988cdc81a31ed4068908484b312dc2ce40d184b201bc3da80d10f6a096450984e92221034639a809901a245bc8478c128f6b03443f9869f04b2033c39987310e062914466890d1292282c4d889271306065471587750f561ed44f38d4505fa0cf41148a5d1dce19c41cc843117e5291655f80d10fe61a7c12c80cf0e661cc4381916f00de1dd45ba8bcb0cba028452286c109222fd41068215012601dc0b481930b392fd669691370f252dd6618808f0032005c7ce8015108222246648861006a0084633878f05ae38ac36682fd067a2e3c77387e8957f03443f9869f04b2033c39987310e061dd455f89e7119a24344a48a0b1362249c4c1819505fa08a419e8b8f065a349c3b2810b073223ba55fc0cf01a245bc12c87310e661fcc34f8abf1796197405086c109222dd410a8eea96eb1e4c2d28e0f2282167255fcc13186200546e28cc91b6e381c10a8e228fe703448b7806f0d622dd412082591df62afc8b780cf0e621ccc03786b116ea3bec22688eb0fe62f2c32e8207012605a45db859c97971b1471686b50f1e057c2d2859e96eb46043a9c2111b6d096612c8a1301a245bc03787530d6211d412c875313060cf4505822913620bf44a4890d119a275c77d8a5d13ce0e6c1cc8513065a042c3b588ef8c6a18dc3e884871c62154223ac29b08ea304a3a9c259019e01bc068916f04821a7c3a9850f1df611344778abf938a282c4f3842d143213fc4a4890d119a275c6b1810d0212042c535845d17960fb402585eb146a1f743378637148d23be14d859d11de304a12cc25920f2033c0688abf22de1e4c2d2859b0b3a3e3c2488b7501322fa632f8a5896eb197c3a54abf892e1aec71681931479296688b8473012923ce15082ce8fe7005c00a909e8ea7027424b828b0d861aec14386e3003e1444866877508950966068916f04b21bbc8b78bb71c1e16742cd85430aea057c0b48d1d0ea601dc25c848d0cba08340494753842a1fca23ac29b1c1e167423a846911dd0a6e2e68dc51c5a0a6c6db4259819e1d4c3ba80d100de45bc358850f089a23cc2d282591b8923ce42f90fb0b3a304c3ab814f032a23bc4ca9047067239bc47289a9135a267c4d1883d14f923be0af8e2d11de46346e4475381a245bc04d86ef976e304a145c497053d0966108801083fb30c40478019002e3e7400a88db10e60bf40a8c5131851034606781fd141628043a981fd136201bc50c86ab04821aa406781510e060bf42938a0b140218bc4a4890d119a114420f8daf1f8a19ac3ba89e7086210bc534822f01a20e6c5fa8b3f067e266c513896881a328044a4890d01a22f94365884307fe2e4a0a8c1fd14162804317815100de033c3dd841f20ba172437c88f3142507f6037828b019e01bc52c8abf03fa033c0378a59157e1ccc37787b502a21aac3c985a51f1e16742cd816902be06ac24886b9012601dc175912104b20f4255fc0cf00de29640a887bb075e0ec43774a5981362fa42d285c906e21cc4479c497120d06be0d781b9029521be61f877511e50b1e00a80171de221ca0a8c151019e0b1c5058a010ea718bc3ba90668ea3043459f42c780de0544145c0cf0eea0b1c503828b13f10b1e163862f23210b1e163874d194627745e189cc8e9b411454342c7934e26b48b089a08543124452c415182a20a8450941fd8e6a02640fe42a180de054482b41fda0c62f5c5f44151854201bc35486ab019e0b1c5058a010c5e107c0a8859b092216742a1853d0aea29e468e415194161dd44d88a190a4e11441208dc5051a1d343818733124e0654068c9e7140218bc335842f086236bc7e28949121a233417e8cb1045e29a451a8abf17ca147c0a8881f108603041ff80d103fa40ba3a6cdc513ce282c3a682a9032a371414f859709320a342e485a51362252448688cd1b8e233c0598a7913360ce43a88969011b0444046475185fa04243eb832d1d5e346c1168625090e17ac766474d9b8a249c3a4c2a922391be61d783b1124d0b1e06787ab058d1bbe00c8015002e21cc0108bc10b4a2fa2163c2c705972edc7c7859d056a057c248807705523722163cbb717d10a8616382a1187e3bec47942c780de0a8437c806b0136434460942a180de033c39884970542457448342a1892e033c39886ba80df033c03782cb21a6033c16382cb00de1a643a687510e920a8438d86d90ddd1d4603790af019d1bbe7b791af0d7a4544142839485970b1c0378a09019e0b2c8b786970c0e27942f089c30dde2e1c4ea46ef8d2e1a6418a8a10859701bc163916f019e437416581a722a21d4c74842cb8e4e1eec6b08a10834f1ca41d787ba80df0b1c34b80cf00de0a840d385e10c16183430382cb1a1e1a5c36c8b75190a3032165c0cf0c0e1a5c8b790890dde1bec6e288f71ea2150a150c6eb0595069e163806f0542033c34b8699034e1d443a68749a1121bb43a48bdd0f7634e46d64751819e0b1c03787270e9a0eb43dd474d8ea242220d3c71b0db23dbc8d786bd081a0a143ba83951f3a00540478861006a222c437884111b610b4114833d0a26358c59881a7169a19c43b386371dce336c26d8bf2872b) (ReplayFast.packedGroup 6 0x11ac3b14f4d8af20912794c9ab01a203ac3b68df30f920bc4167859b0b3a2c5c5ea8655030e1bea57fcaff1909394610983511d09321636c86550cae42047284c238e061d125e8c6d90caa195c8408215041a30ca57fc6d90caa195c8408211040e30ca49bd08110eb0b2435bc0a10d811396593847707ce1394227434186823ca2075c76d0d6e03ac4a346b781d61dc435b8b808f0f35143d146b781d6365435acaff1b99184643a89cc82a30a9403b40eb81d61ce40a8835706b23d443b890050c2216ec35b415181d61dc439c81511352282c4e789f92286264c4ef82f70a263c1a0a8c0d10f921e2c07587390b3a166c3ab8937218e1ad42bc8c8d0f0e05444eb46b58d6a108249bc79308411e1e2dd89d9200a0bc41e88753872e2b2a35ac5bb200a27441788491092e142c3b186b50ec11ce63e480d10b3629e424884b9096612243ac876305861ce22bec85d130903ae3e480ea88432804317906681d71694075834d06ae0d643b886b681d7034407582f1059f0b3c0b7c4c50af903ae068877101d616940b78f510ea632120b7c0d101d60e242ef84c5096e12f42d187590ec60b0c39c809b201205bc00d842081d7034407582f1032628c42ef857d897a1d8a075c77101a203ac2d2857d0ea60d6435b46118c22279a3a9c78b0af21ade8028df32082261c59789548c231d5c0a8c151140115f607580d100ae15f41ac90be8afb290c3c5857d0326177c5e88ff7096e1c7c2d186b7030633140a140eb81a2290c1a687710f1624dc075857900a60e2451885df17a23ecc284844f08f503ae3b8834d0b4a015c2be8a7900e61b7425b8bd10592168c35b81830286032c0758b6d1bf2279a0c2d027167903ae3c989d681a30344075822706c2172c3c3853f0b3a14f40c2806b0dce4552113c0d10eda03ac06882270ee21a5434e869b20fe1df43a98e4e844f03443b8822701a23dbc35386a318461d5c3088f4c9f83269c66e8a029e9b281c4e989fd0c5e3d327b7c22701d6034460490429ea337cc4d44f4d9b9e278a77dc62f1a953bc64e38de114bd308e4d48a0d1612277a308c6111406408c5cb46118c2227a44e389d9129f10b44a746118e0a36c44d18bfd133d089e1c580eb984603ac4d48a0d073a089c068877120bd03ae068876d01a21dc406886110d3a1a6c075822720fd18460688771044e03ac06886110d4e1db482946119846089c3088a191402271451089e71ddf10b45734611844e36543088a03181e11b2308cca30c213bae41b82d88c23184450d4dad802a21ca6c3d1331435351650c87051441303e4fe870514052e4604d90ba8f071314380420993b227a40a2cb3512d503ae068834d041245bc07580d10f0205148254209841203ac06886a7044e1e0c87b806b08160aa4380478381a21e0481f853c841303443b682088d5b011404b8c0e841303ac11382090d591cde2368a028d5b28544fd905b1721082611386ad01a2082403584110e020a9c3c18eb08413089c6a280d10d5a15cc513853d0a82014c2e48dc501de1e0c1048eb1053a138c7a686c108f2125c2274209854e08247a68e6681d7308c075464f802e402a075c0eb044e4462075c0d10ee236b411380d10d3a1a6c02b916f0f061e046c381450c9e19741068c33092e124439b8077013202540c680eb02c62f6c08c80c88e6f1cdc3a54ee7935a3aa658489e29c630fec4e34dad9a8a36b26cacd95136536b66d6822701a21db45c0ca1917022882703c0151d5137366e68a029b5b36b40688e071c2f1db45014e07844e36b4068876d1b9b286c8b089d89b5b089c57f8d95a18226b257fcaff19bb408c5ef4aff8f3e3ae4308d01d17bd089e068876d044e28343b890212161089e068876d0d421a8c34a8227138e1dc44f4842d19f1089e06882271b2a26c2136c0f506a615dc308422781a2089c3b8876d0d461a5413689a712f227746f98cdd12be0e748a7426d81a21a843b8826d15fe267a136c62f01a21a8c13689a3085a366e5a6896e84db0344113876d0d4637cc66e8b0912ea09b44ad4cdd81ea15dc6cd8f8a978f0784021422781a21a845e38d45044e2d4e4d189a119ba267a113c6a1044e2bfe4388bde844f18bc3518aff16a6319c7608cd7044e35865848974844f18bc8cd8227169a10b4215892d149935163b880d0978f034434a86a1137635148118bc69a8b03442a38dcc84db0e7419d826c99bb17b45c34c85990a2782654c39d1341321661f89bf085a2d344be4c238eda03425bac5cb18d91d4e37a90e68e6b1cd47484475866a2662068c0d108ea284235bc59b1952168a23acb75019e3e8c0688b7522de033c66e8f8f147a16742cd849108ea1ccc8a8816902be321223ac06f0d6e1ac40688a1d16ea45bc23a89d50b76332235bc0cf19ba166c248859d147a3e3c0688b7522de1adc399915102be1d4c03b46b78922308c71686b702be058c8a888d9075e09e2687c3351509337606885a519931e4c50e4c8591b201dc1058db696eb034450880cf157e2dd20e9c0dd03a5308e6e48a5922a12dd606889ff00de285c6518a1c90df308c50e40d1819e03447d1886e9637172c609486f81a20e2c0378b750d52033c64290f90b3a2c6c4374c8596ea034406785a50b963214362877521b630fc4ca802b13f624f448089d113c23bbc3234c8581a2)) (q (ReplayFast.packedGroup 6 0x2db20a2c76d028913965bc8968828b2c7c0a284e520c6089c4478b8089cb1dec1bd80d6828b1db458f8c09044e2e042dd8cbd133a429c4a784e5028932f62dd8513197a264c4fc8cc785ea3c1a65eccb513fa24ac4cb44e5997a250c2724b1f8ef6035c1ba8eff163e1dec06b8c8513a2284c34a8102990b1a542068cc70db23d346428edd1ebd3d363e4869505e23d4459287629dff1db477f8f29942a421c5b24eff8eda1dec06b824984923d7a74bca6f072a3e725e8ca631d2d29be453801720ca2f42113c227139d0a8615080768f071c043c18a6e9dbb1bb463e46fd80e601c437e4e6580e2085453b4e61952a235a124c6e309220b243478bbb212a09242d1816d2055373634e8e5099971a6c6654dad8cba01ac32b4da19bc610d267ec4d30c4a13447ba871499ab10bc8bf4cc78d2a384a62ec1e1047d2d9e3668da0968f071c31344e58d4e01442bc8b4709c90ed61da8bd087670ecc5e88e07114f2d9c0b688a697a305ac8b4839487670ecc83283b5003236b21cac0990c1a0e545e1c49902712d9e39982831dba12643614aff8f4e1e8c1cb87031a3d1d2e0e9830a8de30bd46e746b583b62772308c10d19f9089e30889d8820f18bc54340d781ae041c50f89af201a2f7a083c0d713ca26bc0838fa314121ad450886f1142e28744ea874b0bc2089c08148778692356a3a5c909128a232431b86350a26154c0858a471cf51bc63e0871b081a3a4457f91508d6b27545e189ae820f282417e89ff0c5e3bfa075c39114a61bc45b340d781ae21dc62e8e6101ae041c43b8c5d01d61784317876d0d6a28045098bd10f0d1ad606b8877020e33543b6862f0d6a268c6e689a68d6b1db40758cf718ba33d435a8dcd218e27843c786c5198e1a3c3a58a2d0d7a12440508e649b9b03ac2f08dcd1ede40626e6ccf70d363dbc50a8d178fce29e266ac0d710ee041c6fc862f13a227345e8c6d90d2a19545e88c27882629e2083c0eb130e2634083876d133a307e6fb8b6490ef03ac2f088770eda2d4e8588a0c90ef307c3b6887716a644644d14b5387161db443b80eb0bc21e1c3b680eb0bc2345c3b680eb10ee17845a98f2902061a6c80c8b970e992d4e5848dcc90ef1db407588771366268c82085e116a6440c83d487781d61db42f08d1717861db44ec80eb0bc221da60fc0eb0bc2261c08389970eda2e5c4ce41078eda37cc3518cac81af035c50489d5211e041c31789ff1422307c80586e10de6331c85c868e983f27fc7d1900a95ff1ccc3e082e90db2309c60f410781ae041a058c0b10f15035e84780d718ba39842f083070c5e1db462e8cd51366269c4d587a30e0a26b434a8afe99ab1db43178cd51e9a17846fc87878f0e288266ac307223e1a8466a511f8bc20c1c861869519ab37cc656c7c906ae0bc466a861b037a32b2888c0a10d79317658f8c09187d2da63b08c5d0eb5035e5b489cf13be035c4d44b69a11e17845b4876d222227a45cb89e2a2231db45b49111223326b465a89b2a223035c3b68b691e9b17844e98b9713b12da62f08f4d134626845bc895516d2440e1ac857911293d36379876d1e9a035c12bc25713cd43e652d896a9e9b3d344e450e7802a00648734cbd8af201443538d210c3606ec0d88cbca1db005400c80171115439e00b88daa1bb12fc28650db8a3a1daa869cdc902be38b2860c2eb0422235285fc41300ed2d1e23f8b470901423e07589d51412089c85f862f13fe2844805878d0dc2423c89f8654a08f291c40a8843208e129c27f8400a17f03ac083c9d5020e26ba574c50915d142f606e85bd0a5d42ee69f909f14963614857c0dd0a5d427e36581fb14fd423e50e893713fd23be3b288eea1130144844505f8f3e417a239c16908e50dae370836a9ff30cac086810b1ff1020e26d808296d7134c5b54c1f881a307a844c575223d114e01e845298eb3d8463a46ad807e1ab2239c7b508e50b6e05382da9aaf08a46ab4789860e1e22115c63704550b1e00c82c6a067182c819507f8a7645527f0c01f1fc12bf62e68afc9dbb1ccc76e4ea185d63a8282ec63721d9416e17b83669b2713146c941a78f82069a82bc5cb0a790a2604e82889e930f947a44eb585523ad2829ca4b166e28bc1158a46a09704345bd48d586aa2352823c513165e189431685ef0391215e42b8400a0871b8432b422b8e1208ac336502f8f46198c6e7440d8db210321dfcd3f1eee367c1df500b9bf228727d9c0b719d524de3708655126e195a54ec6e1153a195a075c0eb18123eca272c5790b3624ec2724f0d88463c32804d04513c6259480e8a5aa00b085432b494f93b2286c50189e9141a253c4e34fb39f661db488c4cab8ec632ac2854fb38de603aa44bc953112e2672075c77101d51ce6742821304cb09a413282e5047d03ae3b680eb0e722e065c08a0a8e731db4075873913be278c4f48705231d1ce639c80eb1edd3ca63b689d91e5227225a8c51f16a13a161068e849e532c244d047398eda1e5a075c0d101d63ca43b6873907121bec2ef84c10ca93d5e7ab89509e533ca44d889e70eda42f2794cf290eda3ecc4d18f6f13653ece7d990c70f253ece3b68b090f2d3dbe2f6912b16c90d6e2bc835a9e9b2c244ec4f2981d603443b68f2915ff1b6432a8aff1e9a3d446f989551342446c8208b2f130d3d463e4849505e2) (ReplayFast.packedGroup 6 0x182c2f090fb07d6339472b842f1cb2445c44580b301de291c29f86370b020d2c18d8c8503d219244dd4e59898629e272bc9b7138222a442f85570aa239dc3b2851d0e0e36923dbc5e10c0e1db45f182ab027e229c6988df50e6611343b987b721f616946e285930f1e09dc36286be8f6f37d442f83eb0f6e22c447889e31b12319c27f8e6d0c56116422f8a4b08561f7c5178d550336012c120915897df16941f590fa889b181c5f1860d0c16178409f8bef1a621134847801521da005c7ce89271b12319c4308841006a00846358b3110ca395c73e444d827e1ccc155860717c62fbc698860d0c1617843b9858510be37d422688a9138226244cf8e7b18ce0bdc3c98791101a16943628651222e222c05986bd155f09ac89c48eb9e560d9a226c5e10c0e2f8c09f8bef1a620aac6fa877311ca2edc22648e590be37d447283eb0f6e22c447889e3131a362463384ff1cda18ac22c8a4b085628bc0cd81972091113609f87730c0e182c22688eb0bc21db45f18bef1a620aac6fa87330c1a1e443629117155d239645288e5134626b46c4842d18d639dc59888651b66395e27f87070eca147c3158e6d0332414a6fac90d138a279c50c8e7d085a31ac6d984ff0e0e117431581990246091a5f7c60d0c16181c2f088a7211e005487680171f3a00d4010842d18d6042427f810d1cee1c1c3848db31cb12f8e3b686070ee6183430585e1027e149c4de89df140e023c5c684ff0556229c39985a51a6226a45058c670b7e39b4432862b17c643ec1f58459085207740cd8199032e154c3b4836497c722f449c87e9108e282c4c982f70f221b14363840308b21af4214826b03ba066c1b14b179bce106c35f84bb162d2f7610f8ae096e70a643ae4aaf955e025258bc2bd0eb92abe5f18542951b1c1c6fa47b790be2a341e0c42d18d6219459884591cee02f4086876509a23e6a176c2ed041e09a20dac5cb1425060e2798b72827f42ac3ba87730eda1edc0378aaf027e16742cd8bdd0f82031c0c1907f17aa44c458b853f07820bc41e2858100ae050a0c1c13f0b3a1db487d8141828206d460941418f8244842ce87bb0e4e060c60985430a7a057c68e81411cad2f763db8aaf027e16742cd8a6302d6420c3e083ad17ba1eea105c20b0cad2f7639390e08f6f1dd43b987b70ee604fc2cd859d155e3fb45ee80d120da304c0af8b8897bb298c0b2816b2106223400b84891e892abe09f859b013a2f5404c8c13027e166c04e8bd50eda0ebc0d3859d0ee62f740b2827520d62e2435882e506ee2abc4468bef206941ae09f81a720da3fb63df8b749d770b8c853413f827e1dcc3b6806f0c1a182c83588118e521f041748b68827f178409f85a50b961e4c88c413f8c0e1dcc09f87b787d6204215fc34f1ab504fe3b686071fda0afc87d85430a7a160409f814101e61eb43db8e579d760f4215fce570eda284415f84171fde05947a242bf8eda1dcc30387b70f5a150c29e858101d2050409f860b089a18341e882bf2163005c85842bfa1f6447c15e82bf03ce07a40368994a23f150c29e858101d244fc04a4fed9cae1eb47f64e57a0da395c698c7bf1a61395e2f0911f0eda1dcc61f86070f5a453c1f58e572191453e87d8a112293265417a914186723eaa835d08f20d544fe1f4848d1ebd44de500899b1e06260a897ca1713fe2f0450e512b8c9a01aa890c7bd1771447e2d285cb223d35364ff8981135e35344cc511fa0c61e3c88cca19171a2712858d08f11192f8e5f1853ca14f142c3ae50958a6e0322768ced10491423e305860d00310e561ca88a71c46379630587311bc941ee00a8019007d0e5604d839485bf09dc16f82d0a0cb03a42a04bc985fa04241148bc8a083379c361400f801e415a815d09b085a1d945a24a7594ea35c410b80750831406624c8adaa0171cbc36144938b46166c0c484929eeb2774622895e9edf27a44ce8c4512d53d4613e86df0d792f760b68bdd14c519ee33d875c97bb461c5ee4f4d8ede05127a1c2f513213bfe4e689dd1406408c6bd4eb3965e25a2663ca211a8a1e9265ec28318f509fe759859c84eb298c13f8275155e0252656c9a7135226cc4d68eb91361321653c838709221b8c6194bc384fa38b43604bab80aa09a25c4cb1f0caa2e0625c80768d6b1ad44ef4b4385ea3d0a597c96112ca3ae44af4b1f8cb60a9c32a4acd959a05ac764916901252b3604c809b178524ae4c9899d13362eac4c848979182240449e8a4c8ceb22e447c8935149913965668a02859f1744556424988fe11f425d850c83b71a741a88738828b1dc40a24185898e3cca0a2c76d028a1dec06b818506ea26320c2c14513c205140ed89df030a277431789c90ef6035c17a82cf12ea07e419a852a83b705140c289dd13d2277c0ed8c0913c106163bd80d706ea05143bd80d7030a32144f04185849227820a2cb810eda2c7c0a286f3030a1392167c6f30f920bc43518cad059e19d2272c9cf132627e450591430a26331a0c2c145163e1dec06b81850242262c4e68973066a0bd4272910316851396317909b136906162898145163e1bcc0c285bb09ca225c2f6899d1de22cbc881896a912f2e1c31785131256440c5c48896925724ac4c444e5940617b45bc895f2206430a0c2c513204e13948818184828b05145c0c77b06ea035a4a7c2272286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282a206c43d07d1057e0af8d3120d9100e09f83158a7a150c2ba8f5885ab1aac029847a841701cc208837e82bf0dd47af813f0822452209fc13f02be1c6c3b983150dde034410586d9081a2c9435e82bd8cae1d7415e80a084171db416a813f062a057c60e8a1d0e36082c5db849284171db416a813f062a057c38d86ef0ee6034410585cd1b8a172451890331d764542105c13f062a1bbc201415f8eda0b5437789af0ee60c54068813f089611640af85cd1b8a38b432b81e9042a08444cc8d0f1301057e7c7859b0b3a12440af816900ee38b410588d888b31db416a84590b4a172c89744598ee61db416a8a0913fe112c4e1877513ca11643818bfc88b304fc16a83151f1e1db42ce816911b2166c248815f00ee09ec527444b827e112c51e873105163712225c13f08961db416a89c3142e13fc3b98a0922a21dd44f2842d08b217346e286039c5a447222cc3150dde1db416a89c3196e304a225c7730eda0b544ff8a170dde0c54068813f151a21bc20143f9940e328c4fc42d5862a04fc3b9876d05aa1c6c03783f908b2180c22586d9081a384c73287e70cae1af486f911514b2028222cc13f05aa1c6c3b9876d00de0fe422c83150896180e04d84930b9a37142e48a310a162dcc35e44939f1e166c2ce849102be28c46e444598db2103459286570d7a1d7405082e711cd112e09f82d520660b541fc87730eda01bc09f83150e36100c2e685c91462142c3e0875888073e3c87b8c1287f304fc18a871b07e33d448d442e1842a36da16ac77508061db409f831509261dcc06882e108960fe4301819510be0b541f888a9138223a44db899f1cf60bf422c89bb0a22255c1a58e8519091446084833f1d5e2fb222cc6c717262fbc5e043f18a2211641f583f10cb5116642f87ab13c6231480a83c1170611623d5c85f0f561fe454484ff1cf61164216842b17ca1c241cc874122b21b1476347ab9822268a288c85f0a22278c48288c5135a40544fe8ae10c5e0bf479c8229045a1dac61d8ecf16a23be2288c7f9151213fc73d851113ba1b1c3a082ad0e0e2f92288c4ff0ff210b422c83eb21f616945c685eb17ca1c24117867085ab1db43b9813f062a0b84201849308960fe4301819501a226f450389df09fe319c73685111a2e2f2c3818ec70e821d147ef897b0d9a10a416a81dc8a2327e45e085a50a21180e0688f9d21da005400b808f003210b401084ff08b20fac60985a51b8a1e3c58f82c687f31db409f83150806124c3b980d10c06112c1708a0b124e23344a4890d138a279c50c819509fe10b458d8a6b08ba1c0c383870907d62fcc5f290fb0fc216946e2829b0c5a0a34500862f07f22d3459b81c70095180e2e58a9d0a233e3c87b90fa8927100c18a8b61027d100e3ba86ef0f561dcc18a80d105c204fc3cf844b09261c0c2888811163623940ca870301a2149c2c28b7510be100c4f18793202a2ff473e879113fa1874587440398ce13fc7368a890e8239ec36386cd10ce292c40b840309fe1d043628fdf0cae10b421581e9131a180c542862b068a0722201c9dd085a33542014b758e06268c4d6842d17fa13fc22c89a707d62f2c32a4b1b938a279c50c842d17fa13fc7ef8a0090231dcc18a86ef0f56034440845118e06034404790ed002a005c00c89271f3a008421684ff0e823f7c16344938dde112c3d58773062a0344170813f09260b2c068881110be1d5c4cd88cd138a279c50c89b114d610b41f583391f56169414d8b8d140217ac3178f3915c1124e4938e230f2201b43628d83058d112e18a813f0ee628f424b84930b92112c28890cc9023281c40889928f571dcc18a80d1027e172c5ba859d1f1e166c546849102be1b9c3d58dc88ddf0c548d8813e85c30c5409f87730132229c39980d10eea1bbc54683af163616946e2911d0d8a0b843c789c485c302640688a8d17ba1e3c1704bdd8f1e282a58dc315027e1ccc4538099013a3e3c2cd859d1826124472c8a58911717bc5f246ef85560c543b9885f1fda1bbc44588a91382271447489b70bde17ac792488b862a04fc39983af1fda1dcc44588a705c22edc09f87330132027418a8f8f0b3616742488be885c302644f38a6b085a0fac6098dc505360b8413b8a0117ba0b42377c315027e3fb44458773114e03441558df50dde23964e08989133e22043c88a850d8a1b1c0f4865713751bbe155888b062a3fb46fa813f114e02643b988e50ddd2a362e58b1b1f1e43dc20b8c0d2085222e3b98315027e229c0688a0713263fb4408ca0b0f2201b436286c703d2195c4fc43158c161dcc3b683151892222c50b806f1021222e3b68315138613fc3b98a09027e312445389af0c0e279421687b7143a251446485e10a4e116444583eb133236a487d488b85ee113427f87930b8216fc216840388b239b43c887e90d8e211c201444d8c6a436a18ac13f0eda181c3b9860d0c161784226871b00de1f044088b69211e00548768017011e3e741788861108210b48d383c104520fac57083151c0d1ede3df84ca889b181c3b9860d0c1617845f1885f089a423c00a90ed002e3e7473e8841004210b46358b3110ca2a32226c6070ee62f8c42f844d0bc204fc15588a71a6237d43db88a9138239ec44585a51b8a164c3c786c51a49222e30389b711d222a409f88a71a621ccc3b687730c1a) (q (ReplayFast.packedGroup 6 0x9dc88e823b05460ebc168429b914e0a6a101cfed036b04641f5813f082a057c30580f90c1a005445381b50eda181c101877321160fe410585e109a61ccc00d8757075e0b2c5c982c70d8a37142c98d24859727f445c88f91322257c50089dd1eea180c73d42c787d610541fc8b930c5e107c1638339132e1b1c4cd42c787d610545c9862f0c920a5c0f4919b154a082c26982ab08a21c040fc82c705ca0b2c10f885f102219b433784b103461b1c26c8b6b12c90b2e208840705be0b44131910d08e10b1e4c186c712fd082e4d689b1186e269a101c13f02be182c07c860d002a1ccc3e68ed681f3057c10580f91bca1e0a07cc76d027e046420a820b0ee6104420383eb02be0b1c18a83b501260e54038908b059603e43ba82028597057c09f8119080e0c5404982c7076a082c3b9876d0eea0dfa101c411072a0a340688195082a0fac1fc82cb0e061acc10f803b10de236422c85a5040611c6238853e88b300ec3ab8d15152e08a44ba891912a211644bf4203840614da359c7571f8a20444fe88b9126a23e435b453785d6098a1cac6b322290dfe068841508220fac2ba8afd1da201dc0288d4d07f20b2c381837f019637bc2d282d585aa18bc324879321e50dfe3ab91291a5a1d5c317830d22ad0b2e6e386c517260b2c5004315858e04fc08c84150ee6101c1f5815f2166005c140873306fe293a163cfed0417057c08c83eb027e10542038773036a183430582c70e66025488b86c507f22e4c44e41198e92172453c811883cf28045728a0a82330c543a4811902be1dcc2e58dc503ce0a6c0688b1f0eea04fc0af83150e921dcc0f3801d0416172c08c829b01a20e544338a62872b14dc68e85a3092e24ec1ca48678eda057c18a87490ee604fc0f3820b0b96046414d8dc5051a1694381873110ce005401e8195136d298e3b6815f062a1d243b9813f03ce082c2e581190536371414685a50f5606540b48cc914b302cc42f803b11ca0fe406480ff0f2619a450c88cd1292279c3838ecc8f57057c1458014853737941da8014841715d483241e7862a1d243b98dc50536034458f874902be0c541058fcd027e159c14d87830eda1dcc08c85cb1b8a0a342d287ab032a079c3818867007a26de66488e587f223663c9886f8eae28644668949140226c44f38969133614446d783451521219e1fc866b0c5e0b563c98a0083cf1db43a485a50b960c5408c829b02be1e0c3d587730b9214346e2813f2376113c04982d504f6080c0f3821f1992217e3c9881193ce25a44cd834520591eae00b8927003242d4703429ba1ae1d22105c3150e9204640af87730b9617246e2813f0eda15d42a0820b01a230143c1877505351e0e04d849715b50a6e06880cb0a1a3e1423b80510846113c24c829f0e0635343ab83f915ca44a2105c15f027e379453783b5041504660af87730b92371409f809d0132229c399850d01a20a6c3c187ab003a1dd414f8119089e165c84a84768f57057c04e8099114e1e0c13b8733027e1db480c8fcd012a159c88b844f05460b541d790348f07034409f85750a8211dc07490190eea113a3a4c31502be166c2488a79062a08f409f46b792be277422cc5111cf50e562278476862b057c1ca83150b2611646e285cd053638b46db87330d6d11660da831502be1164163c60d0c16249c163879088b31ccc3e64315872a181c0af813f0ee60c5483090990892150c8848499092224ec22c807705c21834305815f027e1db416a874900d2005c83d8ea08e93025413b90748e031d5c4cb88e112a6261c4cd898d1cf62984301c39b0a210dfe0398071120e1c0424c9124862b0e54306860b027e1db429e8575062a31246188e231022221a18ac3950a8644240af8491027e0dfc18a80ed0c0601da395c69f1ed90dfe0af8733072a150c8848491093204fc0da860d0c160dfc076874900ed1bbe19c8b3886ff14f42ba85431a3a0dfc04a80710f06445a1cac1b50c1a182c30385e102be1db44538a6f1892423c49380151f3a008443088410ee60e542d285cd1b8a164c5e18bc107650e560af88a7011e29bc09f86ef072a4184355833f110d1bbe0af88a7011e04fc19c86ab8a7a150c2ba80cb110e296c6348f350a3e0f7c4858431038a28d20dac7b702bf04fc0af84150d561bba0afc6ef036a1cac0af90990ee603445c48b1f1b8a166a377c7ab027e1bbc20a906c8ddf1cac09f86ef047a37140da87f901a22c7a3fcc685163d1bbe377813f0e5608f21bec355193508f687788fa836b06d489d872b047a06d409f84150b3616742a1837d0bb612e45e88275841a197211ec1b5047a458c09f423d836a44ec39581b50ee60df42ce816b0b3624ec2a1813f1cd2289c3b685db0912414416a8bd1002e08cc102827503cd082e00c86ac836b1cac105813f082a1fe46e281b50d8a08f20dac13f0e56082c20a87f917ae06d23fcc59d14c605941bf420b8416172c83185a50f1e06d4105c72b0b3a0594531813f06fe0fac3b990cb027e298c1058f328e571db450890ab027e057c20a86071c1e150c2ba87f92132217c884877317121a7c68a89e1135628144b1872b12f9217e1ba87f890230bdc1a28faa8ff3057c09f841522911eae7d1815f8eda28440af86ef8b964342355d0a507d6104472790c888b30f9c680444b895a129c31243f987f2) (ReplayFast.packedGroup 6 0x3c1a14dc29b0ee609e404681411bf20a8e2a38421128d0a6e075808d139a069c0468141190109fe37d86ed02ca09fa13cc08d0282229c842427794ee084403b41978bde230a0a0cfa30ee603ac0a08197157e283a0cbc773032e0dec55f838b187e144c2a3808d01ae3a0c56082ab127a26ac4fd8a05132a42ec5498a2f021a0e6c59f41418e5201bc0a0420b8bde1f6c517884910ae2dc430e8d651b09080e289893d141e27ec4ca85ef217628ba0a0c7bd02820b043ad82cf18d9073e49d8fd4832f2afc09f41418e521ef43dd40eb811a0504306860b032e005c84780150c0e3e7404685e10ee603ac4938889011e02348738017002a01144308841006a00fc07c802100de144c5c3852d21da0fac6c8847a81f3144c5c6852d1bc6112c5b68b7b1af6296c70e8627021a10c40be824701f208ac62640eb832e182c3068773011e31243c6808d0c16183487386071f3a005c847801510c2210401a85130bc2073c01080eb1c460ce417a90bd16f6042c7d183bf1c0d073e046860b0c1a439c3038f9d002e423c00a8861108200d428985e116f635ec7d1838b1c0e388c85e80f9821610c4217810d146a144c3178d3f01f21c247e24197811a05040e788a70c0e02343b98abf0e660aac2f0820b1346431c4f381970406278a0cbc2fd11e222c4633878f1cda189431386c51a361af41cd819704d60da2105c20b039e229c3b98abf0bc20aac139815f8b76144c6338b6d1af62dec74186250c4e13340af42739292282c46689b105fa08ee289876b0c6e35ec3088b7a8417073c4538607011a1dcc55f82ab0bc222b449488ed1392273c4eb89a1041608760f889d2841702340e78abf13ae1dcc39982038f820ba4037865f0eb507c617e8c671cda39ec0f8843117ca04341cd85531dbe0cc20f8c55718d2043443f8d1b1c31073e04681410c0e27843b9808d0bc2073c37987290f820ba4037876109e63c8c31241cf8ee6023415585e1027e073c4808a051e462db45bd8d7b0c4e047c21881991fb1073e50787730bc20aac09f8fa316f6134c6bd85131d062b0461f8a0513f62a4c69f80f90b7a2e2c5b6415f8332047c12341418ee6051209fc08d13a103e6217810d0216414c24386cb03e2191a046c08d01f21c6c09f876d036a05042e68dc514621f040e74141827e023407c8ff514f203e451e876d02be0504046871b092644844938017027e06d46ec8ce11f1e1f043dd83970f62197c7c1415f8282069c04641418eda04fc04681b501f21c6c2f086070c1618343e081411892423c00a80171f3a2104430815f0b9a371451881cf85de1d6a0afc08d0eda04fc0da81410e3637640478ff502be388c8308887067e296c63487690a3a147c218890b14c228d41cd8d391861057e046876d027e06d46ec808f0f82057c1f584151c0e18bc5c986490d8a07e47c191a682bf0ce46ec808f0d5604fa0a0c08d0f8204fc7fa871b05d205043b085cd031e150c235853e828328c403b82e30eb503e609f814101f2050481f815f011a1f0409f8141144e1dd40d3876d036a166c1ba82030e4229e428484b920a21d8c23d82f100a505060af876d027e02340da91210282105420881a70f82073c10e859b0b4616942e68dc505de2c5487481950f5e3a447db8703187e1dd4105421d8f8242b45ea8507162a1d6417786fe839f02343e081a7075a1eec8988727043905a60288f4a8283057c3b6813f011a06d48908169039e080c38187210e4e05042d285cd1b8a17245af8775163e065461f820b8eae1e4c46689491402279c5058fc5045e08b43b5851f090e079a0a0c08d02821672101c08d0f8204fc7488c130b9a37142e482ef162a2d7a0e7c15f027e435c11e4169811a069c0afc15f011a05a4305860d002a371417185a5027e1ca42f0876d036a1eb45de41b58d1601ba0afc08d0c1618340b48015027e057c2088fef02c601dc17181b51aa61ca48a6846b08de1eb43b0415f811a182c3068169002a1ca43b6815f011a182c3068169002a1ca400e876d036a1dcc3e082e900de330424e80d2836b0074046813f152a127428484b9211905a609f81b5082229e40b441b58c1a182c8588169207e05a484c860d027e289c0e7808d0a861f0417483af062e0f420b4c60d0c16428409f8169080e10543b6808d22421ca404a81b50b4a371417182730ee61f041d7827900de30fc3ad86c50f1e44da0dac08d0e5205a46a9813f08221054890876d0ee61f04174806f0ec21d6c23586ff06ee45320b4c60d0c1642c404687290eda100c0afcdc505c61dcc03787c11d6a1d6a08cc91d1d0e2462046c13f0232023407cc41114f102363ba820b0eda04640da877307d604fc20a820302be03e414d908b01a2104404687030e6200540ca8169072a167414685a50a6a3b4411d805110be00ec472423b85aa0fe2046c20b040604640da80f902be023411d8ce10f56371211dc76d02320fac09f8415036a1dcc0af80f90536422c208819502d20e542ce828d0b4a14ec52c408d827e104457e8ed700ee04fc208841502be0a2c48380150b2e0232105c76d02320fac09f8415040606d43b9815f01f20a6c84584110eae08ec1fc820b04ee1b145c98935059509de239911d222908ee09f811902be1ccc2088203036a0274286877301f20a6c068801b0aea2bf47c2807700a2))) (q (ReplayFast.packedGroup 6 0x19c6ea901d09ca28321adcc970b4e27d214dc05104ab11fc23e84bb14f1069e35a89e8826f0d54028813704ce0f341e58ccd14e215bc0d3877900a20d5409b82670796050c1728d5b071629e418d820505a60bc41dd83cd199a2f8453881a704aa252c2b7811b003a11cc6808dfe84ab15bc07f811103761de4020806f0f763fa41f183e70bae1c0c2118465098e1b140f38c970e86035c6b189e2834f0d54028813704ce0f2c538856f02862f84172831b040a29e41c581a7129604442108040834f1104281867f08f61cb4682413786aa0c6c102837514f20e2c6ad805104aa04dc1ad8a71034e1dcc11b86790cfa3fa42388459076e01a41e885030f9611ec2618d18834f0d5418d8205034e026411f413786aa0c6c12a820514f201440e583bd079e333409b81490ade0a6c11f809d059a1de403786150f750a6e028835514f20c6c102825503960f3c09b81490ade42241c58d5b199a0dd43b982370cf219f4235806919820a6c28184f10bc21e9c1ce808c826f014409b8371046e19f4034850308fd0dc611f809d059a33041248563089e007408d41a786aa0e1c1ba80ad07120e2c028835b17c2050c538855d0ef208fc037809d059a185452781a71426325c1b8447386aa11641c383750716356c02882f105ca0f341e58015199a2f840a18a710a06157423d829b07d6130c619900088e30d540288041178e32841e5826688d70d54028869316b211ac46b843d1fd229e2235c3550d26356c501805108b20e2c53c8a2108d608dc7de8503088211fc23d85750ade0fac76d446b94421a4c7f8826714360b4c17286c70e863ef43818ddc88b304440e58ca0884310f47f4441f868a0bec43444038d0a19521fccb71183218941f58f0c87a7105447b43bf8d360cc62b98c04831b03dc1a98577031a053218ac76521350b8e28a89f685bf1a9c72842d18ed20c0417f8555032e121a167c8f512623c92165c21f0cfd0b1e6f0819713d10afe0cd8e0085470e943a8428b8d0e0afa12bc04708bd08764ec8e311405082e00c864e8407056c67541fd92aa2d0c4c3409f8d9a027a0a0c51306723ddc7248d3f05be065c526413f8396425a037c76d0eea01ba06bc9d713a62f044e6408d935a269c4d8911b178101be046813f00de1dcc06b40eb8e9614b2037c1fd00de03ac0a0813f0e62125c14586c30f06006c14341fd811a080c12b808d00de04fc10181fd041603ac0a08773043a1dcc068810284e739b42e28792841703ac0a0877301a2023410e82c70c76249c37c813b05a2082c38187e704e5082e16f89b105fa23344a48cd504163fe2139c0d1058e286416f819513620bf448688cd129218ec38482cf04e628bc07f81090a9e0b2c4b4866f039629a40df83d321a5082e50c8cd505be26c448688cd12920e6453e820b04e50876456892911da27244eb89a121ce273c0ca83b10276274c73d821d0e0e31da10ec2fd196233545a882e3148e08bc1cc810b066107f6046813f02821dcc10e83b103f90876046806f027e080c3b980eb0276251c10e90c713ce268c16a89dc843b1dcc10180eb00de04fc09d821d1bf20a8a16ac62f17821d32151c08d027e080c15142a18e123d1a09dc7c1027508760a0808d115a24a447689c913ae268487389cf139a0bf40ca862f0ed6319c150866f0cda15342a4870306623a441cc87c104390a8628f851d045e08b451a8b51090e17ac76788150cd60724268862a8473079411c4203957e01ba09fc06f028203ac046813f04063a5c39884971476168c52181650541080e1d6806f04061ed475a8a3c840704fc0758ec900de2b3404681410ee6439c4938019002e023c420803511120b54381871b0042335465882030c760c541d9c3751c450b5663d827d11e63dea101c08d21ce249c8b083b2827f03ac0378383232901be4f0877301d601bc0688203027e144c509810305a90ed662e88d485ab30fc679876a84ff27445078a1302060ed2037c9e1011a03ac101877313a20eb450982d5141e01bc3e087bb0e4e0fe41df827f0ca90efe1d687c10f761c0c1ba83be87f302345ea85a30b36059449743bf8b76144c3fd8ed9140a0b7c6e189fb132a065c7e283f514aa28d216ac08d04061dcc4e88a1306ea16ec28987fb16da28144ca8fa11cda1e3c16a8dc301aa0bd4366876b1a661fa21dac5bb0e760dc21cac339132d0dfe3f48b370faa0b8c0858eae862f056c1b343159c9229548238b708407080c3798a0e8407278404681410ee603ac7d18c3f0f7e1cec39a837b01ae42842648a0523362744460893d13f626ac28982fd032e0c541cb900712fa2c7463686c50b4a294c15680f916da0a9c10180cb195d0c5626487bb0e0613a456d8cd50cda02cc51a42df88620b7a171cbe5148e042c79d42df8bd635ea16ac03d0072358c478427987f614c20a0c76d011a09e40a0877504ad09e655f827885372c9c49d81cf0afe11da13cc775028227820f8c77513c1050607581a7011a03ac0a0877304f207c414d80d1058e040c289863b0a8e0aac50c8949119a24340cb82730bd628bc165906685a30cf419c833f1306266c15f8968859f358c334832c859717ac31a86370fa2042c5f88d630cc6082a163c103141507c64eb89a1034e273c4768929115a0aac4e98e7b03e217ac445429b81d6069c14d42c185fa) (q (ReplayFast.packedGroup 6 0xe2c078813100ee03441aa80510d262d6424e80cf0ade30041b881cf0227024c46f81131bb201bc3818b651f79073e067805101a21a4c2ba8c01039e1032098c0d10d260a6a068c38b00a20d5406880cb077a033c2bc80410aea15bc0138ca1038204dc35281390262275c4f389f50b4e2c2a098cc970c4e18b42678d4f0262276c4f689f10bde0a8416741318bc62f044f14113919e21cc0108ce7178103461aa8051077a0104028835501a207040a180e7019e15d42b78113084604c40f68227034e144c4a7852f17d616ec30f8a011442351465d806683db03c41aa82f10d4a228c02188d5003e2f1a098c0d10382033c2b7857500de07b417886a5026107b60f6835b13ad07b664b835b139a273c09082d51341044e06880cf0aea15bc089806f06b6272460c89ca826304c409941138ade15d41aa81ed043e044c17888a28227089c0d385130a5e187c6bd40d1819e15bc2ba835500a20344211846908ca0ef408982f11146087c0f687c118a204ca0f6c1ed13be2b844ee41ed83da273457089ce83db144c2978eff15c2450a089c11300de089c0d385130a5e35ec2dd902681a30924068809d019e15bc2ba857906aa01441de81ec81e301041aa80f1039a3282124c35500a20ef40288099019e15bc2ba857903db07b409981ed05a60bc4089806f044e069c289894f0a620fac297847b17d616ec2798d450e8904ce1aa8051076a099a068c0cf0ade15d42bc835500a2034400a83bd14f20b9409981ed8272044a099c0150222099c44982c5026614243ae84c308f504ce08981cf00de069c13f915d0d7d04c6020805106aa050c172831911a9010e1aa805105da010c03b40d180a20d5409880cf0ade15d41de8a7901a2044e099835b1a8103462b781110aea15e4028806f0272010c0e78e67080a166c25e847a80870d5402882f10a12228c23d84050085033e020835500a20524068837d019603d407381c103960e2c067825502620c14089826503da051409c824884cb044c12a804106fa072c0288355029203d4349828b093a006448f41ed83da09267c2847d049212ec17680768227010402883550292039c067837d0396095409883050716070407a80cb01a2011421e83e7087207b4020837d00a20d540a480e701a203d41c580cf04aa072c0988305008a10f41f384390382032c7c282650e72083c03b8509022510e60a281390b3624fc7c243058aca10ec82c4255819e01047be8305019e01441aa8041029203d40688255028a04e421c82eb00ee140c24490f5090110e6182804100a20d540a480f5028a04e407380d104ce23540f08043041e10e47f48076860b03440288693088211fc28180770537083c17588d484ab0e2c020837d038201441aa814901ce03d406581ed04aa1ce4089425586aa0144178850704ce235423f81e10872010a0f6c69f0d4a044e14d813306b627244e5854f1831033e1c5804106fa07040288355029203d406585e1019e348427584e10d3e1a9434986a7027211e41f581130c1e04ce1ad8627192e275a089c2270a6214544fb89f513da27ac75c89f0819f01041be81cb00a20d540a480e7022204c40f6805106aa01041be81cb0262044406880cf022504c61028bfb002d044e1c5805106aa01040a480e701ea236c46787770b76044c34f86a5216d044e39c891e819f044400f87770eea1dc430c80cf04ca3fa46bb41118c2a01bc30d404187160102068c35501e2030e0e68a708083034408a811302660d5402880c3008210ec23c8fe714f10106020820517f6252c21f84790a0629e2061c0d1022a044c088835500a2030c09881cd04aa252c53c8405008208145fd4255813a36f400f8405047e3a8403b40c381a23fac12a869f07d61a9c08881390d4a04cc1aa8a71019629e420280c303a21dd411383750a6202343b285150a2e27d447a8931116a27c41828e7a81a304cc068842181ea3f942a040d18222095435381390d4a1a7c09980ff06aa01440688bdb03820e2c14dc53508e6124c210829b13cd10866b18e37084627d464b8ed9191618b209cc06f019d034612a8111026603fc1aa8051013602640e581bb14e2032c210844f07ce11ac27880d102720e042eb40d18b4a0344272852e89e3272409080d109e111ae07f90e508d5108653c80cb01fe1084061840508f212f425990e5071614da210ca790d3e1a9407f838b084211e449d84bd21ca14de1ad8535939213c671b89ca86b713941ad852e88430e2c00f80ff164e2c84872842089cb145428989da8537325c5e04255822204cc1aa805104aa026c08a81cb0e722f8414d801f12450a6e099835504aa072c538811100a20c641324255826e04cc1aa805101ea039c14d80c304aa11f421d811a8537007c1028e851622005c08d843f123d0956061840514f10446099835500a21a4c24e81111296110414d41118d260d540288b5902660444049843d04a9127611b82e504cd0dc6220850308f504ce1b88693026604da249c9f11c6e278a239c9eb1c6e2772238c5e301f10fe62d385e307f10dc61b8806f0ade15d407f846b871610861dd89e71c6e27d21ddcc970f250dc60288355077a15bc2ba80ff06e20e2c1dd43bd8d3e1ce21ddc2271bf2019a1b8c2f10d4a235410981e90ade15d409980ff07160dc4352813686e3069c11385130aa6) (ReplayFast.packedGroup 6 0xe641cd82fd151645dc4874069808a45440378d49005a469c00c8017002a21844208035067a08a48508069004211a428d820b0e061c240c28397200e0cbc3b382ff06024314192420b84520cf43368767065a0ca40d286350ce238ac53e81090216121c5238e81120506163dd8775022101a6037802d002e1b6438d88e31ea219741ba8216807f006400a8017030a11ac876402d88e23ef400a8019002e00b41c58927069200fc034886d14720e7458483bd156a3e748508e0710d61ddc7d8916f0e7101a61ba802d808a454471183391c4611c47de8019002e0054016886b00d2082c436837706f63d7c4938b430f22236c36290a11b8a12448d485a10bc20dbc3d187030d7d124e3bb8b651f39082e17a80230032005c00a8861006a28e442e839d0fae336c5688a2f101e067c63940699c460bd400a8017003200fc4a58069110e0d54185830d03d2032c12f83cb028500b62388fbd0032005c00a80350bce2ad43d182bb05ea00cc5ef886d041600b42f385ab0913319c06c82470c4d082e2f38017003200546d5879b11b63e743bb808f172e082c55d8aa3124d11c6238834088fb006400b801508e70bd417e8e2306ea21b2238c46b21da01148a88473110e010471182f50672295c00c8017002a11ac87680411c460bd44a5804522a22184420803508fa21cc844847115b2236c3528f9d02820a84010447380de11cc6a4447d80de352434f8471110e11ce3cd846888e319844a5806f1a92006400b801510c2210401a80410266422456c82f111b63e7401085a708e111ae0378d49181611a63ba8f9c88cb1a3479e44598bee2e5a1a0c773011d01163b88f9d002e005400c804500421dbc047876d196a3ef2022c76d00d2006400b8015007e062c8d3876f008a1a8434a90ed10e60d043b88f9c86832b8c047404580d2006400b8015007e062c0228e230ede023c7de87711f3a1164876834105de11940a28dc50712044403b859b09222232232d0ed1f5a352222cc0690032005c00a803f0316011471187711f3a0d343e4878b1f7a1dbc8818573110e051410d8d2b14b50d060348019002e005401f818b0ee23e743e4876f011e469c216822915c219c470390a10e061b643ad418b8d462ac2022cfbd008a3d346a4845903163e742fb8f9d21da005c00c801511b62e1c3b7808e8317116487680170032005402288db234e0c1c01f894b08ca21cc1a0888706b215c40c54465802e006434a8a7488b301147a68d49002e006400a88db2206186444385a7166a3e742b69058808b469c00b8019002a011401f876f0ee2023c7ce845921da1a842b9847d077e0fac765887288b31f24216902b110e0d642bb878b177e1a54703444f8a8e005c00c8015008a01a4227867f0ef1113e895864d11c506e600b8019002a3e7482c853d0bc2105c3ba8fbd17be3d7c4364185837210540c2807300ea1bd4067865d0d3e0e2c10b4185889e025c0498095082a011401f850d0d5a11ec2b986850272126c85086e10cba061443a444f812e024c04a8415089e3e740108861108200d42d285cb18c6174c6a4828d163e1bdc3fc86ad0bc61a6c32e808f0aea45440f48215110e388c31381310c4a071427e841f1832346c59b842f0456291a227ce690ace174c356443d8d0a19fa21cc6250c4e33f451784fd101e214c0bb84850b151016038827d1a110f9e3bd879f002a006400b804500d23e743bc81110cfe0ce415185ed05ea005400b801910c2210401a87a319b60f9c228868b0d2600848d3870b03f228bc1878c951c3a37c43b5852b1e06192428e86c907fd0f9e19c82f50bda1e8c66d82a3002a005c00c803521da0f9c34683bd0042233c38584ff1b6646543158d490f36091a1f3c3b9234d0f963b28019002a005c19c8f9d0f3e1dec3bc8703008a01a433f82a305ea336c01a8e070d021a1401090ed0e1613fc2f68db30c56296c12343bd802e006400a83bd07ca2184420803519b21e4c2df85c123810ef63868fc707790f963878f1d077b023c1058777002a006400b804500d23e745b287030cfe1a2c34690ed234e2d9456582bb0bda005400b801910c2210401a8cd91d8236246338e731c362a9c5f243b598ba09a21b8c9d90b7628821adc2fd13610c1687c89e885db3ad40c9865d09820f94814807685cb1f242bb83590ee2440c3b7878b092a27a44e38a0d0d2a26142168bbf14050b563288e60859f24c4037894c853728842f389f48517344c510427f8bee35ea132cde100de086e10d84e5139109566939003065d092667489da8437139464341ed8bce27b20e7c57720c906ee3648fc283731bac6034137884e10ac51941318b5a2d1a089cc9713ea169c4eb40f19346261c599895481cb06ec08840d1a18242fa067c077157a31f2021c05106aa12741788ff111aa01a4152805100820bc41aa8ff111aa08d402181cb00ee086c0678bc7087a102423d80d1027e06e40c7814281a31d5420140cf86aa039422c404380e601d4284821b08261bec33d847a80830d54028804101e20344349849d16b204c403b80cf05e23fc446a811300d2072c0a180e7008610f45e341138a120dc439184c30eb9033e0688693019e039c09b40cf871603c4098807701a20d54028869316b21274067856f03da30041b881cf087a044a0f6c6930826101404b8112839f)))) (q (q (ReplayFast.packedGroup 6 0x2db22c5c58b132225e44d383350c71162e3ab8c288aff1dbc3e18bb9028900b637586950f8600b22b8c6971db9054e0a983648abb26346a185ed00de267229ac69b0aba0e4c29a41bd837a04422b1cd7d0f39157637b90048a9f118475b454d89de04422a4ca6d0a7713041b7446788ce2882071c12d025e02d407145378e3a1c7c00a45358d36033a286caf301b60d145c245038fa20fcc52544f18d7a13a436044e58d7a1b0c25c849a870313042a0430581e6064c29f42df8aee0d4c07a8148820f1a9c083899d05be27642b987c501610b7e2938f4d0a4e1dc4083899d13ee169c3e28ccd0411041e353835107021dc44d983050ede1e2c506857304ca0b7c0834305860a27642b9879915aa393a182c7710a4e0c14270cf4d1a510c163b889e90a260e044d9876f060a1dc450689e90a2601440ed8107820e280a26fc2f5132d03b6076809289bb17cc79244cf8f0e282a262c711073e1e9225dc6351b2d12ce20a872a8927106c515809288fb195c32a8215082e01da239cb9b143511267b088b8888b0eac00a40978f4e0e7483e4095871629e426184c50892300425c83490d8a0dd404b8235040a0c6c1f2877322121ddc04a43e58d1a0bc4130409786ea29e42618c01098a12e41a48093081a0fa4239844501ea0c6402a80970d1a3c0204bc6c50ee6442404ac791119a25244868a19140227d44f38a2121fa3c7c1f240938126025c04a801488e729e475a84c30a85098e13186c50db611c63c88a2088d71b747af4467997227da131c263043e0bc438c868d0eba113c50f87770d7627a426e8e39008625ac19f8109065a0bf4232cf5f1365098e17887190d1a1d74227846509be142c35e846708c23fc41318e1306922242227c7190dba1d741dac4b30d75099e351857700aa0ed4133443993aa16c44f943e78e4a1c8c00a43e598ca146c2fb8ef51e1600fc5868a2e876701bc4ed43418f46287a197c01f00ea130c619432585fa268a135cbdf0a9621720f5cdc520c1034e0f9830a811f37140694045807200ec5be403f8f460aec3d340358d3e2baa018c6e1005b1e7432a84c1160d00664e08965199a25fa00bc53d0a7e130c2ed4015802a3ef401f8340802b428400a803f0926023a00ac03f011e00b48d3804522a20c941a181eb124e005c00c801510c2210401a87771f3a0a8c17a8cdb065e09ac0188ec103f21f941878a4b166e1fa470e8a2f10023bf426c852b18d20382135c02d064a0c1c381803f011e005c00c801504d601148a88777065e1e9c1cb8c7b11ce0bd47ce879f1c0e0f946e788db089e45b432e432f808a454401691a706860bd466d8f9d0546006400b801510c2210401a87a109b62cfc517810b0a961dac6f883e4864b0ecc135c019002e0054436839d007e023c3d387770bda3e720f5c019002e00540f5826b147221b2135c03f011e42840f5879f0f4617843bb8383232a34a20f5d0a10e0600b40229151002a006400b838b1c461e7c01f808f0eee3e7417a8df3022221b4202919507ce352428d83e50ed506e6225852c807f005c00c80150372233c01f837b10d900fe01680150032005c0dc88cf0716388c01f80811f7906e61358017003200540dc88db008a454401691a7007e3ef4420803503d61e9c19e8229200e0cbc1de876710760c941ea8ed483d700fc7de84390f461c4400b8019002a06e446d8861108207ac5bd8323047507ae0229151007e3ef401691a708722bb43d187110032005c00a8861006a0e945178229067a2e5c1358a8f101206e446d884108d619bc46984710ed237b428b832d0866043c0248f8d04a207ac16d4471805a469c00b8019002a236c114866f108200d43b5883b07aa2224296446b91b6210401a87650ece18dc31a832d0faa02d4444852e887309ac00b8019002a06e446d804522a200b48d3803f1f7a210401a87a11c560cf411483bd171e1d9c31a832d0faa02d45b1426b84d600fc7de802d234e006400b801510c200d411483a3074a11a45f9426b807e3ef400c8017002a218401a87a50f4e2b4438885f317e506e600c8015002e11cc0229151005a469c01f8fbd045211a419e826b0032005c00a8861108200d43b59007006618bc31b86350746381c21c8bf303721f52234caed0e1e135c33841b99f3a00b48d3804522a200fc7de8019002a005c803839d10da0e5c114833d065a0404443856b037241642ca8618887300cc67d88b717e509ae01691a70eca10e413583df169910e63b4802d234e01148a880bd22f909ae0229151007e3ef401691a721421da400c8017002a2184420803508721e8c57687a70e061c441cb833d00662f7c5f9886d0faa31ec1ba826b20ba388a21cc04522a200b48d3803f1f7a0ef63b48765171e1e84803403f80de352401f851b08d100fe00c8017002a00fc439862f08fa1daa034c2f51a8d00fe00c8017002a01a4467838b002e006400a803f11b601bc6a48515005a169c29683eb00d2233c85086e106de197424d8075042d0dbe3708e5280d3005c00c8015007e236c03788bf1a9100fe0378d490f3e00b48d3804522a2006400b801510c2210401a803f124e0dbc1af80690f8200846738469183238dc28d8a8b041604342f1842f0e1210e21b7c019002a005c436804522a201bc6a4802d234e2184420803508d2061619e82291a4e) (q (ReplayFast.packedGroup 6 0x18f662781c88c7317cc62786268a571d943b4852a8a0737c4323864503e6140a30bce2d08f918566f184008bf314fc70580e88a8b13fc50c408398de020a29ad02f1af50d663b38cfa85ab151c1ac417180de0b520b6c71f162d05a60378bba81df3024306409381de024a0b0c1610125059e0b3809281d303a404940e781ce024a07ec16d012503160628092816702cc049401d803a03f200dc01b02e1045e00d81168237006c08d40f98db21b8407c82df0eea0a6a07cc6e105be133c4f380f912d22f3c4fa40f98dc2279c36c8a1906a6287450582df13ea38b426781cd01f2279c28d8a0b1292233460c8a8b1c6e2cf421780ff14d205a207cc949121a23344eb811301f105a64a4890d119a03cc2ba841502d23d2c0a385451306011c19985a50416094439f86248a0317e482544df8bc62572267c9f50bc6279a14dc29b099d0d4e3b886d90dc20b7c3b683530d8a32e4266c9f113ee27b465a89da86631a74198400f801e2592182c76d1ade0b7c36c916d0ee20c1481c4493966226e21acce250aa62cc4084895686a7286451089e7141611644fa43519fe6273a182cd2921210b7e03786e105be45b432f89b114422f7c3bb902685bf1b8436c916d0d8a1e44037912285472e5c2f88e8b09b909fe4d98cb51345058e0b18092841f144c564418d8a8e178c0c6901c82a3151c0a88575208a274c228811d032e083c03789f10bc6169c5898c1916da189c25484cd0a0205f40e4881d10b5083e2a3820f143640745ef837b135909b66bd8b710c4e18946f181c9099a20544258434841f05442ba820f00de1852107c1510aea28642a389d3143640740afc03f02bd043619e820b1aae2d3408687650ece33ec6e88cdb17e5054600785470af6054450d8b090a8e054480e8a1b0a4e003c50b89ad06ea265c17a82a3001e285c08e8941120a449c01f8e1d041e06045c5420f81c21ff44008be51032380a0d6c7f10f21054603789f102a22a8c50c41518f6e283a00cc9c1202a281c2a38941118a302c4f8806f1436407459888650aae1d945768da4801f1db43b7800f028a27c44e980191382281c6e98a1b085a09fa007c76f140e00644e0877113c6003c60589f0801f05442bb800f082e06b403b81cf1c5a283a0e7c2a51b5906b607985cd0a7d05462bb8151019615020a8c1ad0032015c0e7857702a20d64107415181e605440d6800f12fe265c5078e2d0cba07a4541420f9176185a0d6c5770a7a23dc007869d163e3e4c32a418d80de27c20a8c57701ea150400c802102a203d42bb8be706a2083c049840b060a01da0a8c577003600740e78b771f16084c2608492804303d41a98057031a00843b8826d082e054418d402185be0d4c2bb8bb3035a073c7eb811a801f003c50c876d0ede281c4fe862f003227042bb877113c62b4c794870309be073c29e8541004203d47ae89968043169428d89f11b8a46ec0108baf1b8d137e6f38534801f1dbc50389fd0c5e15dc3e28771001e278c1c589f109be24ca29acce51ea61aea00cc53513e21dbc0a28afd077e27f40f58997140e18bc293857908a204744a08905118a0bd43b5861f12fe006435387710f8a278c50c8c670a3a147c76086390c7a324c3f4463d932e047440080e1062118e60f481f311aa1f5417591750fd1187e17a862f066a2e8a0f5c38703d514d61ac876f140e14d417a861f19961dc44fe8c2b13c5187e3e28a190c3e27f434d83bf0ee2274c08189e28c3f1dbc503862f0a6a0bd43b8893313c514d63b889e3132e187c34d8535077e286408189d28c3f1db450d877113c617dc3b78a07132e0e2c50c8bdf06ea365230dc00d21e10e0e1c18a5118c61e7230cc085010e1c4a30ac9d313e222fc50c45db9b8a14f429f8fef0822176a308c6a306ae12543e482f10ae6099c04e8b6886a30d44514460d8ee201bc50a802d13c217b43b7912c8c0717b431545d78b4e305a2c5c70d1ac915fe759896a87971cc43998014805b15fc1e5858b0d421a8c0168771157627344da897315c627222bfc3cb0b161a2455d89ce87970e2c3b6858b0bae15fc35087c30c061dc4694860f0f3a16941e58a5f1311180e1c586108baf2aec2bf8771043517163b2851b137225dc84d89ec8ac727a428d89f687972aec17a858b0d1200b43e183cb0b4a357c30a43cb8f8600b42c586890d42184417a876d06f6171435185630796357c2eb45c58b8a30a450645c5873a18322c9cca913b1158e17a856312e635ac4e7456385ea18f21e5c02d0b161a8c34486a10afe184417a876d06f6169430c87c30b8a175c2b184bd0b26180c1ce83cb066a25c462d897a87970bd42c586a10d46015c3448f5506562cd45b680ff01963d5c1ac81430796072c29b90688c331b1436d85d78bae180a30acc3f0ed5184601689911e86385c016858b0d1227e43518979066a08a4194839d06f6269a2c5c58b0c1f0e3c55640c98192024a306c987134e3d744d441fd83fa2682305c21b0ed5181e21182ca8c07262c4e789cd173225ca2ebcc3f2022314c29645c59352267c62d89a08b2f26cc17b899c85c70b8c4ec458b8f861e74555816f0b9e174c1c5858a8b2b21d418d458b8ee2086c3b68d290b4a00b41bd82f10b16164e50189d9153e440c778458b8eae1dc43b7858b1326273c4ef89f9127223f44bd833501d6) (ReplayFast.packedGroup 6 0x1c24501828b2256287c35b806d13391ade1c486168517287c4e384ff1406288436786cd0d8a253446886b70b4a0a2c1b885bb0b821fa432a865d0a86211c37681e919be2614024806d12d603d44ce474d856a04442cd47318d0a04e221ac43518ae0ffa176c6e10062392c3ce82ed0d3e2c8a07dc0fb16fd1c2614586b78f262882350c01f09d10a96152869b831e01da337c207042201dc0b191148ac73d3c4f044e18bce27c218ec5f713c10c16050809d1e910b4682186e110ea19547a484130812027405084e880430084168869b142a0c143e28030860b008416883bf1e9a008416883bf13b21a6c182865506e20fac171852c860b0b4450a876f06090b964b589e913b213845bc42d180420b942b98a030ede28344c282d10c3e2672058c6a10f9202c2172ca0305a226743b7814505c63d7450642d18ede1dc45068985045200845018a0d0c5e0b94881838b143619bc7e287090c5e28848818a1b0d8e158c4f4894d11a21adc18e82d08ac7223c3b589d903d6158a35bc9e9129a2344485862f0d6e065c085848705fe1daa172c9e9069a280c506862f130a00844a688d112d60cec084822905ca15cc44a8a1b0d6f0a8435b43159dd227da172c265150e1cc2010c9c7130a00844b587710ede0c52010c74b05ca00820b8c17121aa3712010ca150e9600844ce8985066a1dc47b58a21138e286c27f82f50aee27a43b78a0d203e0c142168cb70a82299432e474b8ee2271c3b7873993d228340a28733981627da395c3eb1c95085607a8214862b28344f483151dca27a2274c6bd0d8213a424d4447813a111a394c51b13c105563b7908702a91c9e6a28a0a88e732b439b847314722fda356c7190d79085618d8215158518f63a0874705260ac452444f581c2001c7d943939ee213d41c98abc89eb18f427a8ac48c7b150c27ac4171c9d128e2db87e8857319bc15c866a8857087c0c543e78ae6225214ac2450d4600820aac76d1429054e14a89bf0856128c50a815318ce05520a9c3e7052a26fc4fd84a3142a10ac0a98c3f233623042f98c670e5110ae1f38153187e1ab421584f5142a19ac03784db19fe189214ac3e702a630fc8cd89fb094628541f38ec508a223043a88cef0e761b4c49e8295189e466214acfc71d8a18f42f9802f17ca170442c82948c7b319c5e2862a894701bc55189ee87cf054c50243b7867e258a112c703221d054e0a9876f1421054e67781530e42285438183b7032a1d443d187a50be20e8c3994153876e054c67786c5044a285403787c10e7227bc2518758844b0edc3cf83e713de1e4c2d28fff013205ac1ba859d132a1d2411289e087cf179c2d58c6701b205521dbc3e7002a13243b98a15076e27bc3a8874a87cf33bc1f386c502a61dcc50a83b713de0ba43ae84f316ad0ede0378fff00de0dd44ca8761044b0ce450a87510bda2d946718c6518ce00fc02284d30e5613644fd8c690da6386a0a9c15300de285411283af8bda1d82112c15300de0ebc50a4153844a054c1d7ccef0d1a1dec5ef89ab06ea40c20a9c9ef02a633bc2f085e71f6e2852112c773142905563a88cd90e99054e677868d0f1a1c9c0a98773142a0e5c66c86610e7624f43aa8f1105ea0dd44ca4153872e33bc346897d0f1a1c9c1d786610e7626ac17e8901127a0554693822502a62ca450a415393f61b4c1cb875100de0ec44f780150992054c44b415593560e5c0ca83b700de27bc0aa82fd06c90ebe3c68cef0d1a1c9c33087510e760aac31e839707520ebc50a8ad113560bf4019872b00b21d5231ec7830c7a28523c1ccef0d8a01bc7db908d13de128e2f084f3094518f631e87618eee27823aac901165118f6677868b0c7a26fa3a8c6d113f51d3601f872a8e9716ac2f38c67007e189c627872a8e93182430280148e7f37cc078473987623eda1f2c20507c91cd61f3875c8e67319c395463d8bda134c6338d890e662b5c21488c113f6155c36987d91c6a206c091863c8e671e8c01f87a719de1cec39581a518d627ec36988c120251cae4fd86d3112d1c9e4be8727067a2842394c6d3127a00bc50246018c023e9a393c72b14261c9c83191030ede1dc44df802113a205144f785b10ede0514394473186ea03c2394c21b0a5a0fec394472b92fa0cd44ca47299a9e430a393c97d0676258a380cb37037607ec32546ff95da1c3c45746f987f61d943248b2b03f207ec0f98da70fba2cdc25884ab0a66117c06d804a8ddb1a1c09c46bf930e03c44d787571ad91ad60f986488d670ce417a80328d5b1c3c55046ab85ea0ce4344ccd30f2519e634682f104ff2ed43ae41e183c2085a078c76f0d5626a40788679135903c63568695135203c44b78771134609144aa902b077e267a122c577048903c61ab80f10f921a22078c6ad077e1a744d4878b0ee21db46e6857700aa03c410f827f031626b2356c76d0d561ab4359899f0d6a25bc2b989a9134e22541a6861f130d1ade168832c8d6b15cc24a46b393521ab44d38771134618bc5698703085a1aac3088d9a8d5b26a46ca89b10d5a03bc4d246ad9366179c79646ab828a26943b689b31342169c2f39091005a452a344c9ad135219e63b686788cfb267c60589a28cf71b1434e86568cf31dc413f46678ece199c196452b83e614ac75e464f89b60ac45f2402f805e457a326cee91359))) (q (q (ReplayFast.packedGroup 6 0x7fe01487910d8e1e4c2588e6d07e60bdc3ec87ed0162204c41288330ed607fc15980bf08e1150618b80290f221b1c3c984b11cda0fcc17b8fa104e61fb4406882d104a0acc236830d068607fc003847183aa4272236cfa10f261e4417b852901aa1dac0ad81a108d90c5e0b687930f2212c473683f305ee0c1c5428311068a009c0c087d90fda204c401883309ea14a406a876b08da41c4057c39f074202bc18b446da2f2412423680ae887301ac0b687930f2212c473683f305ee161445f85b70872276445688ed0fb21fb43f4880310661e241fa8a8506220d1427a43f58f2616dc3c884b107e60bdc1fa8470894f0a3c8bc42b385ee0d9482d82b3051d11c6058876a88371a647c140e189ce3d2432e400b8196149c7d580b907d6105429f80e1137204742c085470fee002c77b81fe87eb161c6cc81d520b505b6551806f0f2601ac691833900de319c45a878d0f26044c0b68ced0a4e1e4425886c507e60bdc542830d052e1fb43f48b371066200440689ef09ea3ab47378417081e2abc274416d80de05b43e0806f02da18ec0358aa313e61e440a9871b0f26325c2d286c505ee1aec1fa83971c8e45e21fac06f0f76139c7a4914082db1e4436383f480d71db403540b1852e3ee40ec406b816201ac71740b18ede05b4035806f14060b8c1af8145083614f43c8914d0d8e379c0588a1a883705b40358a0308e215dc4b58021066e2a140f4854082db106c037806b02da1e4c010869d0f1a0dc42bb896b066e2a140f48a1505be195a20dc06b0eda38ba1facaa313e105b6035878d05ee1db4010869d0f221e4c36285a50cae07a418880cb0a7e0dc2035c3f5094e01ac0f48541010101ae1fa806b05ee0c44013863b0f261e442588c670e760fcc0b6406b8f261e442588c6707ea1cec1f982f700d622e40b6c6d5073a38fa035c7910f2612c46338aa307ea129c1f98ec100d622d43f687d91066200c0b681e903f215044bb416d8a4e0bdc54284f7062101ae3c881530f26169436283f5094e0bdc1af86510c360c440658543189614fc03585730836379c0b690f700e601d43a68c35056a13bc7d482872081186e3c887930b4a3b042588c6707e60bdc01481f30fda20cc675814f011216721fac3f30f221e4c25883f519463b0400788c5154617043f687d91066204c639839d066e45e45428ead051e11b6042815a87eb1dbc3cf87930b4a1e4436284a705ee0d7c551846d01021a743b884cd07ea150c20b840f0c3619bc32b8cf719ea444230dc4a70f3e1e4c2d28aa30ee2133417b87910d8a0fd42a18c73029e3fba236c79f13f2303c1af846c89ef0cdc27a44a79e9a0eea21ac33701c10fce6fc892907e625142538435150a07a42a0891903f224d434a8771048a24b448a88cb09ed150624a86a306ae0bc42bb8573175513de3b6894c894f13dc06589411bf224a41f989450f221e4c36286c70b4a24d42a08a8503d236b42534541866e24542bb853e89ef37e449483f3128a01f403d807900ba016402d82f7061a0c440f4843512820cd448c876f0eda07744a68eb9126a19ec3c844358eda253404084950aee0cdc48a43f385ee0fcc21a44ad8d8e1d1a21ac435094f2a8c49844798d1a3e0a21acdf91252161416787930b4a14fc2a183eb1c22134c2b385ed12590fd6065831103d236b21f9c0cb1ad9076631f81d886030f646ef42eb94aa14b485e8eec85c701bc7a685cb176e2882121c78d051507be7988014838f00844c28343143d071619e898483871a0409c419d89ee1794312413184420cb2097ca1b0516191c322819d038a13cc27f84f703de1d444e383eb03d2287c4a688d1122207e40f98985025e149c1fa8e4903a614bc52a87d113d20b8c3ef804f026225ac02883d48263071c23c412f930a0c1c4e383eb129a24444ec82430b0a070c2b38e690a82318c2e980cb05d60c044b581c702620d143bb85e9025e283402782ad18f10c063c58051084617620e1c58500c2253448889e91a5230646f18627086a0ffc0e182ad1b1d090e4fb85cb20ae08f42ba85e1168e25aa0f7ca1b09fe271c0ba806107d6234448885a50c3a16b42de89f713b23c2482b838b1cd215d44ce8c2513d231040f98de30166186a0e2c05f143619141f58647129a24443a38741056207142d2817f0b5a16f431589f713b2178482b838b133a23ec0fc856b05b227a441a85ef0c9d07163a087470562017c4a689110c5a18940e18f91011620e416c8f030ea1067650d8a1f0c8e19144a688d11222071403184ad07e6129c6d7844b0c5a1d1c7c8819d0562091c5f9808b10720b640f7834704861f5418084a182020cb20e2ca1f1436191432381e90516253446889110f0607e40f981fb130a18f459b87e909fe1f8402781c513b212846d38bfe88f30d1409743d58ade11e424084430271071627f89c711a225343f4884707d6149c1ff83d50f0e032c0e2896b0f1615d41758c630a791e2e1aa805111aa097c349821f15c228320e2c34503891e1e78489f7183227a42b38540838b2344488812f038a188468d8de3055a37044f4478385161d461c5899c85173c1414544719946286a145ca0308e20a2c7cf86c50ea22baa3aacaa314411d4639887088d6f3e2464e466f8cde36b2145c4711442280c36287091b5a0a2c1b88792851707a42388a151436) (ReplayFast.packedGroup 6 0x28c48c839d0326250435282fd00fa01ec03c805d00b2016c2b381db0cea18bc1788abb0ed6252403f8a39123a1c0c49e8a790dba31fa0c0c07900f6016c03e805900ba07740ec892d0eea25341ce818b1472349c334818083b301e403d805b00fa016402e81d903b9080e05389210ee625343bb8b09125907fe1aa88a2814f029c0ff837b129107fe03e807b00f2017402c805b09a617840d1892d0eee1dd46e181dd129a16ac2dd87a5155224c4494893d0e060fc44a041db8d3e301205fc16100ed029e053894d059e1dd449685e309a5029e05280a90c56370c2f085e70f421694498859d02ca166c05383771701029e2cd859d02d6029c03e807b00f2017402c80a900b61d144a080bf112d076621681808347178c2f682ce8317062c19c891c8317062c3cf82cf071625242d58dc28317062c19f8914831725341ba8921073a028c48c8041034602940548e11159618b41f5892d0b763f5c49440a38316251419e80a2838f29b435d41a18bce44b20c9c7051d19062e05280a90ee21db449686031299028e03c807b00b601f402c805d0146467c0ee40a380fa01ec03c805d00b2016c05188968233101c29e40a3814e028c0c58193129204643b789450ee61ddc4a6892d067a37ac0f481c704a2087c33f842319a224c40ec81a1144624a20ecca79078e1f9c248844f12361e420e3c0a701521c0c38c8745128104660c98949014e01f403d807900ba0164054805b023225040e384ad0ce9071e08c8941038e062c05380a915e2195a08cc1c7023236e449a4119923a090431d876f128a0d0c08c41d58db21ab20e3c91d03d207540e341938316064c49a9043006207a43e28945071624740eac3431bd5064e0c981c78ede25120c9c33d0c7609041c581188317016c02e807900f601f402c818b0cea090405380a90ede19cc3bb8945125a0cf40c989250d1625043a381190d8e068e1c5894883270cf402d805d00f201ec03e80590cea090405180a90232117c1f583fb125206842a18eb503261aec35e84b7053a01da0d0c0a5019603d479a891483171a1449286810316250405380a3015237ac22f81e907d62bc432e418b8d060cf44a24181814602a422e41719d120b620adc0030515041e0b8815b176e041c4d98001133a460c15a8e5d186505c608389b300023a944ce415b820e26cc0ad8d2f0006090a0adc0011339041e083878d00063d7c36e828a820f02143cb40bf892e3c3c00a4085a2263dfc0b8402185be1cc457540038ede02fc0428a1514360084506877113d2000c501869d06a60cc432a89c707d63042001c771141a02fc0428a150006008431d815b020e271c0c082e320ae379c2cd85a1229a33dc0b28a731e2603f20c0c73313d1056e0428a1b14420c540428a1b14421b1c506862f017e000c1718c3d0a7902fe3b8876f00423d344fb89d9010a286c4f48d29017e1ce44e381071442040c7748a02817f00843538691202e271a042c021092a000e3b7800280d70e0c1b04003800615cc2bb805500420d5c03582f103161844166826680d7000c2938b190ae6271c506857700aa25ac0108a1b142a3dac510806b133a076c50186c708ce0b8c8de85e122c901ae506896b11a2253429385731632271c003c42d02120cdc5be8b45084a45945d28e4080071d2c2b9856d0af20b92000c06b02da000450f800305ee071c1868181130a35fc69d8029015e0fcc3c88e990f25000e0428241030200a41f982f715461e443c9829709621f6405888130ed601fc001800703aa23aa042c16d000201ac50f83070f2641c40d1407f8f2606048bc904903aa161c0014001815e00040c0802907e61e443c98297096217041ce917903aa396c3c887930962060414b802907e61fa4035890905ee02c41fa80030ed500063c980010672068a000c7910f2612c40c0829700520fcc17b87d90fda204c4198081048202c43b5800103b2000c00381d506c60d9c1d0815a800706043c882970f2612c41f980290fda20cc3ec881305ee33ac05f815b010a06842534001800201fc0018aa3040507660c08791052e1e4c258802907e60fd4251418185ee0c4401380af07e61e443c984b10302076431d86d5150a0ce403582f71c7e05b41ce8a1e83b30bdc18887930302009c54281d90a5202e421a87930f2212c40b683f305ee1ff4401880d0fb23b041488e3f14060d9c1d0858702b5076617b83110f2606043c884b1004e2a1403583f30ed607641a280cd121227fc77e91be83b30bdc1888a8500d60c1c0ec90d913fd07663c981810f2212c401383f305ee3b0475e87d90fda204c401883309ea33ac2d8846c815f01ac1f982f70f221e4c73684b1015e149c0ff85850b6e07645428311004e1f643f68803106613d41a28d2283b307fc0b68e6d0f261e4425883f30b6e00a43f688330566161c41282f7060e1dac18b81d883ff05b418381ff062f09046f941ff83fe0c5c3c886c70f2639b423841ff86be0c1c035816d0f221b143638793015e149c2588e6d07e60bdc46489f313fe3b84376865703d22a1418881810fb21fb4401883309ed02be1f9806b0a8223240b689d504e620b44068fa1143e10e43c9879105ee1e240ff83110a520354236876b015e0d922a0c43902da1e443638e6d0f260c5c2a089d90f1211c60ff817b20b60acc0ea88b31061)) (q (ReplayFast.packedGroup 6 0x2a63b781451b5a0834047912b1fde103c0b1847c811f3efc32a407d805a1dc43b7814505be36b403e8dc50ca233c43a6849100ee023c07b820d0152058c0729114811f1dc43b78145005a0b7c03e8dc519e21d3424886511b5a032403b876d042e1cfc8d48165037a45a203ec02d05be073a016c169005a053c36f902902d200b404785370e061db400186b900fa05ac3fa837280fb023c381876d00fa000a0a7c169005a023c29b876f028a371415a84910d36059a095cbdf01e1023e01681690ee21dbc0a281a3036a37140f5874d0b361aec047814f025507ae0168169036a3fdc3b781451b8a1db400181a301e20e746f38167213203cc55c83e0836b1b7c14f86bd176a0a643af877d0eb9068e3b7814507e23d443e68ff702ca16840c78166805b00b4509818582a61e420b4c02d0eda1dc43b781a71e5200b43b7876d0ee2069c001818502d22c2465641698ee21dbc0a2876d1ebe01d42488c351ef605a43a68cf709d6130c5398543146e03120c2c76d00061dbc0a285c903032c24035cf5f01e100b63b78145005a18342e5806b0efe415c6f381690b421ba400b416f8c2212541ab82f10e3e15cc13341678a8614fc2b98de6829f007c7a940c98cde084410380e50b3201dc07680c8827b3dfc25b86a0821b016401b842d021904d60db854c825f0bf44d740e78d86139c27240a7941a280c317812e8077300c51c89a4807300e47f5803b008211441c580e714f20dd424f80a70c761ddc01b81130f2627d446689d71362282c6ba851505fa12ec3b5852d027a18dc05a8c4c814f1ddc0898793014e27d44eb8a0b14020bf409a413d8f260cb44c18229141504d628a8c288263072c08a814681cf29e409a877b00de00e42b78547007601041a5811d029e04c41ba81670846110c21d813d01ce04e474240e781ce32740a3416780e615948548a3f04b1053e1ba80390eee14243bd81b500de00e42b78547007601041a5811d029e051c0b38477084610ec35b813c82cf01cc51f84b5098216820a7c5090ef606d4037856f0a8e04742b8813d084611dc25a84c1221104f667c80bb1352269c5df896e8177016401b82fd14722f7c1ce885d0066136c6a880bb18e504d63bd806f007201041a581cb029e06d41ba81350846110c21d843f002a0ba40b3813d01ce3a1467c8a790a120f542618e5d044a1d720b3ca79039600e43bd81b506ea0734020834b087e0054174855f0ae208641e78fa902de167209ac1b5039615bc09a82e914f2142423b84c3079e1d8a09ac749002a141c09a414f80720e2c7f5877b0262250c09a8375029d04d62b787770aca04e409a847e829f00e41c581cb0ef601bc09881cd03823fac08e8443087e04e400a82ab029e29e42098b8922ba19520a7c059006e1dec1459091044e32b423985f305fa0e74393888f1f921fec6338e3f1c3504c601c85e107160dd43bd806f0516041e3bb909080730e2c083803900820474228806f02ce0d7c08980a70f26133c02c80370226086c4fa898313ce23340c089d6820f06140f581850076010408e8451020e0e2c0a78f23034604c417e83752295053e2288a7906ea12440a781a30f260d6c098414f8b4a446c17e839d17be0d942f0814f0b3d04c602c80371e2200cc06c8be517e628bc4218809040622c44ba89e7111e090c28c8ded021e04c2121c52d1e0e0c0425784008407016401b8f11006603645f288431b9e3cfc2898ac116e217b41ed84a902ba10020d1c9c913ae31942f68192820f0e2c3bd828b1442041c50a4185807206120c9c037007e12220c2c3750716044c3c9870913ce43f46ed41819b02065c0c2826c82cf0dd40534045803e30ca01ec26f06c500ee19e803900820e2c46340398aea108201bc03711fa059c3bb88f0806f059c4788771121200dc48881670eea23c201bc0370326241201bc03b007a00dc19c833d11c223740ff8180806f00e401b88dc807300f401d8ae111f200e45be81ff11c100de022803b006e00f4128819315c219c41698905120223e438186d90eb61d7c34b88e909e61172022c0450326244403787bf11ea2a8c4864045807600f40c0890503460114470820311d2070e2b88a788347068c48287c7121a070c55188f4840700dc01e845b07d6384c48041ff86923f8a0ecc5671cbd01160d18909067201120d1c1670ee223c20c5ce150422318a0b3c18b02cd064e01d803d209d062e03789110bda00e401e855683032b8447c416791ea146c741415d80b22dec085820f0f4e00fc1918e948153058c06440a7934226c445f89a4814b0a1413e816702ba123c03b407f814a01fc38c86db0d761f1c5368aaa814b1b6c3e3838b005a27fc3ce803115561a6425b853a80ff00b41bd89af0e761bcc03f87c70996275428a838b13323bec50440a38d4a3e0a03fc9f1005a27ca03eca3901e101ee6bd89d680f3170c69e405980b224b405280a900f1016602c8ebe80f3068c315405d8ace0f4a02dc2f103fd016603e807b00f2017402c805b014e248410181dd0302249403f894d059e24843ba892d0a3601bc17e80a312321dac49e862f126a1a7c43b82d1123a05b44a4407f814e248403c807b00b601f402c805d040607740c089250ef61e7c3bc807f12520e740c9894105fa062c51c8d270cca1dac28a8dc3126216ec379894880ff) (ReplayFast.packedGroup 6 0x37cc35f41e586aa132c7b584390a7a14fc1e68aab0816105c25a80e90d8221d40f2907304c110e63cc84ca886f0d7c1d9843706aa014421a86e708723aac55544398ba608fc2718439117605242038c9c887303a421d85d8886f1edc6f9443581e6030a1d9c5cb2172453213dc6e1228e195211fc5d318c6172c13d86a083670d0c61640c386aa030a0d8c23f19061c7c35e41a793ce27744f181a71dd20eca0d5c4410a0e11fa088c1ab0366052a072cd2101ca04440d8814a82bb17040ae442d8e1605ba215c08f1f2e059a04cc09d01320442212ca7b1f61108619d8a5c880331042a143f5886e0f9e547816887b70f6c242418b8d3e17540c5405d8d3e39d402e818b957a062a1f0c79520361b9a0c6c18d13c50f6e429816e869f03d41a7821306350d8666d836087ab03dc8828076877f21d432e4381878e2a6a0fac415006a0dba0aac155142101b60fa806c86a34514508434d94063f14506429b843e01ac5ad80b2852b0ce4185426d825e1daa122c9e5201a178c03789f2843716442c782910b5a03220e1cd2d08ea2602095c2f505fa266c1ba89b0805b1d9c19e820b04da336c0b4400f8ee200b400789db0256016655189e6801f04ac02c800f0eda00b43b781c3138a1e6c4b491030535070e6058a0a80b3003c28d876d005a1dc46948a5b0eda000c007802d0ee234a42d5851b032e064a007c76d005a1dc469480030ede27b400789cb16f2257402c9103172e27c202cc9ed170e26e2007c02d0ede27b4007876d0ee201644dc84cd038627ac34a824512ba01548158b33085625da0e1c02d0ede27b402c89b90eda1dc4266800f0c5e3d7456987030c22171202cc00f025600b44fa876d00061dbc4f68573077e27ac75c89f1092a187c4bb400f8eda1dc40168d290ede003c4c7834d00b2070c1f389ed13720a542168c6912b9070e016800f0ede1db43b88d2904360f4c016800f13961dc402c876d1a52440c5bc895c80b300b43b7876d0ee21332007c12b0eda000c3b783d503860e0439383510f36003c02c87050aee25821a8c76d0a3600b43b88d2914b61dbc3b6812b07aa070c01683810006003c382835087031db401687711a521e8c00140598eda000c3b78381165e25846e6805887033e2c07a838114f1070e3b6802d0ee234a400183db03861e8a1edc12b07b6440c3cd89688387070c38183db069a22542b983f50a360f821fac15307e72b1c4e841c383860f6a1f8c1a302d10f6e28d876d005a1dc4694800307b61e8c381876f0256282c1f08a0487b71db401687711a52000c3d1851b02561c0c1ed89c5137e0f862d5876d005a1dc46948f9887b7146c3b6802d0ee234a459843d58a361db401687711a521dbc4c983d507b62cc44c443dba2061e6c4a943d58eda1dbc60f800287a7124c4f6412b86f61db43b8802d1a5204ac00143cf991e273a1e3c5d31555093e127825105260b6a1a8ca0b06a21e4a1e0c181011d05760b3808e80b30efc3b7876d005a000c3b883c102ba01621e0c97512ee25ec22c897e8517105c7af415d8b8a17dc7718b4512b901661df876d00061dc43b787a30e0a23144f1800f202a0a2a01bc03702b9001e02c80068163016405843a180b21b52175c03700b20baa1c1c0591ab103ee02c803701f50dfe01b80590df10dde02c8700854700dc02c82a286cf016401b8502805f016401b802e837701640dd4365806e016426e4137806e016409b420b806e0164105436180b200dc38b435b806e0164776435980b200dc288423b80b208ea1abc03700b20dfa075c059006e03aa0a0c03700b20502139c05904e50d4e02c83c0866300dc5a8431780b242ea18ac05914910c4602c8d9e85cb016401b8e9c83a7016401b81d285c7016401b88ee85b700dc16d42df80b200dc5a442d980b200dc59442cf806e01646b442b5806e3bf2159c03700b2372a155c03700b216ba154c0591c4d0a7601b8059169d0a6601b80591a690a4601b8d988517016401b8ef2825300dc094426d806e0d62133c0591cf5096602c8486848f00dc02c8d54848700dc6f64225806e369a10cc0591b09080e01b8df08107016401b808283d700dc02c8e1a839f00dc12341bd806e346a006c037001906d601b87d0834700dc3ea4181806e291a0b7c03700b228ba0b4c03700b22fca0b3c059006e2f920b1c03700b21f6a0a7c03700b21faa045c03700b2022a0a2c0590fb103be02c87ec80cb016403240c980b21fa2054c0591495023e02c8b3680fb00dc02c883c80d7016451a402d8ede0514016857301521db4047806b01de1dc43b78145005a15cc054807d077e1db4001816f0302069a054c5c915a9023e3b680ef0ede1dc40a2802d077e15cc1a68895034e1db400185ed0ede0dd4848407d8ede0514016857300fa023c05440c582a61e3a054c02d00fa1dbc0a285730bb601d43b6849500d737cc035408f869a225203ec76d00061dbc3b8860d028a00b41df9024805b01f4154807d039e00b203ec07d005a1dbc0a28dc50152031404740a9805a01f43b781451b8a02a4062cfef082e2fd2054c02d00fa02a43b781451b8a150c29e87810aee196c68e85a109720a92054c76f028a371405480c50b423fbc25c918a818b1dc43b781451b8a005c3c087851d0a032484c8543171203143a68d070b35032620b86531d61))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfa00dc7b713ee05744f68abb13e236c400d89a4830f2aec4f8401b9a3e45a45c88385003504f66d889f0815f039c0ae89ed08fa04f44d280af131e08343ba89db08ee061c18cc13b13e1061e4fa865f0cba0fac20a8c11137102be3db813b13ea02bc4f8413d803e003c4f9828522d2061c7168467027a105c18c84750cb911f60ae801f001e27cc0ab89a51a3e0a148b48187003638b42338b91027a01d418c8d1108eb2cb44c7415793ee11d44fa815708ef083472784171c95055e4fb847513ea057407c823f06be003c4f9898f1be612cc0ab4475801e27cc0ae89ed116a00044c78cd71d8a13140b3826713e21b6457d8f6512ed078e760802e81cf039c38185e10f661e8c4fb40e782ba27b40e8801f1a3e039c4d281e308fa27d423b861308ea1eb435d84e7093612dc242847e88ef17843ba8476890b003c4fa82b1134a276c23a86bb0002139c24d82fd131e3d241da865d21f61d644f586a5122625da23fc9a50bc222d44f8800104ce263c23f89db06620f4c2a99061049111fe3ba909113ed11f64d285e10f6e11de5ef89f688eb1b143c889f482bb1dcc0ae44718eee34a20aec47113ee1d4c0ae4473801e27cc19c838b131d05764fb815d13ea0dec4d28b0908e31ddc4ed415d8cc222d421d89a51a3e2bfc66c87030e3217c43d289f10f221e4c1d186cd0d9e057221dc2fd073a0ac445a8bdf0be617c4788836505b10c6669c84170cba0c642a14119823210ea1d9c69f0765110e34b8415088511b60b18e4c88cf4674274445990ba008c080806a85130bd478840bf80022692052c28304fa029400a848b051202fa222c00f0d6627ca1dac4bf07690ea61d4844488a7276c4ae8249197d110e70989ee880307fc4bb42b1801e27cc158833d12ed0ac61dd8241001e10044f988b5088626e419f895d069e27ac15889f105e21e440a987930d8a0dd44d285a51fb6276c58489f70f821c6c35d8bb50ebd0ac663384ff0d8e2f047368e9b16ba16fc15883148887100400789f300820cfc4ae44418c5e1bfc0174401801e27cc19c898e86db22ac0b442ff913e0bfc194431b8c6e068a152cdd11f22317c3a0423d8e0e00b20f0c06f0f3e0d247d88213084a0c6c1f589cb04ca3a3a076ca0d00de27b206fc9eb00de280a066c53106da037a010c68515d600840f08e2c80430084259841518021a1460285750ae6196c0f487f915d61b1411e8d930ab6032c15280ed019e1e4450e80cd13350a963428c050aea10540108c0115d61fe411e8d930ab60784612423d8d0a2bac37d81e1831e3ad42ad40218d0a105432d8aeb0042075c152840081ef17846948dc5047900863428aeb004210543fc8c630a861bd4152865a80431a1420a8aeb0042078430b80f708033ad42a141e18d0a105432d820d0ff22bac6c986fd0a862e24206809280431a14602857500a610543fc865b15d607846b888e7003e00846c986fd080100863428c050ae610545758021088619fc22084e488871cb486e867708f510fe38c875c887714f429f841101da01da21cc639032510de178844f14f1102e2d58b8c87630ec409d4347868e36fa1fec2f51d5d0fde045883887930bd418043c18eca2744296852f06020fdc06e863714090e7e0368229073d0ece1088e14803b007464e439f85b60942189cd7b1582114c58940b7816e05e40ac42c5984e300211cc03f02dd07b66d981cf0c5504e61628238825704ac3b540dd81aa03741e040c1876204fa042c38b003101560f684e08077287c4e38a0d12d626141148f8c80330dec0428abb027200646fb8c03131d006655d8085027200644d68e3b13e1006655d8f6b010a04e41cf80190076055a00cc4cb0f6e3dac0428abb003204e418983b31be6015435480c08077169401d43b3982a26a21cfca17141230544f941398032015409c4313937227b44c789a509fe1c143c487a3155217cc2f8839f02ce35943a2883502e104e626587b71ed604e413d80c11be63b84130caef193d03061c683cd07923eea042c01900aa1edc55d8a1b010a0dec06040859ed61edc2658abb027209ec05386c5010a0e341e683c91f7640e200cc7b71576079400c8261138e28344f48c1118160fac4fb8f090b9603cc373808507f9006600c89e284c32aec0f282611312264c6fb898d0aba39f2130cabb03ca04741308313172e1edc7b58d29204604e413d43139ed628244de902113f22e342d2837b02ad098613089bd2042277c5c68af902fe3c643d1870d189e073a130c26110e22e5a130c7051dde0dec8c741579ed62aec370827b0d622aac20b8e4b03d221d4103848f0a86032c07480cd8dde0c4a060c7b71ed62aec50f89c713ee26cc2cb899d141a12ec60589e903ca25ac1a287d7007616942d480c11ce22aaa060ca0d11a2280c3178f770ed6032429180d3034500ee06083b300761edc55d86ef110207946948b8c81831edc7b58a1f20e200ee3ab87b7157600ec4e389f7136626745c68d2903ca25ac13080cd0202055c29180c084c3271c27f862d13ee2e342f2899d04c20f8608f830c80772aec848803b03db1c140f643b39ed6270c60b89f284c323444e389f7141a2e3425d85e900d60cb20f2c4cb0ad609843cc81e484c30dec2b584370f6e0ecc4d689a51366179c3bb8b971351079626583e10f6e14fc1bd80cb03ca) (q (ReplayFast.packedGroup 6 0x1c6c36c86bb09061dd403f800f00de001c4f2851b048a28746918588847f1b643dc423d835a284a052c6bd014a1aea11cce3713cd086e4f390270aa108660078a10841b15d4602420585e60f420fdc5f106c90786037800683a3086c2d4858e80470cd417a8b7d00460ff411083f0837b036423641ad82a632e2078c0f1135d000e0018a1e830f07a4725416d9c8603220aecc671a6e023a08bcfc90fa5044e2ba8e5e815f1d94320400d801a1fba02ac6670aa9002e17d81a2800f27bc00589f5000e1e4200dc5f30c321e8a003c00b015e044c00d8055131e27d400389ed000226943b9816d13e21c647a886c50d76057476089eb0d0200845da811682bb01544c7800b13ea0ac400389ed02ba00044d2877313ee05b44f887190d8a1aec057811300361af422280a51e62061c63388b5019202a41d08829035a05bc16c84c915ae0e5c6a481c1175206fc0fc81f301fe08c45be41ad800e27b43b989f708e200fa057c00b015d061e00389ed001627d43b985bf0f1e12ac238862482db002c4fa8e7902da27dc2f9800b13ea39b478e8c67116a10aa0b6c9f719b2002c4fa89f7007e39b463388b502da06f405485bf0c4905b64fb8f1d0471058666c816e82bb001c4f68777000e27b43b9861282af06f41c1862a8017001c4f6877313ee002c5ef837b134902fe7a083628017001c4f687731a52092c003c00713ea0dec00540198cda19c431a84328017001c4fa866100aa02fc228800b0032272a005c00b13d602fc1fd800f13e618bc4d28055131e22d454081fb03e6055c3ee87df044a086429641578c5e2a040fc83fb02ae012c1a28ed30fae0dfa0abc62f150207cc0fd8b2b07f6117c22d84ab084e0b7c06e85bd06fe14c207dc3fb0c5e13fc5408b9303f207ec0f980fb08be143410c8fdc827b0a840a040bf80aa263c4d282f7001627ac317813d0c1604f44e589ef1372002c4f5862f134a001c4fa8055131e151c3ba89f71be6352c2628cd71d8a02fc28b816313e221443e386db08662dbc05140bf972e131466b8ec5017e2b9a09ec9ef134a001c4fa87b7157604f44fb400b800e27d400587bf1fa227bc3708aab14da13041df40e78f7e1b845558a6d08260efa005c00713ea01544d28df3001626e434f82d113dd02fe1f39172801701544d28df3048227dc005800713ea11444f789370d32131466b8ec513e2022c38284ff10722b3a005c00713ea198402a800b003300644f7407d878e3f42005c00713ea0f1c73a8fd113ee34a45cb8186800f01544c780bf116a001c4fb8c671d8a002c4f58ec119b200ba005c00713ee01f42f9800f001627c46fc89cb088626e47628055131e319c15889f3116a310c07387a5072e055c4bb869913de006c36c8e13081e105c233816122d5055e0b7822900da0e7c33880a908ae01242df8119839e18b208bc6570eba0bc410b40e780aa263c17a800f13e61c0c3d0900713de25dc36c82f10d3202c613f86ba80fb37e44e5800b13e2001c22189b913ee3b1402a898f18ce0ac445a803f1b12111417a816f035a02a2003c2b100aa263c45a877513b602c403e8bb7000d01f628f851d0bd617bc2a5806b16f9001e05882b10eea01544c7800700fa27ba003c9db0a3e147445a895d08a631145d28007045208b403583311f2a38ca03ec00b13e21c6c7a88df91396006c02a898f05ea1dd44ed82b1116a01f44dc835307d63eaa058c00b13e21dd44ed83ad1bf2272c33087930b4a27bc00d813b0e3617841e985531ea2092403ec5750231002e1dd8055131e0bd402a898f001e0ac403e824118ce22d4736830d0f261e4418585a50b7e1b1c05880c9011e27ac3b588011046002a03ec35f12ee003c4f98055131e0ac445a82f504522d2c0368329065a27bc4f581a5003601f46588b8f0c6a1aac15986c50d9a03240d180b3016a103c53340af8f2627d202ac375015e27b44d280e713e2045c4fb8cd91d8a015208bc38b13ea045c6fc89ca822f039c4f889ef00361c6c1c48a79070e293c51883b50ad1039e4d282fd071602bc4f689f5001e27cc15889ef116a328c6d889eb13ee1dd44ed81e112ee2974487820b073608f202ac0af13da0e2c4fa800f13e622d46338f6503c60152057c7730cc20e2c4fa89f708760dd44d24055880227aa00dc0550f6e27d402a801b015e27ac07383ad1349039e158800f13e6015400d839702ba27b40b682fd131e401c195820d12ee1dd45f38248815f0ac400789f300aa006c1cb815d13da18bc05789a502da263c3ba89db05fa243c1958977049208145f340af80aa0eb400d405580360e5c4fb8055050a02bc4fa87a50e06197c35e40af80aa039c05789ea81cf003c0ae89ed00aa27dc00d83970ef22aec4f887a715ce17841d58085071607942118567022e1592057c47300361b8423b823f131e0dac5e6405582ba27b400d839713ee26940ab89eb015e27d43d387a515760152057c8b50f4e17cc2f88c6703c5006e0ae89ed116a02bc4f5801b13ea039c4fb8ec5070a263c1ba89a51d82335c633802e81cf02bc4f5815d13da006c4fa862f003e22d43ba89db01ce347c38183cb0e363f143358cd5032a27c421889170535039e3ba89db015e27ac0ae89ed003627d431780e703a222d44d282fd0ed60cc41338318870b3b1445a8ec10002319c4d2802f0be6) (ReplayFast.packedGroup 6 0x1c343858693077607b608e84ff081e07944c6855d18ca07b2207cca3133503a612481c3067211dc4ce80e90d321a1c6fb40e9819a092419c88a1038611dc4ce800501ee04740748395132a37dc386827b0926266c32a841700ee05d425386cd0d9e33640f540e981ee0334002840f0386315407482490e060ce423b899d05e21d6c3e3899b0f2616942a18d67082e128c4c641ab8356010a124c33908ee267451c898704920dec4cd42498672070c23b899d1472261c00282410f1a1e4c3d287a30b4a09242f0861d07ee119c4cb800f014b05ac29b80a48147066405140cd867212e423b899d099637dc3bb80cc89970ce4259899b08ee2674261ca3906f6261a066c4b90672263423b899d0aba03343d1420f841e31940b744b987620ce400284b9097f37e44cd44b988ee26743e3837b091638ec4c344b39bf20ec20c1c7a303061892258c3a3074a07aa153c059043109a602886a51f760a9c1344281802a0a04805418f99720b520a6c2f3076a3ba416a4005801e0534002818e895f03c41becb090571063e32f82d4829b0ce40a680051329053619c86c5094d00762b7805106fa05340c7801c86fb15bc1be44ad80a21a7c7d744a999720782253c7911335128e5848f5f130d126e1c2841b15550fde2f985f10f421d146b28e8907ee05c2241c059001d10d62f383e78b5610e21c7c41b0709033e1c780ce835f04540e581af022210d40df43b38e0a19ac3b58b970a2e144c28c84d70be6120a1c3c2250a61007673f801c859b10c435d419980b61a9417882cd02661c8c021409d8d4a0bc404e85070e6a04ca066c6ef023a0e541d881990a261c146e8870d032e03321a1c165000d03366bd8b7b0a2605a419c810b10022a3c6d080cc83333d6c2f684ff1b662be456f8f1916f606641c1858b039d0cde28d8f4f007e18047b98dd107cd062e1838343070d015619b80550316156c20a869f0cb607a451280cb1566265219bc4990d3e105451283b281ef1bbc14d8337050d015601084970932126c02a80f70ab634740ad9087225a17842b1846687671bbc10c40f78042125c24d8055082a128c1d9815b01ee44b2251c5a50d8a056c3c790272259126e34f8415144901560f0849709361ca402a449b8042281202ac49b092e11dc24c82f513c2258c08480550ed5126e24c8219227a11da24cc69f0419125e34f8fd281fb03f4233433b80920cec128439f8bc2119a173c2450f4d08de3438725046e0b9c33f875d073e195224ac1d71ebd103e207865489271a1c422449188a610ec03b448f95a205ba246c435085e0052245c79d08762aaa244c3852216001a243cd5317aa454c23344858aea2b5203dc07b13cd120e219884d10a206d4115816288ff195432e869f11cd11f608581b488ef078404c8477062626543df81e109961dcc4c587f318b111de3df81e11fa201f42d2898b0a2a14b41f589950dc2392c555837b14da21d2189c37b0ead046e3b2811a85bb178c189417182e20b720a0c2f5028111d617c80d282bf17b40af40a5909e0292239c5850bb911c62c2849a800f168400344678b3a001a07ec0fd000d116e2e4800688af173400344538ba2001a0b2c165000d05ae0b58006888b172c0034443891a001a21dc5cf000d10d630480068863125c003442f8c0a001a215c499000d106e248800682371d9c08d43138b4e0c4a075c0eb06190a2619c828886cf3d841b342e599260b92200c6a5086d0fc61af909087c7204416a42778d3209da06ec02701b9034634f80d080871a4c021435b80560d6a1e9c575086906ae34581aa865f12d419743c78d3e43021e2c5d31d550f0e372900484c7016413143bb91020b421dad0d904cd0ec664882b0875b45c407843aba0e2000a1d0cce306090e7e1f1854e870f34b418c43858b36001a1b5c5a3000d0d9660384150aea23dc37d43519f962862174c2e90eb9003e00783508387003c0e14245801e091201dc00f007504be007812e86bb003c68640a7801e029a131c00f04c50d06007834086af003c7fd4353801e3b8219ac00f1ae50cae007857a8633003c4c04305801e2322181c00f06b90bce0078a1685bf003c3e542d5801e2872168c00f13850af600785808573003c4f242b3801e160a158c00f13a90a6e0078998850f003c4b34285801e1de213fc00f0d6109b60078a0884cf003c4ff424b801e1aba124c5ab1335071e85181c6827710bc09d8cd4847f08b46588ae109b21c520acc1590b1d071e60c89e682971aec241858880b3016438d87bd0db604ae0e38aaa81332a8c4cd406f9546280202cc77500de001c04c851b00b102663b9809900de001c5518a0b140218bc095413b85721c5208dc6310c660d5a070c00f04d9026604c871b0db2213c35d806f075a1f0420d8375027640dc07040998236026412487750e361b6435d823f00de001c0a586970d021a645da824b0142197425a813b0f823a7c1cb8d1500ee0e247aa851b05aa137c622855c84971c6c36c86bb00de08fc0a58697176a42320a5c6d90295046e38d86d90d7608fc037811b0d2e052e32b83051c25046e38d86d90d7608fc5da82bd0e361b6435d8bb501321dd411f869900ae04ec3e0908d07623a7c1e1875f01420a1c1e2865d0236052c8408539028502663ba871b0db21aec11f806f09ce02647a483028493))) (q (q (ReplayFast.packedGroup 6 0x103417a876b1eee046a243c5150cb1120e0858f0a88f73a4c1c2431d863a340a229c63707fb06d418d43db85ea0b746e742bf8bd20afc313431b900e05bc08783fc861f08b461040dd89760c6c3b540af81ba02bc18743cf879e1daa099c5e502650f5e2d385e70a2a18e414e81b90a5a162401f8ea707ae0f6a11bc1d5046e0282221c62f1d8a14ac3b5824302dd0e462f085f308ce39ac3d441b98b7206e205bc5150a5e02dc2c642a985523e02190cf6907221242095c6e1025503ee07d8add0c5e1e9419083b2806f1b8435e86bb11ce4204725402b83da189a014c51318ca00da013c02b004e00a47c388a087430e84450443b8a2a16cc857442980663c4416c44279e2211b220ec513006d103628a84a487bb080c3b542f98cfa26a2005c2f90015038628d80e085330bdc14882cf106233aa066c42b0199002600483dd053110166f3848887df101423383850ad634741f744078836029400340f382ca0e042a1853d01e60af2202cdfd07090fa6278847087cf42943b542578ba60ec412b853e876b3d9c4e389e9085217d466743b186ca14fa1d5c9550f36268a1c0c0071aa6119a1b2c489090e14f21aec5e30bce27a21a0c9bb13ba302c4fc425788361222049c4430125050e27f8f150c5616940e0854302860fac12b432f83523e92119cabb01ee0dec87f41b1a28e2fe209fc37b20ed04ce2f4816e822b01d403986e706f606aa088c405000503de55a844515561e9c3d28acb0bc20e1420d8761210d0336203840c80b710c41c2400f88361b02002c0cd03860444178800501ee003c02186a500b604cc11981b10431003e0668115048a0cbc0f083ab173e003c19781e1019a044403f82d5022a0eac15c8305000a03dc08e81c3027e1a641da8c9318ce3b042588aca867319e435d432f819a044419782d500fe003a197c1150222033407b811d054e0eac15c85f707cd04560888483022904d60358169176220240874115819a070c07b8005022204d4007877704da01fc16a83ab05360c1408a813f0d320ed40dfcec5094d06de5728cb10846109c0c080b3085628b41f4414d95460b5209fc2f1027e1d7208ac07f05aa1c0c29b871d0002072c08a80f1075205340df816b0bce0d020a6c5e1068104fe03f82d505e20a6c5da814d00e6141409f8199800203c209fc2f10752342c29b874f027d05365da8cab0e9e1aea09ac1c30222033400280f70086066402d8c830d7a086200ec3c706ca01dc0e6801c822306dc0668111000604d40f082d5117e0ec209ac13501ee070c2ba81db019a044400181e1036e0532088c00f019a06dc16a81c3026a001419781110d3e2bac2dd83b08223044406681b70f3e10741ab432f836e03343c982d48223033417981110eee2e5c1364111819a06dc16a82f30f3e03dc0e1813500a20014199832f0aea12641da83570d8e1a4c24e80e50f1e16942d5809d08ce044400a432f819a06dc25982d4836f2aac19781b70f7e0eac19c85e10bce0e1420d800e867303340db87bf06f60d72197c1b70f7e0eac06681c3000a04d414d82f50ba610ec25e84c107621454197826d18523224133432f819a179c1d880f703860144349877708f60ae42118d7a836f03340db877705721dcc1bd83ab05032c2407841b7836e174c1d8843b0a2a033409a829b04da003c1bd828101ce3d741da4281819a0eac2f3835c836f357c00741ab813a106c6198007070a06dc14041358356033400280f7065e0ac41c08339155608640f2841b0d76001c09a838486730ce41d580cd03560dec202ce3b01e10e060d580cd065e0ac417982d109fe0ce41d580f70b4a08640f28f3f05710cbe19c83ab019a0bcc1c081ab05a2175c197800f019a0b442eb843b1ebe03c451c80cd05a2175c21d845300ee1c0c20280f117be10763bb8244865f0e040d580050386003c293837b013a143c555838d0836131c619832f1fc210721c0c339075606ac06682f307020dec078442d88620ea21e9c3f70f490e060668db104d90ce60d5837b03c203340d5800507020ec42d382d10a2a1efc52f82671fa22aac53684c1077e003a0d5c1ab019a0ce413681e105a2302c6234137996204dc33843398ee606aa166cf970f4604a43d24207840e08d45ad41ab8756033417980f703560b342f985f106723e5c0b74339819a0b541d580f703560b3419c82f305a213fc18287410d9a1b3c1ddcc6701510e5635d841b1ebd0ce62f982f304fa1e4c18285c10b7e0ce2166c2f305a213fc16a830518ce18a42df82cd067339b405442cd84920bca13ec70d085909267cb8cd9085a1e8a0d5c2d518ce0bcc08e82490be617c40d5424985e604740f6cf9719b21e8c38581ce83573e5c0e7409d8e5a0b3204dcf9703f5010e021809b013903a635d8f51083601da066c339114211dc4ce80cd049203a41da81ab132612e46fb41ab894603a41da8249019a070c19c8477133a001407b81ab077609f41ca89950e1a1c2c0f6427d8672070c07b8005019a092425181ab0e0619e435d800e835711dc4ce805107a615d43bb898d1612261c0d58703132a1af435d827d127601dc25a8480894703a41da8249019a0ce445081c308ee2674251868d132612e63878abb1336129e3c8879319b21b4c2e0802e894703a41da8249019a0ce40e18477133a03dc1ca89951bee) (ReplayFast.packedGroup 6 0x26cc637835505ea286c50188d10ade1ddc50680a71eee0a8436481bb0152033c0658a710292030c0e080ff0b4a2cfc31381290c59033e5598f370c860e1a061c05106aa04740a480c301fe28fc59f8467073617840ab409186fe1dac69f8278810b020c2228085090a2aaa042c445022a0212041c037133a0bd400280831a8e2612041c0371436267417a800511a2020c4ec85151aea169c06a82bf033a024408d89e88123047446885470eee0c6c18b8a0c81070d5408e8037133a0bd40028a1b1aba07944f48e3701fe020c2ba8ca6810727a428d819706ba23444e383b509fe302c6d98af91b160d846b2838280bb0dec81c4055806e25ac4ce80551686276202ac037133a286c501800512d601741bd89b30fae0bd44688445010601544f48f6f0736045450680a706b206ea041c44506f602141b287770579017601b896b133a1e6c6d589d9006e27a40838055878a2aaa023c4ff05ea2d043a38cdb1eee0c5201bc38b006e283c0238037027d011e01b809100aa01740418047078e12441bd8d030bc217b44f0856f08ce0e14662893b018603442564047848200dc048805500ba020c1bd8d030bc2031c02384910dee124a063cd03026a112c8ad404786aa1a1c2338385198a42045c481cd0eee0cac0638146806f001402e811d06f600dc4d68ee70a8e02ea01bc08300aa0dec3ab8005012201740238df3130e00dc04bcaab0616104c0c3403786f600dc49b867304fd011e1aa80cf06f61b8424589370d0e04d4007c4ff001e011c12e872b08bd024602a8083012201741bd8260812300d4555841708360dba02ac09100aa128a048c09700aa02446f9831d13a1025e02a80911be6020c04b81510bce2e5c18e89ce82a31b843428e0d0806410c39684130812239c23886c0812f025c01b40918122015402e8083034204742f3819b00a21a7c3bb89d107f22782048c08300ba0244067c3c70d3e033a048c5e701061b8402a87a30e061aec8408e4b17f207a40488df680ab01540ba40fb8ad6054202ac05500ba047404180fb0042068207dc5e702fe300a02ac05501f6020a02ac5e7010600d402a805d023a066e3d1817f8e1a1c2c4df8af9171a1e9c0cd817f039d003e555838d079a003c20d80ad10ea097a02ec1b100ba25944e98b430716265a0d8c05d02eb020c507803507260dec89940978e06300a02ec38b00ba025c6f9837b03f9025e04183930466017404186e1012e05d4042841508fe1af43818cf71806111424d4175810609ec34282bd01f60dec12b8aaa81f71b8460187030d7a239c8a38e4a812f020c3708777010a39d420a81d9078a07d422285d508fe30941f4405d8716017407d8175201e025a0bac23301f70174041803501f60dec1f884a481f700d4370868709260dec0678936806b1b8401a81b10109017602e899500ba03ec3bb8005210e05d40f4837b0eae27445ca8a3912a905d602e80fb012e1ddc00283a1210e0904041837b0eae456c1fb84fd09fe04d434f86570d8a2af43a18175055e0c54149830a826b26f46d8899e81f701741194097812e340a02ec77701f601740f4809081f737dc2614091800a2ea202ec08300ba1b8472590430d3e0acc840868f0d761c0c27784ed180602442b2405d80ba0212041c38b010503de17e862f098a1dac46985170269020e07b8a0f06f603dc77389ad05fa020c0f289d317be17cc3bb80fa81ef03dc1bd83fa81ef0e2c07b4203961202ea07bc37b010600143ab80f71a06179c130820320ed09861cf84450ad60ec207bc37b01ee37cc13040f786f600143ab80f7040709040138f1d1f2e00cc0b78169105202fc4c38203134103de1bd808301ee0e740f280f707ba11146da9091022b045455543dd800a009c3ab85e704920e744d1851b09060f720a8c15113c5128e1eb89d2889713fc1fb425584aa25b2101c2f50a56090c3b584a30405016e246805a863b179c18e43fb934e0e7455489f917be0eae3bb9022863b169c66c84a68107020c1bd838b1a2a1d5c6f989a7130e351c4b742559bee2e3c4c94069939a262c034897282d707e46ce844b18e9041e3bb8084817f36c42b082fd073a02fa041c38b0105025e09089630fc62652041c31d000a09041bd8083201212947458a3919ae3c7438281691052025c2ae90230bda1e844e482550a5608c2041c31d06f61d5c0b581070be60eac3bb808301f700141d089fd132e281c1448442810700141d080fb0be20fec51c87a1010503ee4d389ad130e26a438280fa8757274c4d08db11965041e1bd810682d7179c08383aa80b7016c233816b0029129e05b87a3101e09f2252cdb520f90fc651c83f10f42417a048c09106d502ae1c284670156433a202c12107df164c55a439f880a340a18ec3ef088a0dec18e838b073e1294202c4051b691296222838b000a0e7c3ab90910f461e9c349801397be400c00989a2873f159c3bb853f212234741cf43ef86f60eac1bd87770bce424218ec31d010a1ddc1f74405873a03da1f7c2bd06f60eac22283648757300c55a87a117be0eaa1b2c53d080a14fa18ec3ef141e26fc25282bd0a7e0dec18e8364894b169460b844487df0e2c1bd8d030bc2179c22283ee87f7264c3f98df70cda2aa45cb81a905510dde4cb8f5d140d09e61fd827906ee035415a44a381aa0c3208dc5010876)) (q (ReplayFast.packedGroup 6 0x1f670f8018806f00a403e8005006d01f6014807f00f200140078a19119a020c0f0807c80f3003c03c89d7139a262c01489d3115a2f042df85ab0b8207844ec8ec11e3a02a4144816080f300a403c800f140240f44fe8fa11cda027c04287731405021678e86391f2e19d203cc00500f200a401bc03700fd01e6002800f00522864466807f0106078403c40838a5614542d38d750a5a0bac0e98ec30f9d01e63bb807880ff003c4cd9161132d01f60078af50e4e28845058fc50f4a079c3d1862f0352135c154402980520ac40078df905a901361228b790571010e04180428053003c014898b13ae00044d0807f0052273402689b5001e275c4c58ec118ce22b464980c900022684090903b1e4e002c1854029800a00a203cc00f144233644669027083a279a026c00500522734228873b001e275c4c58c67192622b476080a9106e03243f0808f0002268409089732076094c026841f056a19241e4807c8053003c014919280ab078402c823c80530214014805503c2016400a8153158d015605180379d8200dc54b807900a900de3b38769006d028e00788cd1442282c317852b1f8e0bd4221876b1eee17cc6278639044a34dc2de808e80531dcc014409180620052014c085012200a40008ec100f21ddc05140798eca18cc03c40a3801e373c3b590c7134614543c780c50d8a025e38c83948053024454b8777001e2884813802913cd01e63188079015d024617a8085801e12fa041c2f106aa09a201bc52b0ed63b047d0803680ff04840c5407d80ca023c424818107fe1ad2034c059142501760b28a31014900be31786ff0d6600ba02ac52b1d823e848c2808f044a1dac01bc2fb06b60c243244031800226aa00aca13001f0e2c0078015006e1efc19a4015801e005402a80370f7e0dec10c807f0ee600c4073827e80ab003c158829b04ce00dc0f085150ee63d74136403780aa003e00a800f006e02443e3837b00d201f402e8bac80d30dec00a806908ee2eb2034c00f006e0244375837b0eae0214002801500d21dd47e88773090e169455584c11356195434b876b12fa2a5c6bf83c1137d01a60078083006f003c55d803680bb41546ae4037801e02140078069090e00dc1bd8059018100de0348487000a0174501899d13b20bd401b405d80d20dec02e40698eee00140078775002a1cec3c68af500d2280c4ce898513b2283417a843b081a2e647bb831080d30054002800f0e760f5c034408381220dec00a808281231f1c00a8fb50a922aaa041d0551429017600a8df3134602dc4d0405580ba005600a80550dd61a647b187c705e2025c06140558106005402a838b012227a402c89e08123005404180910146146c053837b01831d5c1f340a7802a020c0488a1501471f1c02a8abb0716016413186db13b2267450685a706ba08245c380a3138d024604180150f8e078419080df000a28540f08015157627643e38321133a2344001826306f603b44d98141045e0e6469340838106005402a80a701220d7c55d812113c202de2fb85a70c7200fc05b880f041d02460538055012238ec4d14091814e020c2fb8d028107024402a8015010640845ef837b1351024600a8abb07161cec02a80a7090e02441eb812081231d5c6148090814f021400ac0150182029c0018fd11f9e2aac1bd84b709820efc10c40c1802a099c060826d0c5e015415c80a7000607841bd80e0818300543b98003014f005402a82b906f60a0202ac05505e2030437586991ec6029c061c7c70dd632ac25e8ea28183015455d80550eea029c04280c11406271c6d189d88183015404287750e760f5c20240a785e21a943e3809795d22aaa048ce3b134d02163e3860f0915020e3e387190db611e202ac77500a901761bd835280ab1ddc00a82f3000609b41bd80359b6203c200ac38b001f003c3df8035002a017402a8083118a25fc50389e30416283c381812a8107003c23b803500ba062c02a807d1fa2169431d81e1062602144e8843b14aa36ac0488082810b003c23b805d0316005401a87bf0062025c13f4083833a14542968b8d0372020a02ec00f006a01f402a805d13c6274c0c68b7912ca283c03e87bf006204ac1e582ed04b6030202ec00f006a3f44189807d0f3e015413280050b4a18ec23b81e100ba0214048c5e313c1021631284fd171a06744e88dab087614b452a80838c4e0afc0e781c91d5e205440b8805192a1854087405d800a01f423b87bf06f60bb43ab8ca480ab1dd40074035806a0054007800508ee07843cf877504ca0dec3ab83cf006e277416e876a806f169c0754035802a003c0f087b7187e0dec3ab876b0a3607c200ac773001f0e2c01b8a15006e017402a811d002a1b8401b899d05ea001401a835513b2020c04b86e109160dec01b80351436271c007893681070bd450d88d1087614546ba85a70a5a03540ce82bf07d62fe432a8a0d0d3e271c27f83ed181618b41fe822b039d015600a8037133a25ac5a189d9006a017200ac037142a00dc501899d002a0ee44c24015806e280c02a808513b2020c08e8a1b133a0bd400288d106aa0dec4d98c6f0122271c02880a713d20994163813d1a7e2834349849d0186034436286cb037602741c180cf002a318406581cb02ce328407f8eae81a30a941b08742818709041698b011f760a3418a40a780a2) (ReplayFast.packedGroup 6 0x174035916a810f2a3c317873b032a021c29b87151a3e19ac65883df08660a440c081b7016628c42158457068501a60048af500d101ae22d86dd080d01a676082f50d1200ba013c01b00122bd40068c67004d00ce218836a804f26747608cd90881006e0068009141a00a429380091326009c01985470e760a2476088bd1926319c054887d00363b0445e8c9318ce051400080a910fa023c40680691c0a209c1dc8231100e1da40ee832d017a043c1f08ad680d3179c60185230b5600fc38984d50c320562019c0091326009c45e873b0002324c6338ec1135202a4047887d00660bd43b58c3f056a017400d80690be20a240ee40698f462bfc38180b308561b0c1b58283091900ce2f385ab00360a72013c8bd2042277c6338c931d8200fc013876918ce3b04649808f01a60cc2013c6011ff90036007873b001200a4293899b1416288431786ff1f8e01a42a3806b0ed2009c019814f001a2e4c1ec852501720c32040c48d06d50036007862f0dfe3f1c3b4803302c621e40a78e0510063ddc46686d700c22914255830d017230e400683df1f921894572811f0f422cfa013cfc70c5e1bfc66c8026807b08b401e40278a42009a035c00f1eba282a034c00f14423f1c31786ff119a279c034851d0a3e3194035807f92162b82034c62f0ed63af417d800f144223344f3821b0c02096202fcca306ed011e0078068806f0e742fe4027801e18bc466816302d221e4005876b1eee0a440f981f714fd00263b9800880271c843e084788013004c004800f0e76056a004c01300fe002401380470102017c0008e6d006d02064fd800f0e76418c1208bc10b7e17042248e6d01de02a441c81710e8e18741244047804e0024009807f010239b4023805f006f269c6338f1d075600fc3c987910b7e1b1433a8195006d017e0098ca3004d011e007807f0026009c736873b0052149c83180c50892319c2df80c9108e27ec78e8c671cda25f40fc824d18ea225c27f85f31739009e00780290012004c39d807f14020054013809d138a151400782411e3a233417a8f970066022c4158839017e26c4051874702e2017c031804681471b14365839502e2308a04ec00f0d261ddc06689e7204e2b2c3d18703014e43f41ca857500a20d5457f8eb501ca03f2013c00f00262804004873b005201fc2938983004e27142a28d791bf6003c78e88cd0bda36cc79f8af9189e053c0b38863037636ec2e34027801e37ec0078009140211446f9807f0bda028a004c01300123cbc7368ee9008622e405485ab0bce300c65c827d0e7a441a004c00f002601fc4668a0118063d9c2f3870d004e090400489c5171a2be42d685a9189e059c0dd80468013003c33084510eee279c5848008804f003c2f388cd0e7619846f98983013a27145c6854515f216b462781cf004e0fd204ec00f0cc211446fd8009956a179c28d80091831016e166874480871b342da878e804f17dc432851b1e9e3bd475e832f1e1611f413e4013801e01fc0138013144200044d98a1b015e285201bc09d03dd004e013803700861ddc00789fd140233740094043806e009c03f80a5008602dc060866100021e3c4d685a519b20a2416c8a0f072e016c39782831e2d030646286c502a61b4c36882f50d12000404789ad19b20a241ca81670e063c6a05bc8c5031a278c5b28c671d82324c3d3803f011e3194258816709b231a2021c7770002004e3c882f10d1a1b140a98097089e027421f89a31b6a1d5c2858b651596010c00940a5801e01fc013803704822864052800f0512336433080b7073a158456882ff06d90296013807f001e33643628a190cc2030405289b081830a241ce82d8816f26c40578014814f003c4f3896907c6181c6344037804e00dc6f989a7001e28044fe8791012f1b1404b8152806f003c013807f0cc200a42938037143223146c3897f03f23b046498c67049a283c04780ef019221ec41c88470036094c0b385f10f461c0c1ca86c5014e31d201bc777006d02be2358096814b025c50940379be6009c03f8037014a1e42053c04903d5029676086610d8a054c3688719072a268c5778db512de2a646338b65007e03bc41c888304a6006c38981eb15ae049c5594037801e37cc013866113ce409c3d1803f006e44dc3b28601159211b201bc00f0e0600da051c00f0f461c0c4c186610052149c051913702d61d94318884310963dca051c00f006f26c436283951425009e0078027006e27f43468a0314020bc40374037804e00dc50d809984c6285201bc03700fe3b047978027013223142d585e7192600fc05486b301b205ba04cc2f10d1a01be6018ab50f4232e42d586c5030500de007807f051219842f38bdf1bf62ad42f3851b183200dc564800980120cda013c027001e01ba013c027001e1d52013c0271972003c013807f130643cc89b864b0eca1d9c1f581b30196198401485e70d662d5414e402780fe009c04c86d30da23cbc14480a90d6605bc2d580d88133003c8798ba8810b1364236407f932201fc007840e80ff003c03f899d13361e4400789971336198436281530e320e544c3875701070e74214407f801e026203cc28300b500de28d8ef51e9e18042ff82bb08d900a6007803704ce0b5401482f30d8e223c1584037801e00a403c803713ae089c0f085ab01ad00de00780372325)))) (q (q (ReplayFast.packedGroup 6 0xc45d6406f83aa239c6dc405d803a01e404c801b05e21a04037808100ba04840af876081031c6436c8395046e36e203cc2f1003600740eb827700f22674000846480f3006c010868100de115c014805d019e059429e80f30ab2119a02ec031132900a634087190255007600d8029003a37cc03c80030562086407886d9017216ec040805d0231020628a85e70f461c0c0a5405d80ba0de47af80e908361c7c0404079805201e4014801d0246006c09480c3016e027402f80151d8a02fc39d86d907ae017417a82290d663c445be816702de058c0a78091106a214440587031cc6082c71587a30ce2006412184551da60e42094c029003a37e4091c73b131602bc45689cf12e6319c76290e318861acc0368b7d02ce023c16d88150b7e09443c78fc90246072208cc2450f461c0c048401d8052007403cc797010d019e0578001134100760148079003a04845818df9013a01ac0698067159600fc191823a81b7057c4f04079803a00a403c812081230de4074407985e2006c34c8df9002a1cec36c83d700ba01e42f0846706d612dc7af40798f46060c38185a500f21af200ec029003a00f4048898b016e057c4c6409185ee000404e806b01a614d4057403d934201540af89a2803b00740488994803b00a400e898b016e264c4c385bb0c723b14262808b106600f200ec01b0db2007417b8001019645ea021cc2f06c5007600d86d90d321cec4d080cd1c26195c62a83d707d608442998c3301b6420420d895506aa0072014c02900360a6c0218df301e2000c08c82450266086208cc0f1026a0862021c1190086086208cc12901e100a60148284805f22944d489a312de26ac36c8c07021a267a014c0291be600bc4ce8987026a2652017c029023240e450a8087154600ba08cc0291be6046406181350029046632f801b0232006c596828b0cb904d6017801b0bce04ce3d18aff0e063d4410b83791a21046639d88a5135225bc6338ec513561b64603899f04523364621806d02de02a416d84f90b7e0cec08c402980361a641788029133a04cc4c68b650e06265436c8c07016104ce0148993016e2674178801b0d3201bc7628c4319b2022c419803d005e265201ec993016e261c3ab839d0ac238fc01e4097845a09ba014c029010e0bc400d8699012e032c0218014812f025c20a87a5002a1c0c095c6d90161025e70980148053006c04b84171ebe00a2067c16508ae0e0204bc01b0d32006c32a865b0d8a07a43c785a51985010e34c828b1c2500a600089ab0d321b645d0401b8016099c006801b05e6078477480b88037002c153800d8016010c133800d048a000c05c82f31d820c146498c6701520922006c00b00860ae4122800304ce02e4014800d019e03c400d80b90d8a086404b87190b56146c0a540cf82520a6a006c0b904da0034067801b84321e3c65c85a50035033e05c86d10da60c14633808f18863b1463281668087002c0218777019d04a600080b88087002c0218028801f003c0c74127801e11ca03dc00f00f5047e00783508237003c6564115801e071a087c00f0471041e00781a681fb003c0ad40ef801e1c9a076c00f0afd03ae0078cc681cf003c2a240e5801e0dc206bc00f01ad038600783e2811b003c04640df801e089a06ac00f128d034e007902681a3003c5f540cf801e0d5a066c00f2235032e00790fc8193003c80040c3801e4132033c00f00cd03060078906817f003c46640bd801e0b7a05cc00f05a902de007899a8167003c4b440af801e275a052c00f143102760078a0a810f003c510407d801e2712035c00f13cd01a600785de80c3003c500405f801e260a02ac00f1361010e10c800d005e00ce007814c805f027402e83a9085e00ca006c00f0536066416a400b801e002c500800d13fa002401781e1008622e44c88e6d1e5e051440980010b561dd40d38e37161605dc57b402f801600244fc800d13fa280c607800f155228043d181a91cda22e47628b6518ce2d9c33a802d81923a2415b8a8f00f9009e016876a8037017404e842d000d0036007800b14022a8c007800b1402264400089a7005227ec0358f5e8017003c004800b03c2003450585ab1782281c02c80c4801b003400d8009001611dc0078a1915ea009c0f0909f0c5e0bd41508ba90ed612ec0f98523052206d442a8133061a16b4030817d02f218a472a81d0804f003c50c909f15ea18bc0f0802705ee1dac291805509fa1b24156802e80ab0bdc25d862f0ed6427c23a8298804f427c31781e105ea0a843b58523004e13f4364802f9e060d9c7758746804f0bd431780c901de0a4441981f3061d006e004800d15ea002c23b81e11e5e18bc760800119260324077883300be1da414881f3045a32c419481df057609c2006c00f00aa002e0078009001600345058ca3140d0036007800b02b600247e3862f0dfe24ac0068d4514321e8c0f385f302ce058c41a885105ea2e3c3b58c7122e50036007815b15ea3b04633802e80170024014800d00362bd4760802700d2319c649808713d203bc441808f019218bc39d800b08ea0cc2005c76b152604ec005408795ea0bd404380a399b608bc1a640879d82319c64980ef110620fc064808f00022854317876b0a8e26cc39d8087072e0ea41948b3f099208b405e87151932068a043c087074e0ca41168291013b) (q (ReplayFast.packedGroup 6 0x3e8401540018012000c00c82b916ca0024000800d04320d4c38183791ebe293c716841711fd00663bb80188003002400c80030eee0ae45b280090536006c00680190172000407886870e0605543f38f5e8033002400d800305e609b4382804f001202e400c8df90561006600c801b001200fc1a9800305e609b438280bd001a0c0c3d2839700a209fc10c805b040a32348b4828b1ae1016e65e828305860dcc64683d080a3002405c8415176e39a200cc01b001200fc1a982f304da000c00683050172006400d805104fe016c75a828b0ca9016e1458d8c80a3002405c8bb71c7900fe004800300360bcc1368705007e013e5b282b8807f002405c830500360bcc001826d007e0066158801919b23e5c762816e807f002400d82f304da003424b82d109fe0904001870507a61e8a011cc4f1675002e66d8f208013013c0058005001200fc00d80a5016e02fc07e805100d6034c6328f1d1f2e1e8c0b48703151e016c03e8af910ca36cc0f6811d0212296c053851f0d0e008c02f405b80d619842288021015e01ec71086f0807f00fc027c7730015012e3fd88ac807f0014028801b01fa002c004804b1142265c2ae898d18ce00fc0af898b0042262457c8c4f1cda009a025c0510016012c00d802501fa1984027801b12ca06344f182f51e221acc63480850f45012e00d80fd023a016c00d80fd156e013c028801b01fa047400580090002012c4d6818d13c6319407d8193141e169410385f880b72adc027801b12fe319c17a806d19b23c440f585bf022e03640e740518eee002a027cf970d6639b4018cc67004f3c740b78e7901510076077801d010d0066736809f1f4202a2005c01b0016009c05f80b7013a02cc052834505ea006402f822901c22df4082810100621dd40434031972e3b141de82aa8033009c00580b304820064016c1e10f361dd403540198036027405280b7068a03f407780eb01222e5c1d283a31d8a0fdc2f681690c421f84547804f005a0062013c02700161bbc00d8031114211dc4c98953132e26744b68b9704aa08a42f985f10eca1d9c25082aa8063002c013806700621bbc00d80fd01321c145cb8aa907420bd42f985f107461a240b78e6d16ce02a2018c6ef0036281c462897f12ca0bd4036889b13c600c43ba80fc806308a41968101020a401c23483a30556059c16d83bd1c8a0572013c0670482002c377801b01fa009c6fb899312a6265c5b287a315520e941d185f102ce05a43ee8a8f08960fdc02780190c4200b6193812c804f006c07e8241004e0e84633802d1cda3c740188f9719b20172018c70515522d9c1d1805a805b006c63383a1140e310c76282f519b205bc018802d015100c63c88297052900b624f8f5e804f006c07e8241074200044d489ad0e0a310c6338e6d16ce016a005c031005a02fc05b809d00be062c17a8229200e0cb40d2800b03c20144035851b1516009a028c02d00621dd4005c0b70316002c02f801b013a029400a80f905ea08a419680ff200e069405f80fd01de3b147cb87a319622e3c338816f0bc2034c31a8423036a159405a856f156609fc6c1402d80620474033801b01fa006c01688a11bee264c4cb896d0f462aa42f985f1074605bc16b8b67077500b60e1805101321c145b2802c813325ec17a8f970d1201b466c8f1d00bb39e40ee402d8e0a2aa43d185f30be2319c7368b67074200b40f540518386006c50388c512fe0bd4114900700da1a241d283a308d2073c0b781170151012e00d80d1031a10e2018c11d00360014005863b0096078423b8051017e027405282f5097600c402e81210a2a169c52a876b033a0afc1ed845280bb07843ba806b0932302c03e403183c21dd4018405180ce012e002800b0482047400d80fd00a2012c05f80ef016e02740528091155201f417a83a507461e8c34f85f1041a05bc1fb8cb10242187452a83b30c6a06d2025c01b01fa09040258df71326265c3d18aa917060fda02dc0a9062a016a025c01b01fa047402882850742090408e805d013237e402581208133319c7368f1d01323e5c66c81cf022e077204cc70515522d9c258404b800a002c293801b18ce0e8431d811d140e270476282f519b2310c0b481cf0fc2211c0258099022e2e0c66f4099823a10e42d28a571acd0176002800b0ade076c6f44051803603f402e80510196027455480a480bb006c4c989971b62261a028c757003603f40028001074226a44d6870515521a245b38e6d096100c6018809d00aa01ac17b85e30a361dac60d862f00fa018416e8499015d00c600d809900ba1a7c0288499006200041fc89a28133000432689a68123027400d80a501fa039c07583f7023d006e002801a8103319c66b844080df1a5c2b381d9082a39d40c884810a12049a023ca05118227844df810d12f9006e0378047003501be00d80679546078202ec00105f100c6033898a80531a0423d867e803b032c3d2401b8e7600c4043802900360f5c057401b8062021c014801b003a2ad40eb8f5f019500a6018801b003a00a402e806f002901760408014805300c4043801d003600a46f9849500a900a600d802103ae0bc413b802908ae1ddc0358b0901e60152018c01b003a017403780310eee285406d89d08063006c00e8495006101e62d585e70f4600fc31c81bc8063006c00e805d00de) (ReplayFast.packedGroup 6 0x1c005802d00a61a04362865507d61ddc064407580021a0443b406f8002001c01681d714f1014e34080530e3207546dc8e13015a02843bb84470cfd00b603781e1005a06b2009c001012a004a037c02d02a601d44d5844901fa01bc03cc09b17bd01d639d802d13562854037c06f000d00b6551802c803b001c3308a1b003a26b2037c6610039016e03c89d8805b197c02d81e100de01d458280fd011a2c24016407580020174003406f8cbe000400387190d7601b620d8a7880d31a3421b40638002017602e8a788043000438c80950671007617e80828017001c3b9800100c61b140058007004200e43c7877701fa033489a88cb0039019683780c480c700040038063184e100a031c0070016018a010c00700160084031c77701fa3b9c3c88a410d8e337202ec07508b606aa029ce650001002e00387730002001c34580530072009402d800b003a0174162806313c2232c08189d880c71a2c38c81d51b721b647098139014210f423082e880bb00b44658a0313b2039413282c080b71ddc00340538002001c345802100721ddc012800b003a00b408488cb140628546338173043e1c64131867f0afa324c21182210aaa0cc401bcec1011d00b64f489dd064a3b0466b8c9318ce0e7478880a9091d00764b58b0912b5002e4d989551b6a268c3d18a5b18d21c0c21182cb1215001e01b8007001600b4059400b800200dc00e80a500aa047400381e100a602bc2d38d75033a00e417e807d057e039c316800b02fa073a029c001006e027405f8053069e008c024805f00d6043403e4053800203d41a5801d006e027400381e1005e04547ed856b1fae04c46f384c1002a0f2c0604049800203d408940478c5a17a41c1403b917e274a01bc067000d00c61a08031006e3ba450340379816041a018cee9138100760038059003a0052017c039000100760038059140a0004003802f003a07fc02c87751356258c4be8bc913c100be000801d03fe001c02c8039005e008c023402f800e01640f088bf13a10076003801b80b200360a984a8800f003400e800d00aa001c000809d03fe017c7b28086801b006c07e801b0f2e000400d800703fe261400689b3141a0bf401789e90a362344105876b0cc63062017c001141a07fc4c2822905fa1cec011805300de401c1cc839b005e05ca006c00d003603f2006c01b1366001c0068796805f271c5068985045223444b5803b068e0404024829305b604dc26c84d108b9003600081ff0e7628344c2822905fa23448038399073605cc00689e902160b8c487400d941a26141148023001a25ac4e3803b068e01241498c3b05b5006e018802f07e2006a018c01b1c7600c2019c4c70126150a017c547003600bc019803700b642442fd82fd14723c4442e80bb1c12059c0b481250202145413980dd08d9016e0008033005e001c0ff88bf139e164c8b34033800200bc00d8007006242442f0805b004a01741c48e2d0066007c1598069015501768438a0505462e6a019c0011c5a0174209827500650176000807700d20f0c170846708c611bc867405b800200e45e9838900a300f4716801e806701d4716841b186500c600d873b00660004003801b03fe00c2022d081008a1062018c4c518ce00c200fc00100ea106c1648c33091a007c13a8b23070900f653c800080672d4c66b80328063335c762816f101e20bc7b28030805f2a8c003802300360034017802512c226f401e8a071cda3a2c78e81fb048d00f600d802f19ae1cec5a980338be20bf42138a38805f001c00680230a4e151c00d863b004a00f402780bb005e0a8c019404f97a600fe2128000807b0004011800d004a149c2a3863b0e7607fc05d802f006700142628c6719ae3b140b78167101e1ffc410882f192a20d401880491cc6038c111803300c6337c3118792806700141008252806315f40cf82fd073a15841b48e3f012d00be7b289708037001c00d803d000226a46da8b97135a07fc017401b807e001c551800113523b140118955001a267c00d8aa90f4a1e9c4d687110be607fc0b3896f106a01241148e628037008c4aa88a51352006c4d684ff172e112c7368d790be600c2011c001069615ac10a401b800226a4762873b03fe25bc0248023120608a4127400d8002105473a81d9001a2f641ea4007800e006c04e8055010e0184035862f05fa09ac3b5401b800e3f0400280070036283446889e9136618bc17e876b1d82147c28e807f045a0cc40d1881f106213ec53f86d1011e1e4c0bd8cea8037001c00d8033009b40845a940339d822a9404040178002116c20d84890b29001e0038547002d001e0039191000e00cc50689d901fa23444d9862f0e76319c64982fd1d82019404780a30ed6221411f82248067001c02689a9139e3b042dd8c6719b2324c06c82fd006501360038aa51d82020401fc0cd0f25001e2a38007002f02fc04e8055010e0184065862f05fa310c5688cd70ac2022c05d845910660c041b1828f0c91001e00d8aa3000d003622d8eaa800f00040048a7900ea116c20d800d071e001c1648559002d002657a800913f500ce78881dc805700047ed845b14f1006e4d488a5136600660df89a6801b116c246838e8013281450a8ec1010100161838001800a00040f080090065000600480b900020ac42dd801b00060bcc00c8245009a))) (q (q (ReplayFast.packedGroup 5 0x6407e802907590026004801d0002002400280fd000e007c01c818500560254010805c8057001401c80fd011a00a65ef818d1946408a010c33f0869007e3bb8009800a03f40038009212217b400f833f12b5007e000800501fa001c0048053003e008484885e7042600a400590eb111e0144362807300e2011432e4029800a03f40038009003e0084120803f009e031c4d6402180021a7c43b401f867e03b2004c001000a03f4020801f20be01341ce8008803f000400280fd004243ac6b78001000a0104010834f01fa00a455190eb003e29e2014c09d019603aa010c547000a047407e811b073a1e9c55a85f10be600ac06f8af501aa1e9407b8c0e800b001400383ad00ae071419e8d60800b015c0028039004200cc83c402180ae001403a8029007200840c24039810e032c06987a6805300040028075000e0ccc01c8053005200cc0038053001616ec062403380d20002014c001005201d404a840102a629e40008509082232e422d803280b70cf402f40578eee0012014c001046a0f92002c007000a00a4029c33f016500a60008005010e015404e800701960cf402f81ff00c2047404380bf1d8a2ad43d380d30bda17cc01580f7015d009617e8c2a80170cfc4ac4005800a0a12004c0071b6a268c4cf87a7063e31aa002c0070012345408e81c5086a000400480071a2a00e4199802d000a440436c801f007900160008009000e345401c8af504960ccc016811d0016319c0028bdf0bc201940148703004a0e2420d807714620bbc05840298e6e00a43d2402d8002015c011856b1f163f5c1c481af0b4a116c6f38077018a14dc14f40098002002c00381ff005a047401c80091e5e22fc00c83ef000900b67bc833f19ae319c4b0889912be3b140f14009800207fc00480650002002408e81ff0072319c0028389146200b2021c06d000100160028af5141a280c072821d13b218bc76088d30a6646140b6402586d60e140c48d0a801300040ff800b000e00ac7bc8025001100a62f882e4804b000453c845b01120e3a00cc0010ad629e47c584c11fad002e0008007135222944d983ad03fe0062003c0070ee6002c0438055000e1ddc584806a803b000434388768017001c3b9865f001600a4021802501fa001c00e80790eee1292021c00b005203f408e8043040626aa021c0fd005b1e4c0668a39073a0bf402140299546002c003879103c203f43628063075e340a005c0070ee601bc003802d0016014c01483f3000e00b4014868100de1cec33086c50caa0fac2d58e2900b500a6037807b0f1e1694016800b000e0394066856114722f7c10f87030bc21ddc014407b80de) (ReplayFast.packedGroup 4 0x3e8401b4001800a04bc078800304da002c18c8013050e0df40068009000200b2009c39d0841002e0028219001600f436e801680230014182400d800a02e2000cfeb0001002e1a4800080130d2c000400580020dd4002400786ea0002002c005000e006c02d4005800200140f0800700120034029800b0a2a16c400982130a5a0fac0084013800e0034849800503c2014c004800b0b622f045d3805903590036004800503c2003400d8001015e145410985a714f2375c3718014801b00040208009000a078400980010082003408e8009000a07842d5803b1972035c5e086cd0d9e22e44dd84ff08163e84023400d80020104004800503c201640ff800d002701840578da300f90036006800480130004004834f007e0edc0034009800a001c0048013003a00040028009002607840038333008203d400c801b014a01ac03e810f0bc603fc0a1401b80ce0012004c0070012006c00ecba72126001c02980051dd2078200dc001001200140f08041003200c408a809c801300140f0877500120154030809d004a01aa004c01b000b00740048005000e0eb400f805b038a2f7c025809a803f0cf44bf401d8012001c68a8009000e016c0038009000a00bc00e802301fa0eb466b8ea918ce3a2c7368027151222a200ec009000e016c0028009000e)) (q (ReplayFast.packedGroup 3 0x1425740098eee0006002800903c209b4005800f0572000460582d0800300140f08013057207840038005001a03c40978cb9000a0044000800d089a0ac42d886cf0d9a316431b82cf15ed004e00282b90a3601241228a5b050d003e3ba800880170004006800504ce1b1c004800f03c10026002800304da001c00280350003000400282f28003000402c80088003001400380f100060e741738777000a0a9c0068aa3000e001410c800501e2000c51c80010db21c0c02186ba8003001c0028111000e0002004c00504310006002826d000603c400082b1001a0014133862f230a310c66b8ec502ce0014006801104ce) (ReplayFast.packedGroup 0 0x10ee6001c00280030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469377 : (runProg 6 (evenMask 217) (s2469377,get4 s2469377 0) p2469377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h94 h96 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469377 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z870,Z4151,Z870,Z870⟩,Z1716,Z2401⟩,⟨⟨(R u7 Z293 7),Z3823,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1043,Z1851,Z2674⟩,⟨⟨(R u27 Z477 27),(R Z3969 u53 53),(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1232 27) 57),Z2034,Z2805⟩,⟨⟨(R u6 Z651 6),Z4045,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u94 Z1514 94),(R Z2274 u112 112),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3489,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),Z4167,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1745,(R u48 Z2444 48)⟩,⟨⟨Z315,Z3907,Z315,Z315⟩,(R u94 (R u70 Z1097 70) 94),(R u6 Z1909 6),Z2690⟩,⟨⟨Z529,Z3987,Z529,Z529⟩,(R u27 Z1333 27),(R u57 Z2081 57),Z2837⟩,⟨⟨(R u7 Z700 7),Z4079,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,(R (R Z2327 u105 105) u125 125),Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z951,Z1778,Z2551⟩,⟨⟨(R Z391 u137 137),(R Z3929 u53 53),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1144 71),(R u70 Z1949 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z569,Z4007,Z569,Z569⟩,Z1389,(R (R Z2167 u105 105) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z739,Z4109,Z739,Z739⟩,(R u96 Z1618 96),(R u48 Z2345 48),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3706,(R u6 Z262 6),(R u6 Z262 6)⟩,Z999,Z1826,Z2594⟩,⟨⟨Z443,Z3947,Z443,Z443⟩,(R u96 Z1191 96),(R u71 Z1993 71),Z2784⟩,⟨⟨Z612,Z4026,Z612,Z612⟩,Z1440,(R u123 Z2215 123),Z2910⟩,⟨⟨(R u65 Z821 65),(R Z4127 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1656 1),Z2382,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z4155,Z876,Z876⟩,Z1722,Z2421⟩,⟨⟨(R u7 Z297 7),Z3866,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1053 u69 69),Z1880,Z2678⟩,⟨⟨(R u27 Z484 27),Z3973,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1277,Z2049,Z2813⟩,⟨⟨(R u70 Z668 70),Z4051,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 (R u94 Z1519 94) 96),(R (R Z2297 u61 61) u173 173),Z3098⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3501,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u27 Z907 27),Z1751,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3915,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u94 (R u70 Z1103 70) 94),(R u6 Z1920 6),Z2694⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3993,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2124,Z2841⟩,⟨⟨(R u7 Z706 7),Z4084,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1562 96),(R u48 Z2331 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,Z963,Z1795,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3933,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),Z1958,Z2765⟩,⟨⟨Z577,Z4011,Z577,Z577⟩,(R u96 Z1412 96),Z2181,Z2886⟩,⟨⟨(R Z760 u32 32),Z4113,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 (R u94 Z1626 94) 96),Z2360,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3756,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1003,Z1833,Z2613⟩,⟨⟨Z451,Z3955,Z451,Z451⟩,(R u96 Z1198 96),(R u71 Z2000 71),Z2788⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,(R (R Z1454 u61 61) u157 157),Z2252,(R u57 Z2928 57)⟩,⟨⟨Z845,Z4131,Z845,Z845⟩,(R (R Z1687 u105 105) u113 113),(R u48 Z2386 48),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,(R Z4159 u53 53),Z884,Z884⟩,Z1730,Z2427⟩,⟨⟨(R u71 Z303 71),Z3898,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1067 6),Z1886,Z2682⟩,⟨⟨Z501,Z3977,Z501,Z501⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),(R Z2063 u112 112),Z2824⟩,⟨⟨(R u70 Z677 70),Z4056,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u94 Z1525 94),(R (R Z2302 u61 61) u173 173),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3521,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z921,Z1763,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3919,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),(R u6 Z1925 6),Z2698⟩,⟨⟨Z554,Z3997,Z554,Z554⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2846⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1570 96),Z2335,Z3247⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,(R (R Z976 u52 52) u148 148),Z1799,Z2583⟩,⟨⟨Z427,Z3937,Z427,Z427⟩,Z1158,(R u7 Z1968 7),Z2770⟩,⟨⟨Z586,Z4015,Z586,Z586⟩,Z1416,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2896⟩,⟨⟨Z792,(R Z4118 u53 53),Z792,Z792⟩,(R u96 Z1638 96),Z2365,Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3810,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1028 u5 5) u53 53),Z1840,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,(R u96 Z1207 96),Z2005,Z2793⟩,⟨⟨(R Z628 u69 69),Z4036,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2259,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z852,Z4136,Z852,Z852⟩,Z1698,(R u48 Z2390 48),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3471,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4163,Z894,Z894⟩,Z1741,(R Z2432 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3903,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1895,Z2686⟩,⟨⟨(R Z525 u91 91),Z3981,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u94 Z1312 94),(R u57 Z2074 57),Z2833⟩,⟨⟨(R u7 Z691 7),Z4060,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1545 27),Z2317,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z945 u91 91),Z1773,(R Z2511 u53 53)⟩,⟨⟨(R u1 Z377 1),Z3925,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R u70 Z1941 70),Z2742⟩,⟨⟨Z562,Z4003,Z562,Z562⟩,(R u27 Z1379 27),Z2158,Z2858⟩,⟨⟨(R u71 Z729 71),Z4104,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 (R u94 Z1614 94) 96),(R u48 Z2340 48),Z3257⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3689,(R u6 Z255 6),(R u6 Z255 6)⟩,Z986,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2590 u113 113)⟩,⟨⟨Z434,Z3942,Z434,Z434⟩,(R Z1184 u32 32),(R u7 Z1977 7),Z2780⟩,⟨⟨(R Z601 u5 5),Z4021,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1420 96),(R u123 Z2202 123),Z2906⟩,⟨⟨(R u1 Z802 1),Z4122,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1649 1),(R Z2377 u112 112),Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3817,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1035,Z1847,(R u123 Z2638 123)⟩,⟨⟨Z468,Z3965,Z468,Z468⟩,(R u57 Z1225 57),(R u48 Z2022 48),Z2800⟩,⟨⟨(R u6 Z638 6),Z4041,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 (R u94 Z1510 94) 96),Z2269,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z860,Z4147,Z860,Z860⟩,Z1705,Z2395,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z4152,Z872,Z872⟩,Z1718,Z2408⟩,⟨⟨(R u7 Z294 7),Z3824,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1045,Z1852,Z2675⟩,⟨⟨Z478,(R Z3970 u53 53),Z478,Z478⟩,(R u57 Z1234 57),Z2038,Z2806⟩,⟨⟨(R u70 Z661 70),Z4046,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u94 Z1516 94),(R Z2275 u112 112),(R u123 Z3087 123)⟩⟩,⟨⟨⟨Z35,Z3491,Z35,Z35⟩,Z902,Z1746,(R u48 Z2450 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3908,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1099 70),(R u6 Z1912 6),Z2691⟩,⟨⟨Z532,Z3988,Z532,Z532⟩,(R u27 Z1334 27),(R u57 Z2083 57),Z2838⟩,⟨⟨(R u7 Z701 7),Z4080,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1552 27),(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3632,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z952,Z1780,Z2560⟩,⟨⟨(R u65 Z396 65),(R Z3930 u53 53),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z574,Z4008,Z574,Z574⟩,Z1390,(R (R Z2168 u105 105) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u48 Z743 48),Z4110,(R u48 Z743 48),(R u48 Z743 48)⟩,(R u96 Z1620 96),Z2346,Z3301⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3746,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1000,Z1828,Z2606⟩,⟨⟨Z446,Z3948,Z446,Z446⟩,Z1193,(R u71 Z1994 71),Z2785⟩,⟨⟨Z613,(R Z4027 u53 53),Z613,Z613⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R u123 Z2216 123),Z2911⟩,⟨⟨(R u65 Z824 65),Z4128,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1670 65),(R u48 Z2383 48),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3427,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z4156,Z878,Z878⟩,Z1724,Z2422⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3868,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1055 u69 69),Z1881,Z2679⟩,⟨⟨(R u27 Z490 27),Z3974,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),(R Z2059 u112 112),Z2814⟩,⟨⟨(R u70 Z670 70),Z4052,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 (R u94 Z1520 94) 96),(R Z2298 u173 173),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3505,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z911,Z1752,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3916,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u6 Z1921 6),Z2695⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3994,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2126,Z2843⟩,⟨⟨(R u71 Z714 71),(R Z4085 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1563 96),(R u48 Z2332 48),(R u123 Z3242 123)⟩⟩,⟨⟨⟨Z162,Z3642,Z162,Z162⟩,(R Z972 u148 148),Z1796,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z421,Z3934,Z421,Z421⟩,(R u71 Z1153 71),(R u7 Z1962 7),Z2766⟩,⟨⟨Z578,Z4012,Z578,Z578⟩,(R u96 Z1413 96),Z2183,Z2890⟩,⟨⟨(R u96 Z771 96),Z4114,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 (R u94 Z1627 94) 96),Z2361,(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3767,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1004,Z1836,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z453,Z3956,Z453,Z453⟩,(R u96 Z1200 96),(R u71 Z2002 71),Z2790⟩,⟨⟨Z622,Z4031,Z622,Z622⟩,(R u94 Z1456 94),Z2253,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z846,Z4133,Z846,Z846⟩,Z1693,(R u48 Z2387 48),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,(R Z4160 u53 53),Z886,Z886⟩,Z1731,(R Z2429 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3900,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1069 6),Z1889,Z2683⟩,⟨⟨Z504,Z3978,Z504,Z504⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),(R u57 Z2067 57),(R Z2829 u53 53)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4057,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R u94 Z1526 94),Z2304,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3524,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z925,Z1768,(R u57 Z2497 57)⟩,⟨⟨Z368,Z3920,Z368,Z368⟩,(R u7 Z1124 7),(R u70 Z1935 70),Z2699⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,Z1375,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2847⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1575,Z2336,(R u123 Z3254 123)⟩⟩,⟨⟨⟨Z188,Z3663,Z188,Z188⟩,(R (R Z977 u52 52) u148 148),Z1800,Z2586⟩,⟨⟨Z428,Z3938,Z428,Z428⟩,Z1163,(R u7 Z1971 7),Z2771⟩,⟨⟨Z590,Z4016,Z590,Z590⟩,Z1417,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2898⟩,⟨⟨(R u1 Z795 1),Z4119,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,Z2372,Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3811,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1031,Z1841,(R u123 Z2625 123)⟩,⟨⟨Z460,Z3960,Z460,Z460⟩,Z1212,Z2011,Z2794⟩,⟨⟨(R Z631 u69 69),Z4037,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2263,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z854,Z4137,Z854,Z854⟩,Z1699,(R u48 Z2392 48),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3472,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4164,Z896,Z896⟩,Z1742,(R Z2433 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3904,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),(R Z1900 u69 69),Z2687⟩,⟨⟨(R Z526 u91 91),Z3982,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2076 57),Z2834⟩,⟨⟨(R u7 Z694 7),Z4061,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1546 27),(R (R Z2323 u105 105) u125 125),(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3608,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z948 u91 91),Z1774,Z2541⟩,⟨⟨(R u1 Z379 1),Z3926,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z563,Z4004,Z563,Z563⟩,(R u27 Z1383 27),Z2161,Z2859⟩,⟨⟨(R u71 Z730 71),Z4106,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 (R u94 Z1615 94) 96),(R u48 Z2341 48),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,Z990,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z437,Z3944,Z437,Z437⟩,(R Z1187 u32 32),(R u7 Z1978 7),Z2781⟩,⟨⟨(R Z602 u5 5),Z4022,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R u123 Z2204 123),Z2907⟩,⟨⟨(R u1 Z804 1),Z4123,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1650 1),(R Z2378 u112 112),Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3818,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1037,Z1848,Z2639⟩,⟨⟨Z469,Z3966,Z469,Z469⟩,(R u57 Z1226 57),Z2023,Z2801⟩,⟨⟨(R u6 Z642 6),Z4042,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 (R u94 Z1511 94) 96),(R Z2270 u112 112),Z3052⟩,⟨⟨Z863,(R Z4148 u53 53),Z863,Z863⟩,Z1707,Z2396,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3422,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,(R Z4153 u53 53),Z873,Z873⟩,Z1720,Z2419⟩,⟨⟨(R u7 Z295 7),Z3825,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1048,(R (R Z1875 u5 5) u53 53),Z2676⟩,⟨⟨(R u27 Z480 27),Z3971,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1235 57),Z2040,Z2811⟩,⟨⟨(R u70 Z664 70),Z4047,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u94 Z1517 94),Z2276,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u27 Z903 27),Z1748,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3911,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u94 (R u70 Z1100 70) 94),(R u6 Z1915 6),Z2692⟩,⟨⟨Z533,Z3991,Z533,Z533⟩,(R u27 Z1336 27),Z2086,Z2839⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1553 27),Z2329,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3633,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z954,Z1786,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z3931,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u70 Z1951 70),Z2753⟩,⟨⟨Z575,Z4009,Z575,Z575⟩,Z1391,(R Z2169 u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u48 Z746 48),Z4111,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u96 Z1621 96),Z2348,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3749,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1001,Z1830,Z2607⟩,⟨⟨Z448,Z3951,Z448,Z448⟩,(R u96 Z1194 96),(R u71 Z1997 71),Z2786⟩,⟨⟨Z616,Z4028,Z616,Z616⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),(R Z2218 u105 105),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z830 65),Z4129,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1673 65),(R u48 Z2384 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3441,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z4157,Z880,Z880⟩,Z1725,Z2424⟩,⟨⟨(R u71 Z301 71),Z3896,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1057,Z1883,Z2680⟩,⟨⟨(R u27 Z493 27),Z3975,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),(R Z2061 u112 112),Z2815⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4053,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R u96 (R u94 Z1522 94) 96),(R (R Z2299 u61 61) u173 173),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3517,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u27 Z913 27),Z1754,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3917,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1923 6),Z2696⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3995,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2844⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1564 96),(R u48 Z2333 48),(R u123 Z3243 123)⟩⟩,⟨⟨⟨Z163,Z3644,Z163,Z163⟩,(R (R Z973 u52 52) u148 148),Z1797,Z2579⟩,⟨⟨Z424,Z3935,Z424,Z424⟩,(R u71 Z1155 71),(R u7 Z1965 7),Z2767⟩,⟨⟨Z579,Z4013,Z579,Z579⟩,(R u96 Z1414 96),Z2185,Z2892⟩,⟨⟨(R u96 Z777 96),Z4116,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 (R u94 Z1628 94) 96),Z2362,Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3769,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1009,Z1837,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z454,Z3957,Z454,Z454⟩,Z1202,(R u71 Z2003 71),Z2791⟩,⟨⟨Z625,Z4032,Z625,Z625⟩,(R u94 Z1457 94),Z2257,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z847,Z4134,Z847,Z847⟩,Z1695,(R u48 Z2388 48),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R Z4161 u53 53),Z889,Z889⟩,Z1733,(R Z2430 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3901,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),Z1890,Z2684⟩,⟨⟨Z507,Z3979,Z507,Z507⟩,(R u94 Z1306 94),(R u57 Z2070 57),(R Z2830 u53 53)⟩,⟨⟨Z686,(R Z4058 u53 53),Z686,Z686⟩,(R u94 Z1532 94),Z2306,Z3198⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,Z928,Z1769,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3921,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R u70 Z1938 70),Z2729⟩,⟨⟨Z558,Z4001,Z558,Z558⟩,(R u27 Z1377 27),Z2154,Z2855⟩,⟨⟨(R u71 Z726 71),Z4102,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1576,Z2337,(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z189,Z3665,Z189,Z189⟩,Z978,Z1803,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z431,Z3940,Z431,Z431⟩,Z1170,(R u7 Z1974 7),(R Z2776 u53 53)⟩,⟨⟨Z596,Z4018,Z596,Z596⟩,(R u96 Z1418 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2899⟩,⟨⟨(R u1 Z798 1),Z4120,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),Z2374,Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3813,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1032,Z1842,(R u123 Z2629 123)⟩,⟨⟨Z463,Z3961,Z463,Z463⟩,(R u57 (R u27 Z1220 27) 57),(R u48 Z2016 48),Z2796⟩,⟨⟨Z633,Z4038,Z633,Z633⟩,(R u96 (R u94 Z1508 94) 96),Z2264,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z856,Z4138,Z856,Z856⟩,Z1701,Z2393,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3475,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4165,Z897,Z897⟩,Z1743,(R u48 Z2437 48)⟩,⟨⟨(R u71 Z313 71),Z3905,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u94 (R u70 Z1091 70) 94),(R Z1901 u69 69),Z2688⟩,⟨⟨Z527,Z3983,Z527,Z527⟩,(R u27 Z1325 27),(R u57 Z2078 57),Z2835⟩,⟨⟨(R u7 Z695 7),Z4062,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1547 27),(R (R Z2325 u105 105) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3610,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z949 u91 91),Z1775,Z2547⟩,⟨⟨(R u1 Z383 1),Z3927,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),(R u70 Z1946 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z564,(R Z4005 u53 53),Z564,Z564⟩,(R u27 Z1384 27),(R (R Z2164 u105 105) u122 122),Z2862⟩,⟨⟨(R u71 Z732 71),Z4107,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 (R u94 Z1616 94) 96),(R u48 Z2342 48),Z3292⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3697,(R u6 Z257 6),(R u6 Z257 6)⟩,Z993,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z440,Z3945,Z440,Z440⟩,(R Z1189 u32 32),(R u71 Z1988 71),Z2782⟩,⟨⟨Z609,Z4023,Z609,Z609⟩,(R Z1425 u91 91),(R u123 Z2206 123),Z2908⟩,⟨⟨(R u1 Z811 1),Z4125,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1653 1),(R Z2379 u112 112),Z3351⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3820,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1039,Z1849,(R u123 Z2640 123)⟩,⟨⟨Z472,Z3967,Z472,Z472⟩,(R u57 (R u27 Z1229 27) 57),(R u48 Z2025 48),Z2803⟩,⟨⟨(R u6 Z644 6),(R Z4043 u53 53),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u94 Z1512 94),(R Z2271 u112 112),(R u123 Z3083 123)⟩,⟨⟨Z866,Z4149,Z866,Z866⟩,Z1710,Z2398,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z4154,Z875,Z875⟩,Z1721,Z2420⟩,⟨⟨(R u7 Z296 7),Z3854,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1051 u69 69),Z1879,Z2677⟩,⟨⟨Z481,Z3972,Z481,Z481⟩,Z1269,Z2043,Z2812⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z4049,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,(R u96 (R u94 Z1518 94) 96),Z2283,Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3500,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z905,Z1749,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3912,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1102 70),(R u6 Z1918 6),Z2693⟩,⟨⟨Z538,Z3992,Z538,Z538⟩,(R u27 Z1339 27),Z2117,Z2840⟩,⟨⟨(R u7 Z704 7),Z4083,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1558 u32 32),(R u48 Z2330 48),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,Z957,Z1794,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z405 65),Z3932,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1952,Z2764⟩,⟨⟨Z576,Z4010,Z576,Z576⟩,Z1395,Z2170,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u48 Z752 48),Z4112,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 (R u94 Z1624 94) 96),Z2354,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3750,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1002,Z1832,Z2610⟩,⟨⟨Z450,Z3952,Z450,Z450⟩,Z1196,(R u71 Z1999 71),Z2787⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),Z2251,(R u57 Z2927 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4130,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1679 65),(R u48 Z2385 48),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z4158 u53 53),Z882,Z882⟩,Z1727,Z2425⟩,⟨⟨(R u71 Z302 71),Z3897,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1063 6),Z1884,Z2681⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,(R (R Z1293 u58 58) u154 154),(R Z2062 u112 112),Z2823⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4054,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u96 (R u94 Z1523 94) 96),(R (R Z2300 u61 61) u173 173),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3519,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u27 Z916 27),Z1760,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3918,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2697⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3996,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2845⟩,⟨⟨(R u71 Z720 71),Z4087,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1569 96),Z2334,(R u123 Z3244 123)⟩⟩,⟨⟨⟨Z164,Z3645,Z164,Z164⟩,(R (R Z975 u52 52) u148 148),Z1798,Z2580⟩,⟨⟨Z425,Z3936,Z425,Z425⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2768⟩,⟨⟨Z580,Z4014,Z580,Z580⟩,Z1415,Z2188,Z2893⟩,⟨⟨(R Z787 u112 112),Z4117,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 (R u94 Z1629 94) 96),Z2363,Z3318⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3773,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1027 u5 5) u53 53),Z1839,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z457,Z3958,Z457,Z457⟩,(R u96 Z1204 96),(R u71 Z2004 71),Z2792⟩,⟨⟨(R Z627 u69 69),Z4034,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u94 Z1462 94),Z2258,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z849,(R Z4135 u53 53),Z849,Z849⟩,Z1696,(R u48 Z2389 48),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z4162,Z892,Z892⟩,Z1736,(R Z2431 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3902,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),Z1892,Z2685⟩,⟨⟨(R Z521 u91 91),Z3980,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u94 Z1307 94),(R u57 Z2072 57),(R Z2832 u53 53)⟩,⟨⟨(R u7 Z688 7),Z4059,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2311,(R u94 Z3199 94)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3546,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z931,Z1772,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3922,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R u70 Z1940 70),Z2736⟩,⟨⟨Z560,Z4002,Z560,Z560⟩,(R u27 Z1378 27),Z2156,Z2857⟩,⟨⟨(R u71 Z727 71),Z4103,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1586 u91 91),Z2339,(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z190,Z3666,Z190,Z190⟩,Z984,Z1806,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z433,Z3941,Z433,Z433⟩,Z1176,(R u7 Z1976 7),(R Z2777 u53 53)⟩,⟨⟨Z599,Z4020,Z599,Z599⟩,(R u96 Z1419 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2903⟩,⟨⟨(R u1 Z800 1),Z4121,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1647 1),(R Z2376 u112 112),Z3323⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3816,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1034,Z1846,(R u123 Z2637 123)⟩,⟨⟨Z466,Z3962,Z466,Z466⟩,(R u57 Z1223 57),(R u48 Z2019 48),Z2797⟩,⟨⟨(R u6 Z635 6),Z4039,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 (R u94 Z1509 94) 96),Z2265,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z858,Z4139,Z858,Z858⟩,Z1704,Z2394,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3488,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4166,Z898,Z898⟩,Z1744,(R u48 Z2439 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),Z1905,Z2689⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,(R u27 Z1328 27),(R u57 Z2080 57),Z2836⟩,⟨⟨(R u7 Z697 7),Z4078,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,(R Z2326 u125 125),Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3611,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z950 u91 91),Z1777,Z2548⟩,⟨⟨(R u1 Z386 1),Z3928,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨Z566,(R Z4006 u53 53),Z566,Z566⟩,(R u27 Z1385 27),(R (R Z2166 u105 105) u122 122),Z2869⟩,⟨⟨Z735,(R Z4108 u53 53),Z735,Z735⟩,(R u96 (R u94 Z1617 94) 96),(R u48 Z2343 48),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3703,(R u6 Z261 6),(R u6 Z261 6)⟩,Z998,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2593 u122 122)⟩,⟨⟨Z442,Z3946,Z442,Z442⟩,Z1190,(R u71 Z1991 71),Z2783⟩,⟨⟨Z610,Z4025,Z610,Z610⟩,Z1428,(R u123 Z2213 123),Z2909⟩,⟨⟨(R Z814 u145 145),Z4126,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u1 Z1655 1),(R Z2381 u112 112),Z3352⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3821,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1041,Z1850,(R Z2643 u113 113)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,(R u57 (R u27 Z1231 27) 57),(R u48 Z2028 48),Z2804⟩,⟨⟨(R u6 Z648 6),Z4044,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u94 Z1513 94),(R Z2272 u112 112),(R u123 Z3084 123)⟩,⟨⟨Z868,Z4150,Z868,Z868⟩,Z1715,Z2399,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469377 ok2469377)
