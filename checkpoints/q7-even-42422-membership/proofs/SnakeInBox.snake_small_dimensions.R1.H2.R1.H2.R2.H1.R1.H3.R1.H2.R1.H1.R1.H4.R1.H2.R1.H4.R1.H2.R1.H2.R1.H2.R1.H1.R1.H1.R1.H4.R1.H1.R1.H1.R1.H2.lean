import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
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
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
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
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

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
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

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
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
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
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727060930637) (lf 57349) (lf 57349)) (node (lf 33537051025421) (lf 3408159) (lf 33537051025421) (lf 33537051025421)) (lf 12416639127) (lf 8781650092566125297806)) (node (node (lf 1812062219) (lf 140753663541456) (lf 1812062219) (lf 1812062219)) (node (lf 29140078370853) (lf 3227973) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 14967038151)) (node (node (lf 25839664226311) (lf 68727329366077) (lf 25839664226311) (lf 25839664226311)) (node (lf 10994736881380184383498) (lf 3391851) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 55531042021381) (lf 69825498701903)) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526761) (lf 1425454) (lf 97318524526761) (lf 97318524526761)) (lf 129206375243915) (lf 16443547813))) (node (node (node (lf 4630683653) (lf 62129856897071) (lf 4630683653) (lf 4630683653)) (node (lf 990878240020267148) (lf 3424553) (lf 990878240020267148) (lf 990878240020267148)) (lf 35737953542169) (lf 132506252353741)) (node (node (lf 13624500363) (lf 138554908508340) (lf 13624500363) (lf 13624500363)) (node (lf 125905692565637) (lf 3342667) (lf 125905692565637) (lf 125905692565637)) (lf 69823350956063) (lf 6241869899)) (node (node (lf 113809185431691) (lf 2089087) (lf 113809185431691) (lf 113809185431691)) (node (lf 59926403915789) (lf 3482023) (lf 59926403915789) (lf 59926403915789)) (lf 1026937276964839556) (lf 123710025097375)) (node (node (lf 47832446984199) (lf 3211529) (lf 47832446984199) (lf 47832446984199)) (lf 106114751733905) (lf 12249124504285601103884) (lf 16040911015))) (node (node (node (lf 2617434119) (lf 132507192090799) (lf 2617434119) (lf 2617434119)) (node (lf 12819095707) (lf 3457327) (lf 12819095707) (lf 12819095707)) (lf 864792845495992472) (lf 1761493)) (node (node (lf 42333143932933) (lf 7986913385) (lf 42333143932933) (lf 42333143932933)) (node (lf 100616656707719) (lf 3391829) (lf 100616656707719) (lf 100616656707719)) (lf 106115691307167) (lf 68725718605853)) (node (node (lf 7600842263877932630150) (lf 141304358985975) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96768634421388) (lf 3424633) (lf 96768634421388) (lf 96768634421388)) (lf 127008023109831) (lf 141302345490649)) (node (node (lf 31337759301653) (lf 3440913) (lf 31337759301653) (lf 31337759301653)) (lf 4094107701) (lf 1695823) (lf 7584161833))) (node (node (node (lf 2751602693) (lf 8855513644349823500462) (lf 2751602693) (lf 2751602693)) (node (lf 12953297049) (lf 3178813) (lf 12953297049) (lf 12953297049)) (lf 16845889723) (lf 16443416773)) (node (node (lf 112710479126669) (lf 69827243499579) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716705222823) (lf 3408225) (lf 101716705222823) (lf 101716705222823)) (lf 1441187619047702584) (lf 139103322218653)) (node (node (lf 29139004497941) (lf 141304359002337) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403519221931) (lf 3473789) (lf 131403519221931) (lf 131403519221931)) (lf 118760746303684) (lf 1925349)) (node (node (lf 50029859659787) (lf 3424537) (lf 50029859659787) (lf 50029859659787)) (lf 16443154581) (lf 122609573945547) (lf 16846282987)))) (node (node (node (node (lf 1106053) (lf 68726792429613) (lf 1106053) (lf 1106053)) (node (lf 51129237020685) (lf 3522847) (lf 51129237020685) (lf 51129237020685)) (lf 16577454263) (lf 123709085573325)) (node (node (lf 5033385995) (lf 140753663295664) (lf 5033385995) (lf 5033385995)) (node (lf 55528894275589) (lf 3211591) (lf 55528894275589) (lf 55528894275589)) (lf 68723570745373) (lf 14430036119)) (node (node (lf 43433863553039) (lf 14020088513050675347516) (lf 43433863553039) (lf 43433863553039)) (node (lf 129204361732267) (lf 3244397) (lf 129204361732267) (lf 129204361732267)) (lf 117111747322053) (lf 52232909873183)) (node (node (lf 954862087250813060) (lf 3285391) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106114751783081) (lf 1687630) (lf 106114751783081) (lf 106114751783081)) (lf 128656686538890) (lf 7449944167))) (node (node (node (lf 13221601413) (lf 69826438324303) (lf 13221601413) (lf 13221601413)) (node (lf 34636696870927) (lf 3244331) (lf 34636696870927) (lf 34636696870927)) (lf 35737953443865) (lf 123709085524113)) (node (node (lf 24740152582155) (lf 8523800663) (lf 24740152582155) (lf 24740152582155)) (node (lf 1026919682631049348) (lf 3539277) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 34638307647519) (lf 8255168603)) (node (node (lf 96217938927759) (lf 69827243663455) (lf 96217938927759) (lf 96217938927759)) (node (lf 11068532857727317475340) (lf 3277173) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 43435608825863) (lf 140202699579551)) (node (node (lf 100615985504407) (lf 3457291) (lf 100615985504407) (lf 100615985504407)) (lf 7084346957107568115856) (lf 112713566560397) (lf 1108016365720617126))) (node (node (node (lf 11208351879) (lf 140203907735759) (lf 11208351879) (lf 11208351879)) (node (lf 8191210140077751713934) (lf 3195187) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228358203) (lf 7852499029)) (node (node (lf 81000834017446539126980612) (lf 206716105818216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005338427527) (lf 3359063) (lf 127005338427527) (lf 127005338427527)) (lf 140200551866543) (lf 68725987057741)) (node (node (lf 1187857) (lf 141304358756543) (lf 1187857) (lf 1187857)) (node (lf 61026049810447) (lf 3539321) (lf 61026049810447) (lf 61026049810447)) (lf 1035945575462789254) (lf 141302345474265)) (node (node (lf 10268893333) (lf 3178773) (lf 10268893333) (lf 10268893333)) (lf 4094074917) (lf 52232104534031) (lf 1925227))) (node (node (node (lf 4899282949) (lf 1974385) (lf 4899282949) (lf 4899282949)) (node (lf 15101075613) (lf 3277119) (lf 15101075613) (lf 15101075613)) (lf 1126004372998013082) (lf 1761367)) (node (node (lf 112711552835717) (lf 140204713140411) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166412513444) (lf 3514795) (lf 101166412513444) (lf 101166412513444)) (lf 12953575609) (lf 139103053652125)) (node (node (lf 46731190509573) (lf 141304358772929) (lf 46731190509573) (lf 46731190509573)) (node (lf 131403384971431) (lf 3383707) (lf 131403384971431) (lf 131403384971431)) (lf 50033081294923) (lf 7315726437)) (node (node (lf 10404369013426501148682) (lf 3195163) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 3825655847) (lf 122609439695047) (lf 16846250155)))) (node (node (node (node (lf 1089541) (lf 110016382146554406048989228) (lf 1089541) (lf 1089541)) (node (lf 10478164980977407000588) (lf 3260709) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9076653869361651826838) (lf 132505178595529)) (node (node (lf 10403029131) (lf 8389566517) (lf 10403029131) (lf 10403029131)) (node (lf 99517413531813) (lf 3424585) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244527) (lf 123709622509721)) (node (node (lf 25840603750407) (lf 141304224768245) (lf 25840603750407) (lf 25840603750407)) (node (lf 102816082649227) (lf 3260783) (lf 102816082649227) (lf 102816082649227)) (lf 117111478853765) (lf 69825364418591)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 2080894) (lf 132504104607919) (lf 132504104607919)) (lf 59929625468997) (lf 7986864231))) (node (node (node (lf 882795696851353733) (lf 69826438291503) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 52231030431767) (lf 3391789) (lf 52231030431767) (lf 52231030431767)) (lf 106115288719529) (lf 8265082710607389065360)) (node (node (lf 42334217674763) (lf 69826975162455) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628003282983) (lf 3490127) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608856891438) (lf 8255135771)) (node (node (lf 113810124955787) (lf 69826975227967) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390292645) (lf 3211639) (lf 97318390292645) (lf 97318390292645)) (lf 12027736550504451858438) (lf 1843297)) (node (node (lf 100615985488007) (lf 3293453) (lf 100615985488007) (lf 100615985488007)) (lf 483381) (lf 121510062301325) (lf 7047274569))) (node (node (node (lf 13356032135) (lf 140203773485231) (lf 13356032135) (lf 13356032135)) (node (lf 15100797085) (lf 3326259) (lf 15100797085) (lf 15100797085)) (lf 4228341803) (lf 7852433429)) (node (node (lf 112709673787531) (lf 206716105719864) (lf 112709673787531) (lf 112709673787531)) (node (lf 1035927981128999046) (lf 3359067) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 140200551833759) (lf 51132995575837)) (node (node (lf 97316511015053) (lf 140204578693311) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328850567594852390) (lf 3219847) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 7047028805) (lf 17248821465)) (node (node (lf 14564139161) (lf 3293461) (lf 14564139161) (lf 14564139161)) (lf 7852171301) (lf 61029271330831) (lf 7315742763))) (node (node (node (lf 4899282969) (lf 1657386792662171752) (lf 4899282969) (lf 4899282969)) (node (lf 15101075601) (lf 3408193) (lf 15101075601) (lf 15101075601)) (lf 33539064438813) (lf 7986667591)) (node (node (lf 7527046286980976582794) (lf 139654822969530) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32438747504683) (lf 3228003) (lf 32438747504683) (lf 32438747504683)) (lf 1153027620231119024) (lf 1135030266232406172)) (node (node (lf 10182981059645284720644) (lf 141303419248833) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 131404458746023) (lf 3506559) (lf 131404458746023) (lf 131404458746023)) (lf 50032947060747) (lf 7852630117)) (node (node (lf 102815008776331) (lf 3326235) (lf 102815008776331) (lf 102815008776331)) (lf 4228309015) (lf 122609439694991) (lf 62129722712141)))) (node (node (node (node (lf 565253) (lf 62129856929871) (lf 565253) (lf 565253)) (node (lf 10478164998020038557708) (lf 3211559) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4362543159) (lf 132505178595473)) (node (node (lf 11476787339) (lf 13724936101521842143284) (lf 11476787339) (lf 11476787339)) (node (lf 125906229469349) (lf 3162443) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 119311307448473)) (node (node (lf 81605370723237347941498886) (lf 1153060609606975708) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1053944579064422538) (lf 3375473) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125907840311429) (lf 123710025162959)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833321) (lf 12249052438445024641036) (lf 7986798631))) (node (node (node (lf 319495) (lf 110621361578709332567834670) (lf 319495) (lf 319495)) (node (lf 10551960982613777399830) (lf 3522861) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115288703129) (lf 712789)) (node (node (lf 24740957921293) (lf 140204310192311) (lf 24740957921293) (lf 24740957921293)) (node (lf 10847144912193109417990) (lf 3227987) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200686117051) (lf 68725987057755)) (node (node (lf 113811198697607) (lf 14093884496544902529086) (lf 113811198697607) (lf 113811198697607)) (node (lf 96768634470564) (lf 3309943) (lf 96768634470564) (lf 96768634470564)) (lf 113812943986823) (lf 193520556818524)) (node (node (lf 963870386017198214) (lf 3293455) (lf 963870386017198214) (lf 963870386017198214)) (lf 1532085) (lf 936861435992506508) (lf 62129454227497))) (node (node (node (lf 4899086343) (lf 131407143362735) (lf 4899086343) (lf 4899086343)) (node (lf 12953313425) (lf 3359031) (lf 12953313425) (lf 12953313425)) (lf 8254873643) (lf 16443449557)) (node (node (lf 86321394720901) (lf 69827377979483) (lf 86321394720901) (lf 86321394720901)) (node (lf 7046766629) (lf 3244383) (lf 7046766629) (lf 7046766629)) (lf 1581121) (lf 139103322218709)) (node (node (lf 14027202705) (lf 9445881521099197104318) (lf 14027202705) (lf 14027202705)) (node (lf 91277957943849737030778894) (lf 3342715) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 119311039013063) (lf 876645)) (node (node (lf 32437673631771) (lf 3277079) (lf 32437673631771) (lf 32437673631771)) (lf 12416622741) (lf 12322920488879339945998) (lf 8255266891))) (node (node (node (lf 1006739467) (lf 141303419363537) (lf 1006739467) (lf 1006739467)) (node (lf 1008911880251736208) (lf 3522881) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 35738221977629) (lf 14967054551)) (node (node (lf 17043571204107) (lf 68727732084797) (lf 17043571204107) (lf 17043571204107)) (node (lf 58827831894059) (lf 3391845) (lf 58827831894059) (lf 58827831894059)) (lf 42336097181701) (lf 53332690034719)) (node (node (lf 117108525703317) (lf 1157563658807279808) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781442908838841073806) (lf 1277980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12175328519691929477130) (lf 7852564517)) (node (node (lf 102265185853578) (lf 3473693) (lf 102265185853578) (lf 102265185853578)) (lf 7986405399) (lf 131405532684431) (lf 59930564993069))))) (node (node (node (node (node (lf 90117) (lf 68727060930605) (lf 90117) (lf 90117)) (node (lf 51129237069837) (lf 3440927) (lf 51129237069837) (lf 51129237069837)) (lf 16577405111) (lf 8781650092566125265038)) (node (node (lf 2885804043) (lf 140753663541424) (lf 2885804043) (lf 2885804043)) (node (lf 24741763391493) (lf 3260741) (lf 24741763391493) (lf 24741763391493)) (lf 33538661785629) (lf 16577716439)) (node (node (lf 43431850270727) (lf 68727329235005) (lf 43431850270727) (lf 43431850270727)) (node (lf 10994736881380318601226) (lf 3457387) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 11953940561512800755716) (lf 53332689936415)) (node (node (lf 810733705035423876) (lf 3227907) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106114751783085) (lf 1572928) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461643) (lf 15369543845))) (node (node (node (lf 4630814725) (lf 69826572574799) (lf 4630814725) (lf 4630814725)) (node (lf 1302559) (lf 3457321) (lf 1302559) (lf 1302559)) (lf 4362543157) (lf 123709085556881)) (node (node (lf 7453250302387237781643) (lf 134705476960436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 810742502202318980) (lf 3391821) (lf 810742502202318980) (lf 810742502202318980)) (lf 34638576082975) (lf 8255152219)) (node (node (lf 87420906365063) (lf 69827243729007) (lf 87420906365063) (lf 87420906365063)) (node (lf 59927477723149) (lf 3506545) (lf 59927477723149) (lf 59927477723149)) (lf 1630279) (lf 140202833862815)) (node (node (lf 10256777044238889312262) (lf 3326217) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 132504104607913) (lf 114912724082885) (lf 16577781959))) (node (node (node (lf 4764917767) (lf 140203907735783) (lf 4764917767) (lf 4764917767)) (node (lf 14966579351) (lf 3506479) (lf 14966579351) (lf 14966579351)) (lf 864792845495894168) (lf 1753300)) (node (node (lf 42334217674757) (lf 7986913337) (lf 42334217674757) (lf 42334217674757)) (node (lf 127005875314855) (lf 3424597) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117039) (lf 53332555767885)) (node (node (lf 7600842271574581174410) (lf 141304358985967) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1433647) (lf 3449251) (lf 1433647) (lf 1433647)) (lf 118211393151111) (lf 15101321433)) (node (node (lf 3825410071) (lf 3457297) (lf 3825410071) (lf 3825410071)) (lf 3825639461) (lf 52232104534087) (lf 62129453998121))) (node (node (node (lf 4899086341) (lf 9372026984762365821102) (lf 4899086341) (lf 4899086341)) (node (lf 15100780697) (lf 3244349) (lf 15100780697) (lf 15100780697)) (lf 12550758555) (lf 14295802005)) (node (node (lf 112711552868493) (lf 13946297033705294348346) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716705222821) (lf 3440993) (lf 101716705222821) (lf 101716705222821)) (lf 175926223028284) (lf 139103053717709)) (node (node (lf 46731190542357) (lf 141304359002305) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524477583) (lf 3506557) (lf 97318524477583) (lf 97318524477583)) (lf 118761216090310) (lf 1925351)) (node (node (lf 50031738740763) (lf 3490073) (lf 50031738740763) (lf 50031738740763)) (lf 1098979476296204436) (lf 131405666967755) (lf 16040943819)))) (node (node (node (node (lf 1138821) (lf 59930162339885) (lf 1138821) (lf 1138821)) (node (lf 51131384569877) (lf 3178789) (lf 51131384569877) (lf 51131384569877)) (lf 12282290327) (lf 132505178595533)) (node (node (lf 5033517067) (lf 2007157) (lf 5033517067) (lf 5033517067)) (node (lf 10773348923201055662084) (lf 3260743) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 95509714830349899919687724) (lf 16577650839)) (node (node (lf 25840603750411) (lf 14020088513050675216444) (lf 25840603750411) (lf 25840603750411)) (node (lf 102815948431499) (lf 3260781) (lf 102815948431499) (lf 102815948431499)) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 954862087519248516) (lf 3293443) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97318524493969) (lf 1835104) (lf 97318524493969) (lf 97318524493969)) (lf 1679437) (lf 7986815079))) (node (node (node (lf 11074183301) (lf 69826438324271) (lf 11074183301) (lf 11074183301)) (node (lf 52228882915343) (lf 3260715) (lf 52228882915343) (lf 52228882915343)) (lf 4362543145) (lf 132505178546321)) (node (node (lf 42332338626571) (lf 8523800631) (lf 42332338626571) (lf 42332338626571)) (node (lf 1368103) (lf 3359055) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 6376087579)) (node (node (lf 113810124972175) (lf 69827243663423) (lf 113810124972175) (lf 113810124972175)) (node (lf 11068532865973856059404) (lf 3309941) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 56630687948871) (lf 140202699514015)) (node (node (lf 118208171548823) (lf 3522827) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320592) (lf 121509793849485) (lf 7584161895))) (node (node (node (lf 13355835527) (lf 140203907735727) (lf 13355835527) (lf 13355835527)) (node (lf 10671595673) (lf 3227955) (lf 10671595673) (lf 10671595673)) (lf 4094124075) (lf 6241820693)) (node (node (lf 81000834017453136196747268) (lf 1693418338862825528) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 819750800968704134) (lf 3424599) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551866527) (lf 53332555702301)) (node (node (lf 1140973581) (lf 140204578889967) (lf 1140973581) (lf 1140973581)) (node (lf 61027123585063) (lf 3162491) (lf 61027123585063) (lf 61027123585063)) (lf 1035945575865442438) (lf 15101305049)) (node (node (lf 14563877015) (lf 3195157) (lf 14563877015) (lf 14563877015)) (lf 4094074901) (lf 61028197556239) (lf 7449976939))) (node (node (node (lf 2751668241) (lf 62129856946281) (lf 2751668241) (lf 2751668241)) (node (lf 12953264273) (lf 3326271) (lf 12953264273) (lf 12953264273)) (lf 35738222026797) (lf 6376054855)) (node (node (lf 112711552966797) (lf 139105067163835) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882300070) (lf 3539297) (lf 101166882300070) (lf 101166882300070)) (lf 141300197744825) (lf 1135030266232471756)) (node (node (lf 46732801187861) (lf 141304224686305) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458746027) (lf 3408255) (lf 131404458746027) (lf 131404458746027)) (lf 58829174317131) (lf 7852597349)) (node (node (lf 87421711769739) (lf 3244315) (lf 87421711769739) (lf 87421711769739)) (lf 3825655831) (lf 131405532717255) (lf 15772246187)))) (node (node (node (node (lf 106501) (lf 110016824868412175078228012) (lf 106501) (lf 106501)) (node (lf 10478164998020038606868) (lf 3309861) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1515577) (lf 114912858284177)) (node (node (lf 11476770955) (lf 7852564565) (lf 11476770955) (lf 11476770955)) (node (lf 95119098552453) (lf 3457353) (lf 95119098552453) (lf 95119098552453)) (lf 35738356244511) (lf 119311441666201)) (node (node (lf 43432789794823) (lf 141304224768221) (lf 43432789794823) (lf 43432789794823)) (node (lf 129205167055019) (lf 3285391) (lf 129205167055019) (lf 129205167055019)) (lf 125907571875973) (lf 69825364353055)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849681) (lf 59928551661581) (lf 7449927751))) (node (node (node (lf 1105927) (lf 61029808201775) (lf 1105927) (lf 1105927)) (node (lf 52231030431759) (lf 3440941) (lf 52231030431759) (lf 52231030431759)) (lf 106115288719513) (lf 8855446076609906966672)) (node (node (lf 15944059559941) (lf 13798732086115580952630) (lf 15944059559941) (lf 15944059559941)) (node (lf 56628540203047) (lf 3539279) (lf 56628540203047) (lf 56628540203047)) (lf 96114251522628260181950494) (lf 104576584825608357357895706)) (node (node (lf 113811198697611) (lf 69826975096895) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318390292621) (lf 3228023) (lf 97318390292621) (lf 97318390292621)) (lf 12027736550504854511622) (lf 193520556818524)) (node (node (lf 118208171532423) (lf 3326221) (lf 118208171532423) (lf 118208171532423)) (lf 483383) (lf 121509793800333) (lf 7047274537))) (node (node (node (lf 891803995751956615) (lf 131407411798191) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 10671562897) (lf 3391797) (lf 10671562897) (lf 10671562897)) (lf 4228341787) (lf 12544308438262509764628)) (node (node (lf 95118293049483) (lf 206715971502136) (lf 95118293049483) (lf 95118293049483)) (node (lf 1035927981531652230) (lf 3391835) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 140200551768223) (lf 68725718556701)) (node (node (lf 11879456911) (lf 9445881521099734106334) (lf 11879456911) (lf 11879456911)) (node (lf 11142328842320922066958) (lf 3244411) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1477237857281687620) (lf 17248821457)) (node (node (lf 972878684850667668) (lf 3162391) (lf 972878684850667668) (lf 972878684850667668)) (lf 7852171285) (lf 12322920488879339946054) (lf 8255299691))) (node (node (node (lf 9740205152083120275460) (lf 202317723713644) (lf 9740205152083120275460) (lf 9740205152083120275460)) (node (lf 864778000343957648) (lf 3440961) (lf 864778000343957648) (lf 864778000343957648)) (lf 68723570860077) (lf 5839052823)) (node (node (lf 7527046286980775231620) (lf 2072701) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 25841543503883) (lf 3260771) (lf 25841543503883) (lf 25841543503883)) (lf 1613893) (lf 1826911)) (node (node (lf 10182981059645553156100) (lf 1157564759124345056) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 131403384938639) (lf 3539327) (lf 131403384938639) (lf 131403384938639)) (lf 58829040082955) (lf 7315693637)) (node (node (lf 86871888846986) (lf 3375389) (lf 86871888846986) (lf 86871888846986)) (lf 7986470967) (lf 131405532717199) (lf 62129722712109)))) (node (node (node (node (lf 1409392645) (lf 62129856929839) (lf 1409392645) (lf 1409392645)) (node (lf 10537361557) (lf 3260711) (lf 10537361557) (lf 10537361557)) (lf 3825655849) (lf 123709085556937)) (node (node (lf 13624270987) (lf 139104664461525) (lf 13624270987) (lf 13624270987)) (node (lf 125905424130181) (lf 3244363) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956087) (lf 123709622395033)) (node (node (lf 81605370723245044522893318) (lf 140754468946140) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1417261) (lf 3408241) (lf 1417261) (lf 1417261)) (lf 954875284611965060) (lf 140202833862871)) (node (node (lf 30238650327047) (lf 3547567) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766673) (lf 12249124496039062568972) (lf 6912794663))) (node (node (node (lf 581639) (lf 110621361574202983892762670) (lf 581639) (lf 581639)) (node (lf 10551960982613777399822) (lf 3359023) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 101716973658265) (lf 745557)) (node (node (lf 42333143965709) (lf 139654554501302) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617059377319) (lf 3277139) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 53332555816989)) (node (node (lf 113811198828687) (lf 14093884496544902398014) (lf 113811198828687) (lf 113811198828687)) (node (lf 792728653582860428) (lf 3342711) (lf 792728653582860428) (lf 792728653582860428)) (lf 127008023060679) (lf 23623114846)) (node (node (lf 963870386419851398) (lf 3326223) (lf 963870386419851398) (lf 963870386419851398)) (lf 1532087) (lf 990906280989769868) (lf 7047258185))) (node (node (node (lf 2751668231) (lf 140203773255855) (lf 2751668231) (lf 2751668231)) (node (lf 15100797073) (lf 3424567) (lf 15100797073) (lf 15100797073)) (lf 8254873627) (lf 14564368533)) (node (node (lf 95117487743109) (lf 69827377979451) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940896786378440740) (lf 3293535) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 35738356260921) (lf 123709890928797)) (node (node (lf 936845489248256140) (lf 9445881518900173848766) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524510375) (lf 3375485) (lf 97318524510375) (lf 97318524510375)) (lf 119311039013061) (lf 876647)) (node (node (lf 50029859676187) (lf 3293463) (lf 50029859676187) (lf 50029859676187)) (lf 16443187381) (lf 12322920488879339913230) (lf 8255266859))) (node (node (node (lf 1812045835) (lf 141303419363505) (lf 1812045835) (lf 1812045835)) (node (lf 1008911880251703440) (lf 3547567) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 68723839311925) (lf 14564384967)) (node (node (lf 25839664226315) (lf 68727732019261) (lf 25839664226315) (lf 25839664226315)) (node (lf 58827026554891) (lf 3424613) (lf 58827026554891) (lf 58827026554891)) (lf 46734143692805) (lf 53332690001999)) (node (node (lf 99516071190661) (lf 3162371) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715651726) (lf 1294366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12175328519692063694858) (lf 6778560549)) (node (node (lf 1286173) (lf 3490077) (lf 1286173) (lf 1286173)) (lf 93696104730989123407757334) (lf 8781650092566125297862) (lf 68727060930661))))) (node (node (node (node (node (lf 90119) (lf 62129722466349) (lf 90119) (lf 90119)) (node (lf 51131384569883) (lf 3473695) (lf 51131384569883) (lf 51131384569883)) (lf 12819292327) (lf 8781650092016033906830)) (node (node (lf 5033287691) (lf 132507124760752) (lf 5033287691) (lf 5033287691)) (node (lf 55528357437477) (lf 3293509) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 14967038103)) (node (node (lf 25840603766799) (lf 68726792364093) (lf 25840603766799) (lf 25840603766799)) (node (lf 102816082665643) (lf 3539307) (lf 102816082665643) (lf 102816082665643)) (lf 11953940565910847266820) (lf 69825498701855)) (node (node (lf 954848893111279748) (lf 3252619) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 97318524526737) (lf 1638472) (lf 97318524526737) (lf 97318524526737)) (lf 128656686547147) (lf 134155788124324))) (node (node (node (lf 10000375941) (lf 69826572574767) (lf 10000375941) (lf 10000375941)) (node (lf 17044242358287) (lf 3506473) (lf 17044242358287) (lf 17044242358287)) (lf 3825639465) (lf 132505178579089)) (node (node (lf 1155085) (lf 2023543) (lf 1155085) (lf 1155085)) (node (lf 1026915284316102788) (lf 3457357) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823216705583) (lf 6241869851)) (node (node (lf 96216999387271) (lf 69827243728991) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068316684945203691532) (lf 3539313) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 47834058006599) (lf 140202699579599)) (node (node (lf 10256777044239291965446) (lf 3358987) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 132503030800529) (lf 114912724082829) (lf 16577781927))) (node (node (node (lf 4765048839) (lf 132507192058063) (lf 4765048839) (lf 4765048839)) (node (lf 14966579343) (lf 3522863) (lf 14966579343) (lf 14966579343)) (lf 864792845361676440) (lf 1744981)) (node (node (lf 42334217805837) (lf 7986815033) (lf 42334217805837) (lf 42334217805837)) (node (lf 127004935774343) (lf 3490133) (lf 127004935774343) (lf 127004935774343)) (lf 140200686117023) (lf 68725987057749)) (node (node (lf 7600842271574581174406) (lf 141304358985951) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637770743823) (lf 3473785) (lf 34637770743823) (lf 34637770743823)) (lf 127007486173319) (lf 15101321425)) (node (node (lf 3825410069) (lf 3490065) (lf 3825410069) (lf 3825410069)) (lf 3825639445) (lf 43435743043599) (lf 7047028777))) (node (node (node (lf 2751668229) (lf 9372026984762097385646) (lf 2751668229) (lf 2751668229)) (node (lf 12953297041) (lf 3211583) (lf 12953297041) (lf 12953297041)) (lf 16845856939) (lf 16443416725)) (node (node (lf 95118293049477) (lf 13946306040904549089338) (lf 95118293049477) (lf 95118293049477)) (node (lf 828759099802173604) (lf 3473761) (lf 828759099802173604) (lf 828759099802173604)) (lf 175926223028280) (lf 121510330736797)) (node (node (lf 46732801155093) (lf 141304358904033) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015105904807) (lf 3539325) (lf 105015105904807) (lf 105015105904807)) (lf 118761216090308) (lf 15705358564)) (node (node (lf 10404224882845128286218) (lf 3522841) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1499191) (lf 114912858300559) (lf 16040943787)))) (node (node (node (node (lf 1138823) (lf 68726792233005) (lf 1138823) (lf 1138823)) (node (lf 51131384569869) (lf 3195173) (lf 51131384569869) (lf 51131384569869)) (lf 16577388711) (lf 114912858316945)) (node (node (lf 80396297311661228071944203) (lf 8389566565) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 10773348927599102173188) (lf 3293511) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 95509714816837451367415836) (lf 9076798002144061472918)) (node (node (lf 43432789794827) (lf 14020088513050138345532) (lf 43432789794827) (lf 43432789794827)) (node (lf 129205167038635) (lf 3211631) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342661) (lf 69825364418639)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 1966192) (lf 132503030849705) (lf 132503030849705)) (lf 51132458688525) (lf 7047274567))) (node (node (node (lf 13221666949) (lf 61030076637231) (lf 13221666949) (lf 13221666949)) (node (lf 34636696838159) (lf 3309867) (lf 34636696838159) (lf 34636696838159)) (lf 4362543129) (lf 132506252353681)) (node (node (lf 24740957888523) (lf 7986798679) (lf 24740957888523) (lf 24740957888523)) (node (lf 30239724216359) (lf 3440975) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 8255135819)) (node (node (lf 113811198713999) (lf 69827243532351) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421238057828838834188) (lf 3342709) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 56630151012359) (lf 1008928926440472734)) (node (node (lf 100615582834823) (lf 3178765) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497287824) (lf 121510062301381) (lf 62129454243913))) (node (node (node (lf 11208417415) (lf 132507191861423) (lf 11208417415) (lf 11208417415)) (node (lf 10671595665) (lf 3277107) (lf 10671595665) (lf 10671595665)) (lf 4094124059) (lf 7852433477)) (node (node (lf 86321394720907) (lf 206716105818168) (lf 86321394720907) (lf 86321394720907)) (node (lf 1035927981531660455) (lf 3490135) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 105015642808479) (lf 68725987057693)) (node (node (lf 149534722342924) (lf 140204578824415) (lf 149534722342924) (lf 149534722342924)) (node (lf 61027123585039) (lf 3187075) (lf 61027123585039) (lf 61027123585039)) (lf 1646665) (lf 15101305041)) (node (node (lf 12416393365) (lf 3227925) (lf 12416393365) (lf 12416393365)) (lf 7852236853) (lf 61029271330887) (lf 8255283307))) (node (node (node (lf 4899151889) (lf 1657386792662171752) (lf 4899151889) (lf 4899151889)) (node (lf 15100747921) (lf 3350935) (lf 15100747921) (lf 15100747921)) (lf 35738222026781) (lf 7986733143)) (node (node (lf 6346382602072256233604) (lf 140204578791611) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882300068) (lf 3162467) (lf 101166882300068) (lf 101166882300068)) (lf 17248559289) (lf 1008927826794610844)) (node (node (lf 10182836931263069331460) (lf 141304224686273) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 131403384971407) (lf 3441023) (lf 131403384971407) (lf 131403384971407)) (lf 43435877294091) (lf 7047258181)) (node (node (lf 102815008792731) (lf 3277083) (lf 102815008792731) (lf 102815008792731)) (lf 7986421815) (lf 113813078204559) (lf 1126030764498567338)))) (node (node (node (node (lf 172037) (lf 1957999) (lf 172037) (lf 172037)) (node (lf 10478164998020038606860) (lf 3326245) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35737953558569) (lf 132506252353743)) (node (node (lf 13624254603) (lf 7852433461) (lf 13624254603) (lf 13624254603)) (node (lf 125905692598437) (lf 3490121) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 123709622493385)) (node (node (lf 43433863536647) (lf 139105067245789) (lf 43433863536647) (lf 43433863536647)) (node (lf 129204361715851) (lf 3309935) (lf 129204361715851) (lf 129204361715851)) (lf 125908377247941) (lf 105785658228184424664186958)) (node (node (lf 30238247673863) (lf 3449251) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766697) (lf 59929625468941) (lf 7449927719))) (node (node (node (lf 122887) (lf 69826438094895) (lf 122887) (lf 122887)) (node (lf 10551816850382935736334) (lf 3457325) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 101717107875993) (lf 8855446076609906933904)) (node (node (lf 24740152582149) (lf 140204310323415) (lf 24740152582149) (lf 24740152582149)) (node (lf 56628003266567) (lf 3162451) (lf 56628003266567) (lf 56628003266567)) (lf 106115691405487) (lf 1810525)) (node (node (lf 96217938911367) (lf 69826438225983) (lf 96217938911367) (lf 96217938911367)) (node (lf 95119232770189) (lf 3252619) (lf 95119232770189) (lf 95119232770189)) (lf 118211393167559) (lf 193520556818524)) (node (node (lf 819742003801809030) (lf 3211535) (lf 819742003801809030) (lf 819742003801809030)) (lf 168229171806260) (lf 990906280989769924) (lf 7584161893))) (node (node (node (lf 1677860871) (lf 140203773452495) (lf 1677860871) (lf 1677860871)) (node (lf 12953313433) (lf 3424565) (lf 12953313433) (lf 12953313433)) (lf 8254906427) (lf 14832836821)) (node (node (lf 112710479093899) (lf 2056315) (lf 112710479093899) (lf 112710479093899)) (node (lf 1384489) (lf 3473755) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 68725718491165)) (node (node (lf 11879456909) (lf 9445881521099734106302) (lf 11879456909) (lf 11879456909)) (node (lf 11142328850567594852366) (lf 3277179) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (lf 93091568025198314593222676) (lf 12322848423038629232654) (lf 7449960523))) (node (node (node (lf 9740205152083657146372) (lf 202317723713640) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 1008893188419813520) (lf 3473729) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 68723570860061) (lf 7986667543)) (node (node (lf 7527046286980976582788) (lf 68727732084845) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 58827026571307) (lf 3309923) (lf 58827026571307) (lf 58827026571307)) (lf 46734412161093) (lf 53332690034767)) (node (node (lf 86321931657349) (lf 1157564759124213952) (lf 86321931657349) (lf 86321931657349)) (node (lf 7010555477762724118670) (lf 1179664) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 50033081278475) (lf 7315693605)) (node (node (lf 102265185861787) (lf 3391773) (lf 102265185861787) (lf 102265185861787)) (lf 3691307031) (lf 131406606491847) (lf 68726792478797)))) (node (node (node (node (lf 4630618117) (lf 69826572574823) (lf 4630618117) (lf 4630618117)) (node (lf 10537361549) (lf 3309863) (lf 10537361549) (lf 10537361549)) (lf 3825655833) (lf 132505178579145)) (node (node (lf 11476885643) (lf 139104664461493) (lf 11476885643) (lf 11476885643)) (node (lf 99517413499013) (lf 3260747) (lf 99517413499013) (lf 99517413499013)) (lf 35738356146207) (lf 1008925627905638552)) (node (node (lf 87420906365067) (lf 139105000128732) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538124898317) (lf 3441009) (lf 33538124898317) (lf 33538124898317)) (lf 1026932878649892996) (lf 123710025162911)) (node (node (lf 47830836371463) (lf 3383707) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607917) (lf 12249124504285601153036) (lf 16577847527))) (node (node (node (lf 1543626759) (lf 140203907735787) (lf 1543626759) (lf 1543626759)) (node (lf 10551960982613777367054) (lf 3408175) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115288604825) (lf 745559)) (node (node (lf 42334217707533) (lf 139654554370230) (lf 42334217707533) (lf 42334217707533)) (node (lf 96218610196615) (lf 3293523) (lf 96218610196615) (lf 96218610196615)) (lf 106115691372703) (lf 68725718605901)) (node (node (lf 6420178585566483398790) (lf 14093884496544365527102) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96768634470540) (lf 3375481) (lf 96768634470540) (lf 96768634470540)) (lf 118210990497927) (lf 23623114844)) (node (node (lf 1253401) (lf 3375377) (lf 1253401) (lf 1253401)) (lf 12483739828) (lf 990904631520952460) (lf 7047258153))) (node (node (node (lf 4899151879) (lf 9372026984762366017742) (lf 4899151879) (lf 4899151879)) (node (lf 15101075615) (lf 3506487) (lf 15101075615) (lf 15101075615)) (lf 12819325099) (lf 14832804037)) (node (node (lf 112709673787525) (lf 68727732002907) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318121824421) (lf 3318163) (lf 97318121824421) (lf 97318121824421)) (lf 1441187619047702584) (lf 139103322218701)) (node (node (lf 1220629) (lf 9408965512754617893054) (lf 1220629) (lf 1220629)) (node (lf 105015240155307) (lf 3391869) (lf 105015240155307) (lf 105015240155307)) (lf 972891882211819716) (lf 194620672491620)) (node (node (lf 50029725442059) (lf 3326231) (lf 50029725442059) (lf 50029725442059)) (lf 12148056213) (lf 100949364644899552838074382) (lf 7181262891))) (node (node (node (lf 2885787659) (lf 132507191877809) (lf 2885787659) (lf 2885787659)) (node (lf 1008911880117485712) (lf 3178821) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 35738221912093) (lf 16577667287)) (node (node (lf 43431850270731) (lf 68727731888189) (lf 43431850270731) (lf 43431850270731)) (node (lf 10994520702001000833034) (lf 3457381) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 46734412128261) (lf 69825498701911)) (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 1376296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 129206509478091) (lf 107598678076773038304034852)) (node (node (lf 15944730714125) (lf 3522845) (lf 15944730714125) (lf 15944730714125)) (lf 12819308727) (lf 8191291231262545068174) (lf 62129722662989))))) (node (node (node (node (node (lf 141837671120900) (lf 68726792429645) (lf 141837671120900) (lf 141837671120900)) (node (lf 33537050976269) (lf 3490079) (lf 33537050976269) (lf 33537050976269)) (lf 12819292311) (lf 114912858317001)) (node (node (lf 2885902347) (lf 1153054011731607728) (lf 2885902347) (lf 2885902347)) (node (lf 55528357404677) (lf 3342661) (lf 55528357404677) (lf 55528357404677)) (lf 68723570810909) (lf 16577650887)) (node (node (lf 43432789811215) (lf 14020088513050675347548) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218878664843) (lf 3178861) (lf 96218878664843) (lf 96218878664843)) (lf 11953940565911115702276) (lf 69825364451407)) (node (node (lf 954862087519273109) (lf 3260675) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 132503030849709) (lf 1671244) (lf 132503030849709) (lf 132503030849709)) (lf 128656552321162) (lf 1892455))) (node (node (node (lf 11074117765) (lf 62129856700463) (lf 11074117765) (lf 11074117765)) (node (lf 34636696870935) (lf 3522857) (lf 34636696870935) (lf 34636696870935)) (lf 3825639449) (lf 132506252353737)) (node (node (lf 15944059559947) (lf 8523800679) (lf 15944059559947) (lf 15944059559947)) (node (lf 1026919682362613892) (lf 3490125) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 69823216705567) (lf 6376087627)) (node (node (lf 113809185431687) (lf 69827243728959) (lf 113809185431687) (lf 113809185431687)) (node (lf 11068532865973856059428) (lf 3178869) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 56630151028807) (lf 122609976598687)) (node (node (lf 87421443301511) (lf 3391755) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607889) (lf 121509793849541) (lf 15503777959))) (node (node (node (lf 10134610055) (lf 132507192058031) (lf 10134610055) (lf 10134610055)) (node (lf 14966841503) (lf 3162419) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 6241820741)) (node (node (lf 80999653353768227677749252) (lf 7852597305) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617059360903) (lf 3539285) (lf 100617059360903) (lf 100617059360903)) (lf 105015911243935) (lf 53332555767837)) (node (node (lf 7600842271574514024582) (lf 141304358985919) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61027123585067) (lf 3506553) (lf 61027123585067) (lf 61027123585067)) (lf 1035941177416278150) (lf 17248821471)) (node (node (lf 1261038683667218452) (lf 3522833) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 7852204085) (lf 61029271330891) (lf 108807456308923179341512744))) (node (node (node (lf 4899151877) (lf 9372022478413690945710) (lf 4899151877) (lf 4899151877)) (node (lf 15100780689) (lf 3244351) (lf 15100780689) (lf 15100780689)) (lf 16845856923) (lf 9003002018649834291348)) (node (node (lf 112710479093893) (lf 140204713140459) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768366002340) (lf 3490145) (lf 96768366002340) (lf 96768366002340)) (lf 175926223011896) (lf 139103053717661)) (node (node (lf 29139004465157) (lf 141304358904001) (lf 29139004465157) (lf 29139004465157)) (node (lf 96218744414351) (lf 3359103) (lf 96218744414351) (lf 96218744414351)) (lf 1663051) (lf 1876069)) (node (node (lf 10404369013426366930954) (lf 3162395) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4228325431) (lf 131405666967751) (lf 16846250187)))) (node (node (node (node (lf 9262121092) (lf 110016824881924623630630988) (lf 9262121092) (lf 9262121092)) (node (lf 10478020865789331144716) (lf 3227941) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 16577388695) (lf 123709085573321)) (node (node (lf 9597722763) (lf 8389566549) (lf 9597722763) (lf 9597722763)) (node (lf 10773348927599370608644) (lf 3342663) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1564735) (lf 123709622509769)) (node (node (lf 43433863536651) (lf 14020088509751603462204) (lf 43433863536651) (lf 43433863536651)) (node (lf 129204227498123) (lf 3244399) (lf 129204227498123) (lf 129204227498123)) (lf 125908377215173) (lf 52232641437727)) (node (node (lf 17044108140551) (lf 3326211) (lf 17044108140551) (lf 17044108140551)) (node (lf 106114751783057) (lf 2064508) (lf 106114751783057) (lf 106114751783057)) (lf 59928551710733) (lf 7047274535))) (node (node (node (lf 13221798021) (lf 69826438291535) (lf 13221798021) (lf 13221798021)) (node (lf 52228882882575) (lf 3326251) (lf 52228882882575) (lf 52228882882575)) (lf 3825541145) (lf 8855446076609906966728)) (node (node (lf 42333143932939) (lf 7986667575) (lf 42333143932939) (lf 42333143932939)) (node (lf 25841275035655) (lf 3457359) (lf 25841275035655) (lf 25841275035655)) (lf 69823216607263) (lf 6107521051)) (node (node (lf 96217938911371) (lf 69826975227999) (lf 96217938911371) (lf 96217938911371)) (node (lf 11068532865973856010252) (lf 3162487) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 12027736546106405347334) (lf 1144037465621446814)) (node (node (lf 118209782161559) (lf 3244301) (lf 118209782161559) (lf 118209782161559)) (lf 450613) (lf 114912724033677) (lf 62129454243881))) (node (node (node (lf 13355901063) (lf 140203773485263) (lf 13355901063) (lf 13355901063)) (node (lf 12953313437) (lf 3309875) (lf 12953313437) (lf 12953313437)) (lf 8254890043) (lf 5704818709)) (node (node (lf 95117487743115) (lf 1693418338862825528) (lf 95117487743115) (lf 95117487743115)) (node (lf 1035923583082487942) (lf 3539287) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200551833775) (lf 68725718556749)) (node (node (lf 9731956877) (lf 140204578824383) (lf 9731956877) (lf 9731956877)) (node (lf 11142112669538808283150) (lf 3195259) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 7047028807) (lf 17248821469)) (node (node (lf 14563877013) (lf 3277077) (lf 14563877013) (lf 14563877013)) (lf 3557072917) (lf 52232104501263) (lf 7315742795))) (node (node (node (lf 4899282961) (lf 1657386792662171752) (lf 4899282961) (lf 4899282961)) (node (lf 15101075609) (lf 3375425) (lf 15101075609) (lf 15101075609)) (lf 68723839311931) (lf 6376054807)) (node (node (lf 7526974222789667537028) (lf 138555311341754) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 3195235) (lf 1400875) (lf 1400875)) (lf 17248559281) (lf 1135030266232471708)) (node (node (lf 10182981046451145187332) (lf 141304224555201) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015105872015) (lf 3473791) (lf 105015105872015) (lf 105015105872015)) (lf 58829979623499) (lf 7047258149)) (node (node (lf 102814874558603) (lf 3293467) (lf 102814874558603) (lf 102814874558603)) (lf 4228309031) (lf 131406606491851) (lf 68727060930667)))) (node (node (node (node (lf 303109) (lf 69826572574827) (lf 303109) (lf 303109)) (node (lf 85837127663780156267462668) (lf 3162407) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35737953558553) (lf 123709085573265)) (node (node (lf 10403045515) (lf 68727329169461) (lf 10403045515) (lf 10403045515)) (node (lf 99517145063557) (lf 3539273) (lf 99517145063557) (lf 99517145063557)) (lf 35738356211759) (lf 123709622493337)) (node (node (lf 43433863667727) (lf 140754468946164) (lf 43433863667727) (lf 43433863667727)) (node (lf 1053944578930204810) (lf 3342703) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 117111747289221) (lf 105785658223678075989245982)) (node (node (lf 47830433718279) (lf 3482023) (lf 47830433718279) (lf 47830433718279)) (lf 97318390276241) (lf 12249124504285601153092) (lf 7986798663))) (node (node (node (lf 188423) (lf 110621361578709332567834702) (lf 188423) (lf 188423)) (node (lf 10551960965571011592206) (lf 3506477) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115288703145) (lf 8855446076609772716176)) (node (node (lf 42332338626565) (lf 140204310323383) (lf 42332338626565) (lf 42332338626565)) (node (lf 10847144912192706764806) (lf 3195219) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 106115691405471) (lf 53332555817037)) (node (node (lf 113810124955783) (lf 14093884496544902529118) (lf 113810124955783) (lf 113810124955783)) (node (lf 792728653582860428) (lf 3277175) (lf 792728653582860428) (lf 792728653582860428)) (lf 127007486189767) (lf 193520556818524)) (node (node (lf 963870386419859607) (lf 3244303) (lf 963870386419859607) (lf 963870386419859607)) (lf 1499317) (lf 8117504253868195217548) (lf 62129454227529))) (node (node (node (lf 2751602695) (lf 140203773452463) (lf 2751602695) (lf 2751602695)) (node (lf 15100797081) (lf 3522869) (lf 15100797081) (lf 15100797081)) (lf 3959775259) (lf 14564368581)) (node (node (lf 112711552835723) (lf 69827377979499) (lf 112711552835723) (lf 112711552835723)) (node (lf 7046766631) (lf 3211615) (lf 7046766631) (lf 7046766631)) (lf 9371810785588751548574) (lf 123709890928845)) (node (node (lf 14026940557) (lf 9445881521099733975230) (lf 14026940557) (lf 14026940557)) (node (lf 11142328850567594819598) (lf 3309947) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 119310502125765) (lf 843877)) (node (node (lf 17044376608779) (lf 3227927) (lf 17044376608779) (lf 17044376608779)) (lf 12416622757) (lf 12322920480632667160590) (lf 7449960491))) (node (node (node (lf 1138699) (lf 202317723697256) (lf 1138699) (lf 1138699)) (node (lf 1008911880251736216) (lf 3506497) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 35738221977645) (lf 12618104422856248573974)) (node (node (lf 1171471) (lf 68727732084829) (lf 1171471) (lf 1171471)) (node (lf 32438747488267) (lf 3342691) (lf 32438747488267) (lf 32438747488267)) (lf 55530505183301) (lf 69825498701915)) (node (node (lf 99516339658901) (lf 1157564758318907584) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 1245208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175328513094859710474) (lf 7852564549)) (node (node (lf 102265051635850) (lf 3440925) (lf 102265051635850) (lf 102265051635850)) (lf 7986405415) (lf 122609439662223) (lf 68726792478765)))) (node (node (node (node (lf 2483200005) (lf 62129856897103) (lf 2483200005) (lf 2483200005)) (node (lf 14832345229) (lf 3326247) (lf 14832345229) (lf 14832345229)) (lf 35737953542185) (lf 114912724066449)) (node (node (lf 13624369291) (lf 139104664330421) (lf 13624369291) (lf 13624369291)) (node (lf 125906229502117) (lf 3293515) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 6376104027)) (node (node (lf 96216999387275) (lf 140754468896988) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926403964941) (lf 3457393) (lf 59926403964941) (lf 59926403964941)) (lf 1026937276696404100) (lf 140202833862863)) (node (node (lf 47832447049751) (lf 3178761) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833297) (lf 100344827939107644646129676) (lf 16040911047))) (node (node (node (lf 4764852231) (lf 132507192090831) (lf 4764852231) (lf 4764852231)) (node (lf 10671579279) (lf 3440943) (lf 10671579279) (lf 10671579279)) (lf 864792845495992488) (lf 185823505596500)) (node (node (lf 24740957888517) (lf 135805122822326) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005338443943) (lf 3342675) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117047) (lf 51133398229021)) (node (node (lf 7600770206283894702214) (lf 14093884494345342271550) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119165653132) (lf 3408249) (lf 95119165653132) (lf 95119165653132)) (lf 127007083520135) (lf 15101321437)) (node (node (lf 1677910037) (lf 3408145) (lf 1677910037) (lf 1677910037)) (lf 1482805) (lf 990906280989720716) (lf 7584161865))) (node (node (node (lf 1677860869) (lf 9372026984762366017710) (lf 1677860869) (lf 1677860869)) (node (lf 10537345169) (lf 3522871) (lf 10537345169) (lf 10537345169)) (lf 12819325083) (lf 16443482325)) (node (node (lf 95118293082253) (lf 69827243630683) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716168335525) (lf 3375457) (lf 101716168335525) (lf 101716168335525)) (lf 1441187619047702584) (lf 123709890863261)) (node (node (lf 15944596496389) (lf 141304359002353) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318524510351) (lf 3416479) (lf 97318524510351) (lf 97318524510351)) (lf 114362699792580) (lf 1892581)) (node (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (lf 16443154597) (lf 114912858300615) (lf 109412288176133265261412394))) (node (node (node (lf 5033271307) (lf 141303419117745) (lf 5033271307) (lf 5033271307)) (node (lf 1351717) (lf 3195205) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 14564384919)) (node (node (lf 17043571204103) (lf 68727329366109) (lf 17043571204103) (lf 17043571204103)) (node (lf 10994736881380318609451) (lf 3178857) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505150469) (lf 53332690001951)) (node (node (lf 99516339626117) (lf 3195139) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959233624260750) (lf 1409068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 113813212455051) (lf 16443547845)) (node (node (lf 33537051025429) (lf 3359007) (lf 33537051025429) (lf 33537051025429)) (lf 12416639143) (lf 8781587041621250719886) (lf 62129722662957))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221a4f3c73d192225f44e48ae113262d740f289e7075e33160b9863b18ed32464bd8cc4990b270c4cb8ae50e79279e0f289e707a6242c3588c77998e079a4f3c3b502e6292c31d898513d6079a0f2c3b11921066e6548149171607f403d801b09b2066c64281bd04f6088c6658c77171e07f45bc807b03aa0574052844d079608840f286e913ce2e1c4be80bd199b29842464ccb94ee2664573873d19823312642c0a502ba07540fe8b79171632a40cd807b00362ddc1258b7b1996321453b899915ce314439e4ccb971e07f45bc81d500360574052844d079608840b686e9139a2e1c4c280bd14c61232664cb351571066e0fe8b7903aa0574052819b18a31ad4110419b803601ec0fe84d9195205240cd81bd04f6088c628844d03ca331e4f589851306331602a800698a313646548149033606f413d8223171607f403d8cb318ed1a964cc8ae70e79066e35281fd16f22ddc1258b7b003601ec6548b8b03aa0574052844d07963144110816d076a1ad44e4849912fa1cf44bd89e715be001c0f3899d01fe066c37c89ff04791a960fe8b7916ee092c5bd801b00f632a45c58c8514de29dc4ce899913fe2b9c39e86c50d4a3314660816f0c7e001c4e486ff01fe06744be823d13ce114c0f34ca983fa2de40ea815d014a32a41104cc18d4a192c4bd8cc113053316352864b156a2ae4660c97d130a27244f58cc09987133c425837c9983079c1d8817298fb210c63e4ca983fa2de45ba824d16f609945c1825f16ee32a45c54cbf971a2e445c0884b110932f65bf8c3d16f932ee425888699732ae465bcb3513d52d2e5a68b4a99531ad40fe807b003632a422683cb18a20ed424c8417196b1394659cc650e7931461e5844d18a132c639c8caf98ca1392656cae914ed32a60fe86b500f6006c654462b8c562e12655ca47076932a639e8ae7133229dc27384e3082e10842298ca7876a31465238a4b12fa26144e489eb18a205ca652c3d30ca205cc4e4897d148e2ad41da81e30c7d328e22d890a9943273c64fcbe3000d281e4cc8a06993b12640cd823c993718fc4e48b4d1569321664284e709c618ec0f183c507ce05bc1da89c9169a291a64cc84710821d92642c4e709c60f142298c8498ef139c27184170842114c63b81e4992f31742714c9589ce324e62f8876992305cc22d86511215323e5728c8d9642270a645c4e718bb31744e14c8995d6138c643c99b14f1288e5908a22990b079c623816c98e331c439e4c8392fa2ad431f4bfb95ce2fec4864c81900a31fe4398c4f0e7131f641e876498f70d5456f8c7996d228ea63bc3b518eb27ac639cb3514951bae32086ea98e3313c43b4c6f96422c7a636cb8910922e32635c3d3121d31a62708c678e6e319653b8c6395d22b9a630c4e318bf2c7c62ecb2114e9316e53989e19686278262cc71b12ae256c3f088ee98af266c5134c5596d22d9a629cb5f16b9314631d81e6989f2c7c5908ae4989b255c5c84c4b8caa19e43214c4996ba2d7c5384c4793ce2d344e44c458f8621da621c50d0ac9310624084e2987f100c1fe8956987b0a4c1a04c3b8e3e216c09686170c050cde19b8b7e984f20544118c2706f5133e26484ce98732e7c2c480a106fd30de36c8642986b1c7c619c85b12b130c623e8c25051e291c5a68a0a985f13244748956985b254c4ad88e9099f133c1de495192a225341be4c2b82be058c5f24c2989f213d45f2c00717ca18fa613c12d1711309623c846d0769308e092811f001d308607b812d04761c4c5c44c1f876a29245258981130a28645148c1f06a20d5415b822f0f3224fa60fc3010eb61f6c15b893d045e0d5a60ec2f702160d5260dc06b16fa30661cc8888982f0e944444c1590a2215c3b24c13911a234a608c32b181f27e451acb21146914fe2b285630a1614343b2853f001d303630d8bcd0aca158c3aa85090d02190a605c90f11a6302c5ae49f78ca627dc5a18ac298172d7c59f4c098f3e1d92603c4c3170130165708c0396be2a8a600c12d02b52ffe46988cd0f5622ca5fec9fb17f72ba45b14bf98e6a1c0c5c44bf7910e2e325fac7f317e72bd43ae4bf185e20d525f7c6cd17962f0455a8b4d164d2fb61a7835514322fae3ca82b697d31dc43bc832e97cf001c4c6898a97cb2aec5f1cb13130d2f864528bdf92a62e42218c431086e0ef25eec84117012f6e5708bd996be27d25ebc9ff16d22b7a5eac84b17212f4e3df88d297a31f044694bcf8ac61594284850b0c8614ec286853d0eca003c2c080a2979b1a3c34a864297971aec363863e84b7096c5ba4bc98d9a1cf20acc15916e92f1e30e8611170e15b45c44bc58e7a1cec3638bac97871e441fc86750c7e2adc55d898113122cc457988b3102e1d725e0c64911312efe067830706752ef63d587b50eb92eee2be85ba9773124c37c81e3047200f611d803d03452ede33283e111452ed63df88c897672df415f8b80976321dc43987b517412ebe303850d0bf615fc0074bad8dea1bec31f4bab882610ac174c2e916f92ea63df8552974f14d428786428bbf16f42ef85be974b2df45bf829506812e8e30f850b0b7d2e8640c881f0eb92e7e04d858886bf0cfc1a0835f06312e762fd86030136161a5cdc80510ed2e6630186050c1a161a5cbc87510ee1e443e5875c972b234c46483ed11652e4e2a9803b0a65) (q (ReplayFast.packedGroup 6 0x5745bc816d0dce1ba44e48b870c8625f4055873d12f6291c56f8007076a26744ff8d1100b22e1434981d3049606345bd80ff0469255e4ce89569a271ad41e2801b0832344c05c80bb040e029c5bf8b8707322224441861d170a1cf4573899914ee138c68b8d1b892212545eacbd51701182e3058b889a27006c0528b7902da1b9c37489c9170e25f405e8a4716fe0ed41cc844711060d0419e8291052a1f944518765122e210c47849e797161ad41e2801b171e344c0fd80b9040e029c3788b7f0832279c39e8ae115ca2b9c4c9899713322d7458f8a771882346c1da8a47149629344be8985131227245a98af302e218ec328890f12161f344728bbd125621d268dcb8f0d6a0f1422a890b121a1dc44638875091e20545c786b5088e124c2488455092a2dec5c0890b17220e043288171139225f45768ba117121cac09d895906f61fa447749e788320f1400d89e69a331c0449f49e796fe2e341cc88890c3a2e1439e89e71a2f0ed45268d159312261c02c80069a23124c1258b7a93cf11bc573899914ee138c24889e71a21344e1e2801b02da27244be8a4716f22e2c5c78b770d6a092c20c8b7b076a124c39e846f1911344624884951702130c5c84d0f970610ac5be4d0d98aa29ba685cc8f0e71328665081709a0f331c4de440b970610b42054ce9876a2fe64c88a50881733a45c18cf50815255e4ff823a88172fe45ba8b7708562df45bd86b508262e2c0ae840b0dc6341c3218b8d0d0a30bc24784a1093a2e445c08cef12ad30be1038cd488172df45c58b7b185e2dfc1cb8b7703f60f14209801b02ba2e1c37680af0c82191432a817103a627244be897b000e00cc0dd840b05d530be5bb8207082605740628b870dc6341c3218b8d0d0a33445728ae7132e266458f8a7709c6123c250849d1722255c5c046858cf21a140e9495792ae074c349867d170a256c3df881510e9255e34581af12ae256c6178915182a0ef414c83e299a31ad439e4bf9885607ec5c58cd10de21bbc2c58b7516fa2dfc1cb8b7716f61ad41e284130336006c0ae80a50c82191432a817103a627244e6818d12fa261452389af019201e468583e5093206ec11a804713fe056c4ce860d15be2fe2685c3b5092608d44ff899d1a132b7c39e4cd1840e07ec5c580ad19a21bba619c70317222e046198b889a0f0e94312888899a32ddc5bd83c50826066c00d815d0c82191432a817103a627244be897b000e00cc0dd83e519a1341622383bc9a07326c0b84d0195be33fe5b48aaa910f0e7c4434cfd819233ee00389ad19f32d344bd4cd182e227244be897b13a6291c55a8007076a124c0ce8cd109c52ee65b48a6e833b124c0ce8bb90c7d33de33781a2833b1bfc0ce823899bb1c142508cdd0e7133d65bb825316e933ce39e8cf1989e21ca677cc4f0e7933b64cb8b1f10ed33ae411887499d32e0c673c42d19b133961848b8099c717f45c44cdd97ae08e266ccb7519af2de412f8b76849b2de45ba824d16f5048e091800e99ab32cc27141fd88b20c9a0f2ca3b16d22c620cdc1fd16f2066c13481e4994b1f044374c778f360ada5ddcbbb1711279e1c68b8083cb335c5c1819b03fa2de403d81d5003605740528cd916f6088435a86e10db62e3c3218669085a079422984a109323294653847b09ce312466e41e5970633540fe801b00f6335c66c8b7b085a279c0f28c7709c933864448b8c83cb335c66c8b7b03fa2de40ae80a503aa08840cd86e1171e2e0c66a842d03ca138263bc44d0796329c0c88a6f133a27fc11e86ab18ed279e0a58cd4910322045c641e594e2264c5ae8a6f133a27fc0fe807b003601544f381e499bf2d1c4f1cae913c507960fe807b003601540a581bf000e08f44bd89830d5625f44c289c913d607940f34cdd9216243c35887cd11ca079c5ab8cdb95ba27ba66cc19b03fa09445bc46278c4e2e1266bc19b03fa2de41318b7699ab066c0fe826796f2099c5ba4cd194de331e5b489fe9983104c21784f116fa0a4425f4cb983ce32e431f4ca996fa0aec5c04849902a21242ec8b889923260c00349e79982001a261c84b1105066e6548b8b03fa2de403d81d500360574052819b170609841278b7716f6279c11086b50dce1ba45c38643017a19a45bf873d15be2b8c572899d132a265c4ff8aab16822c7c2618cc7038a01540df8007192225fc4c1898b075e0f4c4c08985131a2cc44f58af503ce1be4357823d19a22e345ff88cd11a62ef449887f110e533460358b7d072a01b45c2896d183618445c48883102a17625f5c4bf09e210c445188e9122d12fe25c84bf0779130e0fe8b7902ba02940ea819b1706279c11086b5171632a439e8adf133a28ec3748b87017a2dfc1278b7b04c22ddc03d801b0766111c22b845319a21c141158b9112c60154035800716fa25fc2188395130213c450c84c317020d545f5834e99a70a441a04cd183fa2de40ae80a503aa066c5c18221049e2dec22986b517161cf456f899d13fe09845bb8cc7199f06fc11e4ccb92da2222663c14b195132de3e688e498a3001c0f38cb71305279e0fe8b7903362e0c1308b77195201ec00d80a518a2279c22683cb1921331641f88450ec93246648897d13923312628cb7903aa057462849e7971e07f45bc819b170609845bb8ca9171601ec00d89e693e326444f848879092) (ReplayFast.packedGroup 6 0x353e2408d4d8856139a6a5c5bf170d35263cf855c86fb0df45c0497b92f6001a6a3cbb906a934965c084c71a4935164cd89c6899b13345c04d43876e0eec1fe8c2f06310de61bc8b8084a725c41294d418bfa180c3f1858686ff0dfc5c04d3f847a08ec0c78c5093072cd44c14d3d911a243a69cc7e3110926263d48764908326244204d079a0e08ea68ec1a51a3718fc4ea8d1796a22ada4c5c75d1316001a687c4e11a1a33da67cc71304a22dea50fc3df054d26464c88a1e99ef24f449f88d711b2334e45488a713fd32b62928a9899370c141ba4c3d893a08ea5d8c8cb0f320ae25d6c56918512cbe5498b44956b2da459e4aab966a28a21c3c38717192a662b4856b13ff18fc3ae89d39a1e2aea4e6c05900c6001a4cec72312b1265e4ac8b90932b12042734993938a32b4272498d814a02f41a0c34116fd261615684ab06ad260617884a506a925f61798354911330dc47388b50ec92106579875c8e432bc43ae44398e422e22205c5250bb50fb621c83bc86f715a42b68c2886771b8c32143098e0a128411d4253885a2e0a0cec17302db26344e8401b970610b464d8b8b1706094c0a4840b033a2e341848d3916f60f140cd801b02ba02945bc816d1392272c4e6897d130226144e98a47156a26845318cf902960cec0028077015233dc4ff8a03133a26545378adf16322b2c271873d0c96088468d83b5091a0fac1f684150d72241403a863f10ee153c37f86768677052c1e2801b02da27244be8a4719f225ec0cd8841000e00dc69e82348613094c0ce8b771936006c052824b16f202e41048207014e34745bf815d08262ddc1258b83171a2e2c0a483c508321cf456f8ae115c62b94573899d132626544cb899914762aac5ae8b41163e29dc2718d3f17020c2431c86450ca20cec1da8a4d1312261c003805919a50cee2158b7d16fe0e042478419078a125422a8b91121630f44448b89153225f44cf833b001e00cc68b807486770e04183812f06760dec14a8c14953325ec5768b2f000e2ec4690803b177a21ac3e785d6911304ec4444309970610ac5be841902ba2e2c5c383c502e227244be897b148e2a6455a8aed165e001c1da803b092a0c245c48bad176217542ed87d510d62e842bc87710c7a3482184c13b061134fe24f8491076a291c5248a4d12fa26044c489c91662261c5798171000e18e432880391a422ef440d88730fa20d4a68ec14b04a5334e5c28d1d0c8522261c0848f092a2e4442d8cd3185d0c261c0848f12f6291c00383b5006612545c8872b10b6256c617837b06fa0a4418383090f4a003c3b28519006106765c18b8b0816094c64d8b87111205240ce8d3983f609e20cec19d078a006c0ae80a502da21044e4807712fa291c5bc82211a72346e22381f899ef08d411d83eb19ed06765bd83c50336006c05c80a902da27244be897b13a6291c55a800719f203fc68d864b033a34f64ff899d14de34ee271846b1a7310641da419d99f208d41f5819c9a370f1467c873d19aa2b7c235899d076a27fc1f5823491132ddc1258b7901722dfc053820704120f1400d873d15ce266453b84e307ce22240038987131229341da8d1b09222e041c388829113015c02c8b7d170a0e6430e888894a3294431f8991157d347e52683b489870e3426148418036032c68f816c84bf0e641838841108e097a64dcb8b1706094c0cd801b017602ac2168c9a9a6f256c5c84c9b878a05b44e4897d12f6001c5bc8b7704962dec1e2816d139225f45238cf91a6e2dec1e28c9a9a6f03fc56f899d13fe00dc11a4d3597c60ed2129cb83085a094a600c38b180134ce40a8823185e134c5c84d318c1a04ac0ad4d2f8f5a1d7264dc73d0e76192c35b86ff193605ca696c1f108d1048e08e81229a57266c504498f800e26444c7485590aa2e42694c9811511349e3d087649a4b13341de4d23876a1d745268d0f96262bca5dccbb914752a4e4cb8a9299af20ec588c98916212f8e0038be314990afe1bd8b8084bf1d9414a833a84a7102c5c18cd716ea2ddc5c5842b16fa0f14209801b014a094c5c38d0f16f6097c5bc8209040e1cf466a8ae315ca33e4250849d132a265c5238a49149a2e045a08b1f12fa26044c4838b13922cc457982eb02e20afc31c86511a422ef43df87c9170a2e8c3b24d219a4221d2129cb770826094c5bd825f16f2082410380c516fe0e5c176829105260a5466a848f094212745c88b81182a308c6174d2191921e445ca4af5904e21d24aac9551721262e4c58add15e9347e4e68b35135d2eee5dd8b8699af2e345ba8b8319ae2e1c3128d1f182f305c5be4d1f88562e0a66bcb8d16ea104c0528cd7018a2dfc1cf842b16fa0bac44182ed0f420a543b287e506792f56250849d17a9344e5028aaf96422aba688c703047506760ce83b49a1f094c5bb4a9196862a4267cc3e709260ed2205cb83085a102a617c38106fa0dec15d83050779279e0038cf914f9102e5c58b830816052435a83c50826006c0ae8b771a1e279c4798d13171a106468881fb017202ec0538b870dc6190c3348c2f1a3a2e1468bc7bf1a2d347634981d3035609e268bc73d15c62b944ca899716822c7c43a88770f960164003897b12fe261c4be8981131227245838b31149a05c440983b50ca21d5c24a88b31769344620c8b770d6a0f14209819b0036))) (q (q (ReplayFast.packedGroup 6 0x6ea0dbc1bd044606da0dcc1bd037106d60de82230369061e0de81fb030d133e5c884cf1701228647988a0888306f426c8440887f0b5426c843e860b2e041828b7e89932e442648b8089af1364490822309ad12e65c184b917210dbe1b78b80896b2e0425a8b8289772e0c25d8b80848309045bd44eb89d62e0a274c4e9170513561a184d904461352269cb9116f6134c5c044cd899a2dea265cb9109962dea263cb7b098e2e02262cb8316f613145c84c079706301c5c844c197062dec2608b80897b2e0c25e8b7a896f2e0c25b8b7a84e707ec26c81bd029209ca2fdc5fb1711180e3018b8898732e2c5c88b75170230ec5c445198a322e1a285cb870a162e125d7cb8717122ebc5c245158a2a2e1a2aac555170914265c385091709145e28b8b868b5f16bc5c345118a222e12286cb870a1a2e12287c50f1709144e2898b848a37162c2a6851a92e723cc398892110d225ca4bbc8690e62248426c897698432dd46108b80984f2dd46138b8085db0bb45be41d383a62dda2b0c5611709157e2af8b848acb15945c245638ac62e122aec55d17090d7e1af8b7e86730ce45bf433f867e2dfa48fc91f171d246e48d8b8e867b0cf45bf44f189e22e0a317c7310b82162c434854d0c5d18d639881490b8221a42a686348c631cc40a4858b0a9a170431846378e6221a42a6858b029218da153c2d5054d0a9616a831b0549110e16a84d9037a110a2d3c5a7170d16a62d48b868b4b16945c345e58bca2e222c1c583171116062c08b868b0f162c2c34c378b8230e45c045898b8216222c2c5c10b1616122bfcb870afe2e222d1c5a3170d03ce18d81fb0b1603ca076c1fb06360524076413f8b820524111813e827b0d0c1118149027905061a185c1029205020a1c343044605242e08142849309245bd46018c022e22290c58b0a41062e0fd818a831306f40c4418583f606f40c2451f8a9a147a0d9c1b316f506ae5bd81ab16ed0cce1998b7e81cb2dfc0728b7881bf037c5bc40e3970e2dd40718b7e872f2dfc5be839716e90e065c08b7f07022df21cecb7f17060e745c6439b97062dd41cd8b7e87072dfc5c18383170103a65bf80e9170d036e5ba80db16fd0e165bf8b75070a2e020a3c3430b82088c0a341458686088c2e0814902890eae1a1886909b2052418d83aa87530d0c26c82d502920c6c1d443ad86860b540a4886909b20eb20adc15b16e9039e5c380e716f118365c38b750c1a2e22304cb87171618245c440d7970e035c5bf40d1970e03445ba40dd970e03745ba461f970a2dd430f8b868c472e1c5c5862316e918765c68b850c3a2e1a310cb87171a18845c54625971a2dd43128b868b5b16b45c346e98dd22de22d5c5ab170d16ce2d98b868db32e2c36c8b8e8dcf2e3c3738b788dc32de45c786e117152efe5c78c3717151b965c386e516f11b8e5c386e3171d1b5e5c386d7171516c62d88b86843f087c5bc46dd970e2e2c36e8b8e8ddb07ec2c587310dd91bbe39888f303f61bba36fcb8716f21b7c5c546f191e607ec398858b0de11d3e3a78b8a8e4b2e443928b888e332e2438c8b8a8e372e4438d8b8a8e532e443948b7a8bc317845c4473f8e7e2e2a3a1c74317151cb639882230b821cb2397c7311242088c397472796f61c9c5c4472b97122e443958b7a929325245c84247848e2dea122c24516f51d1e3a38b8a8e472e2c5c8872316f510e65c5843916f51c765bd871d17151d563aa8b8a92eb2e045ba8bbf16fd22164428b8c9107220c5c6474591e6248426c873112e90e465c08b8307222e321c4c38917050e3e5c18b75071e2e0212ecb8316f609745c543a397062e341d18b7c874f2e345ba83a7170509c65ba8b8b04e22e0a302c5ff0e8a1812429c85310b21d9206fcb7501be2dfa6d9c90f121a224446d83b49b6310b439e8daf91a22566571895396862d02204c9590812254a6d6c803100a1ba65c786e9170d36ae382873a9b530534035810507132df41c48b808d231a5c34886429b4f01bc0358b850d371a6c5bb4da591ce213c4ac495b92b61c94321495b8c06256c34386429b470f3c0b84da1820e05326cfc1091301345e45488a70a6218fc68b8a88857706a415d843508213676447888d19a5366e24483409b330ac4157898a8bfb15fc2fe499b933629126cbc4a11b2b041c389823c9b2715f42fe4d918a6a17f26c7c8751b1b05346c5cb23138b2ba44e24d89842a084c05980a71b0f058469a4d859b0223226c1c90d121e236c46c8d81911e22445284d7f8dae190a6bec2150422121c0b18a5194a20ed26bdc6c90e7135e618284b506ed35de195832f05e20bd414082851a4535d6284850b0c861d9434187a8886710ac27243ed88660fb2661c29107c5326e5c08cc31721111664d8b80888711141db844293cb266c4f24d7383b2075c69a4d538326354a6b8cabb0c7d35be54a890c84db09b45ba4d6d87ae0a9a6b5c4a1188134f64038d3c924b242c49288cc9ad31b046b3c1db042909ce11182729acb242c49188cc9ac72a945908b60952b235c46c89fe9333266454a4c75876a31d40f44d61822e357e38985d89abb185460c4d5b893e24f26acc63f1a2e28626abc8071aab13dc2d04aab8c7e0c045558ab89aa718fc55d8b13031e261c0034d5183b6075c6144cad8bb232b42ed45bf81c616fa48cc919171d) (ReplayFast.packedGroup 6 0x7e611181f882eb2ddc0ba8b7882f32ddc0bc8b7882ef2de40bb8b7682fb05f45bb417b82f62dda0d7c1af16ed069e5bb81a716f506a65bb81a916f510d65be843516ed072e0e58b768bf317e45c445f58bea2e222f3c5e7171114ee29d8b848a6f2e1429b8b888a8315045c4485b97122e0442d8b9092a32e444a88b8091d32e444748b8e89a32e442688b7a887b2ddc5c1843d16f910ee5bb843b16f92e8e5c28bcf170d25e65c28bc717190a861508b7e852b2dfc14a8b7c85370a6c5be429f853e2dfa14cc29916f90a7614e8b7e85c70b8c5be42e785ce2df2172c2e516f90a465be829116fd0a4e5bf829316f90bae1758b7c852f0a5c5be443796fa10dc5c1443196fa10c45c14921971a305c5ba45b98b722e1a2dec5bd170d06b60d68b768a7b14f45c245458a8a2e220f7c1ef16f107c60f88b7a83d72de40f58b7a8bdb17b45c445f78bee2e2208fcb81023e2dd2092cb81024a2dd2093cb89024e2dd2090cb8902422dd209ccb8902722e02099cb8102662e2208ecb75023a2dea097cb81025e2dea09acb81026a2dea09bcb89026e2dea11fc23f16f504c65bd8131171104a65bd8b8102522dd2121c24316f51b6e5c586db16f11a665c2869916ed1a5e5bb8697171522f649088bc8e3f2e2c5c8871f171114d65c48535170915f65c4857d170d17ae2f58b888bd317a45c445ef8bde2e222f8c5f1171117ce2f98b888bc7178c5c4497197122e9c5c245df9712177c5c34539970a14e45c445438a862e22096cb89170204b45ba4845971221145c6487f98da2e42426cb89171a21345c0413b97122e0409d8b7a82572e245ba812b16f5212e5c88b8110962e320a9c15316e90e2e5c08b7d07162dd21cfcb7f16ea0e7c5c6439596fe2e0c1ca8b7c870f2dfc1c38b80871b2e045c6838d16f90e965c68b7d074a2dd243dc87b17190e4e5c08b8d07262dd21d0cb8316ea0e845be439996fe2e341cc8b7c8b7716ec5c345b58b6a2e1a2dbc5b7170d21f65c28b7517462e1a434cb87171630345c2469b970a1a6c5c541cf839e2dda0e8c1d116ed15662ac8b848ab7156c5c2469396ee1a4c5c2468f97161a3c5c2469d970a2f345c545578aae2e1234acb8b0d2a2e120dec1bd0e621a72075cb79170e03ac5bf40e196f22e1c0708b74866b0cd45bf40d396fe034c5bc40cf96fe033c5ba40d996f203645ba415182a22dd20aac15516e903365bc80cd16e903565c380d516f118ce43e8b8c8c272e145ba86131711183e5c58b890c1e2e12303cb87170a181c5c4461b970e2e2c30d8b848c532e2c5c2862916e9189e5c58627171918465c68b850c222e22305cb8d0c162e1a30acb8d171618545c4462d971a2e2c3168b748c2f2e2c5c4861716e918ae5c6862b16e918665c68b750c322e222e0c87f1719052639881490b1617044348632849f2e0c5bd824f16f109665bd8b7504b22e0a12acb8316f609545bb425796f62ddc12b8b8a92df33d45bd425196f62de41288b8a84972de45bd824b16ed1d2e3a58b8a84d32de45c18269171509865bc8b7704c22e0a132cb7916ea09945c1426b96ea2ddc1358b8284df2ddc5c1826f1715096e5c5825b16f507360e68b76829f053c5ba421d843a2de2131cb7916ee098c5c5426d971609b45bb426784ce2e2a0abc15716e91d363a68b8a928b25145c847418e822e2a4a3c947172121e643c8b8c9227244c5c747498e922e2a4a1c943172125865c88b8b12c22e3a4b1cb831722258c5c7495f971a2e444af8b8e92db2e345c7896d1705259e5c68b9112ce2e0a4b2cb8d172225945c5496b971a2e2c4b58b8e8ea71d4c5c547518ea22e2a4b4cb83171e25bc5c544ed89da2e0a45dcb83171625c45c644ef97062e2c4b48b90863713bc5c142a991e621a426c873112f10a8e16a831b054507ee18d82a881eb0c6c0fd81490b1603d2077c1fb0b160524077485d9702308c5ba40f183f60c6c2c5814901e109e60fd87310446052426c827884f706f439884d90292088c13d427583f61cc40de8223029209d213ec1fb0e6205240de84d904f915362e08869124221722a4c54d0a91152e2e0854a8a8f17042a6854690c3248445d4343868621a42e0886090cb0d0c2e0892110d2219242fc34310d2248442f4c15972230545c0451d8b16153428e45ff8bfe2e221bbc377170114fe5c2853f170d2e762c58b9d171123be47988ee973f17045cf486786861704490886690c70d0c2e0892110d2218a5cccb7517322e22478c92111e125764ae8b90986b2e445c08b89186a2e2a0fbc1fb03ed07d60fd822303e907ce11181fb03e5060e0fd81bd030509de39881fb037a13641118276985b2e3c5c88c2d170108861108b7886270c4c5c0431786360c5a186c30d16fd30ee6728b7e86db0db45c0436186c22e02198c33116fd0dae1b58b8086bb0d745c0430f861e2dfa183cb7f060e2e02188c31117010c5618a8b8086170c2c5bf431986860c6248ec91d171d245e48b8b8e86e70dcc5c0437186e22e021b3c36717010da61b48b8086cb0d945c042df85be2df21adc35b17010af65c082bd16f90b4616a82d085bb0b745be436386c62e02164c2c917010b161628b7c85a70d0c16942c385862df2160c2c116f90b1e1638b80859f0d0c16a82ce85c30b845be42cd85aa0d0c16642cb86860b5416541bb8446)) (q (ReplayFast.packedGroup 6 0x37ee3088ce09be31c046f88dfb1bfb270c5908ae50e7537ee06c83b919c2220c30e8df7017a05340848c99129e37e644e8d409bef0ee41488dd50672370c04987e5063235e26f8c70101b21cec5758a7b138e37c41488dd5014a05340848df59af20bb26f8c0d90e021cec56f8b6916ce2bac53d8df10c6233826f8c3bf01b229e44e38be30dd2247c48d889d11aa37c449e8df3902a220a6f8c49f171137be216824a97c711f45f14ded80c634d25f1c4e30172125424d814d076a040c07e806317c537ae23e84e681b303646e7451b8de61c04382812b0c01036628d80d9124137a638087050256376a6f3c6791739036628d80d91109376e37987010c0503664af80d9093e25ac155851b076e20543d082d300120034024815b1bb6038406f824d19b21c1421684e514de29dc5b48ae914762d9c573835706a224f449f8737022e0bd435186c319861d9c6694ddb92be127c4b58ddb07be0a4414c847d0eca330c27187e10e0229dc48e8ae90d6a2b9c39b4ddb8a36056c40a895f093e25ac1dc82ed08260f6c2728a6f14ee2da45748a3b15ce0d44177833901e6376c3b28cc30fc21c0448e86b50e6d376e3b087850b66372206cc96b0a360af44428ddb06e632640ad8299019a0bb413b843a819b033406c800e9bc730ec19c4ddf8afa18026edc51b025225bc216896b049a056c442894f1932227414c82ed1aea35e40688cf988fa2e463658dd28a3718b4312851b0d961cf45758a7b14f22e444af88791b9e376c6ef841305da0a4414b847d001e138c24f885d19f12e465c88dce9ab720d46ad4de187b60f7c1724b919722377c1db84c31bc20b4a5c8cddf1722378c6f3800e9723376c209862d0a361894365873d15d629ec53c847d09c6127c5c84de79bb6104c6f2c29705d9378e0678dd49bc31e844414ddf9bb60af4216862d0a361894365873d15d629ec53c81571baa11f44b78ddd893a138a6edc62d0a361894365873d15d629ec53c84e708fa055c6ea4dd98e02127c657451b8c5a1864673824d0e061cec5758a7b14f21394250895f1bb60bb41ed851b0dce247a28dcddb05da0f6c6e783b70c5618941dc891711061f843d08dd91a821e14261851b00120b4a657ccaf0e75376e1dc83df0532220c6eccc7d122e1f846a04dd798fa220a6eac2910681374e39e8dd198ca139a692c42d1a49373e17383d705d537365d982e49b9725ac6704dc991e224726e3c07112dd371604983389b870a441764dc18c5633826dfcc99110936f642688849b7714e43014db98d6a1b2c4b5891e9b6f1d745848b3515e136d6453893e9b5b18644424da98f0a1d926d3c95f1b4b212c4414aa395c22b945af8b2115462c7c6c94b8b8b4213d45c54d938fe221b43ea859c9b2327e4552cb2115492db65a08b4316d935fe5268c249af30f6c1eb83390682024c61d82e71aeb2ecc15e8765001e00a43c24d6d81b6357600782bd05cd35263d888d09a87229c49b4d4191e2245a69cc077001d34ce44c88cc94932d4452483b49a630a5c15e800e9a5b29dc631873a9a4b32cc2704cf9876e0ee430c82ed05d60a645d98765062a0afc24784d7049a11f4380873b15d629ec53c84e119eb10b44b74ce58e021cea665c3dd05d92f6e39e8bdb04312e464418c99171f0a641764b8b8b42167427b8a98971332644414b87885a1cec4ac88d29707257c2614b81998622025bec3e10cca0622302cb8b0c0a2e22429cb8910a62e02204c40917212de66d68b7896ef36a45c1469196ee1a445c54b7b9b4e2e2a50fcb89171e36945c8495b9722256c5c442bb96ee2df45c082bb16f517f65c385fd17110b5616a8a1e971b0b546b64253971a094c5c54c99971a32645c04cc596f233e45c54b85971236445c24cc3971233145c64cc1970e35d45c2458b9712162c6a04c7d972231f45c64cbb9a4a2dea5bfcb7d19862dfa64dcd2d16f531b65c08b831af22dfa222c44516fd30665c68b7d18322dfa5bacb8d16fe2df45c48d5d171516fe5c38b750b7e2dfa62ccb7f1a862df24cecb7b171626745c843ed96ee0fb45c14c43970e364c5c44c3f9a922e12617cb871afe2e2a444cb8f171622245c84bd59a722e3212fcb7f17022e3412f8b7c8e632dfc5c08c2f16f91a165ea8b8c89b31a145bb401b8e62136400d4c2397122dec5c38d3116e930065c48b7d16ea30045c044c3971a2e045c884c316f9306e5bf8b7d16f634cc5c0433b970e0cec5c7412396ea048c5bd488797222e245c68b75110e2dfa60bcb83172233045bf4c0d970e310c5c244bf970612fc5c848f3972223cc62c8b8a90932e444248b8c97d72e445c08cbb17192f765c78b8317222fac5be4bcf971a2e3c6658b82979b30fc5c846eb8e62162c47986ea978f326c5c64ba7971a306c5bf485590aa2e2242ccb8910b22e0242bcb9110ae2e02421cb8d10862e42423cb8d108e2e02427cb89109e2e42428cb8110a22e424a7cbdd171920fe5c4883f171920f65c8883d171923b64768b9091d723ac5c7494d929a2e424a5c94f1721239e5c788e7172105fe0bf8b78830306045bc494192962e4245ac8b5172122de45b8b90922b25045c841ed96f207b45bd421b84362de244dc89b171d227644e8b8e922324545c748b992222e3a0e4c1c916ed0dd61ba8b80913f22e45c841b183622dea111c89f171d) (ReplayFast.packedGroup 6 0x2d7c51888151c36330c64c87011ab6127c39b893f1b6a1aec36388ab1aee1f346698be90ed2234a70dc89d17c52fbe37b8736830b096c12c815702aa203c0c28884977b14e42ff451b82ae3382121c3190671036615281550246055c12c851b15d62b9453d8b2114f22c7c70d848108fa036406780e3001e2ef470f8bef048e090c3958e23057a0df42fa80529c47127c2728e2188260bb270fc00f0772373c15e8051104e21d419c83190f7e1d8467cc55f0ac6195c2904bef99c601446e74bbd86721fac2c3451b84b61cf412d896f02aa055c12c86cb01c611f470d8a7114e62d7c5a18a311682048c6e7851b179216b24e9c87f0c05146e1df842d19f2003c162805113a61efc28d855f0ac619e432b81bc93a710b44688bef11a5146e28d87bf0abe142c2d4876519c61f245de89d317892fbe5f7873c9c3b16a42af4cf981a233e40674bef814a1b2c0718be917de19b439d4e1b854a055470a82589c3323644864e178e56180a70ac2ed1b8b104c27342a592de096c12c80a504fe0a942408d2f052238544018dc49c2b09640ab825b12de05541528d2f05321204366873d15d629ec53c8e151c0236fa70acc7d1109382639586009c03127c2714dff812a180269dc4291ba534be214844389020d2e3668dd2854b25bc12d825908860a941a587c10852205443a8b25163e29ec5908a7915ca139c23e80e30a371b2c39e434b854a25bc12d825907be0ee41a5873d0d6a247c48e89430fc223c21a5c29108fa2bac1a3ca7b14f22bc2152c25904b6110c1ef827f02aa048c4b78157014a0efc1dc82a505220a6423e834b1a7603440078dc50fe61ffc6bc8b5f14620c94177851b15d62b9453d8b2114f22c7c27384e3082e123c22883b5057e29341a38b1310ea2bcc697451b88fa1cf439d86b50de6247c48e851b128e1efc21682bf03ee139c1248a75009e2c843018b1f15e9146e380851b1bd237de2be8df18a8a1d926e2c32f14622d7c6bcca7115e134ee36588051a1b1cf41978ae116132d7c518434b84b2096c4b7812302aa110c152829108fa0d2c578c42d09cd0d2e148825904b609fc0aa8157014a29c45af8a31065e2014068800f05320f7c6e782c500a21d942af85b3123e24744bb88e6854b1f04214827f014a0d2c23e82a509ce1d9c5388a7316be2d0c5188a21065e0c9416d87f305de01941558379144f0bcc6cc434b84fe038c19a86cb0e7a2bac5728a7b1642289c53c8b1f05b6139443a82ab06960de2221c15502ae221412d896f04b205542d6842902ae110c0c2880f92be3382221c27f014a038c670847d054a257c273876714e229cc5af8b4314622d0419783250fa2203c5848b3515e21d7445383e38f6623420c2c5ad0856250444e81850f0a33e414f4185913a00a43c18d0d12de110c1f186630309343607a8dc501dd261e38284a1127a343421949419986376464c45ad81b216b44b58d3b128221e44af83bf076e373c3d08d79113a0a643c282ed082610ec4c6806d00be01546fb850f1c022c844e1814d01ee261c42682d3020a003429c8563037a1c9c2c54d3b8b5a25ac06c894112be35e469d8299139935e640a8cc319321c0424f81090e762bac53d8a451b9e0aac1ab4d3b913a0a645f1c50b0f09271e30e88849283250406c89c70522221430e89cd85da01b421d49c7928203642d6896b12be0efc442861d0c16373c036870108761cec1768aeb15be0f7c1ee829714f62da453c8a09138e2d9c5f186e9123a23546ad82bd001e035412582210942041c0ea823a81cf039c0074941910a03642d6896b12be250414882ed082610ec6bc806d1bb218424a0c0d90b5a25ac4af83bf017a380459089c3029a00d44a082ed082610ec036805f0c22261e38080fd0e76001c575898714f62c4c53c8a4d1bfe13924a0c94101b216b44b580bd077e257c7008b211386053401a80f71b9e0edc1dc8299052e1d946f886311a760af40078077062a273415f897f09ae2d444da811a9be3250414c8765052e03dc2d68dcf01b225ac4af86110e020424083873b057a2bac0078a7b062a29e415f848f09c6139423e8dee928337c47048763110a16b44af849f01b225ac1df8941017a34ec3088e0f1c270424708ca7b138e0532707cb7315d62acc3088701106a042439c85db127e1b0c35b803b1a2d25061dc89409c172bac39e4e0981b216b44b5895f110a182c380873b15d629ec5228a79138e37c424f883502123764271835506ae0534209831d055637e614882e49be32ecc6e7494d93362dca4a0c2911baa0ce404983188b5b38246f88ce101b20edc261888310fe31f44218df9113a0a643c289170b5a19744a689410c62190c2ad85551b9e1a3402682d29c1337c46fc874d19c137e648f889d1bad37c66fc8df119c2127c1dc8e090522375419c888301261f9418c4e0981b2188405e8e0913862c8453a8e0a9c1b01b412b4e0b89c6139423e842d04c5382630a8e07821205326fcce071bf2211c4414df9877237e43b24e07929e220a702cc8d0299378e1488de29a77127c70080bd1642270c0a680fb139a261c5898a4d157634ec53b8ae915ce1cec39e86fd0dee1b0c31f4df19be20ee44418cc3107e37e2701c6e70c85380653a8ae50e761cf437e86f70d8618fc55e8add149e34ec6ffc49509360ed269dcd3b09c9)))) (q (q (ReplayFast.packedGroup 6 0x332454d4b979696272253cc1050299291617a857a944f0d5c17a8a26928304c430044bd8316074a25bc4b7097921e61da8c7314c512f625e83bc86171c1425781050475013635a830b172e25040268e291caa127c43c82ef00de01b412581051b562bac53d8a4514f20d3c27282ab1ccb104c1754a2196862882714c04d172e21e4177830b0d6a1b2c7338e291cab257c72d8341123e0a5415082d49c53042424f883506aa270c51d820d16d212364de814c809b25045cb887906161ad405283350126390c48d891d12be127c729806f0b5a38a4365860b01d2221400787e51caa0c643bf82e7088e117423185b50092013424685ef020a0922714c3351c7a0b9c1768e2905820ef2714c49f0776111c24681050882092a4a0cb9710f21ad44a080a50126390c48d891d12be394c3088e65110a1b2c72a8e290efe157a4a0cb9710f21ad44a086cb0c3a16ec6a5850b0fd602842848e4306320ee4707c8a3123925065cb88790d6a0d044a0891b123e390c232878107be002c04e83bd054e08841618665031207341754941972e21e4177830b12be127c4a086110c3a042441a8355148a29ec707494186162e5c43c86b5110a1f944af83411ce2157c3c1876512821e84209842b05d539c63f2879f0eca1e0448e846511e139be2b185650f3e1e0c3b24e29814a38f47298538972f2e5c36486b51c52399e3058d4b110a39b46614e299cce2e5c36686c910f21ad47148761061a0c3c3f585bd068200bc28f8663044207e45234e29972e1b2443c86b51c5239ac2de8e6d8f060d02735c0a10b1138a67338b970d9a1b2443c86b5068239ac71485890b7939ae1a08e29005e0c6428f84630cc60882734c7830a3d399e5cb86c906161ad430e8d4b19c22214285874518f939964428cc31cc7142c2da8e618bd6157a520cb211481397e2ec8e5d8ace16ea5f1c29517c52f2e66188849387127c38089879a5a138a43cc30b0d6a0ce419e8027014a2e5c43c82d5123e24744af8e53093e39745e5842b09ca29d459089c314de2da45b388d5110a2054661893d130e0a7c3c186f3077a01bc0a6846108ce01ac07b85650396092272ec02707760edc153876111e12f2e037861090f30cf419c829110f20ef45cb82951cb602947298bca9cb7257c6eb4bcb852a330c5e54e598352074a5e5c8850c1618443658e3d05822986036843505d521e619c8295067a2e5c052830b088e21e44af849f1caa394c2468105110a182c30886cb148f01b4125448d972e02940a689c3164229d457284e309ca0f0420c83b5148e293c5a68add14c22af42468bcb0dfa1cea72accc31ca7042471cc701172337f40a6487986161ad448d88d511d623a43b28883108a0424380814d1ab6270c5908b6e86171ad4185896d123e21e419c833d004e0b545c883390d6a25b448f833d004e0b541ef83bd086213c470bc40505d521e635a830b12da246c48f88791c86002c04982d506810c2e35a86c90d9a2e5c19e834110f20c2c71483190ec21fac2de802f1c2d38a600580a1013a16ec2de82210c3a1e0c331851e86170ee4231830d06160884130802b03120a9c28a8d4b0b7a16243054b91877221e45c886b506720cf414a8b9712da247c48d87e108c21d94278879f087a228c330865900da15825cbc6c90d9a03aa43ccb910d6a1f9471486c90d9a03ac71c88790b76028418c84ed172d38e65c887e51c521b2436680eb06820a543b287a11c72338430e86b5172e01b421e4e298d6a25b45e7891f1236390c00580930142394c1a086cb052a38a25c8ce551cb21b243668e3501d60d041488b909cb3395436486cd1caf03ac19e4e5592da220a729ce43013a034c1108b7d04c1394615e83051c71393e1ef878103f5392e25a8e4a9c9b161c2ff4e4b89760ef2724c43109e1391e603837c9c8b0de41be845d062d390e3f484650631390661d833c9c7f38fc1498e37001d38fe1a08e3d81a603940074e3b860a0cd421882e49c7310c41754e3781a6387a71ac0e5197938ce4548a509c630ddc717cc991c5b0a541734e2b811e0dd2535ca6d14d538a62de861d1c4f198428f4e25886212ec2784c59857a32643b28c5900960bac697c4030f5131661bc8c591a5e0cd41724e2381ae387e183833c9c3703a465e42d58f020b5270bc2a707ba08840fc824e9a37346c0d14d2f86820cf41488305077a32a41754c27974a3262612c68d0c852e5e1dc80eb06820cf4149845d08c613c4110887904c206243318d4a97230a545c88b97077a0bac161c2c10586003c1878764972f0c2c186800f0eca0b141754b9189da220a58fc1070bb12aee269837e830b0a4421d82e881b3096412d896f01b2061455d87c108522e44365873d15d62b945738a7b16422ba453c8b1f168e139443b87fd11a22e5c1f98af717f32fe46124b9188522e425e2cadd14252aee12c825b12de036421481850246055c07180d108fa139c0078a7514ee2c845748b1f15ce1f0455d4ba1904a309a5a0c2ab00a52aee0388875102a1cec3798b4115e62c4c55d8bc51b752d0643b88750fe61ffc40a8ba10eba14e440e8e16946311f469d418584b225bc06c825b1a5e0612152c8070eee243a0c2c25912de036421482a502aa096c0ab80a5101e06140718071110a11f42738a7715d22b9c5398b43168229bc5b48b6714e2) (q (ReplayFast.packedGroup 6 0x16a46d94ee991522342734c5bb0c021c646174e25985e190c28b8d4a9adb316430186010a7214d42bf800f185e32462868d4a98b31c646178b698c862d7e2848d4a96a314342dc8d4b0bda1bbc32a855c969f16a45a6cb130ac92d0e2ff8b358b522c4c2ae40e981ae03a40074b339c3a17fa590c02f1cd12c0e2f685f116062ebc2af4b138d321a4c3214b0b95fa17b458086430d26158a581c0490a722c0c582c50b0abd2c0e2be87650ac6157c3d485090cfa190a580c5090d321572577c37d057e0b24577834095fb16e42dd85090ddd05f63018543009e074c0be864295f704e41be80510c052be62bf8af78b7618042ff86811de12bbe1828e2318761d94150829f001e0ef409c82c706f92bb61cc8c5895d30e0c7284add8ec63ba256dc0cf1ad929b61c48e24937729b44dd49b394da26ca4d1ca6d134528565368a14945f29b451749dd94da277255ecadd15792b5656e8ada953f2b7454f4a8d95ba2a32542cadd150926e656e89b893632b744d849db95ba276a569cb1316152a765898a9c95172c4c5454a1196262842515cb131455286e5898a1a8e432cd43904a55966a29521dacb3507692b4659a8c90959f2cd45994a81966a2a02507cb35141d2b165a88ac494a72d44529400796a2001a561cb51169d29fe5a88a7e941b2d4450649e996a227a24e5cb51139529ee5a68ac2942f2d3450b43d594f60f52046ca7b011927f653d89fc8cef2ba433b4a5b95d2296a553cae9154d2ac65748ab093f72ba44fd4acd96422b32564cb211591269659089a4958f2d0c5634ab796862ada52bcb4314ad292e5a18a4a934f2d0c4d347df96be1f7a3becb5f0ef91ace5af86b28ca72d7c32949a996be26a24bfcb5f12fd2afe5b48abe94bb2da452e49ab96d226aa10fcb69043d1f7e58087de959b2c0c3ef4acb960a1f7a3becaf90ef92b2657e877c958f2bec3be475d95ee1d72562caef0eb92b0e576875c8d672b4c3594ac195aa1aca55fcad10d6519de566867695732b3c33b4ab7959619da52ecac90ced194e560865294b72b143294a59958e194a52bcac30ca518fe55f863e94ab2ae431f4a53956e18fa1fdca5d07f5292e52d83fa935729641fd43d594ae0f524d4ca5307a9269e52a83d4876b292c1da408d935602324d2c9a9011925fe4d3808c843f2694046400792fe001a0a2c3991baa0a4419c809307720c643b183b70b5a25b46708e43123616c42188157043e03bc00482d305c9050e0a2800d0285307e2578c1e98b3003462c4d63900e358a5eec96317b928ce4048a32982f10b460b4e31871a38c26cfc8351b3d35b61c58d6c9837209c60d4c21984204a273cc0851cf13a361c08e8c9ce319f47384a6180de29826f1c3811bc538961dd8e249b9b0e1c71b4db98daa36e2443c619110d33161c58dcc987b041461e4c318e02331260ec4a318392f461e48c30899b10ac5e842bb899a0aea636c38318d93bf61c38ce08b7f18942df4efb871a3382490c95f12413be61ce8bce92eb0e144ba4da3803e368a77bc4c1057d3bd609a800e9de71a4c2ae40e781aa039a778c6e50c8504c6098800e9ddf19543774eed8afe17fa775c89111993ba638d88b51ca93b9e6478a789c531a647144ee58a12190a73dc4711cf53b8e1be8099062d3b860c986ff04793b7e454893e956b07ec1734983800e260c5a94a3b8cf6157a504cab5147527d639b8ae115d62d7c53d89f51412333e66782189b671a742ae49f3842a08ec66389f29ac713dc69e8d630b4129362578737149a2b7c453883114bf2da452f4b6782be08625aec7030e750dee2ce837b0b412bce4478ca095cf22ac4684a5f96ce24fa526c7050d9a1cdc5708aeb15be2b9c5af8a7b16d22ba45ae8a5f15922d1c487890d111a223c46c88d7152a334c3ae819315da2bcc33b8b4d16262bfc5268db3083a12b446883fb05ae153c3e34e778e0a39da76ec465062d3b6e5d982ea9db3041c3818ecc9daf15e40d18a9b13af2cd44eb4ed59a163682769cbd71b55323e6478daa9da304cc0074ecf857a0baa766c6c91d971ce4764cc8f029928ce44682850f7a0cbc3be8a3316862bea4a6c2f511ae20ac49e894d06a93b1e286855e9d8b229c4684d298eba14c46948aee9d8714c415b8ec1951a2b7450e4ebd8f1a3af275fc78f1d7b1d743e38aed169a2bfa75dc2b1055a348a75cc5230abd3ade364873c95072c4c5414eb5930a35da759c55f05ce373c28681fa9cf3041c07f8e790af53ac633c81bc9d5f19e43974ead97660df41bc84b5062d3aae46a890c9d53036c0074abd957a18fa753c891121d3a9625f84f09d471c7c3014ea1831e30aa74fc59d0ada15ac4c54e9d91aa24f274dcd81121d3a6618283ec9d2f223c2824e95887a0baa6d9cdb308ea121c1da4e93887204dc3014e91858a0b9a5e2c7bd18252e9e5d3806d0c4d27465e289d09d1f01ac1754e8d88622ecc6364e8b8b3a16842b5856d09ee13e44c549ef83d20c0c4f78add14593a2653284b09d0f2aa451cca7b14713a161958e83961226fa513ca2706a93a0638e8642997315a42b68cb89cff1abc35382369cfb11cc73dc2f10655293e52783b49cf3263c5504e77817a39d66858a789ce714d42ae4e718cf239565ef8d3708c223ba714c61d199132ae5a68caa92f72d344bd4cc98a121572639c57b0c7e) (ReplayFast.packedGroup 6 0x2c2423e8fbb1f8e18fc7e5c0671f9301744c74fc785e602b41954fbb911e1b4c4874fb584ce0c867da862506423d0c1358fbb0066038407180a50b7e1c1439d8ae115c62f647de8fc1179d3f1644c85071f872a145954fc18d9a122410a821903b63efe0eb8c2a9f7b064c29288a9156d3eee7da83211e8600cc07080e3014a18941358dbd149b16fc3128bcf095e1c143668489149a1cdc3fb880915c22b7c5ec8c55043208540af816303ae263c67b88310eb93ed619080e101c616fc38284a1130f11f44c34ce78f9a0caa190c6250642056a4d7cf8119ce1392190c5bf0c4a03dc19089af1f6a1c147d9873a9f6b047c42e8625067a0d0461d802f0b1216e27d9caeb15ca2b7c6958aaf1e7b31547de49af864203dc2df86251e6e04b400884af1f6609944d7896d17ee27d61a082a1198526be2df826b0e0a3edc39b8aeb1a5608ec11e81d7031e3cf45688487135e03244fa4fb38b7e18941908f37025a1c147d986b50e6e2bac6438fa51c35361e6438fa486433eec7da85bf0c4a2f3c190848904c90c8638280f70e762bac6958ae5155e2b7c62a8fbd10ba004413589e515c2314c5ec8321094e12b413286cd1b0e08dc1098215031e05840568d349b0f12b4253822703b6075c6c384271f7d361e0e3805d1b0d0c866958705047608f4770818f0322099436681db03b23cf41908d829f7b20d425785db0bb224f411d85270a52159c04486af0fb216e42dd85791ee6197454d80110e421d9c28f4fbb9f6a16fc31284a101ee1c1439d8aeb15ca321c6958aaf061207547dd885d00223ef4270842d0846106466c81db03ae07647dfcce9149e2a845f385290bb6175441485789f7b11f47cc8221005a352a7ddc7050e762bac6438dd91f02339a7dac6251f6a2f3c7da826b1e6e004409680f70b7e3edc1328fb9895e1c1439b8aeb1a5608f40c8818f1dc208ec2448a4d03b2076c79e83219b02109c0b083d5064227d27dbc6cd04c93ed609686250b7e12bc3828fb719b23ed47c04fb7885a13947daca7718c61cdc35a8fb38b7617cc4424fa98c4a16fc7cfc74519c13e5664f86c50d7235c26ddc87f0e5636ea7c6c283065d3e1624e8ee11ae2210417a882d06a92ad66e78ab49eff05cc0e345bf9f1a18947bf85bf01c63e540ad8f8502453e563128f8d1efe038c7d44f85805e0d027bfcf8504b618947d9880f1f0a3dfc070847d0d9a3e7a7c2cf7f1f6603847a180a50c4a3e547c28ce112ca1b344af4fb39efe18947d98ce112ca257c23f8f9f0d9a09327d9c6251f1a3ea62dd85671f2a3ea4381873b15ca2abc442884b022e21227d8ca8d16713e8628685b90b121bbc3b186410caa152c2ae4f8d8c4a3e347ca80e3110a31f441e8e6d1f413ebe14983369f5b3d7c19b4fab8b721624050833c9f5325946704fa7892612646748b3b11653e9624e84329f4704ac7044fa18b722e7c0ad4f8d9efe3e647c686b504b63e7e7bf8f9d99ea374a7cdcc8709cd3e6623f847d0dd13e5e31288849f2b18947c9c87f11093e4623f842b178a23444698a27111e20dc5888d70906f1e4441b87f71f1f1f4c4864f8d8d6a3dfc3128f8d12ca257c39e847f15d6321c6ee8cbe9f1b18946704f8b88fa319c6a64f8998c61cda7c3cc871f013e16019847d19c22594381873715c22bac5ec8c87042a08640eb81d91a9a3e044258125057a0df45e3848f077e138420c8d1f1f07005464f4f8188fa37727bfc6251efb259c6704f7b900621ca752c2911d493de638d86429eef041c05280eb1b4226f46638c7919fe08ec1aa8b1f0112076c0ec87dd060215e47baca9f1459350e5f38f7317e623646a14f73931e2a842bc452d8e4214b45684f71980e305415f4f6f980e30541be4f6d8a121a743218f6b8e361d527b4c049008e10427b3c5631ecb003c29e86429ec701b42b14f6186ea0afc3d0854c9ebf1fac2c44f5d8a6a2e1433c855c9eb7208440d8bf29eb3258c48f891b09e2239c25f889d0ec93c964b18f249eaf23a448d4f5592c6301c2784f538d8e1aec31f4f518f7e3d12719c8d3119210747194f4f8c0e142c2da4f4d887a3b3a7a5c1391e93181c29c8b429e8f002400680ec9e8b3ccc39d4f4381ba03440074f4182720af41be484f90aa213c3b24f3f8c0e158a79ec73715d634ac79dc23b047a075c0ec81911a693ce63068d4b0a1a3cdc0ad4a3f944228fa563c7ff050a2b1a79bc1270242003a79ac7391e67313c43a4f318c123164797c69d0ea92c3e41d8721161d3cb638287389e5719342834f299e46143429a855e9e4f18247844f25923623a42184b038c0e17ec58186029e47181c3218b5f8dc62d7a790cd710c7e327c4ee80f903ae05344de8cc7047608dc25681a29e3f1edc3d688409e3b1fcc78dc81b10e53c6637f8d709e2f19743774f158be6056a789ccef10d93c466938d4a9e1f17ac29a8ee48bdf1c642f78ee49e1b36046c28abd1692293c213848702c20f524fbc6d302c6223c4fb8210958f21bc5638b1c9e1717ac70e4f098b762eec2bf8f078d3a14fa693c2ed05d61e0c6934f05801e1d9433f87a100a53c067808f051e0e17ec29a8c2f0b7616d40478029001d3c1e78285ed0d3a2ebc2ae4f0580963c0a780c7190be23c02781c69d0ac53bfe77f85390a6a3c0404a800f0d3a3032780cc2f1dcb3b942da4eff8bfe))) (q (q (ReplayFast.packedGroup 6 0x138c272814d08f611bc20c80a5067a29241778bec854711fc6ee8a7514ee32346318a7905461cf270ccdab0942322267ac57f0c0116fe51a8a7485471cec35c86c5015202d402c86ff17c90a1e143825b050e189476f8259049a25bc2df8cf519c21d1470c80dd01a2038c7a18fdb01b20a8c442894f193214fc285855f0f0a14f47cbc89b0379339e49e8ce7127d386614386251c32096268ecc6709cd33d62df828719ea127c68e80e31fc2139268ec5bf093e0a1c67a896f09ca29c45378a7314ee2f645848c5513c2318c7f080a501c23d0c23e8bef1fba34747cb8701106a1cdc6ad8db5127e1b3445588a91aee2af43e68b5711c6334c178828506493e5e76f862517aa3e5a68ecedf006616fc312828712de2fbc7cb881517aa1c0449f88ab1152294c68e89a1038e00540394bd58a722f527f0ca7718c6189414385bf1dbe056c61181230e02143439b8fdf8d6a352a76fc2871dbe096a7ecc0bf16cd3b7e1438259050e25bc7ec8edf00e23f6e14381291e86038c06880dd01c225bc15e80d919760df41ba894f062e0eec22082ea9dbf01c47ec80a501c2038c23e85bf1c0229c45ec8fdd050e33d4539806714ee318c5f7895314de315463c8b091bb2127c7a180331f2e205466187671fbe1ec47ed86fd1dbd3f6e55e8d491fb6284c17a83af051a0c927efc8d11dd222ac4538fda97df1aec5f74fdd82c61b1c10c4fdb9a922af417a8a1d056e0d427ecc625050e386670c8fc18252056a7d0cdd10e75386614385bf19ea37646114a4d8d7238624eec8db12750a1e526828704e10c8636e891a850f29341908625050e33844ee80d10ea23f2a5e7cbf316a320bc6da49dd949a1894190828719c21d3c5e742878b7e1284526832116a203840718f4308fa3e040198a6f14e6331c63c8cff18aa3e843898117106a08f411d893f1b6a0d5c1aa89810cea076c0eb82f50bb614c468b8d2915122a3c449800713ba0a1c7e08fd187ea068a7e0c42d0322058c4d38a489f4318947a18ce11e2b14e43a8856296a318941908a4d02b633843a787511683352c2dd8c0d0a12026c7b34a4d8b7e18943828a4d19c23c544b68b51014a038406e80e31e861b3442e8489006609ac39b8ae115c62f6410c82151f82057c0b081d903ae19a40c988a917ce293c55b83e5083a12b45258523036e2d025a8cf150c4a0c845268ce112da2f3c5a88fa104c93ef646d893c9f43056c42e8125023e3e8278ac321149a3c5407080d104ee3ef27e5c885129e14fa7dec625110a253c7cfcb130a7d339e66987db19cd3c562df8625064229346708745179e1ba419d82770d2639ae0ad8c0d10b92f3e312887d1b7d2936735826b1cd62f3c7a1803301c2038c0528a4c9cd718941908bcf01c2038c2df82771cd63e7c7d44e6b8c4a3d0c06e8f370a722d0c5eacb0519852f3e5ea826b1cd616fc1908bd516a220d408b8625179e12bc38286cd0e6e2bac4cd8f151f730cf417783549e2b12bc38286cd0e6e2bac695823d031e3b845708bd91f7202fc7e04e6b97aa09925a8c62519c209944b6815b16a23cda5eac5bf0642189478a8e6b04ee056c7cf8fa917aa3e9441a84af0e0a29bc7de8c551dbd2f564428bd506761a4c19e83410fca39ba5eac8850b76026c5ea853f03a23c427dec835022e12bc3828a6f14ee331c67f8c5518c60c2411e8d5b127e1cdc35888ab0d6a1b1c2dd8d1b0ace010c2ee4fa9906a045c25787051f0229bc6638c7918aa0c2411e835506ae26046ad893f0d6219d402082f507ea238c0d18f3d93ba2d62735ccd90c4a3c547d486e90b76159c19085bf1e7a0cf43f58e6a9e7b10b441a8117095e1c142728a6f198e31e467f8c55061208f4770835506ae26042ee8d5b1b6a1ac402082f31e73079c2988a8b13d93c5619085bf0c4a3ce467087451e461ba429a82770d26056c2ae850d1e6d0c861908271064216fc3128f15014a0384071826d1e7a372c389847d094210b42708a731f7a254c5388bd91f9635a47e84f158b7e1284190862504ce3c54389826d085a372c24084e114de29cc53b8cc712a63ef40338fdb047608f47ee823b047a076c0eb81d9031e06444c78d810c7e06fc7ec4fdd83b607640c88d810aa2234a7edc0f702b53f663698a5a9f971c4c250842d09c229c45378a7318a6331c7de8fbb1faa18fc7e58fd3821a3f360eb823a9e7b189479e8dbc9f6b277459d4f3d86423cf41384ccf94e229bc5ec8cc7199d3cf62df8fb5106a045c38984af1e7a029407080e31e8611f47c0803314e229bc53a8b09198e31e462a823b047a0d544c083571ab636d449f86b103ae19d417a83f51f9a346c0d189d51586001c56288e309f61eec1438be9159320245644fcd9f9a019c4c188e29e7b3ed419085bf0c4a099c6e5826d085a045c38984af090213845378cc719fe3cf27dac3211fa63ed42df83210c4a3c5405280e11f0229cc643826d12a610b47ec8dcb1f9b3e045388bd908fa35a47e64fd9832622a47748fd78a9e2ae27eac6c11c313ed61908fb51fa7038c3128ce1110a330c3a78e6d1a953ed67da85bf0e161c4419086251e2a02941368dcb1f9b3e04539895314e22f6423e842d1f9a3f463fb88091a92058c36982189a932af46698d4917e53f3e4698d9d11a13c563128321110a33843a78f150b753f367c08a7118a6) (ReplayFast.packedGroup 6 0x1640318aeb190e34ac6a2814d200a13440538be7193e35fc7f844d1850e33ec268824aa00b106424b84e489a301ec3818c3c8997132c26883bc9d4b0a1c0378bc71d4a40140528e519c36388c19e8e51001d40161438ad70c1640648024ea5850e01b4037806300b22f1c56b860b1d4a0a1c084804d087a25b412a814509e21c0c130848f097e1cd441a8aeb15ca2b7c6958aaf18aa08ec58f893d03b6075c8224ea5850e2f1c026806d00de10f40318ad70c161cf45758ae515be34ac5578c55200a098481d89671d4a0bb281dd03b03ae0c2a823c07f19f512ee60384bb1a820f7c1de50458fb23dca821cdd5208338dc1a08e35067a0a540078c3b060a40fe57683bc99f733ec065503d9be6176a81dc1070e0620d418584af03b62c7c2ed893d0a52235c7b9503991b6242a812c00f05260bb26ebc2951bad2f1e56b860b050e40945e3870320321cec05480b500b22bac64f8c87206f405c23b846b206b347c819c419203f1264272501789ce138c21184190926347a5e3c28700da2f1a682c47708d6347a5e3c287204a2b5c3059033206a405c037805900c6407c39d8aeb190e2f1c81b814c978f16b414380f701fa327c125847d09ce3ffc2118419178e347c6548d04a06f02e41255017938232344a98ae50e761bcc38084d312be212c80b8d370f8a10ac45288d0a06b0a1c8128ad70c1611fc037805900c640d4054814b131e327c54390370e7a2b845758ae518a6321c54984e309ce108c20c8d1f08aa242c486888d118e1fdc795875d0a4e154a81bc98f0d723e5480386fb0e762b945579028a06b40dc81a873ca06f11fc5708aeb1612321c6a284e309ce0534211841901fa327c5f38d1f14261144195832510120a3281ac6cd049540ce143902515ae182c816824aa06311fc02c8063205e1cf45758c8720023fec7f8502f88fe40bc054898f17ce401c7f886fb1a5940be35c847f021205348008c8d15d629d439d86fb205540b605c847d203940ae23f86c5157a3fc2814c5db0baa1f547b95025a00a0a1c56b860b204a02e480c50278ebe396a802d005050d408641a8701129a40841aa4f958a4a14a47ca5025850e408e0368260a0430c74717501f8e02257c80b501d821205346468a7515ca139c271873b0e7a108c20c84910df6406e6748f52a0331c0c0838b90a02f1c0426150159eae0fb2809c2f51081404628c800ea01f1c9c3214ad795ae01b41434bed9122236c46b8d2295af2b5c5f6500d88a607a2805cb09065d40263b0875f10cd401e36286b90c7d40160368254a0071b1435c8ff98dfa18fa717cad115361c0441a85d90af2350c4048a4c97db2fb412a4ad7850e01bc1438ad7014a3fe407580e9006638bc026873d15d6018c6438d4520020534240847908da03ec4078be7093e293c20c84e49c5f0af471788849ff33fe44425001990e35147f8814d01f62f9a7fccff9050e2b5c0529001101e21fc23f8109029a323453a8ae509c6139c39e873b092e124421186b90d8a1bec52850019ff20a1c56b8bed00da016403190011e223802800c0a514ea29dc6468c63029a1cf439d80fb0dfa263c7a9824a9ff32fb47fc88849ffb0af409a837c9ff33ff41434ad7850e3fe44428bed15ae3ff6425884d19321c0439d8aeb190e3ff27ffc4e309ce125424d84231a3d3ff6036805900c63c4469cc4e309ce125424d84130846347c76782ed193e0a6c69c4fef88c2092256bc2871ff22fb40368ad71e2311f41254ad7850e01b44428ad717da38047f789c314ee21146618c630e7a1cec35a86f30b76352c78885eb0a2a10d43218861035607443464ad7850e22147fc8bed101e21fc63e883d021211fc02c806315ae1ad439e8aeb190e35147f8814d1ff702a45f34ad7821211fc40a8f110b76352c20985670f06139c1738a6f14ea0aac63c8cff191a0d4c2eb814d063e149c56b4ff9910a0a1c6138ff7902a013439e8aeb13363fdc24f833d06820bbc14a83550212330a7fbcba518f93fd63f38bb712393fce68085d49fdf38044e18a771776318c6684e859a3e28441464ad788fe3a1402c806315ad3a1607d8e8495af11fc5f38c9f1fe229dc631873d0e761ae43628ad70df635c2742c0a905e63a140a64ad788fe001c568897b17ce2b5c5a98a0b14fa3fc45388a7314ee2c24548895318c61cf435c86c50e2e19b43358fef0f762fcc17a8327051a0f0c7754fef9fde154a7f8c4e309ce0f9c2488423149d3fbe2838759111a1dec4648b3f1612314c193890905e223927f4c00714312bce485889115e53ece4048fba9a4f16040074bed850e01bc6938fe9050e2fb47be8dab15d635143828105029a01b4052843d1f663fb644282ed1fd70a546614fe9850e2fb47be8fe71a4f0a1c5f68f7d1b562b945578aeb1a8a1c144428815109a253c58f810700da01bc2b3814d087a029469385b89fcf3b9c0368fe5817209827edc6b50b6932fe5a988e297db0a1c5f68cbf1b562bac64384a11c32139421984130782106470d80591fb6388c767800e9fb736ac5758d451a560414185814d00c601ec2268d34997f36ac5758c8709423864272847708d610647ed8d1e97db0a1c5f68cbe9fc71e1c5c94fe18dfe2af27edcaeb1a8a01640318c9f1dbf03e4054814c97db041424e880f0546013439e8aeb00de01644cd8c871a8a)) (q (ReplayFast.packedGroup 6 0xaac036806b00be373c17585630882013c02583e507fa09240ea820f02c243523a0c1850ea22b240748287216a01b4310853921763a4a38ec185050e42d431087410e3a190c03685090ac943568698a19056e229c3c788d0a1a7001c17b8a48a1a306143a750c391ae43063e8890ca177330c285855ca16b061412b50b18a6a142c77950af8a2a3c02564c185159225948574ac9959242c20cac98f032a33a2804c8d111a624bc447888d2129304e3dd8c12959306143108ac9110934e608384a1192f325c0a64ac995920a1c86190b5030a25ac23f90c10c4201b402c80632012326469c8a75191a42ec05c8262a17705340838256a013205424f8109201238045378a7518f232341ab814d055642ec173802f1569433e00790cd85360bb2861c1850c42430c44250c981ee041421c8600a1872b24143806d216a06144b5847f109a38045378c79093e43043a78263109a330c4228815030a0a1c864878305ce0aac8618356a1970bd43fb88d70fbd43260c28621050e16d46a5857f1e8e003c863c29b218b0b9c17683ff05a5430e0828256a1832b240378286a0a34144300507191ae2432759cad1193a0ed2564d071050e42d40c28621110a33844b2896b08fe2b247598c99217f142c85ec69d0ac93ace40a849f1c0204248048a6f18f20d5c1558eb31b9e0b9c3cf81fb0012303485cc68f0a953fa67f482b6959342d40c2862119c225ac4b28885102a41c41438ac91932253c28590b8a177029405c86df1a9542e63a78f019a9616d404a8588959311fc6a68a7514de31e424f81091b3e0d5c1aa8985055e0bcc8468b7b00c20b5c2b28a2709e622345644eff9e023bfc6b650b78e32190a739c1850c422214661850b1cc630bc3a48e72a16b061431088bb19c142ce035826ea1630614857c62119c142b66a68a7514ee323463189f70e761bec730d0070e7927de4e3805700c2263a4e3c0a901fa05320c2c9f71cc2212c0c289c6a15704ec704501d81ee04147044e61830a18747308884832f320c0cb897a9f5708fc1104ad98e2e295456c4e61850e061430e89f719c2259c4af887f107a210c63e850b1cc23eac05280eb09024072730c47f1cc240be21684e700be015453b902f0d49398685585b90b12003473050ab88fe0424052814d191a29d46ee8e611e8e092a854cf4b01d1429635a8f991a3938be23e8fa093ef061430e89f71c5e221438088151932142c852818513ee18744428c990a162d32853c2bf00920dda852c73b15ca2abc2af85650a4619ec2e981bd0ace19542da4ed18a1a04e476850a38a4615727fbcae5155e041c75c85da9cc315942af86930a9538be82589f793ee0a1c717804d030a187477c8885093e39843808e530e7202945758c8708663fda850c83502121c0424f873915d62b944cd8c871a8a2abc1ab8355188205342ed804500fa2e360098cfa93ef061430e8e61050e1c04717804d0e7227dc44287e515d63514717833d050e0424052814c93ef398471781850c3a22148048ce1050e013443387870f3e1e843a2883502121c0439c8ae5155e17642b389f701d60d042dc850d21422e347478260a14313b417549f78e0220d4084873915ca2abc2ec85db0ace00ec2af856309e61424589805f037a19a437785310b762a2405280070aea02244fb8a529cc30614717861d110a330c2858e611986142c30e85b917aa03a284fc9e514b1427641a8c7919fe31542ed85d91a52350c15882f306a5426e257893ea1330cec2da5097908242540cf8d1ea12b210454a8d1f115624ea849c891121542465038b70a11f2244691492d995627240b849298dfa1bdc38284890d9a26fc4de8bd918a631e410c8215211624b441889291082242c4478d70a11b0a0c1408d34a1172234404890ea11303dc082900f0c05421e52a816915a138be14381850c3a338444288151c5e25b424f90870e0204248048e53014a02e437485bb0ace1f8c2ec886715661e7c3d08c8708663aca843c61d210b330c285855f210714d42f5833b1e9d42064c78f530e7941fe1ab907d9482281283dc50b00d62d32496c9851302122436686f70dfa3604485892d144e000c0b38c74a0f3327c68189ed111e40e40f450779986142c30e907301ce41a283ac6c50e6d41ce30e8bd49c5f061430e8ce10e8a2214143907302121c04717902181721b347654e2f82121c0440a826100aa017c39d8ae115d62b9456f8c53133635145578c551b3e05342ed85d9014a02a42b385bb2042263c64f8ef109562a3c68f8669090a14c43ad8e2ea0e70614838c61d110a41be661850b1cc615942af865520db14d4321506b8e4e2e12834ce610b71419e24884e2a0cb0c1419e506399761cc2830c49b09c9417e0598be6a0bb0bbc19e505b93363ee282cc8d91faa1dc44855057892a293a82ac6e9123d414e27184e70936125420f8ce8a0a315fc722504f9f9a15e2826c9d50345412e3058dbca0071254801503b83d6028a801c421149d3a964c78bc78e76400c39e44d185e60c920c2c28700de40ec2688ea5050e2f1c03682790309412619a82e6830b2b5c71182bd026a0612822c445077906161738185066a40fe65d8374a0770a1c0378bc701d61344711c33d06822b5c61d830505220a5481f4ad79c36388c00744d19d4a0a1c5e38ad70c160134084873d00da) (ReplayFast.packedGroup 6 0x13cc5198bf3215b235c414893c9f97050c0a88393072239b41c3838d014a3f2c4af8701215a01ac12581070942053486ecc5d0865436e34990d78a7a158a856c42b1c5d3f2e0a1815107260e447368387071a3e2e23f90ac9cdb050c0a88393071a170443d8e6d21b53b9644788d29cdb050c0a88393070e0e342e0887b1cda01bc7728f8b01ce04e45994f8b828605441c38e6d072617041c6806f1dca21ec7c585ff02663b1c0764f8b828605441c38e6d072617041c6806f1dca3872736c14302a20e1c1c9838d0b8221ec037806b1e96039c736813301da2c4c6064e6d828605441c8838d07260e1c037887b00d63d2c07386cd0b822d0c73686010de63e2a0a8c14302a20e64071839d01d6435c7e5896512d6275c86c4fcba1ae054407180a51f9605440718143073a03ac86b8109014a05346468a751a9e0e6286dc06f1dfd43660358256a1af0544071814301d20e642e0806f0a7236ee0358b130ac51df607b81051b7505460a18151117625944b5877d02aa11fc05290d5893e042464b50c98a4a22a42ed893f15622dc285ac109106a127c2718a6f18f231541ab835516a224fc17988ab00be3fa2143c287149d3ece23f849f085a138c5378a7318f2254c1ab835505e6017c5f38c9f143a35c444788cd114e22ac15b4d9f821220d423f849f09c629c45378bd91612314c63c8c551d82367c1ab835500720bcc85a8b511ab624fc46c88ab11520adc50c8a531f662b1285ac7130e0e1c3485a805f193e27b46b881e90da6085285ac71304ad1df60a1815502a222ec4b589650286170443d877d216a127c052904a8efb05440a185c110f603dc08290c908721df2868ccf7219720c45f950b584c601b477f504b9b7e3102815c1d3031a08d23bec6031c1a39b20a8c14302aa0544052877d1f97394c4af477d82a204240528ac9029a323453a8ae50e761bec37a902b0e79069e3de82850ef905460a185c110f62b240a8895f1f96069c0aa4ded97de1cdc3638cd31056339a0d3c0a51dce069c6f6814d191a29d45728e010e7611f46ed813701cd37b607b810101f6376c39d8aeb190e3804802847708d637b27f7c063193d069e0528ee7093e412c0a68c8d14ea2b9470084e50e7611f421686f301ce069c09b85450a863fba825c523014a3b9c07b90010dd2039c2a28543009e3fbc37985e9201e1cec2da8aeb15ca13cc28a8c871526154c3b28e01200a1eec3d887c908ee11ac6914fef8dd2029477386010afa1d94321889b123a23c40f6c1ed1fdd400607d810108fa38044e58a770d8e1aec0318c63193e1cec37e8d709f9705440a185c110f63b9458185630abe19e432b86429dcb050c2e085351cda0cec7724ea588fe380453a8a7700b2018c6468c63029a03ec75241519592050c0a8815508fe0a8c0528fcb029a323453a8ae509ce2f246f74fcb814a04044e586cd148d272e39e806320022baa0a8cac90e8a050c2e0887b02a22c0c3928643128314242af415195921d140a1887b0b82054429c8e6d01ce09e4073872b128203b42868c0d1dde16d2268c0751342272c0038da309a13b0617a87f7065539b629c80e70a6a14dc0a1887b0b8205442d4857d0afe1d9432180ed181a009c733c6590f0905460a88f430a722cca564c31b028524a641590ca90231d9c3b24741911e194a38ec285065d0a1e1798be6830b1b344948d0a828706143108ce115920614310814310221b7c6a58287110a39b464c4287830a25943a08835050e22ec0a1862110221b7c2dd85670e3a1c4c2508e67085a13945378cff163d39ce76085309ccf061440882629c471a6c2b14811850e2b240c288bb12ca25ac38e874113ae050c31088851c460a1c5648185117625944b5871d0e82275c64c8767102a120438984a1085610cc6878a7114de223c3698c5318aa242c4878b5111ae36dc40849d7820e1c4c2508835188229bc6638c7918aa365c11d835506ae356c49f804107ea07640eb88d711520c0451489d715a2017c0d14741830a399c36f81430e81399e8258287030a22ec38e810512ca12844b58c41159218840a18e73110a29bc63c881519860d54177833700de0a520a1c287030a2b2431080e90286399c442806f19323a4e15e8e2c9ccf061445d896b159203ac24080a5050e1c744b284a11c0b041464b4dbf9c0a29d20a1c2870e3a36fc083818512ca1c4c0a188bb12d62b240758481014a12843108885102a32643b38e670d3610b42708d0f0da6333a6dfd04b0287061445d896b159203ac24080e9014a0a1c38e8965094204142718a7114de2f646638c7919fe31546b48dbf106a1c4c0a18d9706ae0d5411d8d5b031a0aac0ec81d711ae014c1808523145a177454f85789b7f06143108bd51dfd1c7638e90d1216a061431082871d26352c03681850c4236fa749d0b5050e01b47494fb987fa1102749c71d030a1d447334dbf8a1636fa733cac901ae06143108fca8e3b43440c288bb216a10b414389651592127c2728a6f18f21c740758e930e811c7614390b500da1c723a0cac91ccd1c7656490d1030a1c7445d8287216a10b44b2849f09ca29bc63c87411d27042441a8fb88e8306143108f088e3b061445d896b09020a1c85a842d12ca127c2728a7312a629bc63c8a7117b22b2431080a501d200cc38e87510e82042441a835706aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1764559899b190e0d542718433063a0e62874cd4b0a1a16ec5dd8f230afe14d400790db21d201ac875c5351e6e41dc30150e98a161d9458182c519814226564849f02861ad4844870121d2319e1cc8c67086543a6844870115921ad47cc909d98ce3802844cac90e8a0cec0a185c110f614d458190778cf2158a7fbc1092111253646d88d914a1202646c893a834f041438284af129a20d439c805700c22b8456f8ff7213a13cc4468809034d3ef629a85fb0b4e157a252c4a51f792e460ec84a30475211e2448ec11ad227fa421c53d0ab9061646b890882a306143108151108e2e4436e888110fe210c87490f521d6035c83b50f582a20614310884717221b74440887f01aa41de83b891ea1d7212c43f814302aa0424052814d191a29d47c090eaa1e3018c5f350eb828606147068154a1d3050c87681549723050c0aa8843108e06143108151172222040c280a50286212c084814d191a29d487690e90732353c07550e988fe377485cc4e7216b10b412b4843830a18840a88843110136ce44689089087050c0aa81850c42211c41e814310860e6406b8b7b0a7d210e0c28621108e2e444218c7d0a16054485c8f470dbe21a2423c14302aa05440c28621108e1b740a190e91b6643c485a90eb08fa43ba878c399070e127c48d843311aa29bc62a8d5b0de62dec3aa50b582a206144238e298dba21a26d9c1850c420544874884711021b740a1884d1b66127c8778e29073210ac3e2843320f7247c539888b1f67254c4694e29893e0614052847d20f6138a6d9c151030a188444090bf1985211e0c2862102a2211c4404d5988fe20d47d98d58908f050c0aa8815108e36cc0c28151028638a485a838701d6275c5d38256a16b38a40198f4708fe098c7d9806b216a0e326d9c847030a050c6d990f121e701bc1cc50f19e8e43be03682629c530e747a382689b67330c0c286210a72142c6d94847828603a407384891c52211c87590ed80de0e8a875c0a5028601bc86a838c908f38a407380e9091220540c28621014a050c8748fb31ab2211c64c850b21713ece38987070e1a095c21684e714de31e47d9806b07193ece084849f07520d5c01c8fb2a173159485c855e9ab31224084849f075238044a68a7114de2f646298c7918aa0d5c49e893f1b6a439446c88ab1152202401c82b71f763562874c18521cf050c85983a29c53039c07481850c4202944268cc3217e421c71450e599ee24f449f8db50da6236c455875d043205ac67450878912380483dca75191a01b453c8256a0f30404800c0fb193d38a60c28621198642fc5eac06d04dd06160a1818502a92cee0d9805289a31ad448f41ed828613441c64185828606141c6815103da2204268c06f0c3907b60a1838d0c663264037907a830b05440c284d117aa03ac0f68e2920021ba40528109029a32345728a751382254c80290190e761bec83c847708d6247c674888b167637bc842c8d3119a1ec44595077828618cc63e877f20ed41e66f784e6a00313440c281ed17aa40c40754e29830a02940f68109029a323453a89bd18aa2f540758151106a38a20f6c1ed172321fc3058b9083db2f5405280eb09a2061475286e90c16039c0a88ee7123e246c4408137107e330c44d900f0c8623c40d981ec97ab06140a1900117aa40b41cc500182a2182c871818502a2182c5ea8c1908fa1344052849f2002325a5eac06f09a306140a880a50c3a134407580e7110220545ea8109029a26f46468cff18aa29d47148c7d0a16157c291853d0bae3bc42b385b49c53127c3808e01127a11fc7cc88d5123513460a18e2907323d1c05284d11ca605447794e2980d613440848185014a05346468a7502a238a423e8f471c023bca714c4d1014a187472980d702a2220441e8f9e89a30614714827d09a13cee11e818f1e7538a643f861d1723054444044d1830a054430e8b91183211f471486cd014a38045388bd90432085453b8c6314de31e46298b09093e220440a8bef0e6e1c1437e908506ae0d5400a803905e613440b59078a10b040407d908713d607a41d882f120f2007c1924b91830a050c1d480e904f22e427f3c7291a6d3bce30e888118fa210c285855f1daf159433d854a830b43940c24e298c164214440418582860e8c03782611c5204240c2814307460e740a880a5029a26f46638c7919fe09543818ed70c3a220440a8c7d1092176c28585670a4616d4779833a9daf1c0c0848835095e0c2c58f89850bb636541aa81db03ae19cc02182f51dad38a60c281510c1638a412a90e302863f9c1ce4e298c160544440860b1986420c8588e290c8543960a1806b0745438e43f8880830b050c1d1806f030941de44085b5107a1622839c08f02793d263948642972304dc7a44a338e0240820c2ca33020a061438180a5172106160c281510c3a41dc440418582860e7451981050c3a0e8c0a880a5110221fc0c2814c946728cc1274f49a0e63d22519c0a514664386084814d1f9732345728bc8946728cc12a4e6d92a62342519c61d02a22204661850b0aca157c33d81bd0caa3c3a0c2c489137e06145848ec082a3050c0a8838d072601bc0a1815107220e1c7e5896b071a259473683930b8228cc86fc06b04c528ce23f8d4d14de315466380a521b2041c38984a11b2e08ec5a8803716f601840eb856517ce) (q (ReplayFast.packedGroup 6 0x3e2c0a88ac90afa15fc0358f9e863b1a043438bde8093069c024895f063a18740a8888118fa21f42858f8594760cea164c6890cfe1572024c2c902860c741d2839f00923e74215824d022e12743818fa514de29cc53b8cc718f2254c6318cd90e6e2f1436286b91f0a20cc1588356a05f20cc4204a3b947615927cec2c902860c741cf847f074a0124366902f0e063e72817c47f1a9a29dc6318fe58d9a1cda632c0a721010c760d38c6512be012430e831d11013e862168fa098cb0b24024861d02a2050c83485bb1a961424286850b18ca3f94817839900d6092c6968fa4a05f190c23f8d270e762bac2b18c8715e21a4a7f2c14305920124632861d0e063f9483a5021a00a33a27f2c47f0c86349c2b1902f0d2531960848fe50df62f246329020a0d30b24024810902861ad4844873915d6321c8109069073201ac7d2824aa0d311fc6ee9068a04312048108d4d07314226164804902861c0c37d8fe520d241d61cc906f80d6092a834c6b508fe092c7fbc42d1ba53f9624090e10172029c05983991a9a29dc02b8c631ddb263c730431d8c3a069c0a8814310f60c72024c1a710fe1874440895f034e21fc30e81511dda16ec6a58bbb0afe1424286850b1b92190c00787650e4a22d43d4804913a53bb60d3861d02a23bb439286430a1219547dec5b91ddf17a42ae4eed834e21fc30e81511dda2c0c29a85391de2003c7778c0c9ddb3ef42e04c67932e1a0c4aa483d855a0b6a164c2c9034e259c30e815111020c7663e883d0a1616e42c4800d1de50b260d389670c3a438a0d3c143034e0e341c9806f02a218740a181a7063a1c041c88387071a0b2421590a51a96142c64c88808b0302d45f3431d834e213430582c91101045608a82af06ad069e0a181a7074a0e7c1d3858105920c7424f8701086629bc62a8d5b11aa246c380842b21490c76215849f106a1c0423f84df14de29cc53b8c5512a6318c6ad893f11b2235c6ce88d308561ef483a8d0e834f16040a181a718ce394c18e89c300de376403f83c107321064031805917ce3a962358a4e98cf3b440d3c1a70b020424380815102861874776849f063a159c2dd86b51d4a319a776c61d034e160408488350e0205440a1839d074601ac75285bb0ace17645598d451fca0532752c6b50dd21ce405c8ec89c1f1ad467f8e5e834f16040a181a721da37c681890f2834f18742c08109106a1c040a881a70b76159c2ec8afd99fe28ce56f873a834f050c2c0810902a2187457e839d14663bc433486b50746069c1274b8199360ef2494c5230bb516062c081510c1616ec2b382c9170237c46f48143074e0e7c23f849f074a10ac3e284df14e229cc53b892912a6318c7e786f70d721cda5c0c60b02a2352c48f877f170137c62c0860b059205440a18d4b0b7622042bf8cc30a16146400780331be201bc1cc847f1d4a380405480b514ee263c6318bc69be316040a8860b1a96330c768850a8b030b242c08de902860e9c1cf83a50856383c85245819be2127c2c04df19be23b4687681429bd3182c6f44df18c160b246f4cde9110137b654f8bf29bd3182c8374ddb8a1641a26e4cdc90c86145c28a8df1001d33068078600959316e47688ac8973304e40074afd906a1c0424f810915fa1ad42dd85670bb22acc5578c8716de138c47e8d5a95fb1c04850873908fe2bac6438e0095f3048457c4af791b2076c3594ac995fa2bda45ec65f0f0917062bf85b90597197432142c98286170443d815115921d14165838d070e0e4c037842b16be0b24380806b214a352c2dd850d0a16190c5898d270ac50b267918535059a22f48528d4b177614342858765001e0b2409c8cc10c0522f6382813b1bb50b360998eec85972b240a182cb059a0e942158dd8859b0b2c564849f028617040a8831d0b023972165c14302a2170443d8ac9059a22f41cf83a508561f147fb8d4b177616ec2bf849f211237242198a7312a623444528de9001200b428c87650f5201c416583ff09b2054c5cc4de98286170443d88bd02a22b24166839f074a10ac3e28ff71a962eec2dd857f093e42246e48de9086629dc631873714e6254c469864911a229bc62a8a71161219a4320851f001e1d9c0198ded00e233626f6c49f08fa2fbc6f68d71015a02fc64f50898c86145c28a800f1e6e1d942a28b990e5e371a7fbc6b51f32380453b8c630e6e383e3828dc6917b0b34564849f0e8a050c2e0887b02a2160487985bb0afe2eec6a5849f075222f43208dc91fee383c007802d202208840ea90890e7601b4575824b1a5630f2844c7051f56376a808c47d0172325a707c49f0066383c39d806315d6321c6a284e3200a05342358477015234d2707c705026e376a6e4c5410a8626268088764917b190c28b85150cc2003c3b282c50a8a1ea445e83bb1b9116060a186b50e7a2bac64384e308663e641cc42cd9592127c3a281430b8221ec0a88b5f211216ec2b390e90e0220d418e839f074a190c33482cd1f4a045c5378cc718f233fc62a823b047a0d541ab89810bba356c5a886b100821f6c29888e315862a22166cb5f0b76352c286850b21d2190c0918d27106a1c0424f843314de31546ad893f11aa229470785810b12003c3b181b3059a014a2c0c00d0b020b2c4c44e0f876e383a693c53b0a7a349c3b2431d906a1c0424f8e530212) (ReplayFast.packedGroup 6 0x1bc420d82cb0ac91bc6024896d0de209826cfc12f1de9189602486b50c4a127c73b8d9f1e0e1c0408488350e722bac4cd8c8706ae10cc27282ab07323992783c0490d6a127c73b8d9f19663bce21984e50732104c7f64e77885a32d26cfc6b51cee092c6b6c49f08fa3352312c0490d6a25b43788625049e21ee41a81090e0212bc39c8aeb15ca2b7c6958aaf18aa365411d8b1f0bb6129449f8673008615a42b688a71e711896024896d0de221ec13080490dd61ad420d873d15c2300c02488850c4a0e726afc05717cd2d9e6018a850a0a168257bc88f15792b2e5f98a850a0921ee024896d0de21ad440a8cc30ece21ec3828105095e1ce45758adf133634ac62a823b047a24f467b893f094a235c46c8639114e22ac3908ac513d6275450c81e7000a021c0d1835900d60ada43dc6f1049d1fde29c85628c4b203405e85a10c4313cc2b2441b8caa06f2151c41b055a22ac525422b81662d9a0a8c07104d9050e389825a8093050c11583a5009201c4151404984560124133814304560e9c02486210fee21ec1cf847d074a10ac1c981510b76352c2b3825b093a13745378cff1eda1fdc43d8625028608ac1c98117106a357a43dc7f7028608ac1d38393073e012435a86dd0dbe3e6412d8f8114e229bc5ec8c5318f2422c43d40ad815a075c10a487b9b3e050c1c9804904b6045c1d3849d073e3e6436f86b5074a18841368fd91f2a289a3fbc14304560e9c1c9804912ca127c1d2842b073e25ac23f84df14de33fc43d862102a22bdc2dd8d4b0ace14343fb883504b61d442b18713022e148c2ee47f79e6e35b2151c04904d908ae1518ef304550a8e3fb80490546050c565838d0732042405c814d191a29d4739c47d1f0242e2565c06f04552606216849d021220d438984e514de331c63c8c551b2e08ec4c0835706aa356c5a8818f03220bcc35882b703ce336c50e422b80922b2c115886895972b2c7398ef3809243ba565ce73009225ac4b287f70546050c0378aca9ce7012431081510456050c2dd856712d625943fb82a31de63c1c1c683990212127c41a847f04a237743898a6f198e31e467f8c551b2e0d5c2ee8b51127e01041fa82b70ce239ca783cef30092437a779c04912d625943fb82a302862b2c024862102a208ac6a5850b0a1a14242dd806b0d36158c693864293af2f9c24d90568fef1fdc115804921de275a3fbc2a304561fdc0a1839900920e344eb8e0d1bd3127408290109ab31a443aa4bcf8f4e0ba24ebc04902a23c9a312c0490c491fde024862102a208ac2dd857f177601bc783422b854601240a186df1ab208ac08387f7071a0e6424e90108fef35641158049185e19a415186df0dba120435a81431a9a29c45378bd918a631544eb83870172422c0358d69042a086402b806103ae069c65b8be7121e128438987f7179d275e0248c2f02860a8c36e86df1ab208ac4eb849d090235345378c7914e2314c0838af70cd21ad4310827300ae018465b80a71bd132de6298bd91ad2085410c81d903ae069c5f3890f12162d5c65b4de99102205463e835706aa1d9c6cc87db2181367e0248d9f185d356657b82a300921b7c36e8c2f0c42050c11582571bd20e341cc80b900da1a746ac85630a7a3bca6f4c04921b11a2e345824884572bdc1158af71e6237a402486df02860e641c682a31f221b727cac81511013e4605c90869e6301246178af700de367a768cce3026304dc0984d9f80921a7429a80490c4242ec4404af780921d3a4ebc3a913ad2b2e1c683990172367a47bcf6d1a95211e36088378e162bda312c1511e610a8e02490e683db134c7f341a78ca20f4c681406980423282024c049034e05440a1806912be07b41d3839f0c4a0e9444082a318f913460af8c9e85471f1421582a308fa139c5398a7712a6318c469873d11161342305c6f50d761cd22e6c497055a0d5a0f6c049028643cc7688069034e257c2e68881009208ac30581ed148e1c0c80c873b016a02a402c8aeb17ce327c6438ff1200a3412319c4771a3d182e7688069034e257c2e68881045640b40f645cd8092069c034895f045605440a18633109631f4768806f073240b4151c6e9123e1dfc6a5422b8c16438a034c04902a2050c15183a7073e0e4c31283a5045610ac3e2847f1a9a42247ce8a73190e1bec37a86b50d8a2a444a98abd0b76352c4698bc50ace13cc47f88f70aa601a429385cd1f2a2fcc1798aca8457050c1d2804900e2050c1d38049074a10ac3e2839f08fe353453989531dca0e4c0d3896f19b210ac23f8d4d14e6254c4688a7718c61b3439b866d178a29bc63c8a7118a62c245ec849d0df22af46b88b15106e08ac7c88357017e0ac4423422b821604441158c9f017e0852151c04902860a8c76890f30092050c7c59031071937c6054898e9397340c0ee8ca0854701244e5806d0545272e02490f302850a8e0d38df10c1622044b38049028611fc037838d0546092c36680b900b2272a6f8c1a7028621fc6f883a7073e0e9423f9069085234ec27386cd14ee318c39d8703049941a66f8906919b1422623f90759a5a3532834c1431be20e9c1cf83a50d9a3e7623f8cb31a9937c676881a7109621fc0248df102853b4676880488c3b223c5ca4049834e0124425861d1f3a257c4404f9d834e050c024839107260e1c1c6884b0c3a))) (q (q (ReplayFast.packedGroup 6 0x447c38191271b8244a43d889171236222c35a873515c6254c4678071182e44ac4905129874e44a2895c1570681449e1d3911f114a1e448935121874e447c89088a50f22229c893c797224e44a64a58ce100e218aa893c70312361ad439a8ae5155e176c08b8c0710962552890c3a7223e1c0c890882f0e762b7c5718c5512a624fc892c937091e235427889170826222c4665121a2420e9c88f870300922484132862b0d9603143d8873515c22b945718bd9207a254c033894b122e222c46781c5084e10746b98210929723a421884f11296220a891c7350d960992890c3a7223e1c0c3d9842f1b5f36bc39d511f8c32338288ec8d5122d446e40387f50eb944660c98a5ca07b2abc81e511788e20852889c2152226086281ec529022640f288ac4a7149d043e41a84a51a3e327c087856d0bb1444e1e28d72a2230d5c0f2c1e510e9443e292910d91522972885c5bf065d442636a880110ee1674883caa716454416250849f0251440e37d873a9d53033c754510197b2300c10c859909ea05c287fc7011913322439c428785e20a1a87ec457010e34d287dc73d180a166287cc49d022e08ea743ce87065143de4868a3516c143d637f873aa1e7138c4fd8a7697af2f5c39c50e98e0a1c0c43f50e78d3e191c31f50e38fba15ec7ba8302a1c303e408380ff21e237ea7abc95f1ead436e4af8c7d123e226c32150c18f7e2e6a85dcd45190e053480b805900c642e607c8c9ea14b321c6ee50a1900a21ca844c95518ce22fa834c0f70176363443b502d980e0e242784f85904a208c09d4ef78ab616ea756c8ab127d0096012838f205a0e2271cc12f001d326e3ff8bf58f7221da345c8170fe621ca341c6c70e7908fe341868a8373058c282402584b2009412780b904aa09740dc8077047e2444122805f191a2b9439e86c717de1cec37e89b78c7e0b2602a898e848b053401a811b00be2b444db423f8982258c278806b08620c444748c9a837308fc12c8025049e02e412a84c104ba41a41dd82c9062611940dc82451222258c62689970f3a0db434588be92231c04411873b1e8a2bac57287b50f563514637814d138e21cc01a805f17ce2fd2122c025049e02e412a86f3048a1cec0358aeb15ca3514637814d138e00d402f8be71222208c67588730f6a2502488c0250982258c3948911102a305443a88730ece25063d58bf492233ab445f8954837341a41648465098206e442d89630e56265a0dcc13b20d20b2418983bb04aa130412e823f04b2093c488873b0e7a1bcc365824900da181c29f867f037206f40278940922304ec83482c908ca0c4c177825d04b2009412780b904aa2b845728b0918de01ac036805f12221ed43d58e3910e6201477b88531d5a1d9277bc6071dee142c2af8f298a72003a77bc29b0a260bb42768f85123538e6435881706520cac3ae83c9142a0a32488c13b004a130443a8877102a20147fe837d1d5a181c00787651e5214fc14d85131aea196451d81bc859341a41dd84c104ba08fc12c8025049e02e412a8469170223a44758e391dee3d8440a837510a601b415e8911001e21d42898b2318c60b22488c7bf102a2ecc15e8765001e144c14d82c915ca31bc43988050f0a181c4888e6285931cec39e86f30d96092430382c90371421e3038e629c7303dc71c813aa0d32e0421882ed05d632a415e83bd052e003a163c65f114508fe127823f058e41a477b809d03ed41a6260825d058e096412a8b81086213c44b1881505d60bb465487a1057a0ef414b8299001e214c3b280770e021f247a287b50f5640c65f985b180aa017c5f342c7847e075412c802504aa130412e83b908c607c423383751dee20543d082c709e2258c0368b81057a003c00882ed0b620a6c48e88530eca1ad438087c90e7a3d1402a8aeb0f6a1eac6a2875d138e263a2d8c2ed053600bc42988a30c8219642a58560858f205412c8025049e02e412a825d09da2e0415e82df001e01b448d86b50e7a2b845728bd918de0844439815d100a0cec2868a3b0b6200c214fc307060a0a7c15083bd058e003a012c025170309540358258804b40c40128b81060e2ba4007505183ee09225c0c025070613041ba8ef719522ecc15e800f16fe1d943f08de317012dfe14a8338804b0e0c149833909820a4c82890691952415c012830518760da41de8765113a2dfa834c3831c760dd2828c383068140c609a812f001e40c4828505797660e0c173505185260e0c1a0833906ce38ea818c129205b01ac12a4b7fa0c610c45bf500190b61c7c6efcddf20a13f9e38f8f2e9f23128421946f180b202ec236814d00c6400468f46e7859601b437846258dee1bf455e42cb8d6a189416586e71e720e1c7c18c9900d63e6279cc73d15d635140358ff71cee0e3423584770936015402f8885149e21344e38be68dcf0b2c3a286250d6a3ce41c38f910dce37345898643110a159486d8c990a26003a7cec3871b793e461c3804901763e0c4268c990e021ce45758c871a8a3e447ccc29506720da41734f91885610cc273814d0936125423c80fd0206018469a4f83870e221279cc0490d6a02f479c87010e722b845758bd9190e35140a689c7020e040c125847d1ffe3e0c10c4f39909a1ad4442838d1dea1b9c5898f318c863c1e29a85629deb10ac375c47d1ba50b2e024896d0dd6) (ReplayFast.packedGroup 6 0x88c3b284bf077a22dc69b872d00da146a424ce9112ce078c02488c31daa01ac036805500be0e8c7be8611110634046b88c9f0ada21247088ab29a03012435b85690e6a34044244ed591863a444b381e321d201ac1d188829d9b0a1440583289d2b0e7402644bb902a20d425d4e91991e29e40f14e338c22221477c881519861d9c67b48c384c212d646184b503c6041408383911759230e461870503c6012405d8dad8d963b2a6b2c4ad222931f607f90b8975b21345c4c6111109219e1c88b88896b12d403781e28cbf085410883cb194112d60f180490176230c38288671d9a0e8c32f843d05da09fc17588671186078c02480f7020a041c5d6884d19520a4425a8730975b041c08286cb0e0a1ce45708c5318062c245ec80bb129a2034244859d149a298c196418b87ba062a186c30d08d112d625a83bc90cf01240f186cb11861c1439c8aeb1a8a25b432f843d074602ec4418bad1d2a0bb43d08c7d10ce1f841634c7d86e213c25d6ca791099298e04590e294af1c0c39c49c98df21ce24a6c1d9222d230e0f188c321da259c4a6887f1105253646181e3009218c47be48c392ce078c02480bb0d96230c67086110e063b52461c96703c6012405d86cb118632345728735119f1c0c28d48c394f20e4241bc0bb00c601644bd8ad113922a6c2bd91008cbf09d40f1451b90fe12ee3088880842f30ec15f41e3a24231f4132883703c625b410b88ab095a24ec46a865e842f01241d38c7d04ca078c4b68a63097609ac89091191186019c571895315ca2b846018bd9106e1b2c467851b0cbe235410b888b123e1bb4322894d14ae18645fb8815109a12bc49e4a5792a63ba45498c03009240f45c5880b0ff22a6452b86b31a9125364608883102a24da10bc049119a234c45487bb19c2220c30c8815207a2e2c49e87f9094e1d74674898f02c2120c0eb82168cbf012448b891b0cbe1bb228dc96d074e146c48b82c711160ce41a088d3019e036c3e2800f19c2220c56d86190fca3a44433451b929a25b41d3851b0679298e05280c506820cf4163894d88ca1fa447842c7922e246c1ef8781058d230e0f1896d074e370225dc26b0826078c4b683a70976123c27844bb884e10bc20e80492242099488c8aeb1a56078c4b684bb0382057c11c823d1ae6044408986191df512ee20e8427224231f413280490d9620dc0f1911915c22f645758d2b09760ed45318a4f12da0e9c4a688c3047a00d46b980671b81230e0ed8427083a446457086cb0326063c6b98abd09fa194c44588c3122e235449d494d84260844062848a8977104c4b683a7088e076425382390382084c1088471089e0294278893d06820cf45d68c3b0975078e8908c7d04ca20dc02486cb119e078c88c8ae115d62b8c5ec8d2b1336254c135841d084e253488d8ce903b2129c23a8213038208e24a6c04918a610744a68427085e104c1d38bed08ea33a47198d65120e2234461875d126e20544148dac9acb11d446c88d711f235943ae4e338c5622147f682eb05da20541558295193212bc08b83569acb1eec27b8e3302c61d024a6c80d09122fb241bc0490d963e245b841e3a242233c63e8265074e078c02486cb22322b845758ae318a634ac4a988370ece34f44468807090e23344698907110a22a4455876d124e253464c8cc30e82045c0ff823a906f314c5ec8049106e44ac6b288cd1156221440a893d19ee236c674848702d62fb410c85930e813596447892319ed20de629804922361d7446b8907111e20dc31f88a9126e248e40a8884906f15bc41b41e380921b2c31586190e7a2b845728adf15c6314c62a89531826078c88d875d224e235c2b588292186112c49b8907106e22a44558d8083c7304c62a8c53225640246b28923127622ac0f18ce908ea242a491c8db1246425a6b2c48711223592895c4ad094e33a42438891121644a649388cca01324f449f8cf711b622ac27a8ce902d61d020f1c8c1111a223c49188a918aa20a454c90091b3a078c55f509798aa24ec49f87d3119a304c4479095212e443a566c8d70fea2b32893d11b0eba235c566c56b10522b32892c82b19ed2fb669e890d17da243a5d6c815106a2eb252bc1d703b62f9c64f8bf309ee154c2928c2b1ae2224c52b5123884e10740e2912698fb259c1d3888304d631f43b391250c32212c08b8815074e259c6e09121119e01248918ae5155e40f42ec856d0ad61d74033898ea24b0e9c7be5121874e1c1438190e912ce2eb2467c8cf04d544663658736906320c484d48cf8eb61d5c1d38049119e25b44b386c90e0a229c39b8ae115ca2b7c5718bd9155e31544a99121105e446449f89370f661ec475e84ad094e236431585db01ee08b4114815b14ba02946be8264a24331544538dad102a426c42648cf874e233c38190e9175b18645fb48cf919e012436483a7224a370439e8ae515262abc89091290f221e5c456855300ba3df45d68618a253233c02486c9074e44946e0873d15ca2a4c5578adf224236bc209842f1efa1864293903d0aa6070c52e8bad106640b2893cd7304252eb62ed85d3021a2eb2892d12100921b24382873715be2b8c4a9911f223331544538705105e346449b84ad094e23646c2852b223144863d88dc0919f0e9c88f8703119e20bc453873b15be2b8c62a8953224a3462467c3a72242)) (q (ReplayFast.packedGroup 6 0x44308896710fe257c2168fa30c86159c024880d08fa03143658645110a0e4c2738a7114ee2f645848c0318a6318c10a8e7d1f8e167c69e87370d56436a733cbdb12de2f6c73383a5072642e48048ed49ccf42e43088bdb059625bc6b6815b0052009c2b281d105da1acc5fb887f201221326b6c5f911093436538827f20152f6e85c8d0d00922034244800b01e2031436582cb0a6a40f45ed4d0da172012436586111a1a2204442896d12be35b477a838c9a1b34343088cc30a262d32686cd0d0016012407890b90c224464661851300d60a6c2b28e6721f5446602486cb110225b423e8ff69a1b0b2c29a804921721b2c062880d207a122400580f117b734340aec03102ba2f6a686c27f1a19445e1c68884a22b1e0448f50fb8f0a00c444e8186a1db22ec44050e39892243286dc1e90a0a2a0654089eaa1731a7430882cb0a6a425e81e85649dd7012405e81c7006e01ac1c68ec105e63f3c5f3876f1dd5410e4068ec1065e0b647e74eeb94262fcc14688a71dd50b2e308856305961a72811c96b11010b2e30882cb1986144c2af500983c6127440442cb8c22158c16590090abe410c30142cb8c22408c2b1800b00920b2c2c58b12a04700b42af50098c2204ac44288810d660e92165c6110abe184485c90970bf6159c02490230ac613cc28985110eca1f9c44288811626190c33e900921b60b2c4b3895f12ba1b242478e7685970b2c7d550db8016002409e86b3071942e6014855ea12f18442b1855f208719e481ec5110c85408e308856300921d8c422855f0a22379c32150098d9602ec87d4f89932a25aa7bfc39d11093df64af851a9eaf38440f14ed58d66146a74ec42909c93a5623e84e29d230e7c6fd4e75883e11e42704e3b89ca138c20a841f089a347a719c14d0156015c64f4e119a5a10ca404c80903c5375e36187389a6b042c4c74d31990e1392680c0df0679329e2e985d9007e14c2467c899157a1ddc3b885690b2d226e29c858b8abe158c32b81bd0cf2162a359c1e30d66257c424c4a11013212421946b383c61214404847f0d661c0c30c90e9119d1ace24281e31012226c68081e310121204237847b00921b24215873715c22bac57189e5190e254c2198bc50932293c6538a85180618ec02486c900e2019402d850517ce15c435988fb0b2d329e0f08227038e01946534d0183c62024237847b09021d1402486c90856340439b8aeb15c62794643895308661264527816d1a62360446988cd0f663e9a698c639032601947bf4d01890a078c44d88098092078c215880909cd25e6024893d121a205440688cf873e2212461ca4f211a2f9c061832e9137120466c448583c610ac242895f10f71284272884994ee12d66318daa890b078c2158049090a12d411984e5101329dc6318eb6896b012425a86e795d63ada275c47b149d12d602481e31a8a321c030814d0866353405580570932124c23d8d34890b012436481e30e722bac6a28c870866353424c849308f6293c68f806118fa053402b845581562f9a0f1c1e31092078c22a8105020e21341c880f901fe12d402488c3119e1c14373896d0d9235ec5708adf1806314c62a88850c2213ac7a0887b101a168440484f9095a129c5f38a4f090a3a9a43dc3911c7a410a275c107020a21341c888850c2225b446788c30092123c2758e4b1012203482182911c7a0af417248099aae03e407f85a10b3a13d427c8cf717ce1f545f98e79114e2022373c45503c60414083884d0722220a22ac6e7072221ec44d896d14da1154603884b204e252c84444558dce0e4443d84b5113625b477d826103c601243828dab15ca2b7c5578c5500da015402f861110ce220c3b38815163e176c4bc85690ad614b44c7875d16a6229c49b893f08aa238a44dc4b504c21b9c43d889b119f259c261489b8dce226c72580490d92078c25a887b11860e443828d7b15c22b946018aaf00da233c40685a109e634042af88850a4620542ed884c9a03012436487051af62b84601859d15d6017c02a806d15c6254c5728aaf1a5618444bc85690ad62f9c6808fcf0386109c6b2823c9a0301242ce856b0b421db474f8ebd105e176a467c391208638f415e8e3b1c61230e1c88049014a02f4821489b90f610dc3738391113613c44b387050092078c4618eb715d634ac1df88cf047a359402a805f17ce0bac17680771a61233e43d84370dce0e4444d84f112ce01240f188c31d6e2b8462983bf0d9206440c7819300be0bac17682bd05220a5c406800f1b0601dc2398d34913701240f186e7072221ec25a88c31d6e2bac6958ae118062c2421b83bf0d92123c6038705047608f40c8818f00da017c87e82eb05da0af41b8827f05220a5c44280bd101a003c308859d065a01dc2b4844d1a7d21ee0f18849896a01ac13046e783c6230c03688c303c6012442480bd014a0e741a086e712ce01ac6eb46e79186078c0248849017a12d4052839d06823a54373889b106a12bc3828dab10f62b7c1638c551d391b9e2578705096a0e741a081e30c2237ec3738dab15d62b7c6958c550616075411083dd005606243228e32913712d40f1804910f625b2424c4b503c6408c024889b10921b0c0f18e751d22259c467489b9d221bfc44d87351d92078a44dc66912ce078c02486b50d92230c48d891f1eae436c47386431136) (ReplayFast.packedGroup 6 0x28ce6af8f5a8ce71ee43fd887689b31b3439c8aeb190e120462084e70932124c20f8d5f149d131605d80b9209a012429980a51e521314339882500de2124791838320ca0d0403583ed0c82181c34985350aba2ebc286818b09b119ce26280bb209a0294035806f0c0e3c8c29a87251f1217ea262c0bb009214cc79480b9014a208c339882700d6258c262838320ca0fb427846738a6619cc6638a328ce702cc0538057000e275464f898f020e02ec299806b0ce63d4c39c8aeb190e436c0d184991c7519ce5f3863d212e1ce45758ae5190e2abc814867321b708f411b84991ae6080420f84e6a12f080c106823b046e0fc42498a4f0e76107c6e84e3b9c7608ea5ccc5ff059a2e62840c6cd0e723cd457287af0f7231bc43987ef0eba015c4c7504d8176012429988151e51410e083810510b540f63ee83009f2f34ac4cd8b9106a61f441804b078f9e3dcc31e897b000e2c1c54488130eae14c2299c0bb0166029c05285330e061c144278f970c0e376a7cbc049102a1bfc3df88751646318c02c90808a67029405d80b91f261c1437f8703009202cc0538059000e263c5448f530e7a2b9463785331f2d153e1f782b68a67153c299879310e93e8e3bb8b949f3f0f142734f9780921cf43df8ae515c631bc54989531752016443b897b000e1dcc53e8b311e5634825d7c6070c06157409c8bae9f271c0c37985c10afa15fc5818703117b14e429a85371b92003c32187650bbe0a8445e45c18c0e17ec29c85350b7216ec28685c1001d3e263038f7f8afe15f47cf4f57872a3752157c35706aa0ab415790fd21a6413411a44c5898a301c41387031e531f047a24f1590461c4c2ed4f03904e3be61ab82ab05d53bce1cc880e9dcf212c1c38bf69a07193c0108d029c9b1c3c0d14dbb8fe62064438471d8ffe1c72648c0dd0c3e32420acc15502b2352a698c66d0f2227fa5a6c7050e06216a239c8db08e643dc73e45838c02180c2c18f2895e717ac6dd49f580d62c4a4e9c00d0a7239324b8c32b0b7e139a404c6c9101a16823bec6030caf403c242c5630cae157a121c61103023e4c308818119c20574024824309091a6605d824e890b18440c08ce1090a22ec3598254890b18440c08ce1093e12147798a7718c61a64359896f009a1cf234cc181171212143088698890b06043088ce102ba0124121c06b1e6e056c067800f11363c540074181873a06041cf804910fe27d43088243017612146468a751eae2202242c87f02ba18440a680f7020a1df480e872b001e160c4e98b130a6a14dc2b286430a1e1d92121c87f073e1844131824b090a22020c0c39d13ea012424f81811012092c24f86cb1c0906064fa869b12e2090c1ce86110302408c4fa826309020e7c02480bb0daa10ac4408f8914e22f6410c8c530d3605743b285630a72003c03b830f0b061fb446a806100ae2bca121c6110ac6184412149718c2227d434cc69b1986090c2b142cb915219bc49f42438d3a25c42b241818c2214dc781415d8c220b2c29b81811f3a0574121869913eb01ac1cf4699859614dc0c086111f3a090c0ae89f500d6036a121c00907320a4c862415d8c220b2c29b81811f3a00245a6815d073243120aec00b0c22057401485650d322d340c08f9d1a623dfc77c839d198620fc3c288a10772090a698c181217234c402486cb0c221cf45758c871f3a381421584e709023b9a0aec2cb0a6a40f40ae4f579a9e257a0aecd310092060430889f5073e02ec85c839d07320e1c5a686cb02ba12047028ee7893e3df25a6c611005e2d32698c181217200243088e3d13ea0e6469881751ada330c44086b3049535b628982a1006134c60c08611001238f44fa8399070e42e46b6851b201234c26b6c1810c22002471e89f5073242e43598d3093eb27d44424d31830234c4035824c9a630e6471a4bdb8852139a0c0c611059614d484b8611059635b44f8824d2172012405e8bdb0a6e14d4125824f1eae00442ab8ee70d861adc6988f9712be10b40de818100623e8c442806b071a127c272805514ea29dc6468c63029a1cec07d86fd17c93a9623b8ea49f47330c035829a9f2f3384440884d19860ea414d8f970f0934c670180271a62220448f8f97198534c64af842d037a19643c2891d19861d943f38d3111093d5e07b85f9027605344408c8d12be29d424f8f39885a1392698c6010de601ac39d838d15d6127c6984ee78c2201ac1278ee712be39dc24f8f389dcf184477d851b1dab127c73b4e05996610ca1a2c34509c52f6e02489f11ada42e4364824b17b6093a6b6c9f121720b2c004861103c6381438284a11eae3b5406683a51ada056a76ad0b903c6381425087051eae184402480bd1dce399e42691169c0b0b2c29a86111c0a40f45a64e05a172078c024851b12be1b245edc47f1fed293624e8e0493e342e473389f104ee078a4f8c61113e221fc76a888093e318445ed82cb0a6a40f42b290b91cce3e8c12c847d009203140de842d0c8a33841c983a509ce27c45388a73101a2c246298953149a410a7d1c61117b6096416585351cce42e4321864500921d144f8884d072622124f8c42d08fa03143658e0114e229cc53b8bd91612254c631821504321cdc5f781610dfa189431f8b2b13e23bd440587f91132334c4664ef59f8e39ec0f44ed5a172399c5ed82cb0a6a)))) (q (q (ReplayFast.packedGroup 6 0x1d342de4b738f562fca450c0a5017242cc1a183951abe0d0c05c80a521662282555c18f047928fe3da886c91430e542788f571c951e76113818f1aa61b046c44343814a02ec05c84c52166012405980a722421e741a188a1104a12bc082871315ea444401c8b2516322b44695899b19fe28a45c8903c9143029405c80bb098a14cc85983951baa012405380b3040244843ce8343104a12bc5ea861b020a09bc7938c590d6a30bc36b86690d1e14d44508b0317c628fc3fd87ef1556223c0b18c3f09e6194c52d8a3d16c640e415ac35506ae0c045148721056a2b42555c0490fde1fec41284af16e6266c55583570082354c840870b16d633da5b9cb4916e633dc3858abd19a6284c49c828b11ea236c786841d11952aae2578d2b133608f411a83550e1607645554a3f898a02ec05280b90a6642cc05380b304022f547938c2f0cd21ad4890826f00921e741a1882510de2c6c62980551f762ebc84048f3833608d21a1cbd5072a375425f83428f3b029405d80b9098a42cc5ea8e512256448482d848f0687186c1ca8dd5147e0d0c39f88f6868714cc1a188f3116e1e741de9135132d23ce30d8c4d11e630bc47b48f3a26a23ca1a1c049225e0d0c3f2833ca25f34dc4cb912f185e227c1de913588ca0cf2897c61b11ed44ae0248815104e1c7c7848b02a0b702ec02480a50172131429990b304de029c059912b009204141ca905b10e528fe30d8f2718b228fa895c7b50f5644aa728c0a50176029c05c80b3098a14cc024912f0ff61fbc3d5875d1ca2263a898c7110326424649f9091047944be05d8049104a12bc26281050166029c89786390c7a22a4388893f16e634ac11e8d5304dd44be05d80490f6a1eac41284af014a02e42628533014e02cc1009131140e44bc89a8fbb16c244de6378872a25f02ec25780a50172131429980a7016608040828b6b18a635bc897826ea26b01243da8cf70e1626dc137513380aa327a898cb7116c63eec54a8909118224e2897c6c104061b4c6a982349adf3eec6b75121a24202ec02484c509de209425780a5014e02e4059853317aa041489782ef06aa290c558874915ea3c5443987b50fde1e323a4c61b1e4e30bc3a48f06a25f029405c90b3212530fe61f85b90afa1d92896c87322571fbc893c2c90eb9448605d8049098a13bc41284af020a02e405290b3072a416e82d8b24a2330a4c1724e278fde21ca299c6dd12d2389c29950fd8a1a16da840cad1131e2a6c840863ea1f71a7487b4f098c1214d46178f08a1ef186c2b150b380d642ca86dc7ef102e21ba859c4c504dd425e286855ca10315dc42348118092205440e88170c02180c5f9857d0a82204283fc383060a0cda100c4c50402394602a826e8a6739448408532a0e341fc11a4a3f8dba30bc36b853511422c0c5f1884e8403131413780a701662f9c05280bb0172131451f8533209a11d45688a29040206448388105095208d45028a4120fa0ab4849c395067941f61a783570fae0c0281ec105104e2c7c81e8354a0e3029405c8a3f07060cf251fc0a5017602e426280a701662f9c8388201210241345ea82ef212e0ef4182845d020a12a451f834121260e5251fc4a905de012413f833120fa104c859843d055a1f041a78a3f05b542ce254861b0092064411a8a0514820d5440a88271dfd41f625484f109de09bc412819106aa41f411a5097a1663d5a849c2ad069e290c5038235032209ba840c6dd12d2247c48d8465077a0f7c111889d06820e0c721800b014216ec2de851f0c3541c61f2904d0dba25a47288e27923e246c2998e43001602842dd85bd0c361dfc713453392d21b7448d891f067a0cfc1ca82d5001600bc2de8d4b0fce14ca728c3831ca20cf2826c475090e293a728cc3b060e0e0c36e89690682247c53682d5005e16f46a585338b121822262c0b30172029c05d80a5098a4134299838120ca2b5c6ea83bd00660f945f38e3b17af11b423c8a4e8a674134100820d0a6639445eb8c3ca09b14cc82681051ca212742718a6f14ee331c631823b04061ce2728c1050176012405c8e51098a14cc05283951baa0cf41779071097e258c13a843d09e141c641284af06aa290c5038c630476080c796504d8176029405c84c504f238ea728c0bb0a66394402487fb0d9a1ce45728c6f1f2f1ed443b4e518176012429986cd0e722b946378aeb1a562b8462980b3014e39440828b911f2e21cc4128f5b103620845f38841006e2d5411b81db040223944864f978176029c05c80b3009214cc72881050d9a1ce45758d2b17222b8462987ef1f2e20947ad882117ce210401b8b55046e08f40ed8201095223948498d1e9f2f01243f786cd0e722bac79a8f970f561d72814c5b90a16213a7cbca2f131e00e47cb478d8f1a00ec4c54e51817614cc366873915d6321c26280b91ca2120427384131ddd3e3e14a82ec9ddf0e0458582ea9ca302ec26280b9014a38ee1c08e509abf41942184baf8fde41c2585c381057a2b5a577c23b07e208da519c7cb1f1d0d9e1b3833689b30e046ea44c58a6602ec02480b30172029c052904d098a1b34840873915ca31bc26c86731466015c4c788ef102e20743ae48ef870601243398c0700de01ac3e088770f961d743c3881f0c0e2c2c56482bf06fa2bbc2bf857d060a0b4400788ef162610342868eef12b9) (q (ReplayFast.packedGroup 6 0xd8222ecbb7123a247c0ba87650c8623c445a853b12c625144b0827b16260d860e4868c86bf02940a586e9044200b46a585bd0c36181c2b38703020e05d41af80a1067a0cfc13f869707ba247c48e83bd063623c413d8945122a251c0e68b13039205e4208864305560b74346842b0f82148c16d85d5156228921afc14b0dd2029411085bd02ea00b46a585890c0d05d63b08ff4805b052c37480a5005a11746a585bd02ea1a5c48f891d0fce23c44b18945122a258431a85df0afe07e4110827b039e07240bc8c2482eb02940a586e908ba16f4016833f068202843f581f906320d7c110838306c20d741ad8c37014a352c0a586090bbe09ec0ba81c900a6003a34bc781176e08842f1c09f03f11176016814b0dd2029422e877f0cc22edc28f8221001607e222ec02d02961ba4052845d067e2c84331822103f201dc02c806319f511760a586e9123a247c279802d014a1794110866316420d0422e85e30b75179604e81f88bc70bbc3df831b0ea609ec4bb8177039a073c0e48945122a251c1de84110c860aac1ad868d020a1274291834f0aa62664521445d8fd2168c05088f10b1237241af89451286180a016c14b0dd202942f2822108ba00b43318b210a3e0cfc3bf846512391176052814b0dd217941108d4b0b7a117482a891d0ea623a423285e192ee0c6c19e445d8f7e222c5db8781067e0d04177830508ca1174082891b0ea60c6c4bb827b0c6a12741d681cd0bc2178c174895d055622941a78a09119117961dc87bf02961ba405281d508ce117c231891b123a0cf419f888b0f02228c5db86610cb2352c2de831b0ea618d42f2857d0bc625dc13d85e10eca25743d288a506fe2324082849d075a2d241718d2b205513160058e428403208c34b41ad8842139a0cdcc5f10e5052e0a580a50176029c05c80b3098a066c4ee8a0314ea31bc5378cff035a1a6c02489df21ee148c100881510ea21cc2ed85d70f561ed438489ab8f9e0ae66f685788403029405d80b9098a01240cd80a7016606b44ee869b140629d463789df14de33fc0a590f70a463c54539895314e2314c5108cc70c360ae43e08c0d0aca29642858033006e00e400789e713c6120435a8c2f0b4e19a438d853b0d0e1d943a7830f0fda34dc46a848f121608d446088c703b226ac10042b980921a6c87b89df0c362bd443b88750f96207c60682b907022964019800f13c60c1c61783370e361a1c148874f099e34da52cc97b133e01d215cc42b00ae001c4c78a190eba1dc43ba88cb05b60fdc15c4a03835a186c1048c9f0066280c27384e50902128436e896111ed280e34d842b13ce310424e8a0187022b5a476c8ed0fd927ee14a876493cf186c36e89e38aca16ec286800f013e028404d8ba293bf186c784856293bb09cc0cd49b78c363bfa450c4930932347a34bc713163d06b603681ac8687003c1498748841340cc6bf9016835b0d0c02c8be7193e06b45928c87202e40cc5eb41ad80de1b7402487bf10ea22841c087491baa41941048293077a33ac21a86091a9616ec590857f0d2e198c00781ad03a5228636e804915ea20943cec6090e3e25846ac47498702375483283bd195210d4172434380921efc1a1806f07021d241a0806f04131a4410447499ad629d4637887510ee436c40e87fb17e61b0602c8be684130e041498291052a133c60a8577001e0c1c1048377164232a416f86410cc606ee0dd81d28aef133c60a87310702429c61d83050eca0ef445b84351ed10d0e24e8c4114ea01646378be710ea21dc3fd8f5a84130a4414a84cf182a1cc404d8bd4833713140cd826e84071b043698abc8403076c1018d811215066e05980a7033601545f3419b8686064c26288a109de1c4445480bb0092029405c8533040202cc053819b1402280c5038c5313c2254c55b8b710aee071c46688d1041222345d7878c8aef109c61f8d6513b9066e1a18193098a228427787110336080c62c419b8686064c26288a109de1c44454863d0176012405280b90a66080462c819b03b230fc0e389df13c6314c5a38baf119a3f3c4468b728687131445084ef0176012405280b90a660d0c85982010166029c2bb863b0da6223c0b1874914261e740c78191136e2ebc485890f11b61fec61f8a4f17e60a2c3d589a9167e3f3a4dbc16316ca2d8c4fe8a5b042607646b98c3f07aa1dec4f3479d82c61b4c02a879d16ca27f44f29123038d1e7644780491216243c46d87fb187e279c84f81c68e930e545f3803315ad15de3a484c5114213bc05980a7136e1c2c0ed857717ce03fc0c782368aef029405d80b9098a14cc45084ef136e23640ed870b14b21d2410080b3014e31640c7819115a22a6c2bb823b094e35943ce889113f62d8c485457791b2076c3858049020e2f8c1168b6b127a205c40e857717e62afc5ad905898b3052c11b49b78166029c4db4c3f883a109c5274a59898a02ec05280b90a6602cc05386c1136d1d2626288a109de02ec05280b90a66080405980a714b21d2438589b697c7314c024810701fe31f48408d710d822eba3a4c0bb014e02cc10080a5017213142998a5911421d244db4a599402314c69580490da6223c0b18fbb14b21fec4f3c06d00aa279c2814749940e2dc45008c5309de012429986c1108e2ebc82c8be30092208c036874897c701546a14bd58b72) (ReplayFast.packedGroup 6 0x40cc22583c1149d025e05e814b10021b8404b42c3815605e441284af020a0b3c1618f3914ea31bc43a887300aa1eac3da87f113150b3e1aa8c7900aa2c645f3887510e61eac3da87f117e50b0e17780bd014a01ac84942b58f1e063c0c88be71fd21ee45f942a78e263dda14fc16302c2294210dc57d0b69080e1fa823483df0d5c1aa898f056a010422b823482ef209443987ef10ea1da40bc84af020a052c0a689bf137a2f646638c7903760d541ab878f17e644b40bb8c1d010e1c4411a820307ea35f20e9c873220e16820e6c70b03cd072651583008377076c385823a835f22a48984179904a12bc082818d137a27146638c7916460d541ab8179046a21cc3e883f5000221d43c78769158a28643e082b682f305e43858825020a12bc0c689bd18f20d5c1aa89c51646000c0a4845710ea21cc3c787690fa21c844f58a2903ce0c046f4805f04dd05e64128105095e06344de8c7906ae0d544e28b2318aa331c001823b013b115c49e887510e6027435887db0ed221043908b551452238c4018300829305e40a48c8f031b0414009814c82f31c1441284af020a05dc1aa8a43138a281c0a6807b061505de03e80871a0e05320a4c8250e0a05dc0a482d71e8905de41284af020a0d5c25a8a4282931c1441284af020a02740a480391fd105261fb83f5212102763c7879910ea24fc62a8b18812f052c052809d0292098c04b822107ba11740158189123e198c32d818c812f052c0a4826904c610b404e802d016e02ac05281d502ee247c48e87530e8e258423381f911e2128404f80970fc213943008a6f020e30c44ab417783aa10b43c083610c8a198432c8177067a063448d846703f2002c16a8381020a12742728a6f198e30f411a81791aa601b4384860e831b1d4c0bcc06d0ac905260a580a502920cf40bc8177044105e6052814b02920cf404e83dd08ba00ac48f891d0bc211941de818d04f625dc0bc81cd039224544a38295058610420c6c8f112c505e61ee802b054e1d7c23283bd04f625dc0e681cf039205e44a28915128e1044321829f0d1a01441674149813a052c052814904420f7422e802b123e247418d897704f624544748947039a07240bc83bd0632104432183ad06c606ba0a4c09d005a02dc055814b03aa086c0a483b90776119c0f7891b123a0c6c3c0827b06c219043308659031a0b5421f80090375063617183810526041424e800f03a600cc0c6804f17ce08d42b08a050f7e31bc43a81cb90ee1ff47ad41498296086c0ea809d005a072c48d891d063625dc1ef878104f60ef41b0865903f2002c16a82e30702041424e81d3031a103c2038235140a331c6378adf0292205416e895c83970274198827f005a02dc0fc800b012e06bc321864503961f0416a891f063625dc21583ad1286251c1bf82ab05b6289451089c518c62c74539887709ca165439c86f90dfe08cc7198d70839707e40058097035e190c0a5821b03aa0274016839505c60e04148827b020a12741de81cb123e19640e9818d081e101c11a8a05198e31bc56f8149102a209469b82dd8de61cea0e5c3950702127416e8295014a22e42f0897706321d9448a8943031a072c3d482350cce2814663851d18de2b7c29b8827029106be04e8331005a19041ad8395052a0a4413d8361077a247c0d7831886b709fc3e082d5123e0c6c4bb8943128e10ac1d6837f05560b6c5128a2118c62c741af4319872a0b8c16e8977122a251c208409d814a0cfc04e817788c6179204ec14b005a2634052833f0442027448d891f08ca1fa41f08665077a0d6c0bb826316fa002c18c806b07010d6e1308383098a2df20bbc27b039a07243f4846505de190c478889f06b612740bb435b86ba0d6c2084177913e04141d682e9055610141a78a4318f2318c58c8149102a209c3928d3682930524439409d814a052c110833f05de00b44c6831b013a247423287e90a8e156c13d897702ee07340e781c902f2251448a8947077a104432182ab06b61a34082849d069e148c29a8a430e06209c55885da8ab723c44b04547a1de119418d827b12ee18dc0bb81cd039e07240bc8945122a250c4a383bd0822190c1ad868d1c861e9c02880a10132151c300409d8296029418d8221005a02dc055888b176e1d9c3bf809d0f7e01b4131855b11a613345d583810556041424e91110d823d6a2adcb45168e31bc631835f90ee05262ca873c813b199404e87530ea2159204ec27b039e15842b2814920d900b60a580a50dd200b404e835f123624742ad833f06820bbc1828463020a088418d8bb7093a142c6a585bd0c36181c2b38703104e2c7c1aa899b1565156e374835f123a246c1dd878108ba0d8411086410a122d7c22f846303de3c8c2de861b067a1624396831b0ec61f8c4bb88bf12b90d7e1dc86e911d21194233833d067e0884015835f08ba177c48f445d8f022eda1afc61b04c62d7c0c4409d805a052c37480a506be07540fc809f013a16ec2de833d067e186c30385550ab614242858703020e190c1b0891f123a09fc18d85e112ee1d944a2891512861a343d4818d05560b7411b842b0f82281451182da86c30f7c451435f805a052c37480a504420d7c284850b176e247c48e845d0b76186c2aa855b0bc20d8432145e18fd2178447345df92ee0c6a1b0c76511e222d44b1894504f6))) (q (q (ReplayFast.packedGroup 6 0xbd41ab82b11d6a202c0308d988597025c0e4820305660b2a161c0970392080c15988bb0c4e0b0c15981c9020a052c0a689bd198e12bc5c881bb18aa31e410180970912120c45d8627095e073425d898506aa24f467482f516b2238a165c8bb0c4e0b0e1ce8ce0856704140e4814b029a26f46638b91095e08f40dd8c8d14ea315463c8203012e35ac64b84e512d611e41f584bb19d20d5449e8b590fb6238a101c14b012e012408287051b59072610181c9012e4022101c09703921c1425781050406184441a901904a7012405280bd0732013419e873905de31ea101c1c904a6025c0828203054f323c0a64203809202f41cc8b890406330c2af87831319094e04b81e300921c142578105106a094c7298b1f0bb602dc055858d1cee00ec52c41c9812e189c86f81cd039220d43898049095e04141298b1f0bb615b42b485231c463ce44c08a6f198e31545d388350e26025c257810512d6017c2528d3e84a720d43898097009212bc0828ab3155e3514695899b190e2dbc0a6823d06ae40cc5a880b7015600dc7f441cd91760e8c67041c9a1be025c0e4869d0c4e158a0e4c09704d207241318253217225ac29c800f00ee14e429b84af1e7229cc4a989e114de331c5388c531612025c0248105040602f4406847f1cfa0cac197805f00aa09fc56890c513d607340c88193037e360c35e8eea840714e429b839917123fac86241c9812e09a43138049095e041413181c900d6306405e847f192d0726131809704d212bc08286e1085a0a9c5378a7318f231544a9806b0c4e012460c90b900be01540e486950566157c29087670efe12ec48c835506ae235417982f51d7e02741018fe8856742e43138c190a72408c00784bb198601dc1aa83570ece0bd475f809d1d8a3fa20e4c6270eaa158c2fa902282f322a4388893e813b22ac1f488d0812f20942578105013a0d5463c8b19012e05de3df887482931b4c3a040978292025c0bc81c902ed05e62578105104a02741aa8c791632290c55889c502f22bd41008f1510e605343da82af80fe1f3c3c641c9895e0414412809d06aa31e458c8a43156227140bc81650392271c57a8f150d161e320e4c825095e041404e835518f2052453781c9054f09a40f7cf3904c507262578105104a02741aa8a3d1612025c0a4814b03921b744018489065507260e48149012e186c77f8f270bde3c2c7a3907319c507260a480970c3614d46178f0f1dfd05963da87ff10dd02760e487bf012e052404e869b0c361f042b285091c4605940bc8825095e041452c8039006e0d5c5218a071b2a41b20e4c165012e05e4412810503920bc40f7805910ea25ec59289ad1a8a05340a580ca83df07242258457076202740b2817902922094257810503de0abc53782a6855f12bc6638c7904761c4415741ef820a07ba153c4e304dd07be52c8039006e41c20e4c09d02ca052441284af020a07bc1ab8c79163229bc43787d1039107be04e816502f22094257810500722b4400389eb13aa21d45928b191a8a34ac62a814d029607341658fd08393098c1378f810392082204ec165013a0bd40f7806b054d073611a81cd04790a9e02a82a7013a0bd4178882502ca05e45f38c3f05662f9c7f48bf311561ffc4378e6d16390ace153809d05ea0bc441287570f320b0c40182b310de31bc5a242c3987e2d5c41284af0586315441889390e16238a161cb3d11a10a9e04e82f505e205940bc8149104a12bc0828357148631e45208a07163229bc5b78f3903de21bc40187ff00aa09a45f381bb16ae2fcc4718203914e24e20f7c1790f561ed4893417783de43ea04ec09d029204140bb89c5054e05320bbc09d00d60e5404b820305de2c8c0bb8e56854f052c134409d820a12bc412809702923ce45378a75198e31e462a8c6f06ae0a9c0b28825095e1c4c04e90f8854f01b413986df01d63c9a101c105095e025c01682031b7e3ce2101c09700da05241778533054e07bc10142a7904a12bc15342038dba080c30d806b1ec63bfc1ca86951cc60d8419c4165904a12bc082807d02ca0d5c52189c50299059603e810502ca1232159cc3f17e60acc3cc8a4f1122232a0f7c53901d23c220b2c07d010e0bec179800505de025c0bc8149104a12bc0828cc718aa08d411d82cb07ea1c2c0f790d314a622540b28ac50f6a0b0c0d189d913b6286c15b842504de0b3c7d98a7285870efc322876711461ed444a842711a62d245a28c8718de3ce443787fb0dba080e4b4891e82cb05e40028105095e021c663823507ea052404b82ef05e60bec17b807d18aa08ec38581ef21a620941658a531586283453f87570f1e0ac43cc828b1272238c0b281a313b605346468a75059e09ba0b2c89500da109c0b28d850a062cfc3a088fd135107be1fa88250596275450c81a300d606fc0e182b70f1e1e6449c88d111aa2cfc5a48b4517b2321c6378f3910de0e5472b820f11f625a4190409782f220942578105012e05344de89c5198e31e4591835506ae21d443987ab0f821ed43f88805158a1d7450c81ef000a021c10182b6812f05e40a48825095e04140a580ab017a0b0c04b8873164a2c64695899b18aa0d5c01c8be715a2001c51689eb13aa0d5416a83b308b2115c49c893d046a19b40d142d586021f6c49c893d0cda0fdc38581a303ce08d2167c4e309ca) (ReplayFast.packedGroup 6 0x21dc16c895492af03141d7849909c629c45378a7517b22c246018cc718de085419785a10b3a21cc0eb801f0c9e171c2e58f3b193a32824aac021079e1dec7424947990e2aa24a2c6b70ad21672416c56b105a176248ac219042a07a463a89eb02d6295247ecf1f1a3d23ee3658cd481af0c1c06b833691e33b8c1bb48bb91aa246245cc87710d7313c39d44b991d212e44aa483799e21cea418c6090b6d1bc623c86f09057317c43a478f90ea317c272475388324182372c6db016a327a36dc14d006a3fba360c81d102e11f4360873d0e761b1c312893517e6138c62f86948d83207440b8aeb15ca321c6378fff0d2a2102281c70515d62b946a28c6f0d161ab434a8bf30a061b0405c85e10942015413046c18a0602d47fd46ad903a10922f0cd2b01fe00dc11e45038a0617840a6819f006a03e434fc06117cd178638281c9094236ac5708aeb15ca2b7c5848d45190e31bc62a814d2066138c34580f908d611dc68f8ce9145631f4181801706521ffc2f0875d0d2f207443a46958ffe3e5a281c705039201ac39d850315d612846438f388c6f2c0c300853901ce18da332cd8d1ef5198e46888cd0f6a423a323c1e3061518d635086af0421179614882951c9618d2281c5031b5617922f7c14d00be31f22f2cc07033e140c2f283890e762d745e486f3169a1cf475b8f410d6a039c0368b030c0e14dc29a85ef117e257431b8601057e15fc2be8edc8c6f181c09985ed21fa003a2f7c607180e0e24654837d0bda2b222f2c5e5086236ac39d84b911d2258c3798c328bcb36ac2ad450395d635140a680ff01f2067c02f8be714262b44514898f00da041c07b8ae518de2b84584850310061fcc3ff88050eba181c3d58875102a207460389630ab6256c13a86e51e49140e43988770f12140c3ac876f065e0ca422583028a071d743eb83eb86520cac1e4828c833f09bc13081e3033e1b3427e83eb100612245e48ae115d62f645848c531a8a085410c832f1f7605340eb83cf003e03fc650443d981e0cba1f5c3eb072a10f417643eb872a10f476d829504de067c0f1876505260e5421e8ecf001e30ec1488e4b052a0e5427889731ee2023c720419f87d60e54130826f087a140c35a86cb0bca067c4b184f1123612fc1488f570672035c72145e587d609bc13085030d960e547a68ad68a070fac137843d0a06156c7968aeb1a8a36840a680f70bca17bc14882950c6b214c39845ef872a0bb22f2c3951b86392a2adc9632059140e13784fd990a29e21f5c26f03c609841f58389098b29e464689c515ca2c8c87a873d08e31b1c35d845c87d709bc0f18261087a13f45708aeb15ca2b7c5718bd91612300c6a28c6f18aa254c53c8da1029a13143458ecf01f20bb413f83eb0d8e1aec281832f08e2156a281c7050ffe334c281886b0f5624fc49b8721094e32fa281cf451192234440e83c714f62c9c5e043eb84fe1c1407f80f90d162534281855b0ffe17943df806307d517963ff894d0e0a03dc52c8607002200540078219042215fc24182290bc23d1440a82cd0c0214d439745e190d61eac49f85df8eba22ac674455b90ee21cc19487b50f12151e181851d945e1d72281c8050b4221dc00c87bf14b113f613781e321ea09846d5873d0e76131434f86c7138a2c8c22e8963087a40b2262c43d14f23d5225ac009001a03ba246c1d70af1118e146817193a205c222ecf1d1ae22af420887ff1eb610fe42084258f5621d2208c87710e61ed47ad440f8d722722203c1e311750fde5ec821887d72f9c7a2881d17e50fa640b8bf287c31ab448343df8c1e3c1a185c8bb06150eb636d86428723362c4394331970a190a190c59b0b3a191c282431b8f82324c219430b8722189c67041c9839201bc0cfc19f012e078c70c819f06361134769830a8637067c382809703c6072402c8063009212bc0828dab15d635146958c87029a08f427280ab017a108c5f38a2d149e0fd48028bb920f9067e0cf90ef0391067e0e4805900da018c04b84af020a052c101814d137e26f46468bd91806331c63c8cff14ea06ec18d823b047a075c5f38a1d06420eb40cf4321906a176c1ab852707ea0ada0cfc097039204140a5814d191a29d4101806d095e0c8404b8203039201640318105029605344de8cc7095e01b44df8bd91806323453a81bb063608f41ef819f22260cc21efc14b012e01240e48105029a26fc5ec8219137a331c257823b03ae06ec601805900da018c7908d5102d616842cc87cf106d0c6e02487110e260c841d6821503ae35444c785a10b322a8418d43ad84de35ac23e896b16e90d7e41590ca86b71b440b1821086631374137432180921b544b5826f1d2a2dd218dc7cf0af50c6630a8ce085f7108423b84dc85ef1ac449e42dd97ce28b20e6c62703990b5e61582d5802a2962167c6d5101a2432161c6d504310ace241832e839307240a58105029a323453a80970406189c15987130586090c60c81cd1ad625aa161c2b3020a12bc0e4814b029a26f466381bb191a29d463c89bf1806080c04b8f8105850b2e32688c8858722ec38987110c4e012425781cd21da12ec661835506ae1d9c17982f5056236645f98a9f157a15ec36884fd0b310ace08284af0392052c0a689bd198e31e44df8b09012e080c31380490476075c15988bb05860b2c0e684bb06aa)) (q (ReplayFast.packedGroup 6 0x35c455e8f1f10ea21dc3ff8f5a85f7183415ac0e3072e17e465e8f36848f012422f860d048e25bc38282b501c62edc4128f50856b25bc3828cd90d823d42123c34708be18340248247056a180c2fc82fb18020e2c6ef88fd80a23d0a17dc82505f61c1437b86fd049a11f47008a7514ee31bc631868b10ea1a0c47e42b588be01240958f37025a054c882870505f632bc1498e20848f0124379873b15d62b7c695899b18aa091c07b812b1e6e04b48828309047a00444128f45127a20dc1ab83550f9a021c15a42478de6117c1a3860d009217e417d8c0107163d0c15e837d01c209dc12342fb8e76209424f82fb1e890d1e22f80490f7e0d1a47ecf1f1ae10bee5758ae5190e31bc17d84e309ca3c74235841711f917e60718a0c868f17e41a38855102a01244b78b8504d921660248b791a950d1e1a382650bf2215442c88150092127c43a8a3d98be3ce24d7c80308fe318443743478bf2215442c8787102a117c4d783471393012424f847d09c629d4637886f0fe61ffc3ae899114e6254c5378c79085a019c46888ab00e2017415b898f05e60d4201fc045007e0d5a1a3c34704e126be07185f90f42117c3068071072e0b9c0ad82931e6d0d1e2fc88550f0e205422f860d009221d47a28b1d16461bdc37e8a9118c61a0c39e8d7115162e4c279834701c63f7a1a3c049102a21d42fc88551e8a1c141a382588bf3205422f80490bf209344d7896f147a27240714a3d88be17e44b7824d135e012440a8c2300e20e5c4e4c177068f11f41a38b24935f09642fcc45f135e09ac03885f9135e28f41d089c88bf326bc132826b08be28f4071815500e217e25c2c7051e8917e602487bf102a012443a8f450bf22c8c3828c630e7a1ad47928f5896e70ac416d4b4d86ae0d541589012947b26bc13849c988be012440a860d02b62dcc3828f50935f272422f8049102a1efc4d780e301c23d1443a8b4d1f0e2c924d7c45f00921efc4e488150c1a26bc5db8f4510ea1c14592884f190e3e941cb8ba4935f117c02487bf139220547a28875169a2c9424e8c87135d272622f860d009228f45c286dd139216ec2be885f02a230024e4c267147a205422f804901c62e2423e84a109c629d463789c89747194410c4b8984ce28f402480dd170a1b7422f860d1712217c3b087e10436147c330891902aa2e8a5dcc1db0d4608525d1c76101ba3cdc0718f430c1a2ad43a3805118852e26071847d094201242718a7518de29cc4a98a7117b23d0c01980a5102a117c429876704da1efc216886f00ce234c46887f3114e21045f98b2917ce075c056820f02c22f025c2c267147a20540248b8501c6200c0cd8d6a970b28f45c28ba317112ede0968bab870a056a5d1c15108bd2e26306804918020e5c42f815b0fca3ebc79b4b85947a205422f8049100635ac53a8c6f171128f640a845f0c1a216c1368267170a2dc453a8c6f17462eac0ad8a3d1e6d2eae22f8049155221bc4018071072d2e8e40a804901c6200c5c4c7bf10dd2e16136885b093a012422f86dd12c21efc79c842d20f52dce3068f37029e28f25b8c49d18812dbe1328b6d8d9a3c4a5b5cf330e792aa63df80489333317c437465587160b9a2fbc8750bee154a2fcc6cd10061efc78945f793322c8a2fac0490d6a0cec39e880319e1117e306845f0bee195429c85f90bea3d0c2dd83310b7129fe3ed88e48cab18347638f37090a1954321487d82b609dc1d046558bee183483b8ce28bef117c306857d0be615fc2f5855f0a7e1214286850b1e0a190a22fcaa90c1a2db42fb845f10fa15f42bf86550c0614fc2428eb090fb117c2fb860d0bfe14e47a185ba8cab14e47a185370afa21f43b2445f8bee2db4554860d16d6195453f8b6f1f7907d605181f508be0eec168837e96df19e420d46558bee183430186010a6a15f42bf86430caa14fa2fbc60d1e6e0374286855f0bee17b42e04897912e354a5b6c60d1dfd2dae30680dd1e8616ac79b8bbc96c7206c4108d22934b26945028234817f0a0c05f843d1fb12d7e362890f120e113c4724b5b957a3d6a5a3c161038d2cf60ed86bb04292b5e1098323042122c652a88b10e412b0e5b6893e955318345898aa9156f14247984aa98c1a159253fc5090b4e190c29a85fe866314242d383308c3b2fcc4208abd166e187252dc48916362c8c6298c631f76422c39b8fe117e529067bf85fe947b213c2f98a358a3216e24c3c705094218340968987070a038c0ad47ad8f5a2fca511c38b014a3d0c07182bd08fa0b9468684e2941b0e5c0ad4a09a0a6139473a846d1411280e43988750ce61fbc5014a09882a33a2501c7af0eb9279e6788d7a93bf1f74179857893bb1b3463849d58d8a35c24e8c8031002038c19e49c98f8621d24c2c89913032af4595495788fe1b2468e42d9818a0b6410c89f917b22a9451a8c6f14e216842ce832f065621cc43b84e309ce1dec3ee83c308a21e2424c8d2285b3031416c83b30932255c2718a7114ea2f645848c0318de0854197832b0b42167443981db03ae1f5c3bd8a630af62a7c7ad42d9818a0b645548c0313fa28e458d894d065e0cac4398877079e1f5c3b787891a450b6606285a10b3a193c01082d909c6139c24983c519d224b42148955065e2c2458d887310ee1f543b687890eb90b665388a7517b22c24637894d065e) (ReplayFast.packedGroup 6 0x2a4c4a982e30d6a0cec3348b9505c20ad40ed815f15ad0b8e1d08f2505d50b8659b8b93172a19346b842c1966e1bfc37c8d710d062b945718a9312a62e4c3268b94848f20843df81b7117221dc37f86f9163a2c8c548895318c61a0c5298abd15122cc47ad8fa31725086e024845f02a609ac12c87bf05f606dc1d0821b103620841608963048d0b0640186cd117221dc37c8a5a848f012422f815304b21efc0db83a1048e1c9419d8f2505823d0c1628f588583054c12c826b0c1a21f42f885ba848f054c1d08347048e3cdc09382c105a61e9425c84311bca0ef2160c405081a34da123c3470c1a091a10dc2ab0092117c3df83470c1a3d4443a86f30dfe1be45928b2313ca318c39e86831ea62af410d911101ee091e0ad88fd0c05086e25484a3046233a461f8b4683f7183460082bd1e8506de4128b8483072234845890902b31a8c47241559fd20d3a095c12b093a04b20a9c45f0c1a0124123825b04ce150425081830826055407b8f37025a053c0a9882509ca29c45378a7318a6331c63c895303760d5c1aa82ab082605646a5802f05cd056602486b50dba120486187bf1f9d05560c18413048e096c2a084a10092099c13683470c1a06dc0aa86050c0615f485b873f0bf213945388b0902b2056c05280dd1e8607ec3b282c5156907ee1eb82e70f0a0b041ed844082ab06dc0c1824704ce09b40fd815505c6086c506845f0a92190438c8859001e00c41ec8186843707ec123854104ce09b422f8787043507ee30681fb0a8a3d0c0ad41fb836e18341a382470306104c12d854109420124133826d03f61d9417086010bf2056c05280dd1e8616ac27280510a8629c4173864316120f5a170c73f0bd216d20fdc34708be18343b0857d0c021c6439f8549106200240288ab501c506de0c1824705c207ec0db42e1848e1504133826d068e117c306800d0afe034442c85ff0e3215243c3815b043701243df8397071620944e441b78c1a0d1c136825b1b92181430185a9216e1c640ad851705c2003c0298401036d07ee123834708be18343b087630afa18042ff90b70e32145c2a480510bf22ad40aa8e68830701241238a2303f6117c0c187bf0435060e133826d068e183406e8f4302aa0bac17680510f021e0c14c86050c06060c2d590b70e86199a10dc0490a82091c12d84a10c1a288c2fc81fb0ec20d1c600815b104a26bc51a8e690a2a15fc85b8dc90c0507ee51182470a82012422f860d0f6e07ec60088250f7e086a45dc3470c1a216430086031bee003a0fdc60d0bf209b412d83471e8605540fd82eb0eca01442be860484371edc0248541048e096c250860d144617e4133847d09c629bc62a826d068e117c4d786dd15523d0c0aa81fb0eca15f410d86010a3e1bcc3a38661117624f20fdc54505da0b14301805303f61c641db81b695531b747348d4b177615fc28f8dc90cc2180c3a3891e8f6f01242a0824704b612843068a230bf2099c23e84e314ea31bc5378c7908be004406e8c0102b6209455487b705560ba23dbc04906ae0d44088810b05ea2f9c3d689af10de1b743ff8bbb17e61e1c3b247ad8f6e1eb2554c54100922094123825b0942099c23e84e314ea31bc0178f7b146b1b740ac4a23848e096c2a084a10092099c07b8f37025a054c41282ed05263e045378c791df1150612383470c1a1c7c2a08f37029e054c5118a350bf615f486683470eca0bb40178aa9185e1b743a78adc955318346a54a358a82053c79b860d0bda28d4511854102a6053c0968f37048e099c17d847d04b60d1c3068aa90dba2be46248b70955318342db802f05d9288e123825b0a8204b424e8153029e049c79b826705f611f4136834708be183420984dd14e229cc629895315522be45c48a22977b1e9c1734a2388261c7c02485bb177617b43b28e25116a1a345e987511ce2222c5114b89880206d257cc71f00921ad461786dd0e9e200c56e890d0eca23542be831d0bf52aa63af90c68a83091c38f885904ce0bec024826d04b60d1c3068ea30c0215f46e48541014a03747a181550b561514028854320021d943218f8114e22c2417583d705cd288e4b0891e87af11f413f83d70f020cbc0c1866710061d4448f4541848e1c7c42c860d068e18042be8ea31b92099c136845f02b6288c0078aa915f20a6c3b285411c492be65e785490d0e056436e874f1ca92aa638f8859001e18340ad83470c0215f47518dc905c600c41ec81870c823892511c60d048e1c7c0ad8859068e18042be8ea31b9228362a18c2f02b121661a3860d024233d215ac04910ee21d43b888211eb62a145468f2b1725091e30682b508be2834123804910b209dc3df847d1445277640189dc944710b47d08ff709ce1b1c35d8a7315b2254c33688d090b3288c0248a0d08be093424e8859155228f651e887690b3117c5068a23049a12745c480e100920d1c30687ff0fe621645bc8af9177613cc6e486031e6e054c28b8519005e190c3b286690f0e0bb45f98413151a13945398a910f7e2e4a5c4c6f315f710b46574a23941a091c3068a2304ee03846004a2387160d1c306872b09a62bec7a18c00941b091c024834708be18344b78cd905f62834600812d07163d0c7a082bd091e133c6ef843b1bc225444a48a231006245a506cf8114ea29dc6378c6321ea1cf478e86c70d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2af45888d3f16562ce441d89c10eae254c67a4ad3944609541378261029613f2521c2f510360d52511c26f04c21b3436386bb0d9609540f1814b033e1f046aa8875102a33cc511866921ea2bac80c8d45029a03dc0378d0d14863c8a511c26f04c21b3467982550296067c35d86c70d6a35c469f8ad30706323c6038963144613c2569c26f04aa09840a5819f03c61aec3638d711a7e27043e08d5510ee1b3467988750f961b2c569881312a61dc43ab8abd167207245ca4cf384aa09bc0f182610296067c3e086bb0d8e355467988769aab2c945918d4518c634fc6a8d0f51ae133ce12a826f03c609840a5819f0f821b1c35d8cf321ea35c469f89c5164621d412a826f04c2052c0cf81e30d761b1c67990f51ae234fc4e28b231382254c55e8b3916561ffc3f988410f821b3440e879119e934fe0a6806118f933ce3ff87f30f821b34363814b15d62b945718d4518de254c0a6887500c231f466b8b2917e61e4467988c89a3b34345898f3e9a1b14d429c80e91e45341e0ec820e99eb3484679c8d1078e226266bc0ff01f22f9a477d0a911dd12e645284b899ab1ad45bc8c7098ff1efc6384a418e06209c63f42cd8c0e0b3400781391481334629c8f3e997f015c6f84cad86fa02641bb45b78a1216da64ec21108ea07a24dac007131e2f9c4da875d1eb6207c08d4c93814e417a034cbd91806314c10c85a11f76243c1e9806898f744948684c6b829a018483c497d810a25f2630c7d911c5317e44c88c898b333fc2ec4c4f8d9620146794c338daa20042ce856d193e2f9c68f904d1d4d24a6494855c9863300c62985a1120e22342824c258e02342c7034c238ad215b45f249e79002279a406c82510e9200e406880300910b7616e8302983b15ec607c28d141e2a6a540ca8103d10a7e4a682150432076c14f4be38c1e1d525eac5990646165a0d2c1c7006e06925b9cabd130a2ce41408b7311652f3e3fc856b0b392e266568b6f8e1e1c2455e441f8906107c27385bf041106060c0839896bf11ec6e8486599520ef207ac38705cd03c6078800b01e9218e432876310c52d3e24090e483eb00340fa4b478c762d7a31bc6070c6d17d62fa8c2e96871c348644af9870e220a56bc0611c65252e4af894a95530e647f645e78bce3c3a52dcc0d1ecd290e3038b42946b0024875433386664122511c9632029283630d8f6c8b4b16945a742cf89120b3a504c1071e2919ee33d8de68977209425d418183020e1a255c70d221d0a8e25582a2940f01ac17349c98f820bb20a1c7010285261e3b090ae91fb042480e48bb89423e9a42cc6071e1520c623f8d4c8f03052c6d044b992c612e2016c02d0091119e42d90aa81b3036412641cd9b7201220c5c1e3039900ae015818a86c31e041b041f988ce07e23dbc47b18d51d0e62f86668e330c1c15f466790ee21d4400882702a519863658fde8cbb127c658464d900221ca306c4a10c0b208c3c745f18fe23c6a2d5c49d09c91526472854590822d522a1c7ef146621ca2a0c7af103e21d228fc49d022e08f228cc19b09c5145e1cb86191fd9145624e8117104e1c0c1ab8a4318f2281c6318a6f21f21ce410284e289a30a442bb445f843208540448c2a87af1ff46aa43479cf6303c4a642d9900a1b2c23e82d8858302fc38e85048567120c0b0821884130a0415941b799d2347c31f86350ae213420a9c45f0582054c215820901c6038423e804908be054c0db8347014a1f0c2738a7114e629d453b8bd91612254c6378c63167a1c7443b88750e7a1cec3f986c71a6223421a3c1531b8e117a171c8030049082622f81530412371a15ac6c5157908260a982e308560824171860d08be06dc02481530a2e0ad437f87c3068e14545398a7514ee254c6378c6310ee21d439e87cb0d6a0f5c4688bd315121e443b88ac48a2b1394273849d0a290d1e28b86f30c1a0d1c0db820905c6002c54b8a91190e2b8c272873d02561ad43018d4b1776372228bc45f02a601c40db82e30c1a054c39d8aeb190e10ac7d284e70a2b336423e8bb6880b210459b8b9487af352c5dd84f30a323f8c3b242c18582054a17dcd4b0cc2247a104c20905c7054c22f82c180e209aa104c2c11e6e0d1c30682e3001a082445d86030ec2150c6e482fb07ae0cec6a543d7979206da17dc60d1a961ad41eb833a841306dc379873b009206dc16081531e6e117c3e183470c1a2bac5728c8718de21dc43a87cb05f615f42028d4b0a2e190c28a87650f0e371c3978fa519ae082228bc6410e4e1c9428f84a1103a1d9c504875c880b117c02481530f8606dc5728c6f10ea1ad41eb833b0e4e1c94412898687af054c024845f0f8606dc5728c6f10ee2bac643860d1006120469d896f16e22eda17dc5ff0b7216ec3408f1706750b8e79b845f068e1834007857f10b217fc34085490ebe16e428f865d0b750b0666c82b588be01c40a94247870a0d0210dc7fb1b6507ee40d87ef10dd06de22f815102a7054c0fd81b704e107ee0a98264836f054c1d083470c1a0bec0db812d180207ec06e80d11c8a1d8455a41b785f6054c0db804908be1efc12c8803048e2dba0dbc21b0092117c0a982590f7e06dc15a88751646318c66882e2856b086c024845f02a609ac12c87bf05f606dc40d8821048e1ffc4208bf3166e2a34160873b15c22b945718bd918de) (q (ReplayFast.packedGroup 6 0xe483e4e639966377272fc3811d9e40925d0c82507162e82722c803017a391272ac4231ca9395e149800e9cab109c0cf4e5181760532722c32f1d060532721c753140638fe27184e7092a108c67449d797b2300c10a85990d5e07a220ac41509c91b9e401847f017a053437383c3806a28e4643832f0656139c27183c3002e020c4eb4e3981ee05340964bbd893e264c703400980120a4c5de90c49c1f209c3818117093a16ac6588e0f14dd38ce6278ea51af9389e41190a088ab02dc22a4e259032389a710c82706a906b66fb81ad19d137de20b901e9be3292453284b29bdb133c3984de98d1209226f3cea915b60af419a83749b431fec6d04de589ce13942408a03093209326efc055029a017c6d9c0fd17cd280e237847b19d10b263ae881f140503264d982c901911e2643b88730f1236ca6e8c2931c7136e640f8db3903221026d6cc030b3a165c6d68c0318a6165c3bb89069b5b02dc28243e18eda1dac1f085969b432b845728c5318de241c3b5887689d711bc2754d959bc61d926c4c3b3093635fe47189389afb313c271900309cd35961c08e3e9abf0e045d28852999b32ac6664d59876e0b446f14d55860e40ea68ec56f016e02ac899430f867a0d0418789fa9903158c2b285371902221267ac6f30e0a3b42679c85306f1323e3d7882110e92fd63fe8bf499070e1470f4c81998621343c190c4989f105c8304c3f81863e325b3ca7114ea300c64685a10b36053435b808517c92c5e24f878e8b5f16bc2b04acb83aa11a20cbca85157a065c2824a5d8d96320244dc8230e023cd2397c07f0af119ee40f881917e518d61ca8f8f05d62ecc15e87651d523902069c0d3072a0c1c09985e5066d162e2b780a9016a44ca2b7c14d00be41e2276ca79031a02a4899440d8e0235ea203c05921e10e8636d8d1e85a71b5410c89550b410b06090802905a6067c1328153018a1b5440184890742101c58d8bd91612300c6298d69129a02b41958fbb059e298c3ed859f06060b045428a2c880f04844018029074f1f0443b43a1824200a4169826504e21f0413742d38c260e9c2034195818602c45f3402984ca0e8430980291e6e056c0a9812101e6025403b825904e20b4c20388050d9603140cf873d15c22bac5728adf15c62f6460189e51a5631bc4a9894d0b4216742798f5d0aca157c0de85230a6e191400c840d02c213b42828a7d150e32ac4bd8195006a39fc64186ff115e2972276c7590ece1ed43bb876510a621b42768582881b25340cf82190c6a12246a981c7082630fc2ad8abd0e0a4432169c15302420e8430980291e6e0964203880502b603cc04a807704e21b2c062819f04de313c39e87b5102a209440d8f5b15c218043928a9f150a2f6460186430b42167432285050af6065e0af8634824f10343d282d2805304843098153033e00444f88029005e009c600825904e2159451d86cb100a03140de826f189e1cf432287b51eb62d9c5704029824227c4138819f0742054c0908613024e04b460082590052065a276c8d3119210743c88ce9162e1cbc41d4197900a0314365819f0e7a2b84601859d0ace3d742d08ae312a62b9463780110016162c17685650a46104c2768431037a106c3228659032e2a8c43688d311a21e443bb8aca832f201406286cb0e7a2b84601859d0b42314c56f87b50f56141453e8a7b0ade1f642b98c83032e0b3c37f891914ba22a44744127801219ea090c61302a6067c1cd827119e6226c0ad8f37024e0484149867b85ce43143b185370f42158c242867b037904861cd889b0c26067c0a9826504e209642038cf302b60484365873d15c6254c5728c6f191e10bc3e0866711a6258c445833d1c86245a44dc27102a6184c0cf814f113533ce13881530c26067c0968bb71137033c44d8ea8991f209412c82710e0a3ca2203c40719c12fc63d787b90eb92e561ab845106a52dce5b983af13092e2e5578c6f0bb221cc2b38b790b752d1e39d883715ca2de45578e5e95632ac45914b15911e2d1a588c4a317e109ae2b487090bb1067e0cf826a8cbf197c181440b8e1e102a569c8af11a12b1e5728aaf0bb501164c88a2f14460d6402282b69447022c180495b8ff628fa280c7c111c62d4c568872114aa224c2808ac6823308e411e81d7023123be180865f945e2d621f6c8a71156293c5468b8b0a6109be12a815304c31c0c4138f4484ab1b2c4028c70844b1c0c7a2419f95a6288c12a826f03c609840a5819f0f8201bc677887710ea08943fd87ef102a200c400873d15d635143c0814d01fe03e40308cd7131e2fcc35688ee844b095413782610296067c0f18a2300de0fb439c8aeb1a8a1e045ca82250a063472112c25504de09840a5819f03c6288c03783ed0e722bac6a28781172a181c0a6806119ae2c5407c80f715c22f6456f80570f8221d440a88770f962b4c60389631076256c3c987910c8a1b8c2848b010cbe16d40ed82250bd229745884b9584aa09840a5826f03c6067c51183ed0e722bac6a2814d00c2335c07b87c110ea205443b87cb15a620143fe838317e61ab46038963057e3a6427843ed84aa09bc0f182610296067c3e08875102a21dc56986f30e061be437f8705180e258c4cb88e907da2c44402838309e12c460378b1316223cfc322906c96231f0443a88151a6e229443b87cb1ae2) (ReplayFast.packedGroup 6 0x371a415c06f02a6047c0248481112e099c3e18703105622e244bc11f0092120412887c310560e9c6388b1d1206254c266482b9202241426689590e79204e38088231e8920466db8812867f054c23e80e31236352c2dd88e716421624050833e8f0b1284411882b09c5105624c84148f070c8c01645a789ca32c453a890519d90c9e4128b1680f3020c03c832a863b3f0c44c42a18a4e21020b4c8231709047e038819e805f1b7408f8c2f0cd21b7c35a804902d2054c136802f09421c4c6b58c49104629c45378a7318a6315449e88db09022ebc13f83830ff623d42168cf71b6a22ac0b18841134e347a017c6df0dba30bc08f816904da120413f80490e361d3c150802f063a1e0c64a8a3a863b1d2c3a78c2f0dbe1b7424086b5009230544db8add091e1d946208a711612314c193890d05de23543f6831d0b4e32542ae42a1900600be1c2815b02a62174150829d005e305426785b9132e1f9c5cf41698dbe1b74240816913f22f646468a71102105a636f814b0dba120461786690d6a3a9c6b4816904311b5e3df90bb164a21da25bc81510463e143004383890210b44ca8a7114ea314c637890f1faa3eec4468d711ade3bac1c1441793322f6a123c82307221e0208fc11f048e09721c1c7ab10dd091e08f86df0dba0e0c123841706ba30bc12b806d0dad105e08f8257096e105a36bc69d1e1512de0358246882f0e041a0435d80921b7461786690dbe1ad440180b904ae01ac1ae84e71882105c210848f096e26fc58d8ddf10e635f440a89b6896f200c5ec8b0918a60854195890d0d6212da1aec0b9100629c453a8bd918a6323410a8219121a271c02a806d0d620b5a123c25b023f1b5c08f827083eb301c2778c66823f1b5c31186df0dba0e0c61786b50092225c65b82471006047c3a7826d17b629c453a8c5318de24344878c4503ea2354445869d0f0a0c742ae41f580921b744018c450e9e142c60a85a7185e1b7435a826d15ba2f6c4db876514e20d746298eab0fd9047e36e86d7112e1ad461786df196e091c40180490c460e0c1368bdb14e229d46298c6f121a243c46a888b188a3c2408f874f1e1a169c2858c1515ba07d418a87649e1b003438d85b901421e141bc8add08120b423c2c78518293c2634e81530c4630bc783855d0b721d3c18e88510b113c1e286885d02b532de0248153048e208c25087c1135d325621687bf192931266b584a10e26208c52f8a6e912f1b5c311838b04da1b740a986df07061ad40ad80f710ba00441a088030caa0dcc1b789b71ad612843898a7114de2f646298cc7015a243c7ea823d112e3cea4dbc74f0dba30bc35a8c6711aa10b44868c4909cd1b5e36f86dd07061b5c4fc8c8d17b229c4408819f185e01b434e87811e15204636f814b0dba35ac0a6878101f2410c4db86db202d1b5e36f814b0dba0e0c61786690d6a3a9c10c8d691e0e05a60b48d71157a1b5c00a8c7c8daf053464b8c8d093229d47cf8a4e82d31b7c36e86b5029608547848c53009235a410c8ea7185e19a40b581630ca205a4487890b0fde1b5c65b88e501fe2d4c1da8499192d1b5e36e80490d6a1b7c0a582151e12314c10c8651121e1fbc0b1869103ae1b5c6178d6b1a7229d485b8c8d18de18240248f0b080e1eb443a8e3910213c2e3048535136e157428588529e13052c4df8a71188208a40a64f078706052c0cf80551b37085410c8d691f7d0e0e24484810706366a782c81516d6012277fc6070b753be634586ad0d2a1d72775c817103a21023d4cbb30f5106ae269824b03564142771c6ab18e90f1e1f386cd09022f641e3845304250f1e366848117b2314c10c821300f60f1a4f4c08102990f1e4f483c718ea299435586b10e72242c4868da115d62b9446387ef1082321c63788750d5a138c41084b2878f27b41e38d1e93d327a452483c783d20f1c358890a9dbb067c13a80249da71ff4402828e9da3127465a4ec7847608d40c987149d8b25844738bdf081222fa75ac8271d6a054c0cf87c104aa3afe03881209d6b067c13a8b809d4f11d474cc1d904293a167ad881b19ae03ec08089b48d3f053407d81010d3d2f8e5df8be282bf2f64584820f065e057c1464c5b88f2058421081c718b61372741c4810daa310440090e2988f1c3c2ec49fb9006031436a8bd91612314c10c8215065e0b3c48786b10ca23bd46238da28b7f200c73d85bf1ce915be5278c7502da15b488044b788ae021c63a4345809202f440186c908fe32140a6873d15c22bac5848c87068a0caa239c10f017a200c3648e55033e12dc4b3873d083a11cc5758d1f1a8a162a25bc10f017a12dc7038c8d15ca3ada25bc19f096e10bc1d144b7833e01b46fd410f93f63a0c2b7839d0d92104c39e8ae515be2abc62a806b00be015474282ed052212dc2788e5512ce1074380810e9d0b01ac0368611155115be3648e55082e1cf45758d45190e39d45278d1f0ade015422a4e8393f610b40f14e7588de419a738c05908aa398e0a680fb080d27ee0cf86c91cc639c439e819f1caa2bac6a28c8709c6124424b849f1a3e10ac4fd814d0176092a4fdc399082603dc08480fb20f21cac43f8011016e1b6c308877d0b060bb429b89fa9ce3067c7318e698902092a731c6c91caa127408284191cc611bc5278d1f14561cf45758d451336053405b80ab17ce))) (q (q (ReplayFast.packedGroup 6 0xbc131814b21761b5c59287fb0fde21d45dd8d4b0b762c3c2bf8787131105ee38f860910b6006c08f8a75191a098c0a58e391bda3a8c300843b05221a442be857f02fa003c6e480e902f600c2530c5a71a0e216c08f83810092006c4d384e3091e3d040748a60934f1efc5398a7514ee254c6378c6310ea21dc39e840f0e761fec3f786c511fe269a683c0490f7e006c25084e314ea31bc43b90db0ff61a5c70c82630296325c07c84068b4f012400d84810b4e26dc1314a65870228041a082950aed26de3df8703136e3d1445c84191032207c3fd8a030eb9169e24080eb023e169c530c85b070228041a08139052237b22d3c4810092006c13184a10f7e1c142d38f451172106440e87fb140605424f4cd711a3e058c683468b89c61a2c53a87ff0fe631bc4f4869797e61eb434b468b8942138c53a8c6f0d1621dc3d689e980c6101c66b80a9192d06b60d688f58926138a476cc150702133c2bb813f060e026c6568bb319521d9447683bc90cb133c15f837d0622219232fc3110626433c3b243c18fb6197a00dc01b04b2006c12d80490f7e006c0a983c113d210b447a4a3987e6347c524884114ca229c25949fd9122108c5e949e9803625ba4bfcd45190e173c7f8401b80da006a464c5250aa520ae43a88771c4a207c3fd8bf28037006c12b46c190ea21dc3fd833e8b9f01646498e628a0f3bac68f446393d221ca00dc01b196d0f3e07d898e8037291c1e0804900361efc02c8063078e0f3c05380fb192e053424b8491191a271453a8b231fe2139c43a8877151a108c674882a879f01643df8063078e101c4c78ff1151e29d46378875105621da1e3c82715ea3d145928b230df635146318c651c0d006e0368a61148e02e402487bf0782047c02c806300360f1c43a8f451b1e2c8c37d85cf01fa318c2fb898f21ce1cf21e3c7bf11ea108c20c80b9078e1cf439d860b22061b1c2e385d11ae218fc808814d193e33a44df845308a225fa00dc06300920f0452386c101721efc00d83cf10ea3d1458d8b25163a2c8c5848c8712a6318c273873d08461aec3638ad90cda19ac46484630bed0f3e031805900920f0452386c101721efc00d811f078e1cf439d86bb0d8e2b64336866b079e2c6c5928b1d1612321c548895309ce2ea4464842308c72fa47e243cf948e012408f83c10f7e016403183c70e7a1b1c05c801b0d2a21dc3f9831d1a8a05344da808301020f3a18ec0490f7e2a5c5a48ba911a22324283842306390f3e4fe8a39041e0c941e78462878f02e45708aeb15ca2f645848d45190e31bc0a684e70d2a21dc21187f3136a0f1c04180810d8e0c94231820e8d831b047854a618036291c6a084d3023e0e0453080e9057a04d42228b2f05d529861c08dd520ca0ef46548a609a83047c1c080490f7e0f044bb881302763c2c40a90630772378c5008d41057a3782785c7bf10ea3d145928b230dfa321c63184e309ce1d4c39e84950846406a784c08713dd27a67558b24878f1cf45708aeb17b235144f482148037012452383c10d9a1efc5e482a918e22b845758ae50ff61fbc02c806317b235146438c6f1882139c43a8423078e006c0a682151ddf02044da4dd18702418c6e883409d5735141e1814c9b8f1a9c3974db787020baa0a8c1510eb9348e3df8a7314ea29dc4a98c6f18c621d443b81fb0e7a1cec3fd88ff0d721b144d3cd3111910f061e082590782096c1e08153023e0124691847908fa0e5c0718dd51c36048c60d8db712de1efc2168875164a2c745918c8712a6318c4d34db788fa0e5c70d812301c637545d28a0120ca390483182bd077a1d946bec79f0362014a691c3c10499269e4d38bd287830f0465bc06d033d10163df895b1e261fbc480840495bb13044eacffd1401225e4ea873c8f87247c4458bd2878338340368a4700921efc1e0811f0f86204c44b882715ba1e3c24b8bd6912f11f450088970702134c15e813513f3111459747c3948e11e423680490f7e0f043e18cb717ae33a468f8a8d13f220ac43a8f45163a2c8c4a98c6311a21cf43368f52996f0c9c802849714e632bc65a89530d761b1c468866d15b11f0e23e811f027628043e18381057a10ec5978cbb08892f1e7fe8d64970b0f344694b2f886a10ec1de4b2181d62c5e09d8d5f05f50f06024811f08261efc20c83c11bde2f5c44b8add95ea101c59280a71c25225e23e8eee8dcb01644e386e48783106421680490f7e0f04209824b08da2f5c3e18ce91a3e2a344fc882b10ea2c945918d4518c61cf4106889690572084415833e93f31efc43b8c71164a08346a288978db603ec0a6482b8f7e1dcc3b8882b0e7a1cec7a9866d0cd623245978ba890571efc5728ae31526254c5d48b930ce223223e1c47d023e3bba306c3811d9d0cfe40d88210eb90bee1c08dd520c505463f78bc7102e33c208fc0490f86047c21582fb00de054c47a815085f7225c08f842b00921f0c03781530c1a01bc02487c3023e10ac44b8153136e188c41586dd12c2099c23e833f01c60bea4dbc7030e7632bc45c8f4515c6126424987cb103e254c46983cd0ee2348a4d3c8270f1e3d14802873d2206124437a89598c92294247ac4e714e629d453b895318de318c46988d110ea21dc39d873d0ee2192440c86f51a6120ae0378151105601bc0a9811f112e1c0c83a489780de) (ReplayFast.packedGroup 6 0x1696638873d15c22b946298c6f121e21cc3b5867a8b03156c5f3898f200e1bec41b88b90e7619ec570876b18a624222adcbfb0e7910f66728aeb1a8a321c4e380551c6616046ef4405938e05340818a5885c3005400b843d043109865ec8b090432083c19286bb08ae27ba08fd06b1e4501ee00d86070b4a15942848cc0803701ec0cf801b00da09c200dc049023e006c3df826100f6067c036815283cb2a34170411f80f6079413881e502a6047c03d8405003601243818b5d15c6254c30e84b9102a3d4225cc7bf0ab6104c25c84308c3b012400d81e502a62d745728c6f0f7e33aa246c48d041d14ce0dd904e897312e446845038a0636aa202c07b03ca09c403d819f00921efc0f28153080a200c00d8b5d15c22b945ec8c5318de21b402e853309121b347ec80ad211615d65f3867a8a6701ec13244fb86fa1d843af854c880b01ec0cf801b023e01241ca81e502a6038c3a1811704ca209c2028533174a2d746ea870315d62b9456f8d2b13362abc62a85db0bb2149c0228963097e2f7427886e31e4901165c884af037624f411e8c610fb206440228b58880b07940a980490e86209c00d807b04ca045c0cf84fb04e21efc3818fe50d9a2db45708ae515c61fec3f78bd9155e31bc4a9840b0bb6176402e8527080a18743ae8d9b0aea004c4c744fb83ca01ec138807b033e01243df81e502a6006c3898743095e099441381171fca2db45708aeb15ca2b7c3fd87ef1a562abc62a8cf70476358402e8163029213ec0eb8d428e870794071807b023e38ea360d11910b9079603d8cb682fb3d046b2417b833e10742138a491d1101ee00d804900f6054c0be817b03ca1b7413381e50f7e11f43c2896104da10b42738a7312a61f0a0f2c7bf0e061cec45c8f4515d61ffc6438db9206d05ee02487bf00f6054c00d811f072e038c0bd8117093a209c43a8b2513364174710417b80f6047c0f2817a8d23280409285f88d170e5c6ea9065077a32a473241e5823e01ec071839720ca079400d8a0104ee2cbc76741e580f6038c08f839700921efc0a9801b067a0bbc3458117093a209c0f28e208d1701ec08f839702fa386c37480e31baa01243df81530036099c42e870319b22e1c445891f123a25dc4a18dec82fb012403d815300361a2c23f880302fa3254136468b80921efc03d801b0d221a2c3a18b708d1701ec345811f02f51a4603d82670d17012400d807b02a605f4024807b02a626dc00d462383363e0218eca7114ea2c24637832b10e60bbc40a837882f7038c31183970bf232f442e407b803601ec082849d02f64044345806d06391a2e64386971bb90c76024801b012e1efc54b8aeb164a2d2434a8f1d15ea21d47ad826310422a3487a873b10821be4170417b80da006c03d849d00920c7452684e3029605ec016431d8092006c03d80970f7e0c740168a79138232344e28a9112a62b945918af510ea21dc40d882110221dcc3b8879d0f7e43d45c98fb11a410c7600d807b093a0414024811f090211bc23d831d164a35144cd8c8700b229e40c6903319f6347c03e8a1b06aa0d3c41082b6863b1204024807b0f7e1b04501900502f7348c131407b80da05ec00d869100f62c9464390bb202e02d40548d1480f71a440bd80490f7e006c34a887510ee1f2c03d881f0cf6210480b8a75191a271c203407b80921efc43b88750f9605ec34a801b0d221a2c03d8b0f0f261e443c18a73190e2a444a9806317520b2c18e478380921efc43a817b0d2a21dc3e5801b0d221a2c587879100f640cc27184e70926108c6748a4f165a1e0c85d8aeb169223743cec6dd0f391e0e05484068d171284345469182f601ec02487bf003611f423b846b0d2e2a5c5758b2516921a5443a88770f961e0c3488981020e207c0a68841191a262668f8a752065260602487bf00362c3c3c9879104c643d439d8ba911ba1be4165898091bb1cf45e08bb48d2f11ac23b8d45190e40cc5278edf080d1a460bd846b08ee01ec024801b0f061ffc3f98691164a3514643814d206603e41d0469188d611dc77c869719d240cc53a8c8d00c6169e66b814c82f701b403d801b005a047c1c080490f7e280415e8159020e05344e28b2310ea33ac40f816f10ee1f2c2bb8767102105be21d8df882b30af41c081390c1a2cbc1828b7f19e501ee02487bf003601b403d847f10061b5c43b80b501522c946438d15202d01ee024801b0b4e05ec083807b02961e0436b8c97191a1fec3f78499092629d4348407b8036041c02487bf00f61b5c43b8b1b164a2c6458e8c8719fe254c02c903309c6139c0318493084633ec03f807d02b21d6c40c87df0816237445d8d8482b3006c02487bf10ee2c94643903309c6124c273842319d22d6458d8c530f0a1a44446821b02b2243a03dc01b00921efc08f87fb0fde01ec24c84930d2229c45398a7512a631bc43a882b00c6207c0b688410eba347c50a889108460a2c4d48ee502dd1a4600d810700921efc80b84e7153a2104211881f0a4e293c43a8b25163242ec67f85d7080e15d4397407b80921fbc3fd87bf00361e1408384e3192e29bc5398a7500b2018c663895318de33ec43a807b103e08ec38486098e1e18720bec7bf0e06269c7a288b9202e206440f87fb108105ee2d3811f070201243df801b1a0e216c530860902f6138c2478f4101d2)) (q (ReplayFast.packedGroup 6 0x2bac5728d4518ae321c637814d0866139c43a887700ae324c33d8bd70eea0fbc16d42fb808e006c7c981070e7a0bec5758ae51a8a2abc30e814c8357067c2158049008e1f0435a889b0aba2aec182824b08860cec39481aa8abb01443d3854b05a21ca41dd81aa876f026400d861f00d6012404c87c1008e0edc25eccef15e90ede03b8049008e02643e0801b0c3e226c2ac82fb059b04bc16642fb808e041c02b873d15d601846a2814d0f0233ea166c307001a002c55d8d550f4e152c16886410d120edc1ff84bc81330264291801b0b7216ec284850d1eca1ad402380490282209c16685f901ee04743818ac70e710b3635a873d15ca2abc63782cc8133026400d861f0aaa0bec2918047009216f435a873d15d62b946a28aaf18de157441381091c0e17ac02a88730bae004c03f86f50f9e3dca2aec3811baa37b40258a00859b011c02480770282209c08485eb0bae1bd42f94141801a280204cc01b0aaa187c17d8523008e16f435a80990e061bd4166855d00960504500455d8d6a0124023855d0b820424432872582121c9403f85b7990a0532166c6b50092011c03b82cd01ee04bc41388bc859b01dc35a8049008e16dc1668109117b1c94432c5d719fe3422392ccef0be7012443a88730f561ed44d540998092011c39c8ae5155e02642f58e5f087629922f5c8270212176a2aec55d1bd91706413855d1835026602485c101ee02642ed882707020cf22e0c0490b82041c2ed8827059b0e0416688648b8316dc2ed81090702134c38c45b7904e0e0470f42fb8a46011c0248701104616dc17d85f901ee2bf42ed42fb808e012441187010a460bea2dbc0470092208c38085230036187c17dc73b15ca2abc50485db01ee042417d455d8876397a166c29101ad011e024801b02a6181c2db87c1008e029407485390b8217ac166881510ea2c947a28d450de6053407b8ce2859b006c29c82cd0ab917ae00d86071669170645e85b68abb054c00d86070bf61c94321806b16010b3600d853902a6181c2f98b32808f01242db87c10036181c02382cd109e142c7ef8f04859b054c00d860715e60cc2023c5b70036011c45e8b12808f17042f5857f0afa0b342ae801b0c0e1424286850b0c86003c3b28725116a180c023868c8abb17042f5801b0c0e15724bbc791161d1706166801b0c0e25da166c5b70b8217ac0a9801b13ea0b3245ec06b02a50b360248153117a025c03582cc917b006c303855d0036181c284850d201e04c430145eb8afe15f400d88bc8b8301240a9801b0c0e17042dc85090a1a403c04b8b99003641b22dbc01b0c0e17ac2db80a501d214e43b785ff13032c1442745ff803614e40a98607160617fc379872b027237f453c45b78bd6006c30385b71bb6213a2dbc5eb130216dc44b89b714c116de00d86070b821c9462585b6930317ac00d860710be25de2e087250c8619e628485b88bd7006c30381530bd603a429c85f30ede338c4bb86790c86006c2424977803633423b7c01b0c0e38722f9c139039204da2f5c01b0c0e1dbc198857d0afe225c42f85eb0be612142af81bd0a1a142c162c67f001e1d9416280528663006c30381531dfe16e4284850d0a16214c0e4900f02620cc23b7c76f0036260444b885f12ee26dc7578b02936f006c30385350aae106c6a5497780361dbc4c0857d10be225c3038153136e286c1ca8341052a0a4c3b2813112ed26de09d906304fa3d5a4c0c01b0c0e054c2e085b90b76142428686ef201e34341018b988edf006c303876f136e213c2858980936f1dbc07589ef112e217c4db8a618036181c58184850e4a06f24f7c0eb0036181c4d3c5c10f431c9477885b78b6e190a3b7c76f02a6012404b89a713de054c024876f012e03ac3d0801b0c0e26dc2428eb1160526de00d86070a6a155c4db47a190be1e824f7c15300921dbc04b88970f4303ac4d3801b0c0e16ec56486e88edf03ac00d86070f421cac3b4876f0afa1d942858a3b136f3bc46a5476f8036181c3b7485f8036181c4db47a180922c8412580eb0036181c4f7824f085a127c50d8cb50d6a1f2c5dd8d4b0afe17ac2f9885f0a1214343d081bd001e19fc0294a1b8036181c216849f196a32bc35a86f31606155c6a549ef9642092c075824f0036181c216849f196a1ad43fb89e28e4f1c9c58149b78afa15fc29f49a790a6006c28586071303421c51d8ef092ef14dc3be48dd8026032a44bc01b1f11215602f80551ee51f2e00d8ef70b7913b64018873106e2c9459186f90dfe351463184ed112d1f0e240801b0c3e054c379870f0eaa1ad46cd807d002633f23cec80319e22f223c2cd4709c51e0e57a8ab10bad1dce0a5848114991dbe81485c08ed3006c29b885516051d0e0848701104a067c2c088131ca6339402f876915ca2abc2ed82af855e1762371c4ad1a3d14661c280e3003639aa258c47f100614621c7ca6b15d634ac5708bd9071e067c02d806502b6263c07b81d7047608dc57784b1037e11d410946cd8036187c0a9804902b603dc78a8f071d711aee46d83028ce72b946378aeb190e054c0248e250ce6379416446b988fe07f230ec07f0ba916967a580e6859b006c3039097059916064118701106d07f640189c700aa017c64f8be7131e16045aa85a50d72401c37d883711721cec40c867b15c223943b78b0903f9) (ReplayFast.packedGroup 6 0xabc37d86f5041a32344e28ae516462bd43d583431ae21a0c127420d808e0ad415786f50df6012403e8743072a006c02a8e07002608345728c6f15ea1eac3da83431a523d5c6b88e250c8a2e945ee42af821201244138f450e7620dc3da8aeb15ca017c6a28aaf055e381a15ac0470212012441383b70df61bd422189bd191a271467f8ae51646175c39e8af510e61f3c3d587b50569110e0238049076e1bd403e8109104e01547038013041a2b945578c6f097a175a106c0470df63194127407d808e04240248827003610b46ec820d08861bec37a807d15d62c945a4873d15ea21cc3d587b5007e0d0c59b8d710c922ffa03ec047041a110c37d842d02120124413801b1a8a27944cd8c8700aa381c8028f3909ce004c24885191516327c298807d0f360d4a28cc9d91a3e0f2c0d24443808e0424024882700363d1439d88370f561ed45758ae500be01546a28c87155e381c0d585d900fe2c1a106c42d008e012441383b70dea110c28c873d0ab221cc5928d45190e015470384e700fe08345c645598092011c28c873d085a1f3c2ac8c8d138a29d459184e715ea24143d587b510211566703807f10a91466024882715d62b946a28c6f1c0e12f603f85f28887011c02483b70df610b46ec8109104e027c2eb87ab0f6a2acc5568cff1a8a2794643895316322b7c70390051e72139c439873d041a12440d58ccd07960f340d28fb517fd0ede57e85ea82830264023844302821c041db444387022b721dbc381085a32bc24789d482830e042698ffd0282003c26c82930576418a04cc047013201d60f6807515d60edc1ddc0470b861cea1dbc049008e209c0f6807515d62acc0d487ab0212006c2ec86fb0dea0d0c6b8873d0d8e092a1a1ca8b05f700ec29841ed809206a43da87ab008e209c0f682fb0df61bd43928343164a21cc3e782b590220ad45f94343809206a43da87ab008e0424413801b1a8a266c703801300fe296401c8353172a1f7428e8a2285f7012441385eb156633fc6a28b1915be381c39c807f0d4217ca168cc65049500fe00d9005092e29bc63c803f06aa1f4469440758092209c0cf801b190e40140848d45133601d470341a9808e04240248827033e006c57a8b25163235144cd8c8719fe381c802801300ea07b42ed86a700fe296401c8353172a1f745118f750e5d01d6009803b14b201d403e899f06a6285c63b409989b2418c0978135068500ae02380490036148c04c85670056187c0d487030e762b9455785d30baa209c07b8baa8553209c24e878e835300ac02482a90f8202642b38523008e25bc21781a9104e21d45928b19163a2c8c6438cff12a6318c2e988d30df61bd412c82cd88662f6c802873d09220f344ac41a98056035e00d861f070a3f02015c2fb0092011c29180990ace0aa43e0809f00d600aa04fc82702121e0a015c2a9033e10ac02487c10132011c00d83b70056035c04f84430096026c007850d0b121d8c76b40d78352035c7af83768353006c02887a705a2152c1dd81a90c821a4c340824b059a026c52d42cd857e092418381f68057012402382a90f82067c21583b7013200ac04f844300960b342a58763173d0b362b38523008e1a1c3408c370fce0b344ae444386fe0fbe1838f5e813f0d8c02887a705a2152c1dd81a90d02092c124809f03ed00ae04c8049008e0aa43e0819f08560edc015837d06ee1fac5cf43b7891e181426940d7814204bc1bc402b8036156402887a705a2152c1ff8e590c82092c01580d71f590aa604c804700360aa430f83970bf2012c04d800f05263eb2154c2a905f702642b38523008e006c7c981071fe62d72154c2a90132159c291804700920bec41381090bae2acc67f8d4513ca266c58c8adf00aa381c57a873b0e7a004c3d586fb0dea319467d807d06a6388415583ef056e286450e8a5313b6192c0d28413085a0e5474742fb87023754831804b0136003c14982bb86ce0b9a154c0990ace148c023801b0552187c1cb85f912de03dc025809b0e0633642ea81471e0e198467f8adf0e710aa615485230132159c0f683810036011c3a490651baa0a5414983bd20c6349c15d804b0ab90b36024870110462bf42e942a98132159c291804700363e4c08385d5156633fc6a28adf0f02053487a8013005a39844d189b300ea001446e41ed8092067c023801b104e04242eb8ab319fe35144cd8c871632381c8028af510e6004c3d587b5035620443e88353007201d415b8a17133d06ae80280490fde39d43ae8ce91406032e21184e6813302640d580cb00921f04023801b0b7216ec2ab86b5097a1462065c0cb00d60262065c1ab0132067c21580cb0036067c02380490b72155c4b78e0f0a31032e0d5801b0b7214242868f650132067c21580490f82011c03b81ed104e2bd43c7806100ae2c9424b849117ce25ec6a28c87149e3fc44d68e0708f2032a0f6c049008e02643e081ab0b761ad444d801b0b72155c29182fb059906ae00d85550b7a026400d861f0d6a0edc03586b50092006c30f87c10a46011c0d5882702122bd479a806100ae2c9458c8b230df6351467f8c631c0e175c63290468357067c02480470f82006c30f86b51136148c17d84d3035603dc025824b08861ce437981ed055234dc343855d8f46152a0f6c4d306761a1c0f6891312b9110e21580490f82)))) (q (q (ReplayFast.packedGroup 6 0x225c395811f028206a440a884f0a16073e51d85f4835739bc3fb90c4835300ac05c801b0c0e2c0c47e8535029a3f2c19d411f8e56225c00d8607023e3bfc42790b11de1047e00d86071606180429a81311de243f2029c07d009200ac0cf801b093e209425881a90c0e225c08f824b1d2a404453b80f7006a03ec52c8c6320d6014c008873b0676179c67a41a99ca6270c19185808283006c77f411f809201f4412802b033e127c258801b0c0e225c125901101ee047a04cc015080901f64b7804700560504024801b00fa1eac3da824b0172026439d873d0c161bec3638d711b7221043f9887316362c945848d45065e005c2024099805625bc05c81a9008e05040cf801b15c22bac5ec8d45190e101427384e3002a106421180991be106a6023802b028201240cf807d0f561ed42c08ce50fe62bac3ae8c8702390506788819e823b1d4c71f40d7892a33a203ec047009200ac0cf801b00fa21d458d8b2517b2351464389c710263d1437d86f5049611f405c84e709c6053420c84231be2040c22982d7041d0266229820e80fb011c024802b00fa1bec37a85d1049602e40a68c8d138a2b94591873d0d2a1b1c6dc8d7080fb011c02488190056067c00d873b15c22bac6a289c7049611f405c8405002a005c130407b802e0cba023c0490056006c30388970276011c03d805310a6142c2af853921061e7407340538036014a03dc01b102a014e589807a808f006c303846702760cc43008679201d00ae023802b014a038c80c8049008e00ac05280e300a61f040a080759c0e362c57a40538056038c0758053033e09d4029819f0056038c07580a5008e012400d80311c0e0ad464689c5055e2b9459186fb0dea1a0c57a8d710f560d0a029c02b01c602940239019009200ac07180e900660294023801b0062209c0848e0700fa26f464689c503da06a463c8cff14ea2b9459187ab0f6a401443981ab077620442ec87d10df63b0c1a9403181d20af41c081351b9e00b61c08cbb20920dd2015c047009200ac40a8053005a00c403a8047033e1c0c08b802b102a012439d8ae5155e176c15782650036187c2ec8567072a218c7ab85bb0b72142428586ef17b901d60168047009200c40cf801b041a0962018c02b102a011c024803100a71f041128b81005b00ac40a8047009200b402987c1085621d45928b1d1646321c4a98c6300ea3e944b78f4511a61bec37a82cc80eb00ac00d802d0c3e0e1419e836d02b5014e016802b008e014c03a8703093a2bec03a8049005600b4029801b0c3e0e5c0238cd90a2a0aac17584131c1d01d6016811c80a7006c30f85f906e621741498654805b00ac40a8047009200b43e0842b10ea1e3c5928b1d1646266c643895318c6139c2248053028204242e6806100ae1cf446983c71206110a029c0470e0643d4168402d808e014c381802c80a7011c018807d00e900c61c0802b06820cf47208a0105220a541b4836d060a3b3c3b283bd0f3e1004029402b808e035c381801b0132187c0248031033e2d745728ae318de254c01587c1085e3ca42a088131172234c41388190ee2099440882c91f6e0e3a015c049008e035c0188b5d15ca2abc04c87030036187c01585f901ee09940e788271e8a20dc2ec87ab0f6a159c3e784850b761bbc40841cf8036187c2fc839b161631b421886c08063011c06b8703013201240188b5d085a32bc5728ae3093a31bc4a981230f823ca43398541099a22e440c87711021048e00d861f0d2100c606b8047009200c43e0842b0552026400d861f00560e140ad885d1626425a018c0990036035c02387030c3e00ac02483970bf203dc018849d0e7632bc575841313363c0a018c01b0c3e0e5c2fc885d1e0e425c14981cf0061035e04c825905f602640238049023a1f0406b88271e5221d437d86f5164a2c745918c8712a6318c16684cc81af026406b411d8036187c02383970bf20474091850d05263eb42dc42fb92de026600d80991f26156403582fa8ab3006c04c8f930ab201240238b5d15ca2abc5758d45005a0e5408390190f0201540098cfb00fe17644138b0b18da10c474745598132006c7c982fb833e00b60248047020e406439d802d15d62b9464382d1155e31bc25e863d1c4a2a843978c47103e0bec2ac45c191da37b2168c049008e041c6a28c870f02053401684bd151e1cec8038ae518de0b44712855d8f560bee3da875c85a3011c024801b1e6a0b4440f82fa897b40cc50180cb09791566024873b0eba2b943fd8cec897b280c47a8ce885a3011c0248aaf18de1754415807f1362237204cc047009202643e082d1104e042457a8b25163a01ac03080571336321c4a9819f0b9a10ac21984e709223d141e388d30df61bd46c08443879a3332168c099028301ac02487c1008e067c21581411e8a1cec6578819103e2bac1688f9a876f10ac21984e707e6112425988b3159e299a0a0c19f085601243e080470e02050443a878f164a2c74643895309ce112446888d307e60f346f84141833e10ac02487c1008e206440f814115d62c945a4873d10ee234c3b888ff1021050602385d10092207c40c86fb033e10ac3e08c870866139c0a082d180922b945718c6f12a621dc469877108922044480847b1472232a0a0cd45029a018402b82d08133011c024801b0132050403e820d856a) (q (ReplayFast.packedGroup 6 0x3b404f811f01aa157a08fc01b10be142c2ab884f14c1027e374801b013d03b601381c90056006c02484ed102a047c01381c901da006c30381c9134d0506013807d020a0724015801b033e225c24e901102821ba404fc09f014a039c2ff8f4f109d0506015804908fe377453a8a7718de318c87a840f0e7a1b1422e409f8dd2050203ec02700fa027c38182b4813f0124013802b00fa140c13a885b0036027c08fc85f14c2155c06ac11f0a72039a04fc85b0036035404f80ed814a17fc073407d804e01f4076814b203103b6013807d0e0602d639d8027020e1c0c0cf80490056006c5758ae51a8a34ac5578c6f138e053434a80b514b200ec01b85e10bb6175411b84930cf639fc66d81e680fb067c0138279112e006c03e885b01aa169404f40d58c6e2c0c29a8ef0813f006c30387a080fb009c029c02b0a060122013c05300560124013815300fa0964216809f08fa3e8427386fb0dea29d453b8c6f18c61a0c22e409f804e093203ec01b004e187c0a98053005601241c5812904b209340ad842d08fa029406e80d11e863e8427380d9057a0834380831d19760df44018851182a0cec29f804f930e06f2013c0530056013c05c80ed01aa014c02780ed02ea01f400d872b013e216401385ed1605027e00d8607005602e404f80f7026205342868c8d15ca3f6c39e409f8e56006c303802b009238246718815013e213a0bac02b017201240ba8aeb15ca3514637805f029a3be401a83ce82eb1cec3418bef0dfa0b22076c02b009e02e4024805302ea01f4027801b0c0e04ec013818908cd009e00d860700a600ac2be857f10b216a442f80ed0efa28ec0de80270a6e19646d441898276006c303802b009e02e4024805320d60624379900f0e7614245708aeb15ca2c246a28c6f00be09140a68ef90d2a020c50a83eb100642620c4c13b0036181c01580490c02338c25b8853013f1e74841407d8056013c05c8053013e01f406ac2b51c0e1bec37a8c8d05922b94341407d813e013c00d860701aa062439581410352213c285807d0ac9062606a809f00922094015801b066205042fa85350e4d027e015804f01720124029809f02eb0ad437d86f502ea0094216847d09ce017c02a8a7114ea2f646468fdd138e2f920bac02b0172012448884891f9607f209bc1f7047d027e00d809f201e142403e801b0c0e159204fc09f01ab01f442f409f8276006c303809f08cd01f600d860700a607b403e8a3b0835027e1988600809f01240158053003605d405280e70066013c06a82b5104e042470380750df61bd44de89c50f561ed463c8b231e3a2fcc6948ac5153e027c50c857913be0b8c4be40d58036181c29c81370311013e00d817501ce035405280530056012415e813503d60b3415a89110de6134c106821d009e06c41208249037a19641309055123a23a44a18317157509861b68261102a0e247234249803616bc29f424189a61d8c42888bf15761fa44ae421d843a0922106c53d05f507ae09a801b0c0e14e40c4c76f0cae338a0bac0490056014c10682cd03120ad437986fb0dea0aa4380882706da1f2c1648645037a19fc33e81750b122e7c0f58249049e132c1d5822107b2332a0bac7e30fce25740ba824104410b26024802b1ae211746c5858a8553014c10682b50de6062416682a90f950ad6024802b0e762bac5728d4518de017c4e380550d2a2f9c33d883712823d12154c0490056014c10682af09a6062416682b5059206f433f82a88593196c2c481eb04410ad626980530ec6214416487eb0cfa06f445f865b19523eac1bf42618092098401541b3808634a20c4c053009200ac10682cd00360ad4284850d0a160b44413832306863d241b6864306c21d9445a868d0366003c0f58221049e06241ec83dd07560bb21b0c04911ce0e3c1d5891d06c2228c1ed82ec871f258c48d436d809200ac4018f7b106e2c9459186fb1a8a318c02f89c700aa3bb21a1c43d0e850c8e00d85230aaa397404f42e38a9e0d4a168c01b056a142c2868509009200ac1068053055e134c60a82d10ac6168c32182fb001e04bc0f582e3047e1ea43b242fb857a04d459d42e3825e07ac18a80a284c310b413042d180360ad42848053041a0b342aa89e3001b003452d42b580a60834166801b056a1582166c04900561ad45bc8cd50e7a1ed45758ae51a8a31bc02f89c700aa15d443942b58a46083402982b5013e159c2de409f82120124413802b013e175c3d587b5156633fc6a28b1900be271c02a8f1d13150ad6024802b041a014c2de82af09a60ad439486890d0e0b24154c589173e0aa2164c8510fce257215ac2b5058a0b243cf854b001a1622164c4d3186d0b1615e8bb30a950ad63b188510fd6152c15e813515750abe21e82e30b010aa60f5824884c31ae423f8c8a841b073c08f81ed8036181c02985090a1a142c2ab900f037a04c462185fd0589073e00d8607156e159208fc01b0c0e28ec778807d8036181c6a5405392de01f4024802b023e029412581ed00a6047c125807d0056006c30388970e5608342d981a9102a073a106c8970056047c029824b1e8e012403e819f0756006c1069087109d083639587690036181c7048131004e431208fc07d009200ac08f824b017207b67038c8d138a2b94591873b0e7a1bec238411f80a601f4015801b0c0e) (ReplayFast.packedGroup 6 0x3ac41181ed09421c4c006820d1d2a29bc62a893d11aa07dc01381690dba006c30d838b0482056c7a180dd057a1954727891c8483003407581ed0e2607f4250820d1d2a29bc6638fd303ee006c07b885d047a00440c78007134201ca106c1f7004e05a436e801b0c36038c1c28f071a9507f60fe81f783da05a40fb802712d21b7400d886883ef03ac3898049104600342508781137a32344e28c5514ea2c8c49f84e5118a21d20f6c02704b605a4024802501d60034015842d03da11f4273805f00aa29d46468c6f138e263c77c41ed82d200ac0358031004e1b7400d861b0b7603ac1c083ef067905a6013816903da07dc1068271043b003407587130912200c0248823094210b462489af11521ed41c186d31a1d08360f681fd804e09b20fbc1cf03db00340b48489100603ac024882301723dec1238b1b164a2c640158b0918a6351462a81b100aa01ac1958fd51f76271c02f814d1bbe13041c482ef193e03dc5168d711ec21c3445487c90d7624da0b4c0eb0092208c006802702d20e1413681cf0e2607b42508481085a13845388a6f14e62f646638c5512a624f446c88d700262d3c3da8fce802703ac0e78713001a03ac0e78fd301c6006c013861b0026056c67e80f7155507b60138270839f009c12d416982d2073a0f5c8a70bbd05a60b4819f01d61c4c006814b020e012412387810ff61fbc4df89bd138a2f646638cff164608043568bf310822a7c29984a7095a347c24381611ad212320e7c02b028206c600680eb0092208c240842d09ce29d46468c6f00aa3894356895b03532fcc6498dde83132c2c0bacc6d086236da0b4c00d029603ac08384a12095054e0e4825c8283009c12e40eb8036009c34e81ce81cf1eac4c540e190062c24629832b1212224414340b583b2075c16e40a9846e24d411a407d9ad22ff47ea405381f23f32027c0490f82128441189990865011e00d80270d390036013826900a6013c01386df0036003402380a501c203ac073807d020e02d40a68c8d14ea3ce4250896110d101f600d80270c3642dc29c869d1991011e0278053004e1b7c00d861b04ce01f40838047016a02a44b0811f941a42f2023c0270dbe003403e82670036186c023871b16d10036029804f004e1b7c00d861b001a029407080eb01ce050429c811f160607244c041418036009c30d8107016a05346468a751e721284068411f8036009c30d853902721dbc67140ed816a03464b08f2e816b0124216847f09ce29d46468c6f00be01544e386950aea3dea054c04f00a6012400d80270c361c4c2508823171629d479c400d804e006c34e800c808f014c0838049009e006c38984a11046011c79c81af0f561ed45378cff18aa2824100893d00aa1f64694400d804e1b7c006409f8f561ed4420400d8036009c30d8d4b13c61424006407d804e006c7934053804e0942027c02704c5011e0248875164a2c646a28cff029a17642ed801300fe00ec67d402b84ae009e024802b004e1f0402380530e06013c2178b5d1e520ad46d7816911722bac40a88271032207c45288030ffe34ac643884117e62cdc03e8265180e258c69b872d0cd222cc1f9805b00ca3f4c5f3407d9f421054682404f808e014c381802b004e067c215804f1c5e3362027c04700a61c0c0278aeb0e75014e013815300d6054c02380490056009c3e0819f0856013c5928b49193621d443b87f300fa014c587879111a101f6024802b004e1f040278b2510ea326c0238fa5067e29d46468a79031a32fa027c0270856011c0158d45190e105421984e7092611dc5278d1f00c2015c5f380a91a7d011e024802b004e1f04023842f00fa277402781531026027c01288271e5221d437d86f5164a2c745918c5712a6318c46988d10d062af45b98b390eae0a1441e88b2813f013c0a9807d004e011c217804900561f04076847d0dea2f6c5398a7514ee254c6378c6311a2326c43a8dbb0d0634c203ec24d009f011c0358026808f012401580270f82067c2158047049611f42738a75191a31bc64d88751eb6209c0a980b90d3d011e013819f0856012401587c1008e092c23e84e714ea32346378c9b0a8236ec3ae89f712dd009e013802b0092006c03e81530c3e1c0c0278117104e027c0cf8b5d044a20dc57287ab0f6a1fcc55785db0a4612142b181bd0cd200ec694409f82a60124413811700561c0c24e809f1f02188c23e8a7114de29d43c28bd919fe31bc179831f0bb22cf42f9409f82a60124413811700561c0c00d861f01c22d1a027c02700fa054c381801b0c3e0e2c04f80b501da047c0a080dd01a23d0c42e82bd1c8e3dbc428850b0a7e28ec20d804e8283006c03e861f0716009c04f80b510fa3c1c07b81530e062d745728aaf0b72159c75c85d4823f009c03e81530e06027c1c580b501da2d745728aaf0056047c06e8f430716217415e815300923b3c55a84e909f5047e1c586cd004d03b6015847d1f4102d6024815316ba2b946378aeb190e1c0c00d861f00560384132815b1f4240cc07b869508ee11ac68f8db91715027e03e802702a61c0c0158049033e336423e873b15d62b946438c6f202e1a546dc8875106e1eac3f9884080fb009c015807d020a027c38182b5033e127480880b481ab344c2ec409f80fa009c01580490282027c0a584c4813f006c30380270392))) (q (q (ReplayFast.packedGroup 6 0x1bcc79740398026009c01589690dba006c30d8a0d0b6900ae009802704e200ac009803180d6067a015c0130036009c30d8031005600e4617868f072a158c606853b0a7a0c3c0074039804e006c617868f0c3603a42d988428063004c0138271009200bc0758827001a042405c86648057004c0138271005e00ac009801b004e012404b84ef10d100ae0a0801381d601240178827004e00ac018825b04da045c24e8fa514de29d463c8c6f002605940328a268027006c013861b002600e44b0802b0dba014201cc039009200c43e0802b005e03ac413880310de073c6c38b2480730034240804900621f04009802f01d6209c0278117093a3e943c28a6f14e629d46638c7912a631bc04d835710de07ec15887fb0eba28bc30480eb005e045c0068b911fa60c02018c01301ba00bc02480eb104e00340138481009e045c24e8b7114e229bc53a8c53198e31e4637809b006230bc3348039100626bc52181651f761eac4ff4039804e006c0188c2f0d1e013c024800d005e2dc453780eb022e209c24e8c7906ae29c45ec84810f0a00ac136874f085a00fc01c87c28063013c024800d005e2dc45378cc7013629d46378cff18f229c462980eb104e045c240849d0f0a006c013861b0062200c4d78a4305e605947dd87ab1082011c2b18523057235c438785dc8137003401780eb03b61c2487c4031806200bc02480eb009e045c413849d001a2dc45378c7906ae0aac53a8c6f14e2314c240878505de00ac0098027072e09b401f86f30e121c3c04d87ab0f6a0bac6e7844107ca02cc3a889d1179a3eec05340b3803600ac013861b0bf2038c5a040a79ae22354420890905f2360204dc02b005e0124075882713a221ba01fc027005609b41cb802f009203ac0278117104e12740068b7114de31e41ab82ab14ea31bc5398953198e29c4240878504762e4411e8fd303b6064c1fa80411b0230ac01f87ab05ce0adc13f8a191352292201fc02f009203ac413886f03f636143fd83010f321472009c02f009203ac413800d093e004c01f804f0e26045c7d28a6f198e31e462a81bb1fa62e4408a8e2102f2356c6da87db0a0223bc471403f809200bc00987c101d6127c215800d0902137c53a8c6f03f629cc4a98a6f198e00ac013825b022e06ec7e74013805e127c02480eb104e00340098031007e11f426f8a6f14ea331c63c8c5518de05940278713022e06ec5888d5b1b6a290c2a288e2809f009c015825a807f009c00986dd0062006c015802f093e01240758827001a186c07185f9039e16ec07b826d0e26159c04d84e5035e051c5388a6f0066331c63c8cff18aa147c5c88fd3037638841ab85dd2136356c6da8191183e30ac3ed8fe91a52345c23c8895007d004e0178049093e0034240802b0062137c5378c5518f2331c5388bd901d6209c013825b04da050c08b821d1892147c0dd8179094a3f4c6ad8db506ae0e5c455818f1b0230ac46b8fe90026307c5a7803f851226a2018c02b004e10b4136402b805600c401f402b804e00ac06887230036186c064403f801a03ac01781090092209c24084e714de29d467f8c8d18de381c57a895b1c4a02cc05387ab0f1a2fcc2f585d7153e371a018c0270056034485a402b805e012401587c108560c9a015c0eb005e0724013802b014a42d45de402b801a0124075802f0212127c01580270dba0724413801b0c3616ec12b8567085a3ce45de832714de29d405980a70f561ed463c8cff18de0d5c2eb85d900aa21cc7f4866b007d00ae01781c9036200aa017c027006209c400d804f004e00bc4b08e2881bb009c4b086dd0036186c08f405181c623da017c049001a12040288d4d14ea31bc0178803074d00be06e80310036009c30d80e3005e324442e8031070a038c00d80270c36056a028c00d090200c402780eb0036009c30d838b01da200c0918857182a142c2b28a3b0abe1a6c2a58051085a049417384e702b609fc53880a52015048e076880300620e2c0068481004e048c0528f43024a0af41368379085a0bbc4b8412380620e2c00d80dd004e186c0ad802f19222172076c031024503760e78031809e03ac00d80270c3600c406884ef01ba1b7448d88e7141a3c0206ec04f00620344603819f001a052c07581070092037440184890f0226fc4de89c517b22c246298cc7164635a41958fbb1ef638941d3869505de205440f83891b72429c15f875d1ae204fc51781930e1e01dc11b81d906050376013804f006203440cf801b0c3601ac0c490bf1829034601380eb001a052c3c089bf17b2314c6468a75138a2c8c06889610dba26f467f81070036186c139869b0eaa1bcc50685b50ace428c2ea40d1809203ac00684811ad212f46208e25202e2d6424988e5043636e4212875c8063009c12e8027009e1c8c075800d0036186c015803108fa0d740764031804e013c391801b0c3600c4064c6dd01a100c6015842d00920034075848109ce29d46468c6f00aa3894018895b10ea1eac0d44031809203ac015806b0062205440f80dd009203ac006802b085a12042738a7518de3894646805501ee367c0a68011014e0324649875d0f6a20aa06ec04f09b237b2027c02703ee09c4106800d03da07f407587130092208c2508e9514de29d46638c5518de3f4c6da816501ba013c3f98bf300b601945f340dd8092) (ReplayFast.packedGroup 6 0x74e0e9800c85870b0c006410f821e00322a5cbf50019151668e800c8a7f1b9c006447388e6003229ec699001914ce741800c8a433b4c006445588aa00320cac19500190b4e169800c8a3b15bc006451593ae0032286c8090019142e728800c87db0fb4006450994ba0032280cdad001913fe6eb800c881b103400644fb9c4e0032135c26b001913e661f800c84ab095400643d787ae003227bc5f1001913d65ea800c89db30c400644cb98460032263cb89001906de0db800c80d301a400644c5979e003225ac4b5001912de619800c81e303c400644b18c9a003216cc2d900191296766800c891b279c0064471928a00321adc35b0019119e416800c889333e4006444391f60032190c32100190b3e167800c887b255c006441b93a6003220acacd0019103e467800c880b230c00644019d6e00321f7cd5700190f7656b800c879f2fb400643c79af600321ddd11b00190eae884800c874f1bc400643a1a0d200321c7d0c100190dee1bd800c86ff32e400643739d3e00321b6ce8b00190d8676c800c86bb161c00640ef81de0032079c0f300190a96152800c8687364c006433b95460032198c62f00190c8e54c800c863f2634006431d9a7a003218bc593001902ee05d800c817b02f400643158b220032189c59500190c462c6800c861f1b4400642fb8d9e003217cc4f500190bde361800c85c7163c00642d18ad20032166c6bf00190b2635e800c85731adc00640b181620032057c0af00190ad62b8800c856315b400640ab81560032154c4f700190a6e2b9800c852f15ac00640c381860032060c0c100190a2627f800c816f02dc006428789f20032062c0c5001909d6364800c84e71b2c006426190160032124c7fd001909063fa800c84771fe4006421d8fe2003210dc805001908362cf800c83fb165c00641fb8b3200320fbc59b001907b62d0800c83bf1b5400641dd973a00320e7c59d0019072e614800c83632e6c00641af8a4200320d4c8070019069e400800c83131bb40064185801a03c41cc888302d30034078839919322dfc1b4833282cb1c1c17b414b92ca130a0a3c00d00c6016403684810daa358c2708a7114de29cc5ec8c0318a631544a982c3042a051c5a1837b0fea2d3c38381a71249051e00686d5105e20a43ae898f0ada07742cc85511f9d050e00686d51b061fd488d8bf319d2236c0ef8af7121505061cc9063057e10ec1838e5e824b058477a8123851a283c4f5411f809232da071c00d191a31bc0718e710be21ff47ad87ad10e901260068e0d148e1b2c024811f0e7a2bac6a28c87200a1bc208fc00d1c1a291c365804901db037470540eb809a03a673b824a809b0e6402640e3801a32346378e7110ee17c43d640dd801a321c6a28e711fe1034600687bf09ca1e3c53a8c8d18de39c40e540cb801a02ec3df897f192e2c94031887710ea1ff474240c9801a02ec03a40b9a04e02ce5d2833d06821d943f482c6814f003427b84f513fd026e006858d0b1e360a024c049196d013e0068883109a18c477d4049809e0e34036804904960146006847d100a02f48608b1b164a2c246a28c87029a138c273832b00f211441f384230741013e036804f1c1a003402487bf04aa092a027c04f0b5a01b4024805104ae026c425884d0e021cec1758aeb1952351464383bd0dca1d4c2238d1f014711dc065409b801a3b3c65d8edb110a18c409d82bf06fa32a432f83bc80a301b40248413165e111c12b8051109621343808caf0e76126c5758d45190e1b943198dc480a30034024804f00da095c59784130b5a32ec05e8883110a257c318813b057e0df4177831317661d943b38f11001a139c5388a7314ee2c244a98c6306561cf439d87f90d6e1b0c37e8d48809f013c006804908fe200c05e8051102a21cc58d8b251612321c197827f1c290146006804908fe200c05e809b01460bb413f8051065d028e0068049017a02e426382bf218203dc6c6409b801a012423f8803017a0bbc195805196122c6c860404f801a012423f8803017a01440538ca9057a02cc13f82df065e28dc58489c514e2013c64c884d129e0dcc14c90cf01460ef2027c04f052e367c04d82be809f32ec02782be816702cc4258c99109a1d9c06482ec814707c42c280a28193012400680bd08fe104c05c84471006139c5388a7500c62c246298c8d06560cbc4e38407142628b4146830311220612059c051014e32a44e680b2817301b459740b3801a012405e8cbb057e03dc17684130882092c6df8994814f0b9c0538c9905360a646cf903e814f0ddc1bc8cbb052e367a028c00d009211fc40180bd05de0cac5848a7100a232a415e8bb300da029c59783bd05da0a6414b8765062a003a053c31306221d946e290ce8137123c2714051801a012440180bd08fe0bbc1958b0914e23714175404f81ee053201fc38105220a4c01f8cbb1b3e4112024c0270702375483283bd068200fe6548cbb07020a541498d9f20c60dd460a8853060e30ec01f854c808f0e0419e8341060e2ba472b403f9afa003a009c3811baa004a01ccc27110500be83f84308057003436a8250804f1364009801b8702309a009ccbb07023ff46e8400d8026009c1388049005e004c013825d012e00e40758049005e0034013801b002600ac4b4825d0f0226f467f81170dba209c30d85670bb2)) (q (ReplayFast.packedGroup 6 0x32423e821b023a04dc5388a7717b22c246018c63042a0cac0e787390d56115c531413788fa0dbc27184e7083237c4229845118220852064c3810aa20e04029813b00ea012c0ea80c9027e418a08ec47d0436039c5ec8b091806085419581cf08ae1abc53140e794e22c6c08e8ef880a7012c13980530e06342c3c0405380ea012c16c838100a6216c06480e7027e133a073c3811e82057c656800f05260b9a064c38104e602ec73b873d091e2bac7a08d4502be38e41be405384e602ec3828f2d094232c45708aeb1cee10645ec8c031a56321c2f0805309c629645eb801500322a7c10881ed03f6076c10e857a80eb3b74025c0bb00ea012c09b80c906c620540da884f04ae1d9c216830d07b629d46468c6f029a13dc43a805f00aa03ec07343dba00a0dbc27284911a3d0c362a289c5164613dc21f41b586c6205418640c9817603240848e07036a1eac3da8c8d043a210453a900506de347c2368491192d0dbe211847909cd0d8e307843906c625841748257091e3ce453a8c8d029a03dc1b8860286c72094186c49f061a29d46468c6f029a13dc356887301f604041248bf317ce017c12b430d9e72095a174c961053104de025813704470e0411181d5047f00fc0f8c38119520af45d9836907221d9419c87e11ab20a4c1de800f03e20c32111c38103eb0dbc65d41d587023ff40af803f807e0b9a0afcbb3070211942858d59052237541ed8339060e35d209bc1f500ea02ec23e821b026e20544398b1b164a2c246a28c87065e05344e384e7002e040c2168a58826f02ec03a847d009607d412384d312c21c8c10d8d37133a1a7447488e702be04dc231415f91ce23a434e896102be0ef40ea875f113a22fc34383fd0ac5075647389610eca222448f88b50446190a0afc9610806227c45b82e9177e44543b2413788fa02ec1b18ca917660ef445f8765077e095c11f81370ece10b40ea807709ce015402f8a7117ce284c0af446391e232a45d983bd117e1d9444e868704ae3d8c1fec74d123d091e10d882308c507d6025860f087207d41c08551048d0e461c083fc848f0e0409d90630c02180c1488537162e378c04a8765048e373a0fac07503ea216c1c841f5843601d423e80bb03ea205423141f5843601d423e804b0176183c21c813b0c02159c307869d04ae159421684f309ce251c0fb404b80ea02ec0258a79149a32344e2847908da29d45919033036713dc674855d00f721d443b8249067d012e03a807b0f0232344e28a75164640cc0fa81b312c215540258815182a21d443987670f5608743ae884117f2405a2aac381091e133c79c813f85220b7c0b7404b870215541bb837d195a30ec182813f096a3b3c0258dcf174a0ef469787648aab0e046548bb308ca422414888e71baa0ce43b28307048f22746ba41b38f02271459189bd18aa33fc66384a1048e208c6cb8a090d5a092410e8179036507d623e821b0d2a1e2480b407b80ea01ec1c081f50aa33e6442943fd86d22dfa0fac3810c1e07d44b08299099e0dbe14882e705bf0e041b2833883eb12840fa838101760b7c6db8ca917660dbc1b284d716fe118419c87650fda0a4c2c185e908910b7e250838108260ff427284d714ea0c146468e3906f20b7c19c41f5870202ec7a081f50a1632b472b82e48a170e045d98465171e3652232cca907020ef4047906483eb0e0420984e514ea323471c873106fa0afc14883db060e30ec6ba8dd4811f0e041de8731060a023c19c829301dd01ee05d847d03ea01ec1c8c9610e3e183c14c848f202203dc75183718a6a1a745f142998e3e183c2ab407b843611f405d84a11d56404474a8b2501fe03e45388ef9161201ec4c741f584362054231885a80eb01d412e41b5904e0e4470340758aaa01d41c484651c9613a40da837110a60a6417241b580ea1194725855503ea0e246e78e4b12d229b4307819f057a2ecc1b781b510c2156448d891f113a088c3b290b70fce1802232c07512d215442aa821b0712067c05d84f10862111c02f805508ca205442988730ece2c6c5928b091806351428580f919ae25ec5098a2d14fa0fac190855f8fba0c0a232c0750aaa067c4b4838903ea29b427884311e8206d4307846505ce2ecc43085591236247c475869d0eca1dfc2b245598e7e2efc3a585350d19119616382df08ca0dda0fac85b03e915562a8821b00ea091c3c089c5164621cc40a81f592d240b421888e903ea2efc48d455180ea0e244b4836b09e210c42a8906486d7392c148838906720d941b581748aa30e242aa85511c9515561c484f108620c1419c829305be38ac07744bf94da0e24603902d08620c144748b7f182a3a348444075833e25a405d8097020a29e44df89bd138227145848cc712a62c8c27b80750aaa086c34a84111cf621dc439833f15aa1eac41388411652156424784bf077e33a40c8841d047a08d435587150c7222bc6994559904e1c7c30788150aaf287c34e81dd0a6a2f8a2aac969067b0e546ea8341067a12fc16384651c9101d605d8a79138a2c8c27b8097096a03c42ab80750f561ed45f98969072a067c02f80550aaa2f9c27880771e4a003c3a5874d0012158a2abc9690e3e0e542aa84f1086223a46268997024e38b44274555872a12fc2a8c4e91b850036722800c8a9f27ec00643e187c200322a6cb670019) (ReplayFast.packedGroup 6 0x150216bc7c107ed05c63e082730176018402b81710cf62fcc43a821d1636300c1b9417197ce03f42db408183aa09cc04086a51449020605d803900960754139818505d210ac3e082d70eb61d5c04088750f1e2c9458e8c8712a6139c1b7846d14720eda040c0bb0072012c0ea8273030a0ba421587c100c2015c1d4814d05ae1d6c3ab806b0f2a1e444da82db010202141db8b3f16922f646018c870422073c0fd836f0a42193c0b843b78072061421583de85af1f0421583b707be2d14637854b05ae21d21dbc7c1076e0b5c1fbc24918e10ede3e088751e6a2c943368c87076d0f7e3e088d085af2c3c10e87d505ae21da1d4c27319090ba63e0842b04e633bc2a5887710ea0874587879500c21cf45758c57190e0b6c273903317a1075601c90d9007206140ea80bb093a437453c41d580960ba442581d485d3061401c82e921b21f043c08c8d138a29d4591843306de40cc2a5887509260d8e6dc8d1e85d300e402589610e3e2dec1ef8be2840712d41a0409990b60ba2025c03900960264139806b033e054e24f8e04813300e40258099017610ac5de849f086629d4637815304860ea44b5860f19c1054e3e0880c8133054c025c03901760264139804b030a10ac1b182030e021ce46588aeb00c2015c24d8d4517ae36cc0a6436388560c2e1398dd284071844426847d1f0506ae38284a1196106160188038809709cc05d87c100d6067c215804b030a01840a680570356139c5388a7517b2300c63782150686152c7778874835702ec139806b033e061402b814d00c210ac3e0847908da06ac5eb8d1f17ce02141018eeb0492152c16bd107039d080e43a8f350f1e2c6c58e89330c4a300c4a982cb03f506ae24d8e04830b1f0464689c514ea2b9459184330e7224d443a40998072436404c830b007212842198a75191a1e0404c884d03a906061c38dfa813300e405d803121b2012e21587c109420c6c219878f0492087453a8061103a32342d38bf2807302ec025803906c609cc04c81851ef902661b18273007202ec612804b007202641b18203073209cc24f8e770c220604422883f155207440d54203893e09cc05d847d213a3a5480886f70dfa29c407d82d6830300e41b182030096057409886110132127c05d82730efa14e4007888500ee060423e909d1d2a404437b86fd14e20b5e08082d707ed0d8e02586270072026405d83631de611f421c8e07149a323412b8a7515e110e64b5851a86c700e404c80bb0096072412b842d177a07546618767102a25ac5ba847d093e3ce453a8c8d14e6254c5378c5514e22c2464b858b00be03ec08085b113da2ca44bd8a1314fa0d8c166830f19ce35c4454866f119a316c5e0436396122f6410c816102c60a34282832505e214520eac6272045026601c804b0132062c12e82730176061639e8e1315d502664b683a31bf500e6025840304e60e340ea85ad017600e44af830d0e021ce45708bd908720d8c10c8099030910e613c8402830b10e40c24363871a16b423e818506c632620c2ccbb20c611946cf829301e900e602584c300960e340af840304e6075405d87010e722b845ec8883193200e410c818501331ce45758d451f42026221fc1070942365c58f85db16a205e401b87cf1a5110e664c818587220a5407a4039871a11f40c280388807189c1fec96b1df50c361c68bac83ab012c1c6896d02be067c0c5825d04e61cf45708ae515be2b8c5578c5512a60754433888309861d9c40a830d045608ec1b1c169174908ae1398bd9045602ec10c8fdd0e020d342ed85d900aa071475e82d11dd2117a1a6c0bb04e62f6410a810301fa2f9c568897b17e627ac53e88a70a0a34642298514861b25b41c6825d09861c04441881510ce1d9c139873d15c6254c56f8c5515c2300c26080bb09e205a42098431008e111c262848303d6233449b888b22390756025896d0986012c1c6896d02be062c12e82730176067c39e8ae11806073c158847103da2b8c4a98bd903aa3f7410c822b00aa071416b897b1dd229f43b68504848f09cc11580bb042a0ac408185cb08be2b4445489eb201a3462111c70104e602ec39e8ae11806073c158847115d6351456f814d00aa06fc16b85c5221907560cf896d071a097426084f1082610c4223818503aa120c83241d58e0209cc05d873d15c2300c0e782b108e22b8c4a98bd900be01542d88ad11656293c4f588ab03d236bc466835b036b1dac44c415f909a18445fb40538c1e3f9a025c04b04e6014c0af8cb303aa087412481b5017609cc064900506de138c2488d1f19d2210419f87ab10ea3cd458d8b2517b2351410a814d01023b8a0eac0bb04e60324642814d01f604040ea8a7114ea2f646018c6f043207b4208802117cd07567f884e317ce0d3400c81d282bf02ec13980c903aa092410e8223092e057a111c0bb04e6032423684791a3e33a4420833f0f562daa0eac0bb04e60324642814d01f604040ea9005092e29c473b8c0314b200640f641d588da11e45eb8ce917ce00640f681d318060cfc58d8f96836b02ec13984fc82bf106465a40c9833e1cf402f805515d62b946a28c6f029a13dc07d898f17ce01ec03ac7ab0f6a2fca029c04b04e601d402980c9044602ec23e821b048e04dc5388a751806323463781cf029a172c43940c980a601d402582730176))))) (q (q (q (ReplayFast.packedGroup 6 0xe402f873b1cee174415c82f7161e091456c87d500f1046e34a821b1df213ec10089bb02362a14001808506410c4e09f80390496012c0ce8a7518de06c43e0821b10e602f40fc8c8d029a29dc6318a71161204fc01c805f0e761cf449a85d105720bdc1228ad9010a01e603c866f0cda11dc189419d827e012c01c819d055f3ce4125419d827e00e4125821b017a04fc0fc804b007210b4273847708d606740a6806b00be0abc6f883f307e20c4c04282450b92172c41b4313885a086c1d482f707922c6c58e8c0312a607dc46687770a0a2a0c18943c985ee10b434a831314222a0c146850507d10ea639e8c05039d0c4e59489cf05ee2f040b982d7919a337c0e342af80be02f4035814d085a139c235847704360abc3a9824519d232ac04180851df2282c58d8b0918060ca41f5877b03ed067610d89c1191a27144f0895315ca2c8c39d873d0d2a21cc49a82f71be20fcc1f888cd038e226400a819d165509ee87a82d6827f0ea409f80bd016e02ac13d81f9009600e41e88a7718c60f24189831a87a30ea401c813f017a02dc055827b009610cc1e4ca59006635921d4c3a914ee318c53a8c6f0072012c0fc827b027e02f4250848f014a0f443e0887706270c4c39e43a98096124c24c84a1091e04fc05e80b700720ea408380ff18fa335c22e88a1202e287421587c109fa0f341e483f6875300e402581f904f604fc05e83a909261264250848f014a0f4421587c107ba015c27388a108aa0f341e48a1d07ee152c43a867b097d0fde5928b1d18ae254c5d882da87a3117426c84508753124c24c84a1091e270464689c512a629d45728b2321ea10e438184ff0e720ae41898abd072321dc43987b50cf504fe13d81f9009600e41d4814d01ee041c1e8845f0a06139421984830826111c1c883f7027d0e461c0885307220baa1fbc38107ee385c26b4503809607e413d83a9029a0f4422f810701ee00e453b8c6321ea130c821813f1a7e0b5e39e82b905ad04fe1c0845d027e37b2261ca7718c643d453a8c6f0e0a3cb410084ff05722af2241d03309ca138c2118ccc88bf03e407f821b0636296400c801708be11ac88584e288bf086c083845f090629c45848c03065207dc0f682b914c5120e8198633202d0f4602581f9075205340838039091e128424c84932086120c1fb842b0f8234fc03088a119ae130c43b887503aa1e543c884fd14e628844a982db07a2232a27ed017079212fa261cb2319de318c15c82f71aa112fe3e0842b087221dc43a8b4903aa315c3ca82da890708cc249845f08c629dc63190f50e7213fc15c8d7088bf03e463e8019002e117a231c8a108ee405a22fc21b14560fa458d8b0918060ca42af81f687d3086c34a81b110e61eac42087d50fae3a1c0fb43a983f2012c01c89bf137a32344e28b091806331c53a8ae5164640cc87a83e909ca10cc2718423075233342268dab0aaa11740838d1088bb216c1fb43a984361a540d8846b10e61eac68f83a910810fa60fc804b191a29d481989c5164627044a98039091e128424983e9203210e2228c38108a23a4c6b24451982a170221cc85b07ee10ac3e0854b09ce21d443b8ccd079a08744bb88ca87ef0e040be43e9892612846468ae521ea29d481989c5164626fc6018b0904361a540d888730f560ea44208b0f07be405a1d4c7d50fae073c19582b905ee11dc528427b83f209ec0254231846210b443d901900d6216c2f78e39075237b41df88a1196a32bc15c82f71e310ea6118814d01f2017c02a898f0bde10b410d83a9196a32bc79c82f70dfe439c2a643a98932124c1198d1f08ee3e82118c42d138232344f08a7515ca3ce46fb84e70e7643d439e84930df208c417b8abd038e0f2c52741f9807209440fc80390096098c19ac49d1e7229d46468c6f14f2063405580550b62263c20881d50f5601ea0fcc03921be00e413183a90072094419a80bd0dc225840fc8381099e0a4416f8a06866b0ea44b080390dc20fa40a6833504c50fa60838052866b012c21683a912c200e43708c8d138a29d45918f391bee139c247849301320f7c0fcc3811aca38dc71a891f12360af45be81f904420b9c14a8335182a0dda1efc21b0d2a11dc1b18872875300e41d48251007202ac0258263076f128479c8a7518de16c4100c6ad04010ea601c83a904a100fe1c08d65057a00fa1d4c0390096098c174c4a11e7229d402f8c8d18de05343568cd70403075443b88730f6a0fa20eac249043a2fca0b8c17104d1012e018804b007207540b8824f012e258c10080a5017a0cf216bc2f71ae1080604b8105029a032464689c50d6a0ae417b8ae5164643d427b845d157a0e5420882491e4a2fcc3c38f58809700c402541d5807209a2025c03904d2012c0b8c1e3049d012e01c8269004a012c05280bd010205c40c2c963097d05c66d58ae5155e080417185808103357c1c4836b02f9012e01282692032012c4b18c07205a216c21888e918ce380c792404b833e09a401290190712140c6d58aeb1a8a38e42f28d65057a281a01cc03903aa09cc0c2804b05ae382a025c039009607540c2842b0102257c42582730dd62be2040c18500721f0404082d7164a152c43a8c8f02e10b5e21580bb1a8a321c63583da82e310ac05d881b1eb6210434f8c5d07b5020601c81d504e6020416b817119de) (q (ReplayFast.packedGroup 6 0x10ac1a541ef8902043c1a5417194ee318c5e440e982e200e407489650c4e098c21681ef08fe139c53880e11096437c0c1c38d17ed038605e880316120cbc1958c531d8239f4179806b0b62015402f8b571426060c14683af1122038448786a314fd07be4b28ba681d300e407480bd068a212c025814d03de041c3089117017a012c0a6842b04f608cc21e41ef81d202f401c88030096053407b8345109609d426981ef0c221cac3008567075107be05e847f1006012c0a680f704ea3e2c1c682bf05de0cac51b8aa718c6073c2e487388097323402540e981d20a04074803904ea07bc08387030e722bac6a28c87053a0e1c16b84cf0522359419c8341057a0cca16bc84b05ba0b5c1c384d91aca0af476790a701ea110461d829515d90b761c38e3d057a0ccc85342d7870e359415e8e9302de15da14ecd4d08660f74129c47b114107be07483871096134c8378bc681d300e413a810f1da203a4308887f048604d61cc888481d70a741a040e9807209d40748039021e125c248804b191a381c055824b010709d42d8873d16be293a025cae5080100fe3478f6a807300fc01c80eb026a012c313826300d63bca025c04b01060b5c24e82530e0638440f742d783de01ac01c824a83df020c1298109026a00fc075895f0732409c05988831cb6029440a829516fe053417382ef137a0aac63c8352826b03ac0258083007202f409a849d04a6381c5268c8d08d629d480282d703dd094e01f80eb1ef904d605e80eb0096020c01f803904a23df47038c8d14ea2b9480283131d4a3fc2075c04b010600fc01c81c9093e094409a80eb021220d43808253085610cc32e8bbd14de0c4462c4253809a094c76540eb826a00fc0418243007e00e404181c904a2012c24f80ea826b012c0418039039237bc01c808303920944025849f017a139453a8a77191a318c0a680fb020204d412542af865e0c9411d82f119a635fa0c6c2f70e7904d602f8e770e76263c15c82f71ff1020e01f8135070e369c09a803f0106063402582af08560a043808cae82070f7407e8103193d0abe01c8135007e0e1c041818d0096359415e8ecf05ce104c14a84e5193229dc4428c6319ca184209ac03f007204d4157906f17050abe01f813512be02f4041818d009609ec15781070806264c0a6427b886629d453b8c8d18c634fc13d42af8c223bea09ac18d05ba1c0409a8083009600e469682ae85bb0ca409ac0bd031a00fc025884920320c32041c03f010604d40fcc95f10962be209ac03f01060a0401c8dcd031a012c6728aeb026a321c16e41358072012c24781f9010600fc24a849b199a0efc837802d870e359415e81351ffa00b400d42dd89ce104c2158e5e85030e1c5d6408383f200fc01c83e9031a0f0c53a8c8d14ee318c539895314e2300c584803f0096125424d808319ca0c32041c0bd029a00d4025842b00c20f2423b8281065e0c9411d808305b90f2668f8a83193e020c04284a5064208ec0f583e310810f0e0fc818d007e012c01c83c907860fa64af884b049600fc03583e88807212c4af842b07d30e3444143c3814602f424a849b1a3e33a45278a2b06262b845758b091a8a05344e3803517ce005400c801707d2136c1e1832504760c0a1f4c31315c6254c56f8c5515c2028c2738c0307d22d6438081b505ee194c26284f5112607ac47185cb126d06d6596863f115223440da88cc87d30ae416884f4879307e4194c03f007241bc18641f9831a00fc02584a10d0a257c57c804b09261264250803f017a0b5c53a8c8d03f10b5e05e803f0096028c52783d115d635140fcc14d020e3df204cc48f094202620c6c03f080600e486f403f809600e40fc803f05ae2c6c5928b09180635146958c87200a0f2479c84e50866138c2118329199a11341258105046a29e40c68037015629621e4c04b03f200fc16b8b25190e2c8c63189e51a8a00e424e824b09221274802842d0a8a1cec27385191a3e19bc1e581c685af00fc0fc804b00720fdc16b83c907d229dc63183d104950fa601c804b03f200fc1fb82d70792401427284e308460f34666844d049604141e88aeb1a8a34ac53c8235006e11521e8d0f500f31cec39e86f900f10f3610d846b0d2a0f421e4c16d085a3ce473b8caf14e60ae417b89e112a62af4337866d038e233402f83d302e50b5e1e4803f03f2012c01c849d0496124424b849d07ee2b5421682d71f42139c5398a7514ee27844a98c8d18c61514189873d1a3e0ae438b866f0cda071c1e988cc85af10b42488497093a0fdc1f48ccd07960f3416b831315d601546a284551c0d0fde208824903aa3d6c21242d793b62b5416b8aeb15c627944a981c7034a19d446642d78e761cf415c87170cde19b416b43e98922125c10d869508ee0f465b18872879300e401f81c9009607e424f813f04950ca605e821b08d6381c0a68a4f1a3e03ec54f90790032005c0f681f706520ae4522413f82363ce201fc039027e00fc1254391872209240ea867b08490c4e39d873d0dea1bec03cc2f7157900fe0358039027e01e401f423f870208fc831411b94ea29dc6378c630235067643b88730f561ed440c875c8237080439d873d05ee189203cc13f0072092c025813f017a06745388c0314ea31bc0fc8c8d029a00d408d831303621eac3e0821b10e61a5453b8c631612) (ReplayFast.packedGroup 6 0xe40238030821310045758c871c860542080c90f120e11bc23d87d30eba4084587403184ae002c0cf8039034e31c42008ae115d6314c6438101118e00c2080c19f1cd2243a077c27503be098a035c1a7156633fc6438b1900d503860d38c8d138a29d4591806a816b09d452b4091834e2bac5728c8718de01ae25e819c80af0b4438388d902ca2b02023c1df049500c673484e6805b01ac01680bb0072002c0cf80b70496069c3e08877164a321c6a2831b1a9a11ec4508c7d07b900b60058039005a067c12b81a70f8221dc5928c871a8a34fc18d82531a9900b60d387c1002709d4638400d950e3a5a005c00d001600c412e800b005a004c30883a31b7a00b4006800b006205740988611008e02f40cf803904ea200c1d4856720d610045708c030a1a13cc5758d4500be053407d81010aca263c0de8a8715421914276804b91ae23642bd40478026002c0168611001a00c412783a3110a330c14a8845109a080c862402d80160034018825d007200b440180bd002600340058031033e09d420683a915c22b9456f8ae3052e314c5578c5512a6012c244908b008e08aa025c00d001600c4127404785620a5c4179030805b0034005803104ba002c009800d0062067c01c840d15c22bac5ec8d450096011c052802d00ae107413a8ddf038a413410c4057801600340188013009600b402380a5007200342068ae312a62b7c62a8ae5155e2bac6a28ae10016067c009803100aa053402f80fd131e015c0d48241077620bc453822b1202233202bc00b033e00e4006840d15d6351402a814d01fa017c64f89ed15be31545708c0317b209d4009803108e20ea41118c9d048d00b6260802c809700e4006840d15c6254c5728aaf15c2300c38082750016004c0188473106a042407081a9111a234c3b6853d03d900c60e48646802700c4005c0130c4e012c02b8e6700ae002c009800d039242d424f81c90072200c23f80bd09be29c45ec8b0918a60cbc04881df0a9e3f6410c82151faa422c09240918392094202bc0910072002c401847f017a004c006883114e22f645848c5309f20cac077814303be085486180570169050e035801304c503be12881df042a3f5486184571e11024601c800b002600340e4823304a1012e01c800b08fe02f40098627001a34e485a803908fe139c538869d180600e440180bd04a2077c31081ec8017002c025801316ea189c3a880618fee0e64640404b8016004c31382431f39002e01c804b0902077c05d80130c4e00340308399012212843898107001610b466784e08017128405d90d50d36388c2b280ef09c2104c72f82eb05da002c16282950c8206ba077c0bb0e26041c25089f303ae29c45378bd9198e08646cb803705a90246006804b017600e424090d5002601841cc81f50c4e3bf409a87510c4e15942b183991932253c73785130a1e009c1738d9f1d0203bc16280911bd104be21d8dc280c300e424080bb00d634e412b404b80c2003402581c90026040a030c0610026003402584a104c610b42708a6f19fe072408387130c4e1a741c385630a46248c2ed410f8c8a132a030c0130c4e0034030804b03923e72081c6271f39018601c847b08de004c006804b00c2098a07ac1fb120a07da030c10709423ce45378a7500aa331c6468d97029a064422a8a4e805b0e646b282bd1b9e00b2025c2510027003401c8013009614fa009c00d00721d1413a8013070e06042068ae115d62b9456f8bd918a6321c62a80610176120410a80f50206125424d8df3021e04bc8618414825f00e413a840d15c2314c18e8bd90176086456f8c55180604bc31d82d1069a00840fd412f81fa00e413a840d15c2314c18e80bb17b2085410c8adf18aa245463a863902ce0d32087c0bb00723b24206410384ea120418e87010e8a2d442708e550832050c6f988a91a3103d600680390e8a004c0c08701081a2b7c62a84a116a22b945578aeb190e34ac5708c53070e09d418e84e1083237cc21f83ce80c3003401c8745002606040308745070e220c64c829501ea03a615e8d6481c317642ed82d1052e3af47e74061881a2bac6438d45085610cc03084e70ea6125423d81031a3d004e00680390e8a09d4087849f09ca32c453a8a770dee1bf43808c8d18c6184460c818d00c235c483c83dc801b00340cf801304ba01ac0c5401381d200340cf803903be02ec0f1840115c22bac5ec8c0318a63514009848910063f6428682cf211608547ee83a90a0a116c35880891501004e4b3839d1b4a37ec05d8e06801b03a405d80390902004c4b28627025e0034070884b026e29c44188182826f200c0ef8bd91612314c6b480ad1d4e0cac16783c114fd0386401848103be02ec6ee834714e22f645848c53043235a4195832f059e3eec0708a7f172e368a006c039025e200c009896501d2077c05d800d1096134c09b899d14e2235462982ce801b004c097896501d200e4119851b017616fc40184811c0e04244df800d192e2f64601849705a508ce240883114e201ac2a7412f802603a40b8812f03df189c4b28ee682e3189c4b28c18825f00e424080bb1a9a29d46468e070485004e07480390902077c05d801310060d14025814d05c205c409b8c7d202d004e074827901d209f401c80e903de134c42582330282004c0978e5f087610d404742338902))) (q (q (ReplayFast.packedGroup 6 0x34e15881fa815308644aa81ec81431ee4413829717e236645178353172a288a04bc47908da01866748d1f0eba36e40304091846e08f4102845303ae0c0c195408b81fa021615885d4810732ec1c0906303e21112040c9390d5224fa035c4e509ce126c5eb4061843a21ca02fccbb047d0156214887a808f335c5eb403988fe0cba018c46f08f6347a016c61100c100ae24081a703be2c6c5928bd91806314c64382c3042a073c4868c4109ce1edc044845b0d620f9c63a400d903a3bac3719094801704cc38c4007810a00ac016800b0106011c04b8007014a02f405d8080800f011c042802b006200e400581a7011601542f7814d01f2017c2d8800715a225ec1008a89153629f458d8b23180600343ab87590a5e01ac2bd81cf05f635c46a988a90e2219da035c63b05922364276400d8016011c042808b0062053407c85b104022c6c6298c031612015402f897b14fa284c04b802b1c72020c0168039034e0c84035800d012101ae042800b0062022c02a805f029a03e44bd8a7d008e16c41008b1b180600e40d38321005a00ac04180971c72028458e895317e639e403582c9103a074a048c389034e1f741f585e50122034c17383691aba039419b40a184022c6c6298c031612284c1c481a70f6a01d419087dd07d6179417682e708620af483f8e3d001b077c00681ec811702140058047012e020c018802d0072069c4df89bd138a2f645848c03198e2c8c43b88730d5a08043da8815102e2a143ae8a150142000c07c83210112022c15a80a907d6064c048835b157902862d88030812303a40ba4077950a2a7c5f38321031e39fc2bd4047810600ac018802d0072002c0d38047015602f405d839504d210045728c6f10e6205403b8c0702f901de2d883f6808f020c042802b0062002c01c80470c1e13bc38f807716ee053453c80f72086301c61a8601057e1f9c050835c80ef00e40158083001600c4042804704d2077c38f860f034e26fc4e28bd918062c8c0e781ed10ee21cc2b387d50f561ed403a88150c0217ec5878a9f0a7204f403b857b0c7a18ec0cb4047834e09d4200804718e22bac02f80751a8a169a041c0850062002c04182e901560eda041c091017600e40058031010a02440558083066a00b405e8381014a00ac07081330272003c1498a0707020d9a070c71f0c1e0e0442d86010c0637b429a853907720a441d685e3066e0884183817f001d020e21682751cee12642498082812300ac018800b010a0cd442d8039034e08c4307871f012203dc07f80f90c02159c07085ef00be263c54380ef14e229d46018c6f1f2e0c82077c42d09ce094c79c40e1834e26fc64689c5180629d459181cf03ee12f443b82fb150e1ed400c8504812300c40058085066a10b40158039034e05344df8c8d138a300c53a8b23097a139c43b8873150e1eac3da8b0f0faa0c8400c80f4810b021405d8091049d032663783f68123021405d80390016069c048825104ea046c6388e430f561ed40a84091810a02ec1288031085a021401580390016069c13a840118e22b845758ae50f561ed46298c8718de139c4398101111e23e405b80ab006200e400581a700aa16c44c78075150e1f54280400d91ae0a6c483898f0019021601c800b0062038407781df0056069c048825d029a03241d48085048903be0ef81a7085a12042738a7114ea017c02a8bd91806314c6468c6f042a073c18e814d10e6150c04489b481c300e4070827504a1038612780e1001600e409287ab0f6a042412840e1849e0494077800b0f6a1eac01580310072069c21680e10eba2b145868143029a16c407d8085161e073c88388728287069c64689c514ea2c8c27388731406401441d40e18016038401c41258072002c0d388771646318c09240ef8072002c03a80e184a2011e0d3840107522b943ea9136805700ac01880390016011c077836101c2077c13440ef815602ec1348b5d15ca16c4637839081c3041c0d3814d137e27146018b23039e0e4415885b080d72fcc28288a70595011e01580310072002c0238b2318c601aa023c391008e02466468ae500d7100412e402b8062002c01c80ef05920bec04887b50056041c070806b029a0154023805f01560c4433d898f188e18fa048c42d034e21dc5928b1d1a8a321c4a9804709ce3ce4237847b1206293c1f988ca805700e400580310122100401580ef806210b4005803902ca03bc1c88047191a29d427380e10902050a0b2c031085a002c01c81a710ee2c9458e8d45190e254c02384e71e7211bc23d8a4f07e623420a1c039001600c4048812588020942077c00b0f6a1eac018842d0072069c58d8b25163a300c6a28c8712a6011c2738f39145a2fcc33d846f08fe11ec14b8a4f039e40141f980ab05fa1f7c47c88cc808f0154023409195d62b946a28c6f00aa0e44023c4551bbd00c601c80ef0062002c0cf8039034e024413180bb0902011c2508d6b192e29c407f80f900d1011e01880390016067c023809104c61dcc24080bb0c1e1a6c0d3871f10b604941d583a10263159c3004125834e1eac3da856509e6074c0f68b0f154a2d845194091808e00c4005819f0072069c63884010f561ed45708aeb15ca04246298c8718de12f44398a870eba04043e987d5111e1402023c0310016067c01c809101c202d43c082628063) (ReplayFast.packedGroup 6 0x77c217804f03c61f0475f81a70e26208c4368b19163a31bc62a895300ae24f446b8fce80b3001c1cd80591c9613a414882e5057a0d94754833680b3001c02781e312e61c141cd84f108620c145d0848c80a311d424384ad1a3e077c02781e30e0a069c2468c710f6a3baa027c00704e100e64018038809b11fc5ed404781c20a1c17c892c804f131447240138422070411a400780a2001c036806f023e013c028800700de009c036819f0102004c026873d15d6351464380470495009e003806f000e01b40288027000e047c027c0f10495009e00380510026013c052806f004d013e003806f009e014400980f5070e16b465d8007023e01646b2838702d211941998376809f0144003811f009e38f402cc01300a20af4003811f070e01b40b78333197638c2027c08104ea001c2008ae117b203d42408219042a2b945578c5300a2004c036805900c602dc72a8419009e134c055808b139618ec4478ca30a39022e00386390a4a1bec0458ca0809f004c00380f501020e1c3a2804e816f02042008aeb190e139c07a40ab909a04ec0a0408f989e22ac7368a7281030144706800680a3001c03780510026001c040808f03c603b452680bd0099023e028808f017a29e46468a750102377407a408f80a20724009896516ea03d407780a5011e020407280bb016e02ac028849d020a001c06e84e3156629c45378cc718f2016464f898f13b202e407c8c3d0a3e068c20580e91066115c0aa40f98e121c3c31f81cb03460bec479874081730ebc1d980b881df03d40288a4d010301440e480130102029405580b7017a03e40f1804d0e7a2bac64380ef01f7257c04740f9810202ec05e80a500a20724009896504d22dd4047846f08f602e6028849d017602f405b80ab020a001c02c80ef080e327c5378a2d149e27b46638c7920fa0fd428f82350e12079a047c399017102060288105002602040f1814d191a29d4572900507a21cf4752804c810301440e4801301ca023c0408262811f014408280e5029a26f466381c9002625945ba826300260e640cf848100a2072481380b3096a051423c849d020a001c02c8063011e0ef41f28bd71ae6276c61e8e4d0469023e1cc902711d20b1c862408192ca11f424483a3101e252c3a6891a80a30144009808f01ca020405e8387017602f418f8d65052a1342040c0e5033e004c04780bd014a02ec07180811c3203940cf8dab15d6321c3a28013011e02f41c3846f08f603e48708753149d03e6072819f08f611bc0038dab15be31545758d2b0e0a128404780bb016e02ac1848eb313d6079c46c893b1156101c527408181ca0204047c00700de004c07c8b8301ca067c0478e1901f5023e072819f01f2023c009800701f636ac57580fd01ee041c4268697071a067c0718d65057a0ccc1bc40fd854e03ea07cc0fb08022bac6a28c8701ca067c0a680f9000e018c07740fb81ca023c13140e9800e018c02c863d0a4a022c628408f811e039413c819e811f001c037808e819712644508d73193e0ac410f408f80260e34065896b1b4a004c06580e9020e03940cf896b0942404400980e5033e0e342d6808f086a0e344418e5f02d2097a047c013071a0ef41829065067205a41638461011d03a64b580e88197004c065814a81d30e3418c40cb81ca032c0cf84a1020e03a40a3800681d3067c20c84a103be1204003805900c643cc88940e3870e16b482040d1892611bc27040cb8026213430a91168093347c6748841077600c614b81ce8027001c03780f5006202ec05e80a50026001c02480e50196041424e80e301a229d45028ae50832138c241844d187a08d43378081031a1be402c8d1a8197001c01880a501ea012407280810156101c065870310d60e42065c03101ca02ec05e80fa810302ec1314031806201460378006808322ac0408d88806303d4003803100a201045234051800e1efc0718a7506de401402389c5164601ec674849108da032a023d005000e173c1d38ff0808300c407a80070f7e293453c8105093a038c4de89c501a2281463c8b230832108c43a807b10422644674844d089608d41a78041056d00c602380070062291a023c00701ea01441c080310f7e01b402382730e7a2bac5728d4518de053443a80f7102a04bc8314047800e01b412b8031800e1efc0728047203200c4074821b01f705646b240e998e222e443b82f705721bfc5928d711a8a03a2023c0e504c600c6003806301ea011c59280fb0f7e21d45a48a970062087412480e501fa26fc6468bd914ea0dbc81980ff10822c3c04b901681ff001c02c80631ae61e4c3c885530596234418a9113042211b449640fd902a00c410e8249000e03d402880130f7e03a43c08e3916522c3c6f687930f220efc2a982cb18bd011e0038d45190e42ec0a69033008d03ee07a84a10062087412486ad0402210466b814d192e323423c846d131100c607a80070f7e1b5c43b847908da2c946a28c8701d240d2015c2df05c9004e009802b017600c4128402b806203d400980070f7e069c43b802b04a103d665b80068063069c00387bf01ca067c43b8b25190e00c405580b701df40cc0038059080e327c2759016806303940cf80070f7e069c43b8b25190e40cc6a286d7006203a6003814d01f21b6a009c1a7000e1efc00940e580da001a070cc030a2a)) (q (ReplayFast.packedGroup 6 0x1232026c08b0102051c0ef8001018a048c23f804b1006013405f841f14e2321c5ec8b0918a6085410c803906563f544878457010e194414290c3060628a429683b514aa22c438681991571022e0998123009604140d4818d028202040458146835310b40a3418d8096208c000812309622c94643847f09cd02c605882f30655048e027815f0096013c38082750e662b9463780011006208c43687bf0096013c3808275033e1ccc5728c6f0002200c411886d15c2314c6018bd90246243c5d780f90ed609d40628fd91fba14342828a8500e9048e0c68000811304342ec407d83be020202ac70509423222025c001009601f40448275024611fc02a8d3b0139015602a80fc82bf078c080412380fa03e2044c08100fb000424481df024606a404481a90096000403e815f14e2013404e41a980fa0402091c14100fb077c0008489018a200c0918d6b094229c4537807d17b22c246018c5302be315405682191d8207b40e7890f054a19442bd8c73153e1c4463d415f83be000424480c510062c246018c530656073c7ea82cf11b6298a091c04b033e01c40c040ab8e0a1cdc8528aea8097012c06d804b015609d40d781a90942349407e404b815609d40d781a9009602266598e008097012c05581af0002031413a81a91006027439e83a90ab62b8446c88db17b22c246018c5314c6086410a8fd90a1a0a9419687b70112048c0f4404b815606bc00080c504ea06a4401870500fa42741e38ae117b22c246018c53043202b44a6850d039e0b3c3db8021054a298c0258c0f065902ae0a08081035e06a40008803018a077c03e80ab1c0229c45ec8b091806314c10c80ad00723b040e7890f0f6e1de400f8c1c815706bc0d480010382057c0a3809b89420004401842d09c229c45398c8718a6254c055809a82bf213407081050272057c0ae810701e61d1c6ff41c183be0004062811c835f03e4014819f0352000440180c503be013c2ad873d0752235c46c88db15c22b8c5ec8c0312a6085410c83ef011205842bd8a9b076a1c843d88062835300040cbc47f031b122407c407f80fe07f20c5c05b03ae2f9a0c1c00902ca052405c4007800e1a2a0c0c0070581048600381208053001c014417f800e320a0bec0071bcd05d60038d0082d3001c31a4167800e2e8208cc007023105960038ea882b7001c3334157800e09ba0aac0070a2d05460038bb68257001c095414f800e19520a6c0071b81052e0038a348293001c79b4147800e09b20a1c007029d0506003825a81bf001c06f413d800e0e5a09dc0070709033600380cc8273001c30b4133800e18a2097c0070c2504b6003862c8253001c3154125800e186208fc00702ad04260038c38820f001c6004105800e0e2a081c00707490406003825881ff001c42e40d9800e036207ec00719b103e6003826481eb001c1c940f1800e221a077c007073d03b6003892081d3001c66240e5800e2b6a070c00702590376003812881b7001c12640c7800e031a067c007019d01ce0038072817b001c61040bb800e036a05cc00702b502de0038974801b019c02e8be68003001c006824d000e0034000896e813b001c4b74001813a00043a280b701721c042408fa08173001c1cf911e816f001c04e8001090209d400680b71a4a25ba05bc007001a0274000896f092a126c0d3848104ea10b45e4855b15c6235c46c892712a63f3c3d58662813b001c12d800d801a000404e800719b209d42508e76813b0004006870504ea1ce45758c871ad501be2168c68801b001c133800704da001c000848100de0e7c31684a1085a13845388a6f14e62f646298c5512a6027404d87b10f8a00344428815198605e414a806d068102ae3d881df063a243c1e78d6f118206443888fd6801b019c0ef831d198e00343898fd31f920eea04dcc5317b2077c774806311a623446c18891114e09041dd8ce91f9e3a9c04d8846813b001c000806f073e18b40458e9102061d44121802c811712040ef84a1085a13845388c53063a29cc4a98a6f18aa1c4c5a8808b1dd235bc1208fcf05a2211a045c0070942120421684e114de31543898b51198e3f4c0ef8a7118a60c745ec8c8712f2235c46c8a7b15fe1f1c0458885102a2d3c67b831702c60522045c1df063a243c1e78d6f1b3a064455c80650f1901be0378081800e099a037c00704da00040ef8481034e128421684e114e229bc6438c53198e315418e80810f5601bc6b7882502f102060d380010902077c250842d09c229cc4a98ee9070501be00381df175e069c7ea831d1f76334c3d580751ade26e4388817903262ae4411803b023100060038265000e000412c400d9ade0f3c0cc84aa8003001c02781e3034e000413a819f1e5a2b84629890f0ab6236c46c88d715c6254c56f8c5515ca31bc63187051f760c744488d9d00de208c40e800d125604841e781930f7e107404e83fa80df069c4368cf70f56231c256866280db001c0ef80a51d5200cc6cd4001800e000413240518326071a000c007009e00040f182588003001c12c8007034e0144412804f033e2f245728c6f10da2b7c62a8aaf15d634ac5708c0308ea121c13a8705213600043df812080031c1425781171dc23c5479d800101820fb2031c41d15cd01660578be680af0b9c14a844880a3001c132800704b2014402c8007033e) (ReplayFast.packedGroup 6 0x315484d8ae5155e2bac4cd8d2b0002229c00d81171ac2011478a401b809e1c140038825033e1cec56f8c55213622ac45384af02f224f4571895315ca2a4c5708bd904e600a404487bf1e26113c10e818d084e2e12003c007013a001c06d803500020414015815f009a16b4003801b04e611f469287010e762b845ec82730096021c596849b092a293c60180c5098a11f47ee8ae312a6000421681b50c7a11c4207826103d6233200dccbb01ba041483181f106ea0ccc00d4007800e03f4026803516ba2bac643802b02be128479c4007800e00d4015815f094201343808273018a11f439c8ae115d62b7c5ec8b091806321c62a894d015a138423e80c504320f142628b51083233a468f875d1456098418180a90659001e00080350056057c00380df01c5001e015803502be09cc00381aa814f397c067817e809b00ac0928e66805700ac02680da80bf063c0e34055800233a40da404d806a00ac02684a109863ce407e404d81f200ae0158035009a208c3808508809b00d4139802b018a0004026811d0049013601a82730056031410d82d91e5a067c0148ae115ca2b8c5ec8c0318de254c4a683d700961efc43680630a0d012e06282b2807b041417380bf017100ae01e80db007a03f401584a1027e00d201ec02b006a0134025805f04e61c0439c8adf18aa2b946378aeb190e34ac41184a11a4a34645a8817909c222ac462842310da092410e81d503d6276c0ec803d19b9012e02680350056110c01a802b04e6012c39e8ae518de1efc053805502ed029e026803504e600ac2508f2d15d6321c2708007882618340b28006809b013402fc0bd00bd01564988db101390136015847908da00d413980010e0a12847968ae115ca2b7c6018aaf18aa013441180731a322d440bc893d11562f5c6748a8d16b201542e98ca70a522f9c14380c103f501561688c60809b2b7c62a8ae5152631bc01584a1006a1c1408280e100961efc0268815102e01540ac8165174a39043b28bb306f20c1c182800f165e0a4c074405595c6254c5728a93085a018c6d88ee9031901363df8179127e22ac436821d0319012e097804c805703e402a8001005600d40128705033e1cec56f8c5515ca2a4c5578aeb1a562b845ec8273009605e449f893d114e022403980a703b2238411c8ea10425029e01a8001004a1c14015819f0e762b945708bd91526015456f8c55009605e449f88a7011224f446a82730b02092410e836b03d605a40b0843104260c14565408984e600a43df80a71e25012e01a827300aa000401580250e0a067c39d8ae518de2bac4f28ae117b2129c256804b01121604356824900c102262138161038e089c10940558056015407c402b820a208c04480e11c96179421b802a80ab00d402a8001004a1c1439d8adf18aa041449e88d506d605a4218830520ca11a406781f280ab123c02a8089820a205441181671e82038461d81650bca2e9482b876480ab00d40008025095a129c382819f0e762b946378aaf15d6279402585810d5a08047a8824900c22a3421383cb038e064c116818f0a623c52025cf51005100d600080d500aa013c01a84fb164a321c02584e300aa013c23e808080e70ac4044403580aa013c040847d0096138c53a8c6f071e015404080c5009e11f410d804b0282051c79c80e7023a29bc53a8b09059a0c3c6638c6f065e3be410089a3157a1c440c9823d006a005c03940558002015406ac12d07f9015602a80bd852204146fa4055810202f40cc805f0e26208c02a804f0096035406b81468353293c1da8abd16a60be41878c6103f9035e3df8823085a138406b8a75114e31bc033805d10da06865f381d4817b0664000805f0e26208c02a804f0096041409980810352051c270809b14e229bc53a8bd9198e315463781791b6a24fc49e886d1156092410e872110822d4c0d083b103b2238405e89e9035f029405c41a180fa238c0ed80bc83330154027804b010204e40a38141085a13845388a7314ea2f64548895318de1ab402687bf192a3ba4053404d82a2059405d804c831b229c52781eb151a0aa45c940a7843a07545468b93062e0c546b380a680ab0154411804f0096050404081a90e2611b423c84e50f1e29bc53a87ab0f6a31546378ead00c103561588fd3021a0352091c46d08f207aa06bcac311a1017e06e805e817f0a4c07f409b820a01f407f82931392053c1ff844080fb041405c816502fa3ee47674055809e012c040813908da11e40a3815102ca02ec2168f3914e629d44a98c6f009a1efc43a887711a2205c12481ea809b0af4082853900ad012e02784a102810006000804b024611fc026849f00aa09d487f405580fa0152045c7b1108101560258123009a127c41a800108fe200c02a8a7114de314c62a890f2116223c67b871302810156000804d024611fc700404d8116012c02a870104ea0134000812308fe200c3998ae115be300c6298c55121a243c84590ad16a2223c1e78bf3152a12ac0d0819506d9022e045812309420272045c04b00aa1c0413a804d0002048c23f8803078e156c5708ae311ae2364629895304ea3494216849b1f9e1ec41e740878936035a02ac14702460204000804d08fe026c0a0404d8002048c23f804d04ea021c69d80550139021e091804d010e04a43a28efa810f012c02687011046)))) (q (q (q (ReplayFast.packedGroup 6 0x2260278089023604b477d413f885a13845388a731806254c02e813f11a103a6000847f01d1046e0d3804f00da1efc4368b1d12a62c946438b1b18a6300c08d413f86da22b41bd402d834e013c3df886d164a321c58d8c53180600b40a3413784d63602091c001177200c4472402d834e12040ef890f112210b427080d100ba019c24c802c823700040d38081028e12040ef842d121a1384068805d13fa019c46a848f093230d4016c02d015e12da036c13300da046408d8ce0823b000423f842b093a137c5388b09016213e45378c7918a62f640ef80c5059e422c1a38bb91d82289c47281111305046e027849d01ca2c946438b711d3a098a08cc001009e02042408d4d14e229d463780e503de03a6062813681cb069c652406d826601b406b8ce1009e0204071c00108fe200c24e81df1f02031429989af14e20d1c3da87ab17b22c245dc8ec10a91035e000804f02e202260408b7114ea31bc258406d800204cc0278081090203540a3842d00920314273813714e101260278147085a069c099808103be1204044809b10da2c6c5928b1916462f646018c53190e33fc487831d121a138406888910932012438787091b0101260008ce916b2012405c80f704d6176414b88e48093077c052806d009222b40c9852b0ced026e04d82911b9e03941b380b88113000409981090112041a06ac00117d5021e17882f505e63aec130840480d710a46574055859a0b440e7404185ea08ec195402584363112003c46d1d31000606b80db004a0104139800702a6035c04e80d501ae027402080d701b609cc01280071462010401280e301ae036c139873d15c6254c5758c8713ca2b846018adf000e10ac0008e771a7601ac1b78c4f092a276c0438281165a1c0407481a502c607fc02a840f05a244a455f40e9800e009421586390c7a0152073cae117b205840d7821881c7035c06d80d7013a00940208273000e1f0408d813f1b6231c41b78495049208740f540d7800e00944248040815704a405540418082020206ac071000d033e1878ba311a501060038041017f01c40a34043801a2f5a020c141004a0104096800112d6001c7c88a6f18f23154021847d018a29cc4a98a7116122f64055842b028e02fc0678ee900b60a7c166830f0c7e2af46b880d50eae09846bb40d596ae0d7c01284a1000e00041578b4d050634d2067c007004a3e4453980bf08fa03145378c5514e22c245ec84a10f661ef425d81791aee0a7c11d82cd061e27fa05fc191054502ae07a8ce0808703bc67040418282010400387c1004a10ac25080cf0f1e0c6c411821b0272010c0a340418082051a018c21d0061023e062894d015a151a020c13300820502031c1611131010601280070f823e4453a8c6f19d6010400380251f2229d463787c1043621bc0628a71161211f438e8eeb165208242158a7312a63ba45ec8001011e13345e0829e8083010440a882501c205440b280bb0a72106c3b084488087001c3e0802508563e44539895311a20104497881714ea31bc5378cc714e22f6425082010a9626e4091805b00860464166830f1785010e02d8151023202940df82188083001c01284a1006b1f04215878e804b013c0af8025009e001c3e0825501f1009601a80f9000e1f04000804f04e61cf45728c6f008220340124041800e067c038804f0e0a001c3e0819f085e09cc39e8ae312a62344453806311a63ba45728c6f155e2b845ec80010242208c436824903aa2a3465382e306463f7444a835b03b2006a016c00d149d006e43c848a800f006c06d801b013a00b4139801b02023b54003402d8282006e00d8007005a02fc05580bf005a0104081801b000e00040928042815703f40008fa9028d010e670896b01fa11f413980aa805b02fc07e80bf028e1c1400d8007005a20d4021402d8082040c0928923017e000402081470e0a00b439d8adf18aa001c84d88ab095e24f40bc8aeb190e2b8460181030036035c0aa876708262cbc270844708f2048c3e680d4817f006c05f8007095e1c1457d40d7824a2f2a05fc0010082040c0968dca805b000402081030036001c0948ce1110a25ac40a90e9017e00b407e8043822e12bc00082730e722bac5728adf1a562abc62a851f172206ec6b085db02f2426c49e83f90086068c79e8c60805b05540e8802c817f0004020801b020604a4670896b110a09dc06f8e3502ea2e9422487e51811010602080fd0036010400384af027e0202020c041017e1c140a340bf8082006c0038825095e02fc0a340d591be06a205fc2731e5a06ac79a8adf118a297a022c10b1f99010600d8007085a033c0208045017e1c140994041904a12bc79c8a7518de01345378c5502f229c45848bd90002086c062847d10de0cac3d582f517e621045aa8041053e0b341878abc819f1efc19340bf808a1c2c3898007003620942578f3914de31540bc8a7313c231e4216805705560d5c0858111045e30ac0e34057827a0b9c149814900ae02a605c80898a720592022c007003620942578f3914ea31bc5378c5518f2331c2168db50056426c49e88ab008901361248a3e808b001c412801b095e0c9c27b87b50eba264451782b706ae0d4408584590601006e00d803582be013a00dc0f9000e209402787050a12006a015c1111555006e0278705000e20940cf873b15be) (ReplayFast.packedGroup 6 0x26000800300223e9402d8a7518de29bc6638a7117b2007c002849d07ee2b54004806517ce062c0858215059a3b1a008c001003e000c00281390e3e10bc40a8011091e002c0128dea80170384300813b001600f41ae4011803e000c0028e9d002200960008a7518de29c438f810901d200944b083708023038409d80710089001621788271032207c002803908da11e4008849911422f5c5158db905fe09242a58b1b164a2c6460189e500460154020830f0416014455e4041839e07b42e5828900b6032a008c31b1d3a07545388a6f17b2331c0084039885e2f6c5388a6f14e629d45ec8cc713c231bc2a583911b72004445081610046083c11381c68047016c004401180b600240328be703ae3f4c1ad8b6e8013030402c4003809e000400181390e3e007c21680411036127479c8a7114de29cc5848c03198e254c00680090436031423e80b106560cbc1a4801100462fa446940238082002424e8f3914e22c2410d80c508fa0cbc058801f067e3d6c50a8038802320543da807500ee00440118149026207da004c00100061c7c020800d0092000409e8045029204e438f801f102a010c00488e703b9012600080030e3e0104006849d0a6623540214045800204e400f881501523a8a021c001027a04e438f801f102a015c02187510fee060c2b1404380022f7c20487a5024e052c45f400d8002127479c8a7518de29cc4a98a6f198e007c40d8821085a20543df83f702b621dc4688961049222945628d3717be2cc447484d5001a0f94022866d11650106000842d000604e438f801f102a038408486010082086c23e8deb192a29c429a853701d2041c76281528083000400f881501c202f46f64003803e000c0278005818a086c40f8819104e10b423e8deb192a00fc5388a6f14ea2f645848c03198e31bc197832b0d2a0e440ce808f150a28bc1878abd03261c3c04880170b960c82001c04f003e209c0208003000225840998105000a05940598143057a1cfc03e89511bc22462002c035020a0aec05c4003803e206441387bf009211b423c8063049201b424c88a1008621dc5158003000a02bc0868b1905fe032a036c7bf1479018e40f8819104e19ec6dc8721001a347c4508a29015e075c08682b103220bfc4d240498f7e0104216801f103e325412481d51b72139c5948a7114e62f644a9806700ba2f4c5f380af03ae033c031820e808310b400f8827020a069c0ef8481008204cc04d8049111a302a024c0410902077c0d3842d104e041440f88190cf636e453d8a8516aa282c02488a109c229c45378bd91806314c6638fbb121a01b4003812280db029406080b90a0a03dc0fe85c71e75012624081df085a0efc448816100fa243c07f8b6500220a2c1ea40418902077c0d3842d0f7e302c44688910cf636e4450813f015e003201fc1db059a01546c88214807b00044288216806b00041498295052203fc60a8dec805b04140a1817c803f007c05f8141005a040c09e821b003e1efc4388b25190e013c082849d0081007e0a08001005a007c4b08081009e051c216803d006a02ac077849d08fa13745388a6f17b22c2463c803f022e04542e68b1106aa0d5c1798087211a058402589a91116073201fc0011ef900d601e804f028e00b43e0803500da04ea01ec04f005a040c082813d0436188a01cc01717ce0a340c78c5a803f0204027801f005a12046a68a7518de039407780f5100604740a0401f810200b409e8105009e007c0a0402d82820204000803912ca2584027802d01c62dc453a8c6f01ca044406b402d8002013c01c896103be25940d3803d0f7e21b458d8b251806321c6a7802d0e3e04e4070885b0c02159c0e780a5020d00f6000804f007225842408965007a01240a380e91af100f600080390232258201cc141007200f401f8035809e127401a403f8102051c027803d0f8201b4038803e80db086c23e8416807f013c01e87c108561e3c0278499007a1f04036809910ea2c946438bdb17ae0dbc58c8cff0856022407b814301fe00fc39f80eb023500fe000869d026600fc32187550a221bcc494408982661f0405c8165011a02243a590d7177d0226000891b12a20222046c1650066029462b82ab05b609fc032833917ce35cc177810d0562023201ec00100da00f409680ec8223013c24e87bf10ea2c9464380419e72051a01ec081007a1efc0278875163a254c5928c8716362f64036836f2066051c2168f3909ce019c5e988d109262f5c02e8ce91ae62f9c59680af06b622643ab82a9117619c42fb403d809e00f424e81590436020473980c508fa29c45378a75161231e46378fc7065e0104437827f00ea0b9c15583570222005c5f341598002013c01e849d0102051c79c8a6f14ea331c63781590de61c7c7bc90f90a3e19140ed8193157a0fda0acc06d016704cc34e80b30ea900f60278081028e10b401e821b08fa066c2734153812a0d7201ec04f028e04cc05e807d028639045d2803d17661d92059c1330e962efc2b190d70a760594059411b8002133c099869d0eaa1b640c38d6d182a30b44448996811304cc797406d828200e40278089034e01b43e2886d164a321c6a780808113022401cc12d19c1007e000847f1006077c7c080c514e20d1c5ec8b0918a608646b48ec100720b3c84587b7003e0a344728b4b1415)) (q (ReplayFast.packedGroup 6 0x2419640198006005c0f1842d16ba2bac643801b0b56006200dc0030002005c0f18b5d15d6321c4f28ae118a6300c216801304ea200c23f855b121e03446928891111e12641da8a4f16a600142388026800b000c00b81e3085a004c0628004803300045c180178026005c00c80f90006086c139815718fe29043e080288033005c07c8003002600643e08254803300040018013018a09cc10d873d15c2300c0f68bd9129a012c571895315ca31bc5758d2b0752005c00d80290e0600c400f886d0b96006479d817b1b5e234c1f9877706c5007e0018013018a09cc10d873d15c2300c0f68bd9129a012c57589e50f6a1eac03a8841150a347c20e8191038e00640dc401b8006000400980c504e6086c39e8ae1180607b45ec894d15c6254c5728c6f18a6005c3df82871e260d0c40a84b909120b3c59e80ad11ca2d4c02e8ad0802f000c00982d9002e1efc3da87ab085a1f0400d8aeb15ca321c6378df71e7216ac273849308c60f7c42087c9003d006e00180170f821efc00982d916ba0f4403a87c9003e006c1fb401f800204bc070885b020e106c066401b8006004c5928b23190e318c6fb8ddd0e763a9437f8078802f000c009821b036231c445c8b2516460bdc15c86ff190e318c03c863f1bee3a940d640138006004c00f80010006004c00b80f9005e048400d8c071d6a00b200dc0010006004c3e0842f0036005c07c82730e7a2b8c4a988d3111600bc09087031b5e229402d8ae518de2abc4b180650046205469b872d0c82062448f40238002000c38180f912c601cc4368be703aa247c3cb88ad0ba6043c0c44017802610bc01180df005e00ac00b80030f821274768831b195e1e3c17b82b904921bfc5ad402f80e2004a016c00304e61c0c39a8ae5155e01cc08b85d915d6004c4cd822500ca0282015c0030046004c214801b0e062d740358aeb15ca124c24c89e5190e2abc637805b17b6152c2a08ccd0796071c0c9822d00ca00ac4398073034100ae40c867b1a5202145f3401b8006004c13a801b03c6069c39e8ae115ca2b8c6018c6f12a610bc3e08bc511a2234c02d886d0f22223c03881810cf62a14032837317ce141403f401b8006004c00d801f81de1acc00ec0710299006e0018013085209d40d3801f1a761cf465a8c71090211bc23d8ae500e212643d787b901be31bc0308017825e0542009c003000204f400b801d03c6258c07c8273005a1cf45708ae515c62f645498953005600a43df8067005e0cf40528165023e050c019803900762f9c08581d70026085425184a9003500ee12487bf1656075401d88d111a6010645688990c76010a01dc00112c60102009c003049209cc39e8ae51526019c571895315d634ac5708bd91dc23cec37c803b008610746b9801280871efc46888d30f2e261417c8ba88083000409e8413182e0bb201dc001043a09243df81d51082079201cc00315c6254c1398427170a039a017c003003a078c015802901f209cc63f402b8006000400e801701f209cc0f1873d15c6254c5728aaf005a258c09e81170e06209c2ed846700e600bc015848f09e2104c21888e90076245c44588d3119a19c401c402b800600740f1801701f209cc01688270e061cf45728aaf022e176c039802f08ce2bac6958c6f1dc200ac11e803910da09246948797038636ba01cc7b50f5634a2017c0030f7e149c2948f1300ce0682016c001030900760018017003a1274216802301be009473b8f39195e0bdc15c8a750dfe2af40644025800203ea00ec13d006a008c06f8340802f009407c802501be005c09e801f005a04a405c80f7003a05740a4401d800610b424e82750e0602d46928aeb15ca2b8c237847b1a562abc4a98ee121f2147c233819119560ed467484eb135a2d4c00e890107762e1c3c588cc803b000400180b515c2314c6018275162a2af41bf847103c207f400e80c6805b005c00f802d024a000400b801f005a21fc09a402d8006000421682750e7a2b8c4a98c1315ca2abc5758d2b093a349423d846f022e1c0c2338ee10a3e06445248ce916621d748428833026d0096001801704ea008c0f181a7004a00b44138c7f025d00b6000800303c62f245728c6f155e2bac6958ae118a6069c13a895b10da1efc3d58181022e1c0c233826b172221045f98b55162a239455e855b1dc2121c2548d1e804b000c00b802303c62f245728c6f155e2b8462981a704ea00944138c7f03010096000800303c6069c4ad886d0f7e1eac0c081170e06119c13585db10822fcc2918b550ac6121458a81bd0cd22af200bc017004600046038035005a00bc0b4402384ee000a00fc003000209d439e8ae518de2bac6438ae118a6300c0d3849d10e632d46388df709ee39d441084211a3e33a44208b5907c223946d0401781be00d409e834080070004001812d003e25947ca40038006051a008c2db002e0a3a006c36f11421392001c14100060202004c017051900160b680c3032a05cc02f4003809e002400080030f8210bc00f80050e3e00440068fa514e6254c012805b14e2300c5ec8a6f093a208440a846d08f212044b082990072293c5248ce900462cc419f8249008218f431d88b3036e232c3bb820c8083000456a8cc700ca2f9c0c5810b1d8d00e6000849d07ca064415684d5149623a45f0402580021ad40ef896100a5) (ReplayFast.packedGroup 5 0xf941fc83bd119a23a44458916805b0024002847917ae347c6b989db00560a1c46481a2802f002400284670846106468f8a4f13b600ac00b82a90aa600dc29281a2802f119c817801680571eec045402980060024381801315d634ac013849d1fa62b94557811708ce2e44643899b15c2314c240831d09c2108c20c8d1f14562104180883306b21e6c2ed40278002004c5758c87003207e40048d4f00470014000884b01de00d40538b2f09920c141a090a702c9007e139801a80330014001801904e603f200cc005013a002400c821b00262bac5728c8718de40cc0518873033a1a546748db908d6405a00cc00501fa003c004801315d62b946438c6f003e006400e401f801210ac2a090330a96025c27340198032377200ec001000a04ec01a87490286059415e816f05ca133c4fc401b800a03f2009ca570005003e002809c8013067c002c0050202001406d8013001e120423e8009001700044af80f08013000c00082730e7a2b946378aeb190e003c23c846d08fa0014009872b001210a4038801f025e134c42d800a8027000c13980090e7a2bac643801308fa2f6a009c00100260024077800f0902257c00e4013800609cc00484290e7a34ec65a8ae115d62b94038846d08f2300c4f28c6f0a82152c03083f1038e019402d8163040e00c453d875d14fa263c28280d2801300140808005085a0024009801b01b6000c000827308fa120423684790e7a2bac5728c8718de007c0928ef2803f13dc1ed900519d2027c03d401b800a036c001800100260024139847d09021cf45758ae5190e31bc00c8ef3023e009200cc827009a21d480287ab012d003e0078002802f176c23382a080130014004801308fa036a007c2731fee000a004c0030002041400280dd09a600f4004800f002e0cc442d8ffd06fa05945d98ba50ec9005e001800100260024002800f0f7e041406e84d3085a036c05c8273090211b423c80a502ca02ec06c873d1b620cec7fe808315ca2b8c60a83bd1526254c3b383e517a6347c6558841164e0102009c003000a10b418580da801f000408284d301ba212c831817d09b100260008105000a134c06e803d006a0bb40a7817d07fe0af45d984410eca0f646b680b7001d00160018017000a1acc004800110fe049444040098006005c00286b303c610b43818caf093a01c405540058002000c00286ff0df2004c00b81e300320494076847f100609d439e8d2515c2124c24c8c531d35001600080030026005c0f18019024a03b423f880304ea21fc081873700de2b84575848f0926126424e812b1612314c4f282bf063a243c1778891111e22845278a11000a))) (q (q (ReplayFast.packedGroup 4 0x22012c4e3001100862708008803f13940044019893a002200ac601000f001400380fc80270004004863d121e243444888e516a62d541da802b08322b4a003c0090006004c139847d000e32cc00b4007800600140008009003200540948013018a11f413980ed001e200c05a8703007e2b845758bd91806314c6958219015a001c262850d059e1edc034802111ca044c7598b52802b000c00480050026031423e82730e7a2b845758bd9190e086400b80151f0240141b78ff109c6336c2488046802f353400440158006002400980c508fa09cc39e8ae117b20854629801508b60b3c00b40158006002400082730026031439e8ae11806131423e8bd904320854571895315ca2abc5758c87003200541d7842302d60f4c27088d30f761ec40158ac517e629a458684b3107208a4263401580060014139873d15c2007c04e800300120014139873d15d6321c009847d09c203145708c03098a2f6410c8ae312a61264450802b019e0054496401f800600240008013018a09cc60184c518a610646748b59002e200c167805511c9005e00080191705004e001801f000a027400280fd00060024000801315c6254c5728a93155e2bac6438d2b0e0600640778027022e127487c851f1f4a2e442338029028a257c0a6801709c200940b28033005a) (ReplayFast.packedGroup 3 0x1c0238025003e39540d9802f0035001e0208aeb190e010c5728c6f00160064003801b004e0084209804e8017010c02a8045008e065c02b803b0065001e003800a80130034004405986de002202bc3cd001101560518008800300040038b0e80a7001c4f840038a1a000a028c7b70011013e0038154809b002416c800280972cf40014005800a340a024c6b30005011e8028008808b377400440439f4a0022020c73d000500fe000880e807b0004003885a8077001c09240398002252201bc007020d00d6000800701e100ce00080ec8063001c070402f88da0022016c47d001100ae2158008805309cc00140278902)) (q (ReplayFast.packedGroup 2 0x321c62b8059001228440084003803601045758c8715c2314c5ec800b000e03d401d803d006200b4062894d002e012c10c8037007e200c16780510006014c06a80f3012a024c00a8039057d000e4018ae312a62b846298c030006073c00287d90025002e0038023009200d2003c01900822bac5728c8718de) (ReplayFast.packedGroup 1 0xd8029001e001c00180410002013400d400195ca31bc575801d0f82152c43b8875043a00043ca801b0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h4 h24 h40 h44 h60 h64 h80 h94 h109 h116 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2748,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z679,Z3462,Z679,Z679⟩,(R u89 Z1370 89),Z2027⟩,⟨⟨(R u1 Z205 1),(R (R Z2887 u116 116) u118 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z894,Z3635,Z894,Z894⟩,Z1516,(R u105 Z2207 105)⟩,⟨⟨Z306,Z3176,Z306,Z306⟩,⟨(R Z1067 u17 17),Z3803,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1732,Z2390⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨Z1228,Z3903,Z1228,Z1228⟩,Z1907,(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z722 u94 94),Z3510,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1406,Z2070⟩,⟨⟨(R u65 Z239 65),(R (R Z2995 u121 121) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z928,Z3670,Z928,Z928⟩,Z1563,(R u41 Z2281 41)⟩,⟨⟨Z330,Z3211,Z330,Z330⟩,⟨Z1114,Z3830,Z1114,Z1114⟩,(R Z1763 u97 97),Z2417⟩,⟨⟨Z532,Z3352,Z532,Z532⟩,Z1244,(R Z1950 u40 40),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2817,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u80 Z753 80),Z3540,(R u80 Z753 80),(R u80 Z753 80)⟩,(R Z1443 u124 124),(R u105 Z2101 105)⟩,⟨⟨Z265,(R u60 Z3054 60),Z265,Z265⟩,⟨Z970,Z3708,Z970,Z970⟩,Z1587,Z2339⟩,⟨⟨Z349,Z3238,Z349,Z349⟩,⟨(R (R Z1147 u94 94) u118 118),Z3860,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,Z1808,Z2467⟩,⟨⟨Z568,Z3394,Z568,Z568⟩,(R u25 Z1289 25),Z1977,(R u60 Z2646 60)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z2836,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u80 Z815 80),Z3598,(R u80 Z815 80),(R u80 Z815 80)⟩,(R u89 Z1486 89),(R u105 Z2151 105)⟩,⟨⟨Z288,Z3121,Z288,Z288⟩,⟨Z1020,Z3759,Z1020,Z1020⟩,(R (R Z1629 u16 16) u64 64),Z2371⟩,⟨⟨Z471,Z3293,Z471,Z471⟩,⟨Z1178,Z3877,Z1178,Z1178⟩,(R (R Z1868 u68 68) u116 116),(R u113 Z2507 113)⟩,⟨⟨Z633,Z3434,Z633,Z633⟩,(R u89 Z1324 89),Z2005,(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2752,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z689,Z3467,Z689,Z689⟩,(R u89 Z1380 89),Z2058⟩,⟨⟨(R u1 Z212 1),(R (R Z2892 u116 116) u118 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z903,Z3644,Z903,Z903⟩,Z1520,(R u105 Z2211 105)⟩,⟨⟨Z310,(R Z3180 u64 64),Z310,Z310⟩,⟨Z1072,Z3813,Z1072,Z1072⟩,Z1749,Z2397⟩,⟨⟨(R Z509 u73 73),Z3324,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1232,Z3909,Z1232,Z1232⟩,(R (R Z1923 u97 97) u109 109),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z738,Z3521,Z738,Z738⟩,Z1411,Z2074⟩,⟨⟨Z250,(R u60 Z3005 60),Z250,Z250⟩,⟨(R Z934 u81 81),Z3679,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1570,(R u41 Z2288 41)⟩,⟨⟨Z334,Z3225,Z334,Z334⟩,⟨(R Z1118 u24 24),Z3847,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1772,Z2427⟩,⟨⟨Z544,Z3366,Z544,Z544⟩,Z1248,Z1957,(R Z2626 u116 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z776,Z3555,Z776,Z776⟩,(R u25 Z1448 25),(R u41 Z2123 41)⟩,⟨⟨Z270,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z270,Z270⟩,⟨Z981,Z3716,Z981,Z981⟩,Z1594,Z2343⟩,⟨⟨Z353,Z3247,Z353,Z353⟩,⟨Z1164,Z3864,Z1164,Z1164⟩,(R Z1815 u97 97),Z2473⟩,⟨⟨(R u80 Z592 80),Z3412,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u25 Z1293 25),Z1992,Z2681⟩⟩,⟨⟨⟨(R u4 Z157 4),Z2840,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u80 Z819 80),Z3610,(R u80 Z819 80),(R u80 Z819 80)⟩,(R Z1497 u94 94),Z2170⟩,⟨⟨Z292,Z3135,Z292,Z292⟩,⟨(R (R Z1039 u68 68) u116 116),Z3763,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,(R u80 Z1638 80),Z2375⟩,⟨⟨Z477,Z3300,Z477,Z477⟩,⟨Z1187,Z3881,Z1187,Z1187⟩,Z1873,(R u49 Z2523 49)⟩,⟨⟨(R Z644 u9 9),Z3443,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1343 25),Z2014,(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2757,Z35,Z35⟩,⟨(R Z693 u16 16),Z3493,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1392,Z2062⟩,⟨⟨(R u65 Z225 65),(R u60 Z2959 60),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z920,Z3654,Z920,Z920⟩,Z1555,Z2256⟩,⟨⟨Z317,Z3185,Z317,Z317⟩,⟨Z1082,Z3822,Z1082,Z1082⟩,Z1753,Z2401⟩,⟨⟨Z518,Z3328,Z518,Z518⟩,⟨Z1236,Z3916,Z1236,Z1236⟩,Z1941,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z2805,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z743,Z3528,Z743,Z743⟩,Z1425,Z2078⟩,⟨⟨Z257,Z3016,Z257,Z257⟩,⟨Z943,Z3686,Z943,Z943⟩,Z1575,(R u41 Z2295 41)⟩,⟨⟨Z341,Z3229,Z341,Z341⟩,⟨Z1122,Z3852,Z1122,Z1122⟩,(R Z1789 u33 33),Z2435⟩,⟨⟨Z555,Z3378,Z555,Z555⟩,(R u25 Z1257 25),Z1965,(R u60 Z2636 60)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z807 80),Z3561,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u25 Z1458 25),(R u41 Z2127 41)⟩,⟨⟨Z277,(R (R u60 (R Z3077 u44 44) 60) u64 64),Z277,Z277⟩,⟨(R Z986 u81 81),Z3733,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1598,Z2347⟩,⟨⟨Z382,Z3253,Z382,Z382⟩,⟨(R Z1170 u24 24),Z3868,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u4 Z1834 4),(R u80 Z2480 80)⟩,⟨⟨(R u80 Z610 80),Z3418,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u25 Z1297 25),Z1997,(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z2863 u24 24) u40 40),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u80 Z823 80),Z3615,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1508,(R u41 Z2184 41)⟩,⟨⟨Z297,(R (R Z3157 u109 109) u121 121),Z297,Z297⟩,⟨Z1044,Z3769,Z1044,Z1044⟩,(R Z1654 u94 94),(R Z2379 u109 109)⟩,⟨⟨(R Z483 u9 9),Z3310,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1192,Z3885,Z1192,Z1192⟩,Z1880,(R u49 Z2527 49)⟩,⟨⟨Z658,Z3449,Z658,Z658⟩,(R u25 Z1353 25),Z2018,Z2737⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z2790,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z697 u16 16),Z3500,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u60 Z1401 60),Z2066⟩,⟨⟨(R u65 Z232 65),(R Z2971 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z924,Z3661,Z924,Z924⟩,Z1559,Z2264⟩,⟨⟨Z323,(R Z3207 u94 94),Z323,Z323⟩,⟨(R Z1094 u81 81),Z3826,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1757,Z2413⟩,⟨⟨Z522,Z3337,Z522,Z522⟩,Z1240,(R Z1946 u40 40),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z2809,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z747 u16 16),Z3534,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1432,(R u41 Z2085 41)⟩,⟨⟨Z261,Z3044,Z261,Z261⟩,⟨(R Z962 u17 17),Z3701,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1583,Z2332⟩,⟨⟨Z345,(R Z3233 u64 64),Z345,Z345⟩,⟨(R (R Z1143 u94 94) u118 118),Z3856,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1798,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z562 u73 73),Z3388,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1273 89),(R Z1973 u118 118),Z2641⟩⟩,⟨⟨⟨(R u4 Z148 4),Z2832,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u80 Z811 80),Z3572,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u25 Z1465 25),(R u105 Z2146 105)⟩,⟨⟨Z284,Z3108,Z284,Z284⟩,⟨(R u4 Z1005 4),Z3753,(R u4 Z1005 4),(R u4 Z1005 4)⟩,Z1606,Z2367⟩,⟨⟨(R u80 Z399 80),Z3261,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1174,Z3872,Z1174,Z1174⟩,Z1849,(R u49 Z2491 49)⟩,⟨⟨Z621,Z3427,Z621,Z621⟩,(R u89 Z1317 89),(R Z2001 u40 40),(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z2874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z827 80),Z3619,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1512,(R u105 Z2197 105)⟩,⟨⟨Z302,Z3165,Z302,Z302⟩,⟨Z1057,Z3776,Z1057,Z1057⟩,Z1725,Z2386⟩,⟨⟨Z498,(R Z3316 u124 124),Z498,Z498⟩,⟨Z1197,Z3897,Z1197,Z1197⟩,(R Z1896 u33 33),(R u49 Z2531 49)⟩,⟨⟨(R (R Z670 u73 73) u109 109),Z3455,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1357 25),Z2022,Z2744⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2749,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z680,Z3463,Z680,Z680⟩,(R u89 Z1371 89),Z2028⟩,⟨⟨(R u1 Z206 1),(R (R Z2888 u116 116) u118 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z895,Z3637,Z895,Z895⟩,Z1517,(R u105 Z2208 105)⟩,⟨⟨Z307,Z3177,Z307,Z307⟩,⟨(R Z1068 u17 17),Z3806,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1735 u33 33),Z2391⟩,⟨⟨(R Z506 u73 73),Z3321,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1229,Z3904,Z1229,Z1229⟩,Z1913,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z724,Z3512,Z724,Z724⟩,(R u60 Z1407 60),Z2071⟩,⟨⟨Z244,(R (R Z2996 u121 121) u124 124),Z244,Z244⟩,⟨(R Z930 u81 81),Z3672,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1567,(R u41 Z2282 41)⟩,⟨⟨Z331,Z3222,Z331,Z331⟩,⟨Z1115,Z3831,Z1115,Z1115⟩,Z1765,Z2418⟩,⟨⟨(R Z536 u9 9),Z3359,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1245,Z1951,(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2818,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u80 Z757 80),Z3542,(R u80 Z757 80),(R u80 Z757 80)⟩,(R Z1445 u124 124),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z266,(R u60 Z3056 60),Z266,Z266⟩,⟨Z971,Z3710,Z971,Z971⟩,Z1588,Z2340⟩,⟨⟨Z350,Z3239,Z350,Z350⟩,⟨Z1148,Z3861,Z1148,Z1148⟩,Z1809,(R u80 Z2468 80)⟩,⟨⟨(R u4 Z573 4),Z3395,(R u4 Z573 4),(R u4 Z573 4)⟩,(R u25 Z1290 25),Z1988,Z2647⟩⟩,⟨⟨⟨(R u4 Z154 4),Z2837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u80 Z816 80),Z3601,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u89 Z1490 89),(R u105 Z2152 105)⟩,⟨⟨Z289,(R Z3130 u57 57),Z289,Z289⟩,⟨Z1026,Z3760,Z1026,Z1026⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2372⟩,⟨⟨Z472,Z3294,Z472,Z472⟩,⟨Z1180,Z3878,Z1180,Z1180⟩,(R (R Z1869 u68 68) u116 116),(R u113 Z2511 113)⟩,⟨⟨Z634,Z3437,Z634,Z634⟩,(R Z1340 u94 94),Z2006,(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2753,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z690,Z3488,Z690,Z690⟩,(R u89 Z1381 89),Z2059⟩,⟨⟨(R u1 Z213 1),Z2946,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z906 u17 17),Z3647,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1522,(R u105 Z2212 105)⟩,⟨⟨Z314,(R Z3181 u64 64),Z314,Z314⟩,⟨Z1076,Z3814,Z1076,Z1076⟩,Z1750,Z2398⟩,⟨⟨(R Z510 u73 73),Z3325,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1233,Z3910,Z1233,Z1233⟩,Z1924,(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2802,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z739,Z3522,Z739,Z739⟩,(R u60 Z1412 60),Z2075⟩,⟨⟨Z251,(R u60 Z3006 60),Z251,Z251⟩,⟨Z936,Z3680,Z936,Z936⟩,Z1571,(R u41 Z2289 41)⟩,⟨⟨Z335,Z3226,Z335,Z335⟩,⟨(R Z1119 u24 24),Z3848,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1782,Z2428⟩,⟨⟨Z545,Z3370,Z545,Z545⟩,Z1251,Z1959,(R u60 Z2633 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2822,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z804 80),Z3557,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u25 Z1452 25),(R u41 Z2124 41)⟩,⟨⟨Z272,(R (R u60 Z3074 60) u64 64),Z272,Z272⟩,⟨(R Z983 u81 81),Z3719,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1595,Z2344⟩,⟨⟨(R u4 Z354 4),Z3248,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1166,Z3865,Z1166,Z1166⟩,(R Z1817 u97 97),(R u80 Z2474 80)⟩,⟨⟨(R u80 Z598 80),Z3413,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u25 Z1294 25),Z1993,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z2841,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u80 Z820 80),Z3612,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1502,(R u41 Z2181 41)⟩,⟨⟨Z293,Z3140,Z293,Z293⟩,⟨(R (R Z1040 u68 68) u116 116),Z3764,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,Z1639,(R Z2376 u109 109)⟩,⟨⟨Z478,Z3304,Z478,Z478⟩,⟨Z1189,Z3882,Z1189,Z1189⟩,Z1874,(R u49 Z2524 49)⟩,⟨⟨Z646,Z3445,Z646,Z646⟩,(R u25 Z1344 25),Z2015,(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2759,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z694 u16 16),Z3495,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1394,Z2063⟩,⟨⟨(R u65 Z226 65),(R u60 Z2960 60),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z921,Z3656,Z921,Z921⟩,Z1556,Z2258⟩,⟨⟨Z318,Z3187,Z318,Z318⟩,⟨Z1083,Z3823,Z1083,Z1083⟩,Z1754,Z2402⟩,⟨⟨Z519,Z3331,Z519,Z519⟩,Z1237,Z1943,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z88,Z2806,Z88,Z88⟩,⟨Z744,Z3530,Z744,Z744⟩,Z1426,Z2080⟩,⟨⟨Z258,(R Z3025 u57 57),Z258,Z258⟩,⟨Z954,Z3688,Z954,Z954⟩,Z1579,Z2300⟩,⟨⟨Z342,Z3230,Z342,Z342⟩,⟨Z1124,Z3853,Z1124,Z1124⟩,(R Z1791 u33 33),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z556,Z3380,Z556,Z556⟩,(R u25 Z1261 25),Z1968,(R u60 Z2637 60)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z2829,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u80 Z808 80),Z3564,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u25 Z1459 25),(R Z2143 u44 44)⟩,⟨⟨Z281,(R (R u60 (R Z3078 u44 44) 60) u64 64),Z281,Z281⟩,⟨(R Z988 u81 81),Z3735,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1599,Z2348⟩,⟨⟨(R u80 Z387 80),Z3258,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1171 u24 24),Z3869,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R (R Z1839 u40 40) u44 44),(R u80 Z2481 80)⟩,⟨⟨(R Z615 u68 68),Z3422,(R Z615 u68 68),(R Z615 u68 68)⟩,(R u25 Z1298 25),(R Z1998 u40 40),(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u4 Z164 4),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u4 Z164 4),(R u4 Z164 4)⟩,⟨(R u80 Z824 80),Z3616,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1509,(R u41 Z2185 41)⟩,⟨⟨Z298,Z3158,Z298,Z298⟩,⟨Z1045,Z3771,Z1045,Z1045⟩,Z1712,Z2382⟩,⟨⟨(R Z484 u9 9),(R Z3311 u124 124),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1193,Z3886,Z1193,Z1193⟩,Z1881,(R u49 Z2528 49)⟩,⟨⟨(R (R Z666 u73 73) u109 109),Z3451,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u25 Z1354 25),Z2019,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2791,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u80 Z698 80),Z3503,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u60 Z1403 60),Z2067⟩,⟨⟨(R u65 Z233 65),Z2989,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z925,Z3665,Z925,Z925⟩,Z1560,Z2267⟩,⟨⟨Z326,(R (R Z3208 u94 94) u118 118),Z326,Z326⟩,⟨Z1095,Z3827,Z1095,Z1095⟩,(R Z1760 u97 97),Z2414⟩,⟨⟨Z529,Z3339,Z529,Z529⟩,Z1241,(R Z1947 u40 40),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z2813,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z748 u16 16),Z3536,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1434,(R u41 Z2086 41)⟩,⟨⟨Z262,(R (R Z3047 u121 121) u124 124),Z262,Z262⟩,⟨Z967,Z3703,Z967,Z967⟩,Z1584,Z2333⟩,⟨⟨Z346,(R Z3234 u64 64),Z346,Z346⟩,⟨(R Z1144 u118 118),Z3857,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1799,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R Z564 u73 73),Z3390,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1277 89),(R Z1974 u118 118),(R u60 Z2642 60)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z2833,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u80 Z812 80),Z3575,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u25 Z1466 25),(R u105 Z2147 105)⟩,⟨⟨Z285,Z3109,Z285,Z285⟩,⟨(R Z1011 u24 24),Z3755,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1607,Z2368⟩,⟨⟨(R Z402 u68 68),Z3262,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1175,Z3873,Z1175,Z1175⟩,Z1855,(R u49 Z2495 49)⟩,⟨⟨Z622,Z3428,Z622,Z622⟩,(R u89 Z1318 89),(R Z2002 u40 40),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z2875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z828 80),Z3620,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1513,(R u105 Z2198 105)⟩,⟨⟨Z303,Z3167,Z303,Z303⟩,⟨Z1058,Z3778,Z1058,Z1058⟩,Z1727,Z2387⟩,⟨⟨Z499,Z3317,Z499,Z499⟩,⟨Z1198,Z3898,Z1198,Z1198⟩,(R Z1897 u33 33),(R u49 Z2532 49)⟩,⟨⟨Z671,Z3456,Z671,Z671⟩,Z1366,Z2024,Z2745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2750,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z681,Z3464,Z681,Z681⟩,(R u89 Z1378 89),Z2029⟩,⟨⟨(R u1 Z207 1),(R (R Z2889 u116 116) u118 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z896,Z3639,Z896,Z896⟩,Z1518,(R u105 Z2209 105)⟩,⟨⟨Z308,Z3178,Z308,Z308⟩,⟨Z1070,Z3809,Z1070,Z1070⟩,(R Z1736 u33 33),Z2392⟩,⟨⟨(R Z507 u73 73),Z3322,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1230,Z3907,Z1230,Z1230⟩,(R (R Z1918 u97 97) u109 109),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2796,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z735,Z3514,Z735,Z735⟩,(R u60 Z1409 60),Z2072⟩,⟨⟨Z247,Z2999,Z247,Z247⟩,⟨(R Z932 u81 81),Z3675,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1568,(R u41 Z2283 41)⟩,⟨⟨Z332,Z3223,Z332,Z332⟩,⟨(R Z1116 u24 24),Z3832,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1770,Z2425⟩,⟨⟨(R Z538 u9 9),Z3361,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1246,Z1954,(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2819,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u80 Z759 80),Z3543,(R u80 Z759 80),(R u80 Z759 80)⟩,(R Z1446 u124 124),Z2117⟩,⟨⟨Z267,(R u60 Z3061 60),Z267,Z267⟩,⟨Z972,Z3713,Z972,Z972⟩,Z1589,Z2341⟩,⟨⟨Z351,Z3240,Z351,Z351⟩,⟨Z1162,Z3862,Z1162,Z1162⟩,Z1810,(R u80 Z2470 80)⟩,⟨⟨(R u4 Z579 4),Z3397,(R u4 Z579 4),(R u4 Z579 4)⟩,(R u25 Z1291 25),Z1990,(R u60 Z2648 60)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z2838,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u80 Z817 80),Z3608,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u89 Z1491 89),(R u105 Z2153 105)⟩,⟨⟨Z290,(R Z3131 u57 57),Z290,Z290⟩,⟨(R Z1036 u68 68),Z3761,(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2373⟩,⟨⟨Z475,Z3298,Z475,Z475⟩,⟨Z1185,Z3879,Z1185,Z1185⟩,(R (R Z1870 u68 68) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R Z639 u9 9),Z3439,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1341,Z2007,(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2754,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z691,Z3489,Z691,Z691⟩,(R u89 Z1382 89),Z2060⟩,⟨⟨Z218,(R u60 Z2957 60),Z218,Z218⟩,⟨(R Z907 u17 17),Z3649,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1525,Z2221⟩,⟨⟨Z315,(R Z3182 u64 64),Z315,Z315⟩,⟨Z1077,Z3820,Z1077,Z1077⟩,Z1751,Z2399⟩,⟨⟨Z512,Z3326,Z512,Z512⟩,⟨Z1234,Z3911,Z1234,Z1234⟩,Z1933,(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z741,Z3524,Z741,Z741⟩,(R u60 Z1413 60),Z2076⟩,⟨⟨Z255,(R u60 Z3007 60),Z255,Z255⟩,⟨Z941,Z3683,Z941,Z941⟩,Z1572,(R u41 Z2293 41)⟩,⟨⟨Z336,Z3227,Z336,Z336⟩,⟨Z1120,Z3849,Z1120,Z1120⟩,Z1784,(R Z2430 u109 109)⟩,⟨⟨Z546,Z3372,Z546,Z546⟩,Z1252,Z1961,Z2634⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z805 80),Z3559,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u25 Z1453 25),(R u41 Z2125 41)⟩,⟨⟨Z275,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z275,Z275⟩,⟨(R Z984 u81 81),Z3722,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1596,Z2345⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3251,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1168,Z3866,Z1168,Z1168⟩,Z1818,(R u80 Z2476 80)⟩,⟨⟨(R u80 Z603 80),Z3415,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u25 Z1295 25),Z1994,(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R Z2861 u40 40) u64 64),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u80 Z821 80),Z3613,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1503,(R u41 Z2182 41)⟩,⟨⟨Z294,Z3146,Z294,Z294⟩,⟨(R (R Z1041 u68 68) u116 116),Z3765,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,(R u80 Z1651 80),(R Z2377 u109 109)⟩,⟨⟨(R Z480 u9 9),Z3305,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1190,Z3883,Z1190,Z1190⟩,Z1875,(R u49 Z2525 49)⟩,⟨⟨Z647,Z3446,Z647,Z647⟩,(R u25 Z1345 25),Z2016,(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z2787,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z695 u16 16),Z3496,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1399,Z2064⟩,⟨⟨(R u65 Z227 65),(R u60 Z2962 60),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z922,Z3658,Z922,Z922⟩,Z1557,Z2260⟩,⟨⟨Z319,Z3190,Z319,Z319⟩,⟨Z1084,Z3824,Z1084,Z1084⟩,Z1755,Z2403⟩,⟨⟨Z520,Z3333,Z520,Z520⟩,Z1238,Z1944,(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z2807,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z745 u16 16),Z3531,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1428,Z2081⟩,⟨⟨Z259,Z3042,Z259,Z259⟩,⟨Z955,Z3697,Z955,Z955⟩,Z1581,Z2329⟩,⟨⟨Z343,Z3231,Z343,Z343⟩,⟨Z1127,Z3854,Z1127,Z1127⟩,Z1796,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨(R Z559 u73 73),Z3384,(R Z559 u73 73),(R Z559 u73 73)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R Z1971 u118 118),(R u60 Z2639 60)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z2830,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u80 Z809 80),Z3566,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u25 Z1460 25),(R u105 Z2144 105)⟩,⟨⟨Z282,Z3105,Z282,Z282⟩,⟨Z989,Z3738,Z989,Z989⟩,Z1600,Z2349⟩,⟨⟨(R u80 Z393 80),Z3259,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1172 u24 24),Z3870,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1845,Z2482⟩,⟨⟨Z618,Z3424,Z618,Z618⟩,Z1314,(R Z1999 u40 40),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u4 Z165 4),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u80 Z825 80),Z3617,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1510,(R u41 Z2186 41)⟩,⟨⟨Z299,Z3163,Z299,Z299⟩,⟨Z1046,Z3773,Z1046,Z1046⟩,Z1723,Z2384⟩,⟨⟨Z496,(R Z3313 u124 124),Z496,Z496⟩,⟨Z1195,Z3893,Z1195,Z1195⟩,Z1886,(R u49 Z2529 49)⟩,⟨⟨(R (R Z667 u73 73) u109 109),Z3452,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u25 Z1355 25),Z2020,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2792,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z699 80),Z3505,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u60 Z1404 60),Z2068⟩,⟨⟨(R u65 Z237 65),Z2990,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z926,Z3666,Z926,Z926⟩,Z1561,(R Z2272 u124 124)⟩,⟨⟨Z328,(R (R Z3209 u94 94) u118 118),Z328,Z328⟩,⟨Z1103,Z3828,Z1103,Z1103⟩,(R Z1761 u97 97),Z2415⟩,⟨⟨Z530,Z3341,Z530,Z530⟩,Z1242,(R Z1948 u40 40),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2815,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z749 u16 16),Z3538,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1437,(R u41 Z2090 41)⟩,⟨⟨Z263,(R (R Z3048 u121 121) u124 124),Z263,Z263⟩,⟨Z968,Z3704,Z968,Z968⟩,Z1585,Z2337⟩,⟨⟨Z347,(R Z3235 u64 64),Z347,Z347⟩,⟨(R (R Z1145 u94 94) u118 118),Z3858,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,Z1800,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨Z565,Z3392,Z565,Z565⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1975 u118 118),(R u60 Z2643 60)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z2834,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u80 Z813 80),Z3578,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u89 Z1484 89),(R u105 Z2148 105)⟩,⟨⟨Z286,Z3113,Z286,Z286⟩,⟨Z1016,Z3756,Z1016,Z1016⟩,(R (R Z1627 u16 16) u24 24),Z2369⟩,⟨⟨Z459,Z3263,Z459,Z459⟩,⟨Z1176,Z3874,Z1176,Z1176⟩,(R Z1865 u116 116),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z627,Z3430,Z627,Z627⟩,(R u89 Z1322 89),Z2003,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z829 80),Z3632,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1514,(R u105 Z2199 105)⟩,⟨⟨Z304,Z3168,Z304,Z304⟩,⟨(R Z1063 u17 17),Z3780,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1730,Z2388⟩,⟨⟨Z501,Z3318,Z501,Z501⟩,⟨Z1199,Z3901,Z1199,Z1199⟩,Z1900,Z2548⟩,⟨⟨Z676,Z3458,Z676,Z676⟩,(R u89 Z1368 89),Z2025,Z2746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2751,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z688,Z3465,Z688,Z688⟩,(R u89 Z1379 89),Z2057⟩,⟨⟨(R u1 Z211 1),(R Z2890 u118 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z902,Z3641,Z902,Z902⟩,Z1519,(R u105 Z2210 105)⟩,⟨⟨Z309,(R Z3179 u64 64),Z309,Z309⟩,⟨Z1071,Z3810,Z1071,Z1071⟩,(R Z1737 u33 33),Z2396⟩,⟨⟨(R Z508 u73 73),Z3323,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1231,Z3908,Z1231,Z1231⟩,(R (R Z1922 u97 97) u109 109),Z2575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z736,Z3515,Z736,Z736⟩,(R u60 Z1410 60),Z2073⟩,⟨⟨Z249,(R u60 Z3004 60),Z249,Z249⟩,⟨(R Z933 u81 81),Z3677,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1569,(R u41 Z2287 41)⟩,⟨⟨Z333,Z3224,Z333,Z333⟩,⟨(R Z1117 u24 24),Z3842,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1771,Z2426⟩,⟨⟨Z543,Z3363,Z543,Z543⟩,Z1247,Z1955,(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u80 Z760 80),Z3553,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1447,(R u41 Z2122 41)⟩,⟨⟨Z268,(R u60 Z3067 60),Z268,Z268⟩,⟨Z979,Z3715,Z979,Z979⟩,Z1593,Z2342⟩,⟨⟨Z352,Z3241,Z352,Z352⟩,⟨Z1163,Z3863,Z1163,Z1163⟩,(R Z1814 u97 97),(R u80 Z2471 80)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3399,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u25 Z1292 25),Z1991,Z2651⟩⟩,⟨⟨⟨(R u4 Z156 4),Z2839,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u80 Z818 80),Z3609,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u89 Z1492 89),Z2169⟩,⟨⟨Z291,Z3133,Z291,Z291⟩,⟨(R (R Z1038 u68 68) u116 116),Z3762,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2374⟩,⟨⟨Z476,Z3299,Z476,Z476⟩,⟨Z1186,Z3880,Z1186,Z1186⟩,Z1871,Z2522⟩,⟨⟨(R Z643 u9 9),Z3441,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1342 25),Z2009,(R u113 Z2724 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2755,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z692 u16 16),Z3491,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u89 Z1383 89),Z2061⟩,⟨⟨(R u65 Z221 65),(R u60 Z2958 60),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z908 u17 17),Z3651,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1553,Z2254⟩,⟨⟨Z316,(R Z3184 u64 64),Z316,Z316⟩,⟨Z1078,Z3821,Z1078,Z1078⟩,Z1752,Z2400⟩,⟨⟨Z517,Z3327,Z517,Z517⟩,⟨Z1235,Z3915,Z1235,Z1235⟩,Z1934,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2804,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z742,Z3525,Z742,Z742⟩,(R u60 Z1414 60),Z2077⟩,⟨⟨Z256,(R u60 Z3009 60),Z256,Z256⟩,⟨Z942,Z3684,Z942,Z942⟩,Z1573,(R u41 Z2294 41)⟩,⟨⟨Z340,Z3228,Z340,Z340⟩,⟨(R Z1121 u24 24),Z3850,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1788 u33 33),(R Z2431 u109 109)⟩,⟨⟨Z548,Z3375,Z548,Z548⟩,(R u25 Z1256 25),Z1963,Z2635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z806 80),Z3560,(R u80 Z806 80),(R u80 Z806 80)⟩,(R u25 Z1454 25),(R u41 Z2126 41)⟩,⟨⟨Z276,(R u60 (R Z3076 u44 44) 60),Z276,Z276⟩,⟨(R Z985 u81 81),Z3724,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1597,Z2346⟩,⟨⟨(R u80 Z381 80),Z3252,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1169 u24 24),Z3867,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u4 Z1828 4),(R u80 Z2477 80)⟩,⟨⟨(R u80 Z604 80),Z3417,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u25 Z1296 25),Z1995,(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z2862 u24 24) u64 64),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u80 Z822 80),Z3614,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1504,(R u41 Z2183 41)⟩,⟨⟨Z295,(R (R Z3156 u109 109) u121 121),Z295,Z295⟩,⟨Z1042,Z3767,Z1042,Z1042⟩,(R u80 Z1652 80),(R Z2378 u109 109)⟩,⟨⟨(R Z481 u9 9),Z3306,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1191,Z3884,Z1191,Z1191⟩,Z1879,(R u49 Z2526 49)⟩,⟨⟨Z652,Z3447,Z652,Z652⟩,(R u25 Z1352 25),Z2017,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z2789,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z696,Z3498,Z696,Z696⟩,Z1400,Z2065⟩,⟨⟨(R u65 Z231 65),Z2965,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z923,Z3660,Z923,Z923⟩,Z1558,Z2262⟩,⟨⟨Z320,(R (R Z3206 u94 94) u118 118),Z320,Z320⟩,⟨(R Z1093 u81 81),Z3825,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1756,Z2408⟩,⟨⟨Z521,Z3335,Z521,Z521⟩,Z1239,(R Z1945 u40 40),(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2808,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z746 u16 16),Z3533,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1431,Z2082⟩,⟨⟨Z260,Z3043,Z260,Z260⟩,⟨(R Z960 u17 17),Z3699,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1582,Z2331⟩,⟨⟨Z344,(R Z3232 u64 64),Z344,Z344⟩,⟨(R Z1142 u94 94),Z3855,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1797,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z561 u73 73),Z3385,(R Z561 u73 73),(R Z561 u73 73)⟩,(R u89 Z1272 89),Z1972,Z2640⟩⟩,⟨⟨⟨(R u4 Z147 4),Z2831,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u80 Z810 80),Z3570,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u25 Z1464 25),(R u105 Z2145 105)⟩,⟨⟨Z283,Z3107,Z283,Z283⟩,⟨(R u4 Z999 4),Z3752,(R u4 Z999 4),(R u4 Z999 4)⟩,Z1602,Z2366⟩,⟨⟨(R u80 Z394 80),Z3260,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1173 u24 24),Z3871,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1846,(R u49 Z2490 49)⟩,⟨⟨Z620,Z3425,Z620,Z620⟩,(R u89 Z1316 89),(R Z2000 u40 40),(R u49 Z2694 49)⟩⟩,⟨⟨⟨Z194,(R (R (R Z2866 u24 24) u40 40) u64 64),Z194,Z194⟩,⟨(R u80 Z826 80),Z3618,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1511,(R Z2195 u44 44)⟩,⟨⟨Z300,Z3164,Z300,Z300⟩,⟨Z1056,Z3774,Z1056,Z1056⟩,Z1724,Z2385⟩,⟨⟨Z497,(R Z3315 u124 124),Z497,Z497⟩,⟨Z1196,Z3896,Z1196,Z1196⟩,(R Z1894 u33 33),(R u49 Z2530 49)⟩,⟨⟨(R (R Z669 u73 73) u109 109),Z3454,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1356 25),Z2021,Z2743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z712 80),Z3506,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1405,Z2069⟩,⟨⟨(R u65 Z238 65),Z2991,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z927,Z3668,Z927,Z927⟩,Z1562,(R u41 Z2277 41)⟩,⟨⟨Z329,(R (R Z3210 u94 94) u118 118),Z329,Z329⟩,⟨Z1105,Z3829,Z1105,Z1105⟩,(R Z1762 u97 97),Z2416⟩,⟨⟨Z531,Z3351,Z531,Z531⟩,Z1243,Z1949,(R u113 Z2613 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u80 Z752 80),Z3539,(R u80 Z752 80),(R u80 Z752 80)⟩,(R Z1442 u124 124),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z264,(R (R Z3049 u121 121) u124 124),Z264,Z264⟩,⟨Z969,Z3706,Z969,Z969⟩,Z1586,Z2338⟩,⟨⟨Z348,(R Z3236 u64 64),Z348,Z348⟩,⟨(R (R Z1146 u94 94) u118 118),Z3859,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,Z1801,(R u80 Z2465 80)⟩,⟨⟨(R u4 Z567 4),Z3393,(R u4 Z567 4),(R u4 Z567 4)⟩,Z1288,(R Z1976 u118 118),(R u60 Z2645 60)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z2835,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u80 Z814 80),Z3579,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u89 Z1485 89),(R u105 Z2149 105)⟩,⟨⟨Z287,Z3119,Z287,Z287⟩,⟨Z1017,Z3758,Z1017,Z1017⟩,(R (R Z1628 u24 24) u64 64),Z2370⟩,⟨⟨Z470,Z3292,Z470,Z470⟩,⟨Z1177,Z3875,Z1177,Z1177⟩,(R (R Z1867 u68 68) u116 116),(R u113 Z2506 113)⟩,⟨⟨Z628,Z3433,Z628,Z628⟩,(R u89 Z1323 89),Z2004,Z2705⟩⟩,⟨⟨⟨(R u1 Z201 1),Z2886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z883,Z3633,Z883,Z883⟩,Z1515,(R u105 Z2200 105)⟩,⟨⟨Z305,Z3175,Z305,Z305⟩,⟨(R Z1064 u17 17),Z3793,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1731,Z2389⟩,⟨⟨Z502,Z3319,Z502,Z502⟩,⟨Z1200,Z3902,Z1200,Z1200⟩,Z1901,(R u113 Z2556 113)⟩,⟨⟨Z677,Z3460,Z677,Z677⟩,(R u89 Z1369 89),Z2026,Z2747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)
