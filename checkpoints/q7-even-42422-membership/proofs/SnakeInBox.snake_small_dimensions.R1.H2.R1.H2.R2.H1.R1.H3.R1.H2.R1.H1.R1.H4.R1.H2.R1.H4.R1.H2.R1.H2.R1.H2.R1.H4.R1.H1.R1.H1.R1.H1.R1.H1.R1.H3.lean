import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s650782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298154428528259072156) (lf 57349) (lf 57349)) (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (lf 483381) (lf 119310502125765)) (node (node (lf 22541666230281) (lf 63778452963364) (lf 22541666230281) (lf 22541666230281)) (node (lf 121506572230805) (lf 3195219) (lf 121506572230805) (lf 121506572230805)) (lf 35737953443865) (lf 8117504253868195217548)) (node (node (lf 42334217805837) (lf 131407344877742) (lf 42334217805837) (lf 42334217805837)) (lf 30239321546759) (lf 95507501207548606221221916) (lf 14832804037)) (node (node (lf 7600842271574514024582) (lf 138555311341754) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 33538124898341) (lf 106115557171377) (lf 9150593986187843240136))) (node (node (node (lf 2483200005) (lf 52232641437727) (lf 2483200005) (lf 2483200005)) (node (lf 101715094462601) (lf 3309861) (lf 101715094462601) (lf 101715094462601)) (lf 7852171301) (lf 58829979623499)) (node (node (lf 92919001325701) (lf 15503794345) (lf 92919001325701) (lf 92919001325701)) (node (lf 52228882915343) (lf 3342687) (lf 52228882915343) (lf 52228882915343)) (lf 136901614280873) (lf 131406606491847)) (node (node (lf 95118293049477) (lf 138555110105300) (lf 95118293049477) (lf 95118293049477)) (lf 1035927981531652230) (lf 139100905971885) (lf 7986667543)) (node (node (lf 114910844559501) (lf 17249050813) (lf 114910844559501) (lf 114910844559501)) (lf 11611185293) (lf 55530236715013) (lf 14967087323))) (node (node (node (lf 1543577607) (lf 1843297) (lf 1543577607) (lf 1543577607)) (node (lf 10404368998033204142090) (lf 3309875) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 3825655847) (lf 120410416439435)) (node (node (lf 2885804043) (lf 1925323) (lf 2885804043) (lf 2885804043)) (node (lf 122608365592731) (lf 3309943) (lf 122608365592731) (lf 122608365592731)) (lf 3959775259) (lf 114912724066449)) (node (node (lf 43431850270727) (lf 66528440393785) (lf 43431850270727) (lf 43431850270727)) (lf 12416524455) (lf 34638576082975) (lf 66526426882121)) (node (node (lf 86321931657349) (lf 141304224751809) (lf 86321931657349) (lf 86321931657349)) (lf 105015240155303) (lf 47834058006599) (lf 51133398229021))) (node (node (node (lf 11208417415) (lf 141302345441489) (lf 11208417415) (lf 11208417415)) (node (lf 15944730714125) (lf 3260741) (lf 15944730714125) (lf 15944730714125)) (lf 12282290327) (lf 50582702817292)) (node (node (lf 1155085) (lf 7449960495) (lf 1155085) (lf 1155085)) (node (lf 29140078338053) (lf 1425454) (lf 29140078338053) (lf 29140078338053)) (lf 35738222026797) (lf 1744981)) (node (node (lf 96216999387275) (lf 17249018041) (lf 96216999387275) (lf 96216999387275)) (lf 10994736874783114616842) (lf 864796144299262110) (lf 123709622509769)) (node (node (lf 47830836387863) (lf 3326211) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 127008023060679) (lf 139103053766861)))) (node (node (node (node (lf 1106053) (lf 6510338139) (lf 1106053) (lf 1106053)) (node (lf 48932092846103) (lf 3227927) (lf 48932092846103) (lf 48932092846103)) (lf 1532085) (lf 114912455614601)) (node (node (lf 79790579942186610048679940) (lf 7986798631) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103914386137229) (lf 3342675) (lf 103914386137229) (lf 103914386137229)) (lf 94300641436780481776877592) (lf 52232104501263)) (node (node (lf 86321394720907) (lf 68727597867061) (lf 86321394720907) (lf 86321394720907)) (lf 56628003266567) (lf 106115557187741) (lf 16443416725)) (node (node (lf 9346788458504) (lf 68727732084797) (lf 9346788458504) (lf 9346788458504)) (lf 270240719472721932) (lf 869299194305118384) (lf 1794139))) (node (node (node (lf 10000343173) (lf 123710025195727) (lf 10000343173) (lf 10000343173)) (node (lf 119309428007061) (lf 3227943) (lf 119309428007061) (lf 119309428007061)) (lf 12416622757) (lf 58829174300683)) (node (node (lf 110511187435657) (lf 15436677288) (lf 110511187435657) (lf 110511187435657)) (node (lf 52231030431759) (lf 3260771) (lf 52231030431759) (lf 52231030431759)) (lf 136902151184537) (lf 8191291231262545068174)) (node (node (lf 6346382602072256233604) (lf 8121147495) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 31338833174537) (lf 9298023808194401697948) (lf 16577667287)) (node (node (lf 7674638247921714299016) (lf 9445872513900345000124) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 25841409253391) (lf 55531042021381) (lf 14967070923))) (node (node (node (lf 2617368583) (lf 53332622934104) (lf 2617368583) (lf 2617368583)) (node (lf 102815008792731) (lf 3277113) (lf 102815008792731) (lf 102815008792731)) (lf 4228309015) (lf 1053962173263995018)) (node (node (lf 5033517067) (lf 16040943787) (lf 5033517067) (lf 5033517067)) (node (lf 855771350710796430) (lf 3195259) (lf 855771350710796430) (lf 855771350710796430)) (lf 12819341499) (lf 941365585509941392)) (node (node (lf 25840603750411) (lf 66528373276728) (lf 25840603750411) (lf 25840603750411)) (lf 12416589993) (lf 4228309039) (lf 66526963769429)) (node (node (lf 117108257235077) (lf 141304157634752) (lf 117108257235077) (lf 117108257235077)) (lf 131403519221903) (lf 47833655336967) (lf 53332555767837))) (node (node (node (lf 13745036271623) (lf 1153045214564942032) (lf 13745036271623) (lf 13745036271623)) (node (lf 33537050976269) (lf 3211591) (lf 33537050976269) (lf 33537050976269)) (lf 35737953558569) (lf 13758980293)) (node (node (lf 24740957888523) (lf 909391) (lf 24740957888523) (lf 24740957888523)) (node (lf 10773348927599370608644) (lf 1687630) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 68723570860077) (lf 5973385237)) (node (node (lf 113809185431687) (lf 8389615707) (lf 113809185431687) (lf 113809185431687)) (lf 96218878664843) (lf 35738356260921) (lf 119311441666201)) (node (node (lf 87421443301511) (lf 3260681) (lf 87421443301511) (lf 87421443301511)) (lf 97318524493969) (lf 127007486173319) (lf 139103322218709)))) (node (node (node (node (lf 1089541) (lf 53332690001951) (lf 1089541) (lf 1089541)) (node (lf 396330512580509704) (lf 3162395) (lf 396330512580509704) (lf 396330512580509704)) (lf 4094107701) (lf 13490495625)) (node (node (lf 92918464454791) (lf 2023655) (lf 92918464454791) (lf 92918464454791)) (node (lf 990878240020267148) (lf 3293529) (lf 990878240020267148) (lf 990878240020267148)) (lf 136902151184567) (lf 495447641359466510)) (node (node (lf 112710479093899) (lf 68727329300533) (lf 112710479093899) (lf 112710479093899)) (lf 100617059377319) (lf 139100906021021) (lf 5973401671)) (node (node (lf 1140949000) (lf 68727664967740) (lf 1140949000) (lf 1140949000)) (lf 32988369027084) (lf 1153027620231119024) (lf 6241869851))) (node (node (node (lf 11074117765) (lf 123710025097375) (lf 11074117765) (lf 11074117765)) (node (lf 972878684850667656) (lf 3244331) (lf 972878684850667656) (lf 972878684850667656)) (lf 12685058197) (lf 12175328519691929477130)) (node (node (lf 7379454313395251101828) (lf 7449960523) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 423372451913875470) (lf 3178869) (lf 423372451913875470) (lf 423372451913875470)) (lf 1531963) (lf 8781650092016033906830)) (node (node (lf 7527046286980775231620) (lf 7986798647) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 22542538801160) (lf 35738356244511) (lf 14967038103)) (node (node (lf 1220629) (lf 7986733119) (lf 1220629) (lf 1220629)) (lf 61026049777679) (lf 112713432342661) (lf 14698504347))) (node (node (node (lf 4765048839) (lf 123710025212113) (lf 4765048839) (lf 4765048839)) (node (lf 120409073885339) (lf 3244349) (lf 120409073885339) (lf 120409073885339)) (lf 7986405399) (lf 42336231399437)) (node (node (lf 13624254603) (lf 15772262573) (lf 13624254603) (lf 13624254603)) (node (lf 999903581552427150) (lf 3309947) (lf 999903581552427150) (lf 999903581552427150)) (lf 12819325099) (lf 712789)) (node (node (lf 43432789794823) (lf 141303956299993) (lf 43432789794823) (lf 43432789794823)) (lf 32438747504683) (lf 106115691405487) (lf 66526426865689)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (lf 105015105872015) (lf 56630687883271) (lf 68725718556749))) (node (node (node (lf 40133852209159) (lf 876645) (lf 40133852209159) (lf 40133852209159)) (node (lf 270231922305826828) (lf 3342663) (lf 270231922305826828) (lf 270231922305826828)) (lf 66524279136297) (lf 13758980237)) (node (node (lf 24740152582149) (lf 61030076637231) (lf 24740152582149) (lf 24740152582149)) (lf 98967590600869) (lf 68723839311925) (lf 7852433477)) (node (node (lf 96217938911371) (lf 8255266907) (lf 96217938911371) (lf 96217938911371)) (lf 102816082649227) (lf 4362584124) (lf 123709622493337)) (node (node (lf 118207768879239) (lf 3260685) (lf 118207768879239) (lf 118207768879239)) (lf 106114751766673) (lf 1646665) (lf 139103322218653)))) (node (node (node (node (lf 4630585349) (lf 6376087631) (lf 4630585349) (lf 4630585349)) (node (lf 396347555212066824) (lf 3326235) (lf 396347555212066824) (lf 396347555212066824)) (lf 4094074917) (lf 1663051)) (node (node (lf 110512261111943) (lf 16040911047) (lf 110512261111943) (lf 110512261111943)) (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 122609573945487)) (node (node (lf 112709673787525) (lf 13724936101521842143284) (lf 112709673787525) (lf 112709673787525)) (lf 127005875314855) (lf 106115557073053) (lf 7986733143)) (node (node (lf 114908697059465) (lf 17249050875) (lf 114908697059465) (lf 114908697059465)) (lf 11879686309) (lf 55530505183301) (lf 8255135819))) (node (node (node (lf 13221798021) (lf 1008928926708973726) (lf 13221798021) (lf 13221798021)) (node (lf 32437673631771) (lf 3162419) (lf 32437673631771) (lf 32437673631771)) (lf 16443154581) (lf 113813212455051)) (node (node (lf 1812045835) (lf 7181262891) (lf 1812045835) (lf 1812045835)) (node (lf 105014032031895) (lf 3342709) (lf 105014032031895) (lf 105014032031895)) (lf 8254890043) (lf 123709085573321)) (node (node (lf 25839664226315) (lf 136905775308983) (lf 25839664226315) (lf 25839664226315)) (lf 11342766245) (lf 4362592311) (lf 1777753)) (node (node (lf 46732801122309) (lf 67077592039486) (lf 46732801122309) (lf 46732801122309)) (lf 495430047025676302) (lf 112163609419908) (lf 53332555817037))) (node (node (node (lf 13355786375) (lf 141302345490641) (lf 13355786375) (lf 13355786375)) (node (lf 981871590655615114) (lf 3350935) (lf 981871590655615114) (lf 981871590655615114)) (lf 12416639127) (lf 414373501882368012)) (node (node (lf 11476885643) (lf 15705145516) (lf 11476885643) (lf 11476885643)) (node (lf 55528357437477) (lf 1277980) (lf 55528357437477) (lf 55528357437477)) (lf 16845856939) (lf 1761493)) (node (node (lf 81605370651179753903570950) (lf 16712114393) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 58826892337163) (lf 106115691307167) (lf 66526426767385)) (node (node (lf 954862087519248516) (lf 3260675) (lf 954862087519248516) (lf 954862087519248516)) (lf 8781442908838841073806) (lf 12027736550504854511622) (lf 105181121517887267174711324))) (node (node (node (lf 40133315338245) (lf 1917158) (lf 40133315338245) (lf 40133315338245)) (node (lf 3394471141484863324172) (lf 3260747) (lf 3394471141484863324172) (lf 3394471141484863324172)) (lf 66524816023605) (lf 14832738501)) (node (node (lf 42334217707533) (lf 7449731119) (lf 42334217707533) (lf 42334217707533)) (lf 1368103) (lf 33538661785629) (lf 14832836821)) (node (node (lf 113810124955783) (lf 139105067163867) (lf 113810124955783) (lf 113810124955783)) (lf 1053937981860438154) (lf 141300197744829) (lf 136904298930377)) (node (node (lf 118209782210711) (lf 3293455) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912544912) (lf 48383411142724) (lf 139103053652125))))) (node (node (node (node (node (lf 90117) (lf 9298167940976408625308) (lf 90117) (lf 90117)) (node (lf 48929945346069) (lf 3293461) (lf 48929945346069) (lf 48929945346069)) (lf 483383) (lf 13490512069)) (node (node (lf 40133852274697) (lf 1892455) (lf 40133852274697) (lf 40133852274697)) (node (lf 103914386186381) (lf 3227987) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023593) (lf 1695823)) (node (node (lf 80999653353768227677749252) (lf 2007157) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 56628540153895) (lf 95509714830349899919687708) (lf 16443482325)) (node (node (lf 1187857) (lf 138004414546106) (lf 1187857) (lf 1187857)) (lf 24741897609229) (lf 141300197728441) (lf 8265118743802991411352))) (node (node (node (lf 4630683653) (lf 6376054815) (lf 4630683653) (lf 4630683653)) (node (lf 119307280507017) (lf 3326245) (lf 119307280507017) (lf 119307280507017)) (lf 7852171285) (lf 50032947060747)) (node (node (lf 110511187370117) (lf 16711753897) (lf 110511187370117) (lf 110511187370117)) (node (lf 52231030431771) (lf 3162467) (lf 52231030431771) (lf 52231030431771)) (lf 136901614280857) (lf 122609439662223)) (node (node (lf 112710479093893) (lf 136355885252788) (lf 112710479093893) (lf 112710479093893)) (lf 1384489) (lf 139100905971869) (lf 4353854988144777674774)) (node (node (lf 114910844559497) (lf 16980549853) (lf 114910844559497) (lf 114910844559497)) (lf 6936768500368374268044) (lf 55531042086981) (lf 14832853195))) (node (node (node (lf 2617319431) (lf 53332690051161) (lf 2617319431) (lf 2617319431)) (node (lf 10404369013426366930954) (lf 3326259) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 3825655831) (lf 129206509461643)) (node (node (lf 5033287691) (lf 1925291) (lf 5033287691) (lf 5033287691)) (node (lf 105014031999119) (lf 3342711) (lf 105014031999119) (lf 105014031999119)) (lf 8254873643) (lf 123709085556881)) (node (node (lf 25840603766799) (lf 66528440164409) (lf 25840603766799) (lf 25840603766799)) (lf 97318121808009) (lf 4228341807) (lf 48934106505241)) (node (node (lf 99516339658901) (lf 141304224555201) (lf 99516339658901) (lf 99516339658901)) (lf 97318524477583) (lf 56630151028807) (lf 68725718605853))) (node (node (node (lf 13355901063) (lf 9445746397716005191888) (lf 13355901063) (lf 13355901063)) (node (lf 33537051025421) (lf 3293509) (lf 33537051025421) (lf 33537051025421)) (lf 16577388695) (lf 114912724082885)) (node (node (lf 15944059559947) (lf 909415) (lf 15944059559947) (lf 15944059559947)) (node (lf 55528894341157) (lf 1572928) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026781) (lf 6241853525)) (node (node (lf 113809185431691) (lf 9445854497302812229816) (lf 113809185431691) (lf 113809185431691)) (lf 10994736881380184383498) (lf 864796144030826654) (lf 136904298930391)) (node (node (lf 10256632915856673923078) (lf 3350935) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 106114751783085) (lf 118210990497927) (lf 121510733389981)))) (node (node (node (node (lf 1138821) (lf 53332690034719) (lf 1138821) (lf 1138821)) (node (lf 31337759285257) (lf 3277079) (lf 31337759285257) (lf 31337759285257)) (lf 1532087) (lf 14564270279)) (node (node (lf 79791760533807327459983364) (lf 6912794663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 121506572181645) (lf 3178841) (lf 121506572181645) (lf 121506572181645)) (lf 94300641405253634983526424) (lf 495447641359466566)) (node (node (lf 95117487743115) (lf 66528306045013) (lf 95117487743115) (lf 95117487743115)) (lf 56628540137479) (lf 139101174472891) (lf 9003002018649834291348)) (node (node (lf 9346788458504) (lf 68727731888189) (lf 9346788458504) (lf 9346788458504)) (lf 32988369076260) (lf 9445602264933595545776) (lf 6376104027))) (node (node (node (lf 11074084997) (lf 123710025195679) (lf 11074084997) (lf 11074084997)) (node (lf 828746454143238280) (lf 3260711) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622741) (lf 58829979607051)) (node (node (lf 110512261177481) (lf 16644636840) (lf 110512261177481) (lf 110512261177481)) (node (lf 279240221072211982) (lf 3309923) (lf 279240221072211982) (lf 279240221072211982)) (lf 136901614182553) (lf 8781587041621250719886)) (node (node (lf 7526974222789667537028) (lf 8121147479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 31338833158153) (lf 9298010295745849426076) (lf 14564384919)) (node (node (lf 936845489248256140) (lf 8255365215) (lf 936845489248256140) (lf 936845489248256140)) (lf 34637770743823) (lf 11953940565910847266820) (lf 16846151899))) (node (node (node (lf 4764852231) (lf 6510329948) (lf 4764852231) (lf 4764852231)) (node (lf 120407194837147) (lf 3309881) (lf 120407194837147) (lf 120407194837147)) (lf 7986470967) (lf 1053962173398212746)) (node (node (lf 9597722763) (lf 16846250155) (lf 9597722763) (lf 9597722763)) (node (lf 999886538786652302) (lf 3219847) (lf 999886538786652302) (lf 999886538786652302)) (lf 12685107371) (lf 1008921229322190992)) (node (node (lf 43432789794827) (lf 545000433883217976) (lf 43432789794827) (lf 43432789794827)) (lf 11879653513) (lf 4228309023) (lf 53332287332377)) (node (node (lf 117110136316053) (lf 141304157438144) (lf 117110136316053) (lf 117110136316053)) (lf 96218744414351) (lf 56630687948871) (lf 68725987057741))) (node (node (node (lf 22541129293831) (lf 1153045214564909264) (lf 22541129293831) (lf 22541129293831)) (node (lf 51129237020685) (lf 3227975) (lf 51129237020685) (lf 51129237020685)) (lf 35737953558553) (lf 112713566560397)) (node (node (lf 42333143932939) (lf 909359) (lf 42333143932939) (lf 42333143932939)) (node (lf 99517413531813) (lf 1835104) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 6241820741)) (node (node (lf 96217938927759) (lf 8389615675) (lf 96217938927759) (lf 96217938927759)) (lf 129204361732267) (lf 35738289143864) (lf 136903762043033)) (node (node (lf 100615985504407) (lf 3293449) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783057) (lf 1035945575865450695) (lf 123709890928797)))) (node (node (node (node (lf 872488965) (lf 6510338127) (lf 872488965) (lf 872488965)) (node (lf 396347555212083220) (lf 3244315) (lf 396347555212083220) (lf 396347555212083220)) (lf 3825639461) (lf 14564335817)) (node (node (lf 110510650499207) (lf 1892551) (lf 110510650499207) (lf 110510650499207)) (node (lf 990895282651873428) (lf 3342681) (lf 990895282651873428) (lf 990895282651873428)) (lf 101717107875993) (lf 495447641359433742)) (node (node (lf 112711552835723) (lf 68727329169461) (lf 112711552835723) (lf 112711552835723)) (lf 96218610196615) (lf 106115557138605) (lf 7986683991)) (node (node (lf 97316511015053) (lf 563017031415988284) (lf 97316511015053) (lf 97316511015053)) (lf 11879686315) (lf 1153027620096901296) (lf 6376087627))) (node (node (node (lf 13221601413) (lf 122610245034143) (lf 13221601413) (lf 13221601413)) (node (lf 972878684850651272) (lf 3260715) (lf 972878684850651272) (lf 972878684850651272)) (lf 16443220149) (lf 12175328519692063694858)) (node (node (lf 7379454317793297612932) (lf 7449960491) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 423372451913842702) (lf 3228021) (lf 423372451913842702) (lf 423372451913842702)) (lf 4228358203) (lf 114912858317001)) (node (node (lf 7527046286980976582788) (lf 7986667575) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 30789077352456) (lf 4362592315) (lf 14430036119)) (node (node (lf 15944596496389) (lf 67078129041502) (lf 15944596496389) (lf 15944596496389)) (lf 279249018239107086) (lf 117111478853765) (lf 16846119067))) (node (node (node (lf 9597689991) (lf 141302345490653) (lf 9597689991) (lf 9597689991)) (node (lf 102815008776331) (lf 3309885) (lf 102815008776331) (lf 102815008776331)) (lf 4353710855362368028694) (lf 51132458688525)) (node (node (lf 10403045515) (lf 16980222125) (lf 10403045515) (lf 10403045515)) (node (lf 1351717) (lf 3342715) (lf 1351717) (lf 1351717)) (lf 12819325083) (lf 745557)) (node (node (lf 43433863536647) (lf 141303956299961) (lf 43433863536647) (lf 43433863536647)) (lf 25841543503883) (lf 106115691405471) (lf 66526963769417)) (node (node (lf 117110136283269) (lf 3219847) (lf 117110136283269) (lf 117110136283269)) (lf 131404458746023) (lf 12027664488512367419398) (lf 51132995575837))) (node (node (node (lf 40134925950983) (lf 876647) (lf 40134925950983) (lf 40134925950983)) (node (lf 414347110381682700) (lf 3162443) (lf 414347110381682700) (lf 414347110381682700)) (lf 66524279136281) (lf 14832771277)) (node (node (lf 42332338626565) (lf 7449927759) (lf 42332338626565) (lf 42332338626565)) (lf 94569275629700) (lf 35738221912093) (lf 5704818709)) (node (node (lf 113810124955787) (lf 8255266875) (lf 113810124955787) (lf 113810124955787)) (lf 129205167055019) (lf 4362584120) (lf 136903762026697)) (node (node (lf 118209782161559) (lf 3326221) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 40136939708425) (lf 139103053717709)))) (node (node (node (node (lf 1409392645) (lf 52232909873183) (lf 1409392645) (lf 1409392645)) (node (lf 84122774184073) (lf 3178789) (lf 84122774184073) (lf 84122774184073)) (lf 4094074901) (lf 50033081294923)) (node (node (lf 84122371432581) (lf 16040911015) (lf 84122371432581) (lf 84122371432581)) (node (lf 17044242358287) (lf 3342685) (lf 17044242358287) (lf 17044242358287)) (lf 106115288703129) (lf 113813078204559)) (node (node (lf 95118293082253) (lf 139104933028053) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360903) (lf 139101174472877) (lf 6376054807)) (node (node (lf 114910844559503) (lf 16980599029) (lf 114910844559503) (lf 114910844559503)) (lf 12685025453) (lf 42336097181701) (lf 6107521051))) (node (node (node (lf 7231862348606289805445) (lf 1008928926708908190) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 50029859676187) (lf 3195187) (lf 50029859676187) (lf 50029859676187)) (lf 9002857885867424645268) (lf 129207314784459)) (node (node (lf 2885787659) (lf 549499634859982890) (lf 2885787659) (lf 2885787659)) (node (lf 122606218076311) (lf 3211639) (lf 122606218076311) (lf 122606218076311)) (lf 4228341803) (lf 114912858284177)) (node (node (lf 43431850270731) (lf 136356019618006) (lf 43431850270731) (lf 43431850270731)) (lf 101716705222823) (lf 35738356146207) (lf 53332287348809)) (node (node (lf 10182836931263069331460) (lf 64878568783934) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 495430047025643534) (lf 116561655931012) (lf 68725987057755))) (node (node (node (lf 10134610055) (lf 123709890961617) (lf 10134610055) (lf 10134610055)) (node (lf 981886983818403978) (lf 3178821) (lf 981886983818403978) (lf 981886983818403978)) (lf 12819292327) (lf 42336164282380)) (node (node (lf 13624369291) (lf 16913105068) (lf 13624369291) (lf 13624369291)) (node (lf 29139809902597) (lf 1294366) (lf 29139809902597) (lf 29139809902597)) (lf 16845856923) (lf 1794261)) (node (node (lf 81605370723237347941498886) (lf 16712114361) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32438747488267) (lf 105015911243935) (lf 103971162662587912732344344)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 8781505959783715651726) (lf 118211393167559) (lf 123709890977997))) (node (node (node (lf 22541666164741) (lf 7852564549) (lf 22541666164741) (lf 22541666164741)) (node (lf 414364153013239820) (lf 3293515) (lf 414364153013239820) (lf 414364153013239820)) (lf 31339638497305) (lf 121509793800333)) (node (node (lf 24740957888517) (lf 131407411798191) (lf 24740957888517) (lf 24740957888517)) (lf 30239724216359) (lf 68723570810925) (lf 14564368581)) (node (node (lf 113811198697607) (lf 139105067163835) (lf 113811198697607) (lf 113811198697607)) (lf 1053944578930204810) (lf 106115691389105) (lf 123709622395033)) (node (node (lf 963870386017198214) (lf 3326223) (lf 963870386017198214) (lf 963870386017198214)) (lf 864788446912512144) (lf 40136872591368) (lf 9298167940976811344076))))) (node (node (node (node (node (lf 90119) (lf 1826911) (lf 90119) (lf 90119)) (node (lf 31337759301641) (lf 3326229) (lf 31337759301641) (lf 31337759301641)) (lf 168229171806260) (lf 110514274869385)) (node (node (lf 40134926016521) (lf 7986864231) (lf 40134926016521) (lf 40134926016521)) (node (lf 121506572230797) (lf 3277139) (lf 121506572230797) (lf 121506572230797)) (lf 66524816023577) (lf 43435743043599)) (node (node (lf 81000833945388945089052676) (lf 68727597867109) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 56627600613383) (lf 95509714816837451367415836) (lf 14832803989)) (node (node (lf 9346855575561) (lf 2072701) (lf 9346855575561) (lf 9346855575561)) (lf 33538124898317) (lf 141300197728433) (lf 9150593986187843240088))) (node (node (node (lf 4630814725) (lf 6375989279) (lf 4630814725) (lf 4630814725)) (node (lf 119309428007063) (lf 3162407) (lf 119309428007063) (lf 119309428007063)) (lf 4279914871868140847124) (lf 58829040082955)) (node (node (lf 110512261111941) (lf 16644882632) (lf 110512261111941) (lf 110512261111941)) (node (lf 34636696838159) (lf 3195235) (lf 34636696838159) (lf 34636696838159)) (lf 106115288604825) (lf 131405532684431)) (node (node (lf 112711552835717) (lf 138554908508340) (lf 112711552835717) (lf 112711552835717)) (lf 31338833174565) (lf 139100905906333) (lf 14967054551)) (node (node (lf 792713258540826760) (lf 16980549821) (lf 792713258540826760) (lf 792713258540826760)) (lf 1433647) (lf 46734412128261) (lf 16846135515))) (node (node (node (lf 4764803079) (lf 53332622934104) (lf 4764803079) (lf 4764803079)) (node (lf 10404369013426501148682) (lf 3178809) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7986421815) (lf 1053962173398221003)) (node (node (lf 2885902347) (lf 16846282987) (lf 2885902347) (lf 2885902347)) (node (lf 122606218043535) (lf 3162491) (lf 122606218043535) (lf 122606218043535)) (lf 8254873627) (lf 123709085524113)) (node (node (lf 43432789811215) (lf 66528305946681) (lf 43432789811215) (lf 43432789811215)) (lf 11879653541) (lf 4228341791) (lf 66526426882073)) (node (node (lf 117108525703317) (lf 141303956119745) (lf 117108525703317) (lf 117108525703317)) (lf 105015240155279) (lf 43435608825863) (lf 53332555767885))) (node (node (node (lf 7305658333200028598407) (lf 1013431976714764496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 51129237069837) (lf 3342661) (lf 51129237069837) (lf 51129237069837)) (lf 9076653869361651826838) (lf 14027432139)) (node (node (lf 24740152582155) (lf 7449927759) (lf 24740152582155) (lf 24740152582155)) (node (lf 55528357404677) (lf 1638472) (lf 55528357404677) (lf 55528357404677)) (lf 68723839311931) (lf 5973385285)) (node (node (lf 87420906365063) (lf 2056315) (lf 87420906365063) (lf 87420906365063)) (lf 10994736881380318601226) (lf 860289795624386718) (lf 123709622509721)) (node (node (lf 10256777044238889312262) (lf 3178761) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 97318524526737) (lf 127007083520135) (lf 139103053766813)))) (node (node (node (node (lf 1138823) (lf 53332690001999) (lf 1138823) (lf 1138823)) (node (lf 48929945329673) (lf 3293463) (lf 48929945329673) (lf 48929945329673)) (lf 12483739828) (lf 13490512009)) (node (node (lf 79791760605869319544422404) (lf 531485236082032678) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 121508719730837) (lf 3211609) (lf 121508719730837) (lf 121508719730837)) (lf 106115288719529) (lf 423381800648753166)) (node (node (lf 112709673787531) (lf 66528306044981) (lf 112709673787531) (lf 112709673787531)) (lf 10847144912192706764806) (lf 103916399599773) (lf 1761367)) (node (node (lf 1140965388) (lf 68727329235005) (lf 1140965388) (lf 1140965388)) (lf 24741830492172) (lf 1153027620231151800) (lf 6241869899))) (node (node (node (lf 13221568645) (lf 123710025162959) (lf 13221568645) (lf 13221568645)) (node (lf 972861642219094152) (lf 3309863) (lf 972861642219094152) (lf 972861642219094152)) (lf 16443187381) (lf 12175256455500821782538)) (node (node (lf 110512261243017) (lf 1925227) (lf 110512261243017) (lf 110512261243017)) (node (lf 423355409148067854) (lf 3342691) (lf 423355409148067854) (lf 423355409148067854)) (lf 9150449853405433594024) (lf 8781650092566125297806)) (node (node (lf 7527046280383705464964) (lf 8121147447) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 252224121671548936) (lf 1564735) (lf 14967038151)) (node (node (lf 936845489248256136) (lf 8255365183) (lf 936845489248256136) (lf 936845489248256136)) (lf 61027123585067) (lf 11953940565911115702276) (lf 14967070875))) (node (node (node (lf 2617434119) (lf 6510329944) (lf 2617434119) (lf 2617434119)) (node (lf 102814874558603) (lf 3326265) (lf 102814874558603) (lf 102814874558603)) (lf 3691307031) (lf 1679437)) (node (node (lf 10403029131) (lf 16980467917) (lf 10403029131) (lf 10403029131)) (node (lf 999903581552459926) (lf 3244411) (lf 999903581552459926) (lf 999903581552459926)) (lf 12685107355) (lf 1008921229322158224)) (node (node (lf 43433863536651) (lf 66528373047352) (lf 43433863536651) (lf 43433863536651)) (lf 6789194545579406164104) (lf 4228243487) (lf 66526426865737)) (node (node (lf 99516339626117) (lf 3162371) (lf 99516339626117) (lf 99516339626117)) (lf 131404458746027) (lf 47834057990151) (lf 53332555702301))) (node (node (node (lf 40133315338247) (lf 1153045214430691536) (lf 40133315338247) (lf 40133315338247)) (node (lf 51131384569877) (lf 3260743) (lf 51131384569877) (lf 51131384569877)) (lf 66524816023607) (lf 14832738507)) (node (node (lf 42334217674763) (lf 7449731119) (lf 42334217674763) (lf 42334217674763)) (node (lf 95119098552453) (lf 2031736) (lf 95119098552453) (lf 95119098552453)) (lf 35738221977645) (lf 7852499029)) (node (node (lf 113810124972175) (lf 68727732002907) (lf 113810124972175) (lf 113810124972175)) (lf 102815948431499) (lf 35738289143864) (lf 123709622493385)) (node (node (lf 118208171548823) (lf 3178765) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 1035945575462789254) (lf 139103322218701)))) (node (node (node (node (lf 1409359877) (lf 53332689936415) (lf 1409359877) (lf 1409359877)) (node (lf 3246879172297385738248) (lf 3277083) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3825639445) (lf 14027399305)) (node (node (lf 92919001325703) (lf 1892519) (lf 92919001325703) (lf 92919001325703)) (node (lf 990895282651873420) (lf 3178845) (lf 990895282651873420) (lf 990895282651873420)) (lf 136901614297257) (lf 4058707078016750108686)) (node (node (lf 86321394720901) (lf 13724936103172250566708) (lf 86321394720901) (lf 86321394720901)) (lf 127005338443943) (lf 106115557138589) (lf 5973401623)) (node (node (lf 114908697059469) (lf 68727664771132) (lf 114908697059469) (lf 114908697059469)) (lf 103915460059301) (lf 1613893) (lf 8255168603))) (node (node (node (lf 11074183301) (lf 122609976598687) (lf 11074183301) (lf 11074183301)) (node (lf 1269787) (lf 3309867) (lf 1269787) (lf 1269787)) (lf 12148056213) (lf 120410416455883)) (node (node (lf 1138699) (lf 8255266891) (lf 1138699) (lf 1138699)) (node (lf 3468267126078467915790) (lf 3277173) (lf 3468267126078467915790) (lf 3468267126078467915790)) (lf 4094124075) (lf 123709085573325)) (node (node (lf 1171471) (lf 13798705064517816729654) (lf 1171471) (lf 1171471)) (lf 30789077336072) (lf 35738356211759) (lf 16577650839)) (node (node (lf 29139004497941) (lf 67078129041470) (lf 29139004497941) (lf 29139004497941)) (lf 495430047025676326) (lf 117111747289221) (lf 9224371956933029609626))) (node (node (node (lf 10134560903) (lf 123710025179345) (lf 10134560903) (lf 10134560903)) (node (lf 120407194820747) (lf 3211583) (lf 120407194820747) (lf 120407194820747)) (lf 12819308727) (lf 51132458639373)) (node (node (lf 11476787339) (lf 16913350860) (lf 11476787339) (lf 11476787339)) (node (lf 29140078370853) (lf 1179664) (lf 29140078370853) (lf 29140078370853)) (lf 16845889723) (lf 745559)) (node (node (lf 43433863667727) (lf 16712130777) (lf 43433863667727) (lf 43433863667727)) (lf 58827026571307) (lf 106115691372719) (lf 53332287234073)) (node (node (lf 954848893111279748) (lf 3227907) (lf 954848893111279748) (lf 954848893111279748)) (lf 7010555477762724118670) (lf 12027736546106405347334) (lf 68725718556701))) (node (node (node (lf 13745036271621) (lf 194620672491620) (lf 13745036271621) (lf 13745036271621)) (node (lf 414364153013288980) (lf 3195211) (lf 414364153013288980) (lf 414364153013288980)) (lf 35737953542185) (lf 121510062301325)) (node (node (lf 24740957921293) (lf 7449927727) (lf 24740957921293) (lf 24740957921293)) (lf 98967322140804) (lf 68723839311917) (lf 7852433429)) (node (node (lf 113811198697611) (lf 8255135803) (lf 113811198697611) (lf 113811198697611)) (lf 129204361715851) (lf 4362567736) (lf 119311307448473)) (node (node (lf 100615985488007) (lf 3211535) (lf 100615985488007) (lf 100615985488007)) (lf 864788446912544936) (lf 48933166964745) (lf 121510330736797)))) (node (node (node (node (lf 2483134469) (lf 6376087583) (lf 2483134469) (lf 2483134469)) (node (lf 101715094462613) (lf 3227941) (lf 101715094462613) (lf 101715094462613)) (lf 7852236853) (lf 58829174317131)) (node (node (lf 92918464454789) (lf 16711999689) (lf 92918464454789) (lf 92918464454789)) (node (lf 34636696870935) (lf 3244383) (lf 34636696870935) (lf 34636696870935)) (lf 136902151184565) (lf 131406606491851)) (node (node (lf 112710479126669) (lf 139104933028021) (lf 112710479126669) (lf 112710479126669)) (lf 1035923583082487942) (lf 139101174472861) (lf 7986667591)) (node (node (lf 97316510998665) (lf 17249050869) (lf 97316510998665) (lf 97316510998665)) (lf 11879686285) (lf 55531042054213) (lf 8255135771))) (node (node (node (lf 1105927) (lf 1008928926440472734) (lf 1105927) (lf 1105927)) (node (lf 50031738707979) (lf 3227955) (lf 50031738707979) (lf 50031738707979)) (lf 1499191) (lf 120410282221707)) (node (node (lf 5033271307) (lf 1958123) (lf 5033271307) (lf 5033271307)) (node (lf 105014032031887) (lf 3252619) (lf 105014032031887) (lf 105014032031887)) (lf 4228341787) (lf 123709085573265)) (node (node (lf 17043571204103) (lf 135805122822326) (lf 17043571204103) (lf 17043571204103)) (lf 97318121824393) (lf 4362592303) (lf 66526963769431)) (node (node (lf 10182981059645284720644) (lf 549504033107984446) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 4058562945234340462606) (lf 116561924366468) (lf 53332555816989))) (node (node (node (lf 11208351879) (lf 141302345474265) (lf 11208351879) (lf 11208351879)) (node (lf 981886983952621706) (lf 3195205) (lf 981886983952621706) (lf 981886983952621706)) (lf 12819292311) (lf 50582702866444)) (node (node (lf 13624500363) (lf 1957999) (lf 13624500363) (lf 13624500363)) (node (lf 55528894308389) (lf 1376296) (lf 55528894308389) (lf 55528894308389)) (lf 9224227824150619963546) (lf 1794263)) (node (node (lf 81605370723245044522893318) (lf 136905641107641) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 58827831894059) (lf 105015642808479) (lf 103972048137830297584173080)) (node (node (lf 17044108140551) (lf 3293443) (lf 17044108140551) (lf 17044108140551)) (lf 8781505959783715618958) (lf 127007486189767) (lf 139103322218715))) (node (node (node (lf 40133852209157) (lf 7852564517) (lf 40133852209157) (lf 40133852209157)) (node (lf 86322065875085) (lf 3342667) (lf 86322065875085) (lf 86322065875085)) (lf 66524279119913) (lf 13758931085)) (node (node (lf 42333143932933) (lf 131407143362735) (lf 42333143932933) (lf 42333143932933)) (lf 25841275035655) (lf 68723570810909) (lf 16443449557)) (node (node (lf 113811198828687) (lf 139105067032763) (lf 113811198828687) (lf 113811198828687)) (lf 1053944579064422538) (lf 141300197744825) (lf 136904298930329)) (node (node (lf 963870386419851398) (lf 3178773) (lf 963870386419851398) (lf 963870386419851398)) (lf 864788446778294416) (lf 48383411142664) (lf 8265136760400524181660))))) (node (node (node (node (node (lf 141837671120900) (lf 53332690034767) (lf 141837671120900) (lf 141837671120900)) (node (lf 48929945346057) (lf 3211543) (lf 48929945346057) (lf 48929945346057)) (lf 1499317) (lf 14027399367)) (node (node (lf 40134926082057) (lf 7986798663) (lf 40134926082057) (lf 40134926082057)) (node (lf 121508719730843) (lf 3293523) (lf 121508719730843) (lf 121508719730843)) (lf 66524279021593) (lf 52232104534031)) (node (node (lf 81000834017453136196747268) (lf 68727597867093) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 56628540203047) (lf 106115557187757) (lf 14295802005)) (node (node (lf 9346788458504) (lf 68727732084829) (lf 9346788458504) (lf 9346788458504)) (lf 33538124849165) (lf 141300197695665) (lf 9150562459341049888920))) (node (node (node (lf 9463472261) (lf 105784551419033653416149022) (lf 9463472261) (lf 9463472261)) (node (lf 119307280490633) (lf 3211559) (lf 119307280490633) (lf 119307280490633)) (lf 12685090997) (lf 58829979639883)) (node (node (lf 92919001391241) (lf 16644882600) (lf 92919001391241) (lf 92919001391241)) (node (lf 52228882882575) (lf 3228003) (lf 52228882882575) (lf 52228882882575)) (lf 136902151184553) (lf 8781650092566125297862)) (node (node (lf 112711552966797) (lf 2023543) (lf 112711552966797) (lf 112711552966797)) (lf 22542605918217) (lf 9298023808194401697964) (lf 14564384967)) (node (node (lf 936828446616682632) (lf 16980353213) (lf 936828446616682632) (lf 936828446616682632)) (lf 34637770743847) (lf 55530505150469) (lf 14832853147))) (node (node (node (lf 1543626759) (lf 53332622934104) (lf 1543626759) (lf 1543626759)) (node (lf 87421711769739) (lf 3211577) (lf 87421711769739) (lf 87421711769739)) (lf 4228309031) (lf 1053955576194228362)) (node (node (lf 5033385995) (lf 16040943819) (lf 5033385995) (lf 5033385995)) (node (lf 122608365592727) (lf 3187075) (lf 122608365592727) (lf 122608365592727)) (lf 4501284810151336165402) (lf 1008921229322191048)) (node (node (lf 43433863553039) (lf 66528373276760) (lf 43433863553039) (lf 43433863553039)) (lf 11342749833) (lf 34638307647519) (lf 53332287332425)) (node (node (lf 99516071190661) (lf 141304157634784) (lf 99516071190661) (lf 99516071190661)) (lf 131404458762415) (lf 56630687899719) (lf 68725987057749))) (node (node (node (lf 1122313) (lf 1153045214564942040) (lf 1122313) (lf 1122313)) (node (lf 51131384569883) (lf 3162439) (lf 51131384569883) (lf 51131384569883)) (lf 1515577) (lf 114912724082829)) (node (node (lf 42332338626571) (lf 7449927727) (lf 42332338626571) (lf 42332338626571)) (node (lf 10773348927599102173188) (lf 1671244) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 33539064438813) (lf 7852466261)) (node (node (lf 96216999387271) (lf 8389615723) (lf 96216999387271) (lf 96216999387271)) (lf 102816082665643) (lf 1581121) (lf 136903762043081)) (node (node (lf 10256777044239291965446) (lf 3211529) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 106114751783081) (lf 127008023109831) (lf 123709890928845)))) (node (node (node (node (lf 9262121092) (lf 6510338135) (lf 9262121092) (lf 9262121092)) (node (lf 252215324504653832) (lf 3326231) (lf 252215324504653832) (lf 252215324504653832)) (lf 1482805) (lf 114912455598217)) (node (node (lf 84122371432583) (lf 1958119) (lf 84122371432583) (lf 84122371432583)) (node (lf 846763051944411276) (lf 3277145) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115288719513) (lf 495439394686681102)) (node (node (lf 95118293049483) (lf 68727329300565) (lf 95118293049483) (lf 95118293049483)) (lf 10847144912193109417990) (lf 139100906021037) (lf 6376071255)) (node (node (lf 1140965384) (lf 68727664967772) (lf 1140965384) (lf 1140965384)) (lf 32988369076236) (lf 1153027620231151792) (lf 8255152219))) (node (node (node (lf 10000375941) (lf 123710025162911) (lf 10000375941) (lf 10000375941)) (node (lf 972878684850667668) (lf 3326247) (lf 972878684850667668) (lf 972878684850667668)) (lf 12685058213) (lf 12175328513094859710474)) (node (node (lf 6198790635083801870468) (lf 8255299691) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 423372451913875478) (lf 3285391) (lf 423372451913875478) (lf 423372451913875478)) (lf 9150418326558640242840) (lf 8781650092566125265038)) (node (node (lf 7527046286980976582794) (lf 7986798679) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 30789077352484) (lf 35738356244527) (lf 16577716439)) (node (node (lf 936845489248239752) (lf 8255168575) (lf 936845489248239752) (lf 936845489248239752)) (lf 34637770711055) (lf 117111747322053) (lf 16846119115))) (node (node (node (lf 4764917767) (lf 6510313560) (lf 4764917767) (lf 4764917767)) (node (lf 120407060603019) (lf 3178813) (lf 120407060603019) (lf 120407060603019)) (lf 7986405415) (lf 51132458688581)) (node (node (lf 11476770955) (lf 16980467885) (lf 11476770955) (lf 11476770955)) (node (lf 999903581552459918) (lf 3277179) (lf 999903581552459918) (lf 999903581552459918)) (lf 16845873339) (lf 1008921229187940496)) (node (node (lf 25840603750407) (lf 66528238829624) (lf 25840603750407) (lf 25840603750407)) (lf 1400875) (lf 96111964126363120197550110) (lf 48933972287513)) (node (node (lf 117108525670533) (lf 3187075) (lf 117108525670533) (lf 117108525670533)) (lf 131403384971407) (lf 56630151012359) (lf 68725987057693))) (node (node (node (lf 22541666164743) (lf 843877) (lf 22541666164743) (lf 22541666164743)) (node (lf 51131384569869) (lf 3293511) (lf 51131384569869) (lf 51131384569869)) (lf 31339772715033) (lf 121509793849485)) (node (node (lf 15944059559941) (lf 7449960495) (lf 15944059559941) (lf 15944059559941)) (node (lf 99517145063557) (lf 2064508) (lf 99517145063557) (lf 99517145063557)) (lf 35738221977629) (lf 6241820693)) (node (node (lf 113811198713999) (lf 68727732002875) (lf 113811198713999) (lf 113811198713999)) (lf 129204227498123) (lf 35738289143864) (lf 136904298930389)) (node (node (lf 100615582834823) (lf 3244301) (lf 100615582834823) (lf 100615582834823)) (lf 97318390276241) (lf 1035945575865442438) (lf 123709890863261)))) (node (node (node (node (lf 2483101701) (lf 6510338079) (lf 2483101701) (lf 2483101701)) (node (lf 396347555212083208) (lf 3293467) (lf 396347555212083208) (lf 396347555212083208)) (lf 7852204085) (lf 7969930299079227113608)) (node (node (lf 110511187370119) (lf 16577847527) (lf 110511187370119) (lf 110511187370119)) (node (lf 990895282651824268) (lf 3244381) (lf 990895282651824268) (lf 990895282651824268)) (lf 136901614297241) (lf 131406606508239)) (node (node (lf 95117487743109) (lf 13724918087123332661300) (lf 95117487743109) (lf 95117487743109)) (lf 100616656707719) (lf 139101174472885) (lf 6376054855)) (node (node (lf 97316511015049) (lf 68727262117948) (lf 97316511015049) (lf 97316511015049)) (lf 11611234469) (lf 46734412161093) (lf 6376087579))) (node (node (node (lf 13221666949) (lf 1008928926708973774) (lf 13221666949) (lf 13221666949)) (node (lf 17044376608779) (lf 3326251) (lf 17044376608779) (lf 17044376608779)) (lf 16443154597) (lf 129206509478091)) (node (node (lf 1006739467) (lf 8255266859) (lf 1006739467) (lf 1006739467)) (node (lf 87421577519247) (lf 3309941) (lf 87421577519247) (lf 87421577519247)) (lf 4094124059) (lf 114912858316945)) (node (node (lf 17043571204107) (lf 136905775440055) (lf 17043571204107) (lf 17043571204107)) (lf 101716168335525) (lf 35738356211743) (lf 9076798002144061472918)) (node (node (lf 46731190542357) (lf 67078128910398) (lf 46731190542357) (lf 46731190542357)) (lf 495421800352890894) (lf 116561924391109) (lf 1810525))) (node (node (node (lf 11208302727) (lf 141302345490649) (lf 11208302727) (lf 11208302727)) (node (lf 120409073901723) (lf 3244351) (lf 120409073901723) (lf 120409073901723)) (lf 12416639143) (lf 50582702866500)) (node (node (lf 13624270987) (lf 16913350828) (lf 13624270987) (lf 13624270987)) (node (lf 24741763391493) (lf 1245208) (lf 24741763391493) (lf 24741763391493)) (lf 12550758555) (lf 185823505596500)) (node (node (lf 81604190059559036492267526) (lf 141303956283609) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 32438613270539) (lf 106115691372703) (lf 66526963769369)) (node (node (lf 954862087250813060) (lf 3252619) (lf 954862087250813060) (lf 954862087250813060)) (lf 8781505959783715651750) (lf 12027736550504451858438) (lf 68725718491165))) (node (node (node (lf 22541129293829) (lf 1925351) (lf 22541129293829) (lf 22541129293829)) (node (lf 414364153013288972) (lf 3244363) (lf 414364153013288972) (lf 414364153013288972)) (lf 35737953542169) (lf 14027432077)) (node (node (lf 42333143965709) (lf 61029808201775) (lf 42333143965709) (lf 42333143965709)) (lf 98967590576260) (lf 68723839311901) (lf 4280059004650550493204)) (node (node (lf 96217938911367) (lf 13946297033705294348346) (lf 96217938911367) (lf 96217938911367)) (lf 1053944579064430763) (lf 106115691421873) (lf 136903762026649)) (node (node (lf 118208171532423) (lf 3244303) (lf 118208171532423) (lf 118208171532423)) (lf 797232803100295312) (lf 48933166948361) (lf 139103053717661)))) (node (node (node (node (lf 4630618117) (lf 6376054863) (lf 4630618117) (lf 4630618117)) (node (lf 119307280507029) (lf 3260709) (lf 119307280507029) (lf 119307280507029)) (lf 3557072917) (lf 43435877294091)) (node (node (lf 110510650499205) (lf 16711999657) (lf 110510650499205) (lf 110510650499205)) (node (lf 34636696870927) (lf 3318163) (lf 34636696870927) (lf 34636696870927)) (lf 101716973658265) (lf 122609439694991)) (node (node (lf 112711552868493) (lf 139104664330421) (lf 112711552868493) (lf 112711552868493)) (lf 1035927981128999046) (lf 103915996946589) (lf 5839052823)) (node (node (lf 114908697043081) (lf 17249050845) (lf 114908697043081) (lf 114908697043081)) (lf 12684992677) (lf 46734143692805) (lf 4501428942933745811482))) (node (node (node (lf 1006706695) (lf 1004422578034032798) (lf 1006706695) (lf 1006706695)) (node (lf 10404224882845128286218) (lf 3277107) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 4228325431) (lf 129207314800843)) (node (node (lf 1812062219) (lf 2056427) (lf 1812062219) (lf 1812062219)) (node (lf 122606218076303) (lf 3277175) (lf 122606218076303) (lf 122606218076303)) (lf 8254906427) (lf 123709085556937)) (node (node (lf 25839664226311) (lf 2039929) (lf 25839664226311) (lf 25839664226311)) (lf 101716168335497) (lf 4362592287) (lf 53332287348761)) (node (node (lf 10182981059645553156100) (lf 141304224751841) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 97318524510351) (lf 1630279) (lf 68725718605901))) (node (node (node (lf 13355835527) (lf 141302345474257) (lf 13355835527) (lf 13355835527)) (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 16577454263) (lf 414373501882368012)) (node (node (lf 7453250302387237781643) (lf 909419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55528088969221) (lf 1409068) (lf 55528088969221) (lf 55528088969221)) (lf 1548349) (lf 14631485652)) (node (node (lf 87420906365067) (lf 17249018073) (lf 87420906365067) (lf 87420906365067)) (lf 58827026554891) (lf 864796144299327662) (lf 103972048106303450790821912)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959233624260750) (lf 113812943986823) (lf 123709890977949))) (node (node (node (lf 40134925950981) (lf 6778560549) (lf 40134925950981) (lf 40134925950981)) (node (lf 103914386186389) (lf 3162451) (lf 103914386186389) (lf 103914386186389)) (lf 66524279119897) (lf 14832738445)) (node (node (lf 42334217674757) (lf 131407344877774) (lf 42334217674757) (lf 42334217674757)) (lf 56628003282983) (lf 68723570745373) (lf 14564368533)) (node (node (lf 7600842263877932630150) (lf 138555311341786) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1417261) (lf 141300197744817) (lf 136903761928345)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (lf 450613) (lf 48383411126280) (lf 9298167940976811278492))))))
set_option maxRecDepth 524288 in
private def p650782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10325f5c00717a6296a5f4c753109d2f9e0368be58282063a5f1c81313752e5e2458a45880a2e5c5224be180da17f4025818e91a7234c56f4b9f973e06f25efcbd313f92f7609e818e960b227c5824bdb880a278c52148038dd21cf45ec47ff90061b6c3ff4bd994fe06f25ebc04506612f5600389ed17a72b1c4e64bd18e3607925decbbd011e06ba5e7c8930bd92f3644f88cf10f12f2e1b58ae091a3234456f4bc98d522ba25b6c08f16d92f0e5e18b8c977f2efc56b4bc785f20eea5e2c165001d2e560488b9497871be436f4bc18f6e213a5dfc76b03da08ba5dec1ab035e057c5b64b7f967612445bf49a193422bba5c9cb9315bd2eee0408334942f2a7c50b4b5b828a063a130c4c9081906ee1308ad9037606c4070823505221fc45778b5b051d2ee639c875910d61b145724b5f884e13245af4b7596ea10cc4b14bb7919e2cb25dacabb12692e961218ba50dad2ece2328bb195ba0c4457049d593aa001a5d1c00704862e8c4ea4baf8a1214542064a1993c628625d6ca4f0a092eae54b87d897532af45414ba78a7e15ba5d2ca8317472af45094ac5958e2b125d0c9ed0209228e56e88a315c928e651c8404971f1d2c42741bb8376098456c81b101c208d4148828f171e2bbc5adc4df0f6e02e400d8b5a973f28045cecb11000d29fe36b89fd158e29fa5cdc22d08b208ca5cbcac7147128465638a10815b02b456e4b8f8a4a1fe456f80f915cd2e260ed821696f314b42b84b658e6a1cbc1664b6188ce15d24ffc06f042d27be39c884e93af2dd457649cf939e29fc36b41bb81c209840dd80b900362de211fc757109d06ee56a81b101c2098456c8235051e137c14887b715d62b8c0dd8407081610f411f8aef0fee1f9436f89d7171e06c456c823517120a3a4ebc23515b607e42b8852d059205ac5b0423f95c606c4070826115b208d414784df05221edc05c801b130a149c1bf810313da27bc11f89cf13ae28e44ff8b64972b02740074b6596ca2e3e151884a96cb2e3c20281bf098a1bd44c941bb95c606c4070826115b208d41478b49172606ec213852709922d940d880e104c22b6411a828f16922e4c21385270962119c5778ae309be0a443db80b90ade14dc4ca89970f3a108c12184051717284c5b4cabd14792d960d880e104c22b6411a828f16922bbc56a82910172006c11f810516d219340ff8b6504831b6436e87fa83772b8c0d880e104c22b6411a828f16922bbc26f82910f6e02e400d8b8b03761b6436e87fb0c9a04144f689cf142228e411f8241097a14dc12184050f3a108c4c9424184c22b640d880e1172908fe4f789d713fe27b44e78a11047e090420086d3037d06ee1308ad90362038411a828f15d62b5414880b9003606ec0ff8b65172e0a8c5ccc7b710952e5e0d88ad9172b08d45c3828e96cb2b645a48aef09be1edc11a8adb17221e8436f86e116ca12f411f8a11139e27f45b381be9727147c286840c97230b34167816503f52d9626f8b8f16c906ee57581b101c2098456c8235051e2d2457784df05221edc05c801b15ae2da414c8b8d0e721be436f878903760a8c42441bb83762e3e20a856e971b08bc119805503f92e2e0d880e104c22b6411a828f0a5a2e265c38ae296c71ce442441bb837627f44e78a1116c6090a5c3c4df0ae12e16242856e96cb1b840df89fd139e2d925c1cb3b16fd2e0617c833296ff24e45ba4b7d891e07cc3b2822e813f027c5724b7b900a21125bccad9036208d4147851d15de137c14887b716b52dde4028813059e05b45744b7592c61c0c4924b738aae07ac24782cd045e2dc63d086f916df1c9436f4b6d8136003a5b5c46709062d741154b69836203841308ad9046a0a3c26f82910f6e02e400d8b65139e27f40dd8b678846265a5b2c4df0f6e284411f8b63898a2652442c9b71372221449a4b618a7a2b825afc45508192d760538adc93e3276c4f84b5b932a265c4b5896908461bd412181bf14222b1c4fe4b598a5a14fc56d816b05a12d5e27b857096ab163c2c985530aae12742064b5396a621ac43487dd16752d4e415882f16762d3c4364b3d89be13cc1d1c3a315bd080e46e88e9167a0f6a100c201040617fa5a8c4f50ae92d3e3f487dd0dbd2d3636287f115f52d2e2798b3905d228e45638a1a9693148c288840c968f08ac56b4b3b8ec62cea5a2c89d113e2b940428adc968706cc0db8b129683093c1484b3f8b36165c589c00716261b5a59ec16f15d12cee3b786de967313bc2718404966f059c0b0800e966b04d40b782b1104a2ba2598c405147628f44e989d7144e28c459883b507720c341538b33911226ea598c36310e622dc18689b9054e0eea597c35b02920ee2596c89d10f12cae00b8390965324144a74b2782de06a2592c34f071d2c8e555887496430d441dc4b018f9e2c0457e8a7f158e2ac258fc7db0dbd2c7643e83909637288458cc00713be277258bc84d109e20543e68ae90d6e2b9a58acb01000e2c4e5428b11955e2762587c7cd0f9e233657388cd15dd2c3645e888f10f12c2e246849908192c26250849508192c1e30b8893160b233443c4b038ec21db436f4b018f7a1f2436b4aff8f9e213a57ec6ed12312bee3bc89bf10d92be6384843912450c5656e831515c12bde3a985f895eb035c3254af38d4e1abc06b864895e317fc2fc80450bb1) (q (ReplayFast.packedGroup 6 0x436573810d15a90466573811915a91b065728ad50d822b9a361cae715d61b0c56a4b3b95da2cec575467f8cfe2b9a3fcc7f915b119b63368ae68cdf19bc573467b8cf62b9a33cc67915cd1fa657587e915dd1fde57787f715b11fc656c8aef0fe22baa5a7caef169e2baa42dc85b15d51f8657387e115dd1f6e57387db15d51fd657387f515b11fce57387f315dd1f9e57387e715d5214e4298aea933f267c577485f90be2baa33ac67515cd1fb65738aeb0fda2bba3fec25f0c9a21043fe47e595de1f9456c47e395ce1f8c56c47ef95ce2b643f78aea8ff72614420864d0ff51ffe4c2825f108219343ff482d95d220b4575485190a22baa42ac85515d520ee3418841053220ea41bc8410d0620da41cc841053220e2419cadb10662ba241acadb106a2ba2162c2c515b530ae5758c2b15b520be56d882f15d520ae56d882b15d521b64368aea90cb2194575486390c62baa435c86b15d520064c2825f0c9a2002293c567130a0dfc29349cb930a21042b389ca9393261449f856713912d4e56d8aed15de2d4c57543e787ce2b8a1f5cae315aa0fac57049c595c62bb44e28aea91f723ec47e887885930b4416487ad106d046e56a811b15bd1fe657787f915cd342e35c886c9a13205c4264d07917a21e2166c2cd04620b440698a029a0b06440c68081028e0f9e56e83e715c1340e3b887650dbd3406042808115ca1dee3bd8ad699ff020c0c84cfd8d721de44354cfb8d721dec67cc86b10da20b45a74cf7883e06f267ac7790efa2b940418ad699e705140c64cf1828e30f21eec3d507ba23246764cef893a12442064ced911e23fa633c92b1252175c36b8c6714d10c460f5831109261192675c49f038608ca674c907120a317a672c13719c9339e0db875104313396071818699c70bfc17e89dc8d5318e43544ce1987e333a66fc67b0232043400780930bc6185a66ec53f19b7051466cc8250565335e31b86a899ab176c354422d845a2b5a669c27704ea03bc07181b5182133466658949128e11fc3a88a42999f26544cb8ccd92d625a4665c9071212290a629c0cb18a52c7e3f38b1e999321dc4534cc78d7e21a443587db1605331666080610591330e0d78119178a06b24d4c9231351290e521840499830b24167873103f532fe3e5884a997b0d9c2a883d69977014c06a800e9973020c5728cb7914221e241ec757109920ee41d86dd107932d61c7839106a20d5416a82d9180932ce2418572984f123c6134bbd977a2b6a658c52d0a7632be1648ada995b05c4129855b059d316e62d8ae0977b2db40858bbc991f164c64785909957124461b4ca9847208dc6084ca783c22762542ca850dad329621482f485970b2c56d4ca3859a2b6a650c53f16ad02b60568ad6993f07843a28216993b2ef456d436b80ae01641b54c9b8f8608ec13b4c9992ce25a46014c97928a17fa5c5c40517160912649cc231925325629e89b8992730dc6174c918dae319c5134c23891a308a647c557186d32362e185fc9917166433049d98dae2a1455781dd13b2001a62ec5c318b9322611d8237167d321e2cc8a2e98bb1a4462e8692990b0b1416383dc9907187c30d85c1162532064d48aee98ff290c59c4c7d89ee31ee241857498f30f7457049cd939a001a059c00b001a02ca63bc00b001a02c2603cae10ab6301a2c7c58f15c50f6624b84a308190dae1ec86ab06d619222aec55d15c131d60a3818e814b029404c800e98e70f6457048c78d521abc463864898e31d6410c43df87be2b8258dcb1b05d131be17c8c6d924e1192554c905132d276e4ed8aa898d7079c634c6d7140e319e5658a8093bb21d44ee800698cb20144324a2f8eb217fa21bc43705e9278e4f18a2e98c710140f38a3b1596281a630c9b91376259c4b48c5f925624a46014c5d8b82313262dc36707a931664a48889061d315e2028363147a2af45184c55861e10145138acb147508be117823300aa314e013800e98a30254050800e989f08bc56b483190622192626c61b0c3a300e36b887518062a12625c5950c9e31263858c479206265a622c4f70ae9310e44585fc988313ec1c84c3f85f615241dd4c3d86a2150c1dc4c3b9032186c3484c3986a60ee261bc5070a26103261ac61b0c3e30ce59f8660986330bc28b850b081a2c2c6114c2f8b26163c2a98b0a95532aa443a4c2d8aae12442c84aa7954e21d2615c83115d130a62e08692984f126c2064c258aa609241664c238aae1642610c50b0aa6163260fc1ab035e057c5ca4c1d8fe61f8436f4a03812e028c00749df93be280a60dc5d9000e29a456589d091530c8c4544c19810a063a521ca430dae278c5444a3f947e101260bc00702ba274456589f4982b13842b84c1380820aaa5e6cbcd15b930465888404964f0fa45934bdf800e2f7c0df4c0f84a613725e2c15f1789303647d8ae093c3001c4f189e0981717142fe4c09902a21324e9c9d314d1301e2ae840c980b101443a8a3f18072abc5544c0182da20cc3564bff8a7615c25fecbd502092fee3e5884e9623001c5888a3e87b70f6c5704bf9848e0a42053c0a717ef0fa45f84aab8d6e2fca4eec9dd153e2aaa5fac77712361c2a5f9c16d034d2fc60b581a497df1bec01d422b899a091c1258b6d046608ac0f481ed03d6003c36f840d0df610bc01d4bed87c20f741ed831106ce) (ReplayFast.packedGroup 6 0x7fc420893f0f091e0642085f1127e1e024abc95715d925464a88aec91a32344573439b87362b7a4d3c9a715dd268e4d18aee934b2694577499b93362bba467cadf119e2bba1cbc39715bd0e7e1cf8ade87330e6456f412795b22b9c0938ade823b2b64573811d15a906560ca8ad485130a2456c428385062b621d0c3a115bd0e761ce8ade821f2b7c0878ad882172b7c0858ad485170a2c56c4285850a2b620d0c1a115a909f613e8ad8822b2b6408a8ad48327064c56a410995b2042456a411195ce044456c47dd95de1f7457546078c0e2b9230ac61515c91aee5728ad50d762ba235ccaeb15d21ae457246098c122b9234bc69715d11a6634c8ae88d672b9c57286b315d11afe5738aeb0d7e2b92362caeb15ca1b1456a49c1962e2b5235ecaeb15d21af456a46cb9082060c32686830d95215e42b8aea92bf257c576499993322bba2bcc57915c5216642c8aea90c32184575485d90ba2baa2c1c58315c525864b08aec937f2bb457789bf15d526764ce8aee92a72bb457789c115c524ee4a98aec92432b8c57789c315d5240649f8af8914b24fc49d4787930a24fc490437f927e17c40ff878685ef17c449f88a484bf0dfc17b413386fe097c0c1864d026504ae12f864d030604aa2b3cae1166e2b521fec37f0646060c2b383fc825f097c1bf864d030604ba47fc68311fd22a62f888a88bdb17c42f645eb8be21a0c2f545ef8d0617ba1d2c3a51201236e1bf89850c9a236a46ac9850c9a235246bc98506fe235a492c98512490bc6191837f05e116e632685f10b71248e49f89228d571aac57443d787ae2b8214bc29715b12cb65768b2d15c92bce3268af315d123661bf864d11b125fe4c2897e95eb1a0c57a4981930a260212dc25f04b514a64c2825f0ace14a212cc29904be0962149c29315b10a3e1478ad885230a4456c4295852a2b621b9c37315c10dee1bf837a86ef0e941bf837697972f2c56f43cf879e2b821c9c39315bd0f361e68ae0877f0efc570436f86de2b7a1b4cadf06d22b821b8c37115c10dd61ba8ae086db0db456f4379874a0dfc1bc437d874a0df21e9c3d315c10d061a08adc87970f2c5704337866e2b7219fc33f15b90c4e570831315b90c7e191831e87870f0c57043c187822b82190c3a506410c6618c8adc862f0c5c56e431b86362b8218ec3a506460c7219ec33d15b90cee19d8adc8acb0e9414c856483fb0a640fe41fb83fe07ea295c25f130a0dfc29544af927e0c8c0ff84ae895b24fc19185670959143e577850f15bd141e56f850715c50d9e570836715bd142e577850b15c525f64be8aee84a3094456c425784ae2b6a160c2c115b515ee2bd8ae28aef15dc57143d187a22b821e2c3c515c11546570855115c51556571855515c115861d282990ace1582163c2c715b50b0e1618ada857b0af456d457f8afe2b8a2bec57d15c5158e1d282990ace158a2afc3a50ace157a2aec55d15b5156e56d855b15c115665718adb0ab22b822abcae30aae2b6a2a9cae30aa62b6a353c6a715d11abe3578ae88d631ac4574467d8cfa2b9a2d7cae70b5e2b922dac5b515cd16de2f8864d0b6d16ce2d98ae48b632b9c2d88ae48c07180c572460f8c1e2b924e3c985127e21044e34b3595aa2cd4570420395aa080c570496392c62bb2119c23315ad08c61188ad68b13162457145918b222b8a2c9c59315c516362c68ae28b17162c57146c98d0617c432681830d911b1e42086830c9a17c436346cd9082060c34185f10d9922ae191893f0be222aa367c8410be219340c186ce8c0b1814572409995ca026456e40ab95ca2b540558adc833f067c56a419983322b52051cae501462b5a111c22315ad02a65728ad501522b5a04fc09f15a9026e56a809b15ad028656e80a115ad06760ce8ad486870d0c56e40ad815a2b9204ecadd013a2b52048cad501222b720d1c1a315a902be19181ff030602ba1fbc3a503060c8c1bf83f687eb0c8c2b383a506fe0fd217ac32305e90bce191837f05e5229e191893f114d19ae3358ae68ccf199c57346438c862ba2323c6830c9a191a324c64d0c91192e341864a8c7b18f4573463b8c762b9a334c66915cd19063208ae88ce319c457346458d061934322463995ce18e457446638cc62b9a332c66515cd02c60c185f1064602c2098c37f04be1934098412984be0dfc0c18128825b0dfc3268183025905fe1d28683030605fa0d2c1a515a90b3e1678ada85a30b4456d41a7834e2b520d6c1ad15a91ab63568ae88b7b19342de41d984be07620ebc1ff03ad075612f81ff03a916ee2f885ba8ecf2b943b38aec8ec72bac3b18aec83ef07dc56d41f983f22b6a0f6cadb03da2b5a469cae711a62bba28ccae315be146456c451f95b2147c56f452595b22b7c2928aee8a372bbc571851b15bd048656f812115b1046e08d8ad8823f2b9c56a811f15bd0fbe56f8add07de2b521f0cae115be0f8456e43f195c62b541f88ade87c72b7c57183e315c1049656f812515cd045e56a811715bd0f9656f8ad507ca2b8241fc683053220fa0c0c3a50d060a640c043f9874a159c0c1837f07f10fee1d283230306159c1fd41ab83562b520d4c1a915a906be0d78ad496ab2bb456d8b5515c519ce3398ae682472b9c0918ad88d6f2b9c56a86b715d11ad65738aeb0d6a2ba233bc67715cd044e573811315bd))) (q (q (ReplayFast.packedGroup 6 0xc4456d4ad995b22b5c6758adc8d532b9c3548ae895ab2b545738cdf15c910de5728cb715b90c8e191843698cb0c8c6524adf95c62b7c6558aec87b32b5c1ec8aec985b2bb456d8c2d15c5029657280a515b930c65718add15de30c456d4c2598ca2baa4d4cad915c6309456d48c795d23354572464d95d21934463493f927e26a4577422f845e2b5a0ffc1ff19822b6a64ec1ff198a2b6a603cc0715b5303e6078ada99272b845718cbd15bd316e62d8ade986f2b8c61b8ade991f32e456e4bbd95aa2b5c5de8ade990b2b7c5718adb19262b721b5cadf15c22ba4326836a98ef2b6c6428ae098a32b846568ada985f2b7c5718c8f15b5308e5718adb18462b72613cae315b630bc56e4a0395ca280c56b4c2195c62bbc6108ada983f2b6c5738cc315a9307656b8c2715c5303656b8c5115b920c65758adb10622ba25e1cae719ae2ba258fcae7163e2baa2f8c93f06463322059c3230be207fc0594183864617c40c18c7697072b9c5758cc715c908ae56b8adb15aa08ac56c429995ae0a645e1498595da26145c18aea96ff2bb45758ae3130a2dfa5facaed15ae2fd45774bed95be2b845f68adc972b2b545ca8adc96db2b545b68ad6960b2b9c5778add160a2bb25e6caed15be2f345774bf995b62fe456c4c0195aa2b7460f8ada979f17c45e74bf795aa2b6c6008ae897e72b5c64e8ad4964f2ba456e8ad5164e2b82053cad715c22b7456a80a715b52fc656a8adb17e62ba25e2cadd15c22b545fb8ada977f2b545708bf115b52aae5738ae915aa2aac56d4bb995da2efc56d4bb795ce30745774baf95aa2f1456d4b8d95ae0a645c64b9b95da2b9456f8bb715dd2dce56d8ad716e62b8a5c9cad9175e2b8a5b2cb6515b52e4656a8bb915d52df65cd8ad696ef2b5c5718b7d15d5275e4c289d696eb26145ba8aec96d72e4c56c4b5d95aa07fc5c88ada96b32b845ac8ad4969b2b545bb8ada84832104326898504812d2656b8b6b15a923f657488fd15c12d166068ae892f325e4577497b92f62bba13fc27f15b10a361468ad885030a0456c41cd839a2b620e8c1d115b1073e0e78ad8926f24dc576424995b2092456d424b95b2092c56d42b7856e2b6a15dc2bb15b50ae615c8ada87ab0f54570493992722bb20fac1f515b5148e56c852315dd2476576891d15dd247e48f8aee8a2b2b8c28a8ad884bb0a6412e41c983922b5a0e0cad703822b620e2cad7038a2b620e1cad903862b5a0e5c1cb15ad071e0e38ad683e707cc56b41e995ae07a456d421b84362b5a0f5cad703d62b6a249cadd09262b5a352c6a515d11a863508ae88bc3178457245dd95ca177457445e78bce2ba24aec95d15d9123e571848f15ad129656b8ae3094a2b7224acaed092a2b7224bcaed092e2b5a250caed09422b7224dcad709362b8a24fcad7093e2b72251caed09462b5a255caed15ba12ac56b422184422b5a24ecaed093a2b8a248caed09222b8a10ec21d15ad08961128ad689532bb456b84a915c525564aa8aec92b3256457648a195ca228456e489d95ca22745764b41968a2bb244fcaed113e2b724adc95b15d91486577852115bd144e56f851315c5145e577851715c52cde56c8b4915dd14765778ad90a3a2b8a143c28715b116062c08ae28a1b2b642868ade8a232bbc2888ad88a132b642848ae2962f2bb45728aef15b22b545a68aea8c231844572460d8c1a2b923bfcae515da1dfc56b4347868e2b7219cc33915b90e561ca8ade868b0d1456e46178c2e2b92451c8a315d90d361a68adc85d72b741758ade85db2b7c1768adc85df0bbc56e449995ba1264571448d95c6123456e4b0b95ba2c2c5714b0995da2c2456e4b0795ae2d7456a44a795da2b742538ae283df07bc56b45e38bc62b920f8c1f115ad17962f28ae48bd317a4574409395ca024c56a409795ca025c56b409595ae025456e408f95ae023c56a424d849a2b62129c25315b5095612a8ada848f2b641238ada87930f24570469b8d362ba215fc2bf15b51a8e3518ae882c32b840b08ad482cf2b840b38ad482d32ba40b48ad482c72ba40b18ad482f72ba40bd8ae082eb2b840ba8ae882bf2b540af8ada82e32b840b88ada82ef2b840bb8ada82cb2b540b28ada82f32ba40bc8ada82e72b6c0b98ae882d72b6c570816b15a91fae57587eb15b1246e576891b15dd1dd6572877515ad1dde576877715ad1dc656b877115d5176e57485db15c918fe31f8ae88c6f2ba431b8ae68d3b1a74574469f8d3e2ba22efcae50bbe2ba20b7cae915c205bc56a417d95d22b840be8ada82db2ba456a816d15b5066e0cd8ad4878f0f1c570434b86962b720cbc19715a90d261a48adc87d32b8456e83e915a90fb656f8ae307da2b721f9cae315aa0fcc56e45878b0e2b8a2c2c58515c51f7e57587df15b118d6573863515d120a6574882915d5093e1278ad896072d0456c46818d022b9a57dcaef15ce2c1c5724af995d62bb45728afb15dd219e4338aea90d321a4575422984522b5a113c22715ad1dee572877b15d5087e10f8ad68c27184c572476995ae1da4572476b95ae1dac576476595d61d9456b476195d61d8457249c395ca2c0c575477d95da2bac3be8ad68ee72bb43b98ae48edf2bac3b78aec8c17182c57246018c022b923b6caeb0eda2b923bccae515d61de45764783908207fc2f887828f0b) (ReplayFast.packedGroup 6 0x21a44148cb69ceb1ce43a98caa9a67185c699822c9ce7320448082929ce31dec4364e6f8e721d5c4364e6d85ae0e42735c2931ade3202734c1b304f5399e40a883c9ccb1bfc0eb4e6389921594203852a9cc3085c10c81df03ba06d40d98c10986b30d432e4e5f8b2e17fa72ec92d1299396e2c98b470862076272cce55023204342b38e5796da06b272ac1af035605845b64e53924e16fc39b4e518e4a0dfc727c6db107d3936665899099f708cc5a38cfb0e560c4c0fe4e4b9bda30742a885090b1d39262aa8551183a103428b859294132af45044a73958e29ca723c4cb06f539166e38dcb196d390e3ef88689c8305d40074e3f92ce23bc4dc4e3d890e0cca4e9c8750bae274c5524e3b8bae0c345378a9f145938e617f82fb180937b62c98ded0b2138de4e1860b10521a9a530caaf14c138d65f585aa9b73051409e8db90c6538ce284825c977b2ef47154dcd90563732715c1ad1c5606ba718c093013e2ebc007810b035538be28c811b035e06ac0b58baf005600a41d18e0509ae0a3a716cc011c2e38ae08b8bae9c37389c5b681ad1c3606ba714c117001d389e085816303552a1e54386d69c4b13f4711c909132d388628c811b035e06ac583809b16da03540698e1f87460a3c21a82f49c3b042c70dc11702d2003a70cc9651371385e0d681ab02162e5270ac1df042d384e6178c1d0a0e154c2c74e1183820a3a707ccb704521f7c1494df39be230742838df29c1b241c2d54e0b8a32163a704cc2b02f21aba703c24b0f6938161d1828f048e0df2701c249161538060408c8e97bf1bcc5ef4dff96160c5464949dd8cba198430e861f0b32166c4ee4dfd985e2b7c5aa4dfb90fe0cd26fcc5190b2537de3198967131d37d66f88ae715be37ce2a8858e9be3164c2c88555186d37be2ac85909b43102c20385551b4137b62aa8b929bd7313c5c68de98e6a258a6f3c081030d379641182b29bc7370c2a8855515ce2e4c2c94de18ef21dbc59d87db10d220ac3d481810d02002c2dd4ddf8d020a446eec0370b75376e17f83329bb3014c0c04dd785b20e426eacbcf0d4d34de69b83b89ba7373c59d87df1ba320ac4344dcf90da21ac3f587df1b9b20bc36f4dcb8fbe372641488689b8f21b443587eb0fbe20b436f4dc5893a164a6e1c5910b1e12445c94dc18c36187c5d24dbf8de6008c0df4dbd89d236ee1a8838e98830b546204a41948210126dcc9e114f936de2c98c2d172536d64b18c4f038a24926afc0671abd36ce1258ca29b631e843d682929b5f070c6274dad924a258a6d5c0f9032136a636f87e304a2369e14a8293005e075a6d2c2510529368e0da81b7122d317662e86929b4314ac2c54d9f88de0cca51ccac7147136760a989cd958e27326cdc6190f692ea636b8ba914ed36660a1818c9b2f0d543194d3787760d5469b4d95989e364e0ec8d91846200a46274d8f8efa21b26c6c8290dbd360e2a98d829b17140c5b4c40516d229426c4c51d0b25361e11a87b49b0b164c6168c210a2e10326c1c557081925764ae8b3b0fba25f46404d81852a0a4c0178ada9197232c26c8376876304d41d886ad1aff20144dc4d7d8e7a35ee407884c9af31f2c3e781269aef1ea43554d7585d635ce2a88d728c931abc35587a90c9135ce2aa840c9ae331cc63c84d106f535be3d9825c9adb043c090800e99730b4465c8cae98a7014c6294d6b84622d1c37f81d89ad32f2c43c4c6998d207926b3c9b3130e252a65dc3d7197631e26b2c05508c9358e64982eb072e10342aa83d69ac305143484d5f810a02046aec77f0461005600a86e9173d356e44d831e9ab302040c84d57890215d2101c8eb040535564198bc89aa721ec4cb4d519206253a6a7c8091091353630c865c9a971d5c6a4c7551145351e4b489949a8b1f344274d4380c62f226a0c53d0ae134fe2408c449a7b021c19a4d3b8c6e17a443c4d39890a228a69bc35319c534d638381d49a671ccc2f74d318f66260a697c82b196d34b63988b4e9a57091c1474d298b2a1982693c1c31a2d349657482169a4708d41584d218246003a68fc135031d347603381909a371d4c3ab80ac9a330a5c06682929a2f091c1494d158526092c65b4d13828e0632688c7f70fca1b7a687c805104a2ebc1684d0d89e615d2685c52d0a7a14fc0b58c789a0b2014409881702da1ab2681c813102e05b4680c80510261aba67ec109022a003a64ac8f9192933ee213842f069933e6409884c99eb127c677c1c3168d16de17785b7007533b612382ce99d7045c2b34cdf86d2042c1d14cd7862a0d344478b9502c20da46394cd5927a258a664c5df0d5d331e49489ba998b24645e9c00717a62ac2661c5c10d152b96330859715c92ce62df85fc96232c4459c4cc18b7e019265ec85f035932e63d6825a95d703840d24ae98a6614e429f8c6294772b2c51d840495cb198432e859918992b8627988ce8ee71d9c3b986de95b710e438481d691f7038407c80f50ff20a52420c58f0b261544585468395d223ec57042c98d0621041648ada95af2b945758d0b15d10b365728ad7059a2b6a571cd0515c532de56b8d0315d532b66808aea95db2bac5768ae919fa2b92577cad715de2b945758cfb15d132ae5748aef19f22baa652caed19ea2baa1eec68307ba2b82573caed19de2b8a56ec68319d90c4656b8add15c2)) (q (ReplayFast.packedGroup 6 0x251a7ccc007144d3e5e594894f1646298c7814f95838610327c9c5c1180520e63d088389f2304dc7c7c0e503193e3631c86ac9eef26e47bb89ba9f17307c049809f1e2e2ebc0d54f899f122c7c3b1882f10d53e26436886910562cea7c3c1e7061e28ac5054f85836e2e2c13a4e6981f639a27c1c4d706f53b2e7658c1e9a9f1ef46a74f81951a1d7a6a3c7bb1a8d23ce4798cc69eff11340f24f7d9db20cd27bdc5451ef325ac4dc4f7798be3dd645b838e9ee706bc0d58f71813e159a79dcf3b0461285612185d714da28527b7c14b1edb08dc1584f6b8fde371c4348f6990522cea37dc6810df616ea754c1b11d513d9e3e18d469ecb3bc43404f63929e33a44a64f61836601f410c4f5f86a603a41c74f5d920e1f544cb4f5b923216b45318ab6968708dc5a14f59902e3d5e3e7884a9eab11fc7a9c1b504313d465d8834c9e9f12042b94f4d8012002c0c04f4b96da06ba7a4cb9d0f8e1eec5424eb78ce2046478b8f091d6d3d1e2da86de9e8b14ec6594f4389ea13cc3fc4f41835e06ac0b08b949e7f13cc5ff4f3d85ae0cd279dc22d0936076279cc6dd0f013cde3b2886a9e6b02140c846fb8db21b6c37d883f10c93cce53d8a349e63154462d4f2f93c229f43184f2d954a173c4ea4f2b9be221042468c369e531ce430b4a2f810628ba793c86d10d21ea459d4f2580ba016c2324d6580ae3592778c0531de13c8e1ea83db113623fa790c91b0b753c7e2ed88c70e4a185a78ec8e711c22c8a78dc7c90f7a1b5a78cc17b012e1acc2ef866a8253002400681290d6e05a404881ac9e2f0464086800e9e2b05ec1898c789e272a1c56089349e230e341c580e909ce3042787c2b1056608dc11c81df18213c3603381ae9e170b644404f0982d2058c0074f079632278459189710dad0a9e04082a69e0b205c4254f038de216b2780c6b3157a1a9a77fc0850ea63bf45f4884d0f8e1eec4088a849dfb06440c780e501e204f45ce4da583e207bc36f8b931b4a103277dcb93052e0a540e18ef9849a1032719c2971c660a4277bc9c516763bca77ac8290c6a2f22779c86d16fe21aa778c02d001d3bbe0d581af02d2058c776c09f001d3bae3aa884e9dd306ac0d7816317293b9e0a1818e9dcb223c4534ee3920a2202770c2d3006a0cd423382329dbf227c43c4edd8e8a3b6e495894c9db32a1c5428b2305be2e725bfc82d163d19ae35586350cd62b7e56386169597044c092800e807300e42dd4ac98012016c02e8cf504be0d32563c7750ed21b7a55ec637086d2ace39486de955f16bc3ba8616955b18dc5964aa78b222b7c2c74a9f81ea0642153c757090e085c0c782a710990dae029836a930b101c4c24a59880e2dfa115c2830455293652c8a4c93f729644fd49f394b227ca502ca591409288e52c8a22946f296451b4a0f94b2283a543ca9f150d2a4654f8a9094f72a7c53d4a6f953e29ba531ca9f14c527e654f89f893d72a7c4f54a0d953e283253ccaaf14f129b65578a6c943f2abc50f49e9955e27a2519caaf146528ae5578a2a954b2af45534a3d957a28f2202cabd0809275655e89d495472af45594a6b957a29aa52fcabd14bd287655e8a1c94532af45144a8395962a0a4e8cacb13a1001e565800695132b2c5644a75959629d252ecacb14b92a065638a8094cf2b1c5334a25958e289243acaad10e92a0e552887495032a8c43a46d795121b5a51eca830dad274654086d6880b28f4202400793a2001a598c54d16610ec61d783b086d700341b54ea9890a31c24c2c6dd13092dfe36e8b7e9b5310246d44cf191f233c26b1c3e11ac508ae13f822a966b2cd40b54e498cee3aa271bce491d0d38c635c8e369b73030c6dc4e2f9c6238aa710c3f11c5d37fe1f88e209b0b0f846ff4b4d92a636124aec9bf12b92bae07c8aea95c3205c5a64ad589ee2b8233ac67515a9335e1f48cd696b314f45ac4ed790263092401c75710052e463ab8b90969312145a44b2f8a822cba5a5c41916953b56241894e9d37248474d4e978d6a3a5a6e5c6b91b9539f61f38e7c90830f9c4204e2d87de38b270bc3ef1c2d37ce1f18df29beb0f8c6fa4df187c637c26f1c3eb1bc53b4e4e28de2802b083400a4b53937e2d4a577c92115dd0c462ae8310990b0fb46424ed1823a2aaa649c3e31925337e1f28cde9d9f04245fc4cf7804233da69ac0371a693b362ac83da9d972fcc0868b6c9d930a44340824b15e93aee24785571d753b1e7628b93091e155c2c84ec58b1e164c2a98c1c9d87160c2bc8ebb17253b060bb800e9d7f05e40074d218222348275ec1c50dbd3aee0f584649d731fd43f186de9d6f17a43554eb583820a42759cccb129d3ac614b82950382091c0074eaf83860a5a756c173001d3aae10c81b1052d3aa63388ea798a61aaa752c987136d3a8e31c86aa9d43137c5c9843d199d3a7e36f81cf052d3a763d086de9d3739dc65587dd196d3a6617d83329d2f39dc58f8765105a21aa74aca770c61372e6e38dcb13853a4e16b838c93b3327c4ec82169d23171403885fc9b77139c6dd4e8f98f203541bd4e8d85aa0cd2745c1e110220aca744c7b710893a1e2c785910a163072742c5fd129a085c2df892703b61cda741c455052a0a5c269842b08193a063ab8d089cff12942c94e7d9bda21042468b929cf7145c285840c9cf3317c4a64e7790da) (ReplayFast.packedGroup 6 0x44363e1881d2219457e199833505fe0b64591515d8dea108c5ec515b80462e7a8acc1b31739455e40391558f7a211a8a9c53505f60eea8a8c4ed147d453e0f58e7aa29b0bec1da514b901a201c89f514987b2313a8a3c4cf224145161248ae6a2870d4c1d9514181ca278289fc747150d44f60f48ca2a25307b4894513b975e44e605481a6a26f038c4f08f1b1096213c40387490dad44d617d832ea26740a451f513188d211d44428533147d44be0788b18a25b09241ec512b82a63d1e17e83ba9d932ebc0e082911d92092c7a35129832e443c5d7512785b20cba892c4e11481448e0e18515052d44861248294a23f16fc349511d80da04fc0c74fa1906a05b41ec81ed1f423f3288dc1ed16da446612382ca9ddb024c776511789a6157a88ac17b001d444e0e08baea223076c116510f838208b2886c96904761e7a885c8090dad44260f48291189e0a5c26683d8a20f2dac147510582ea3a8a881c0671555440607a818ca1ff2ebc0f482caa1fb3f240bc81f705a143ee2ee8878a06f051c81b50f98a860d4427484c6a1ef25ac4b48a42a1eb25a44db50f3920a3c2a7bcc5431ef143c619a833305fa40e2877c5c10e8617f2876c2390a820ac2875c5c30d253f864f08fe0a1d324a4496830ea1cf3bcc59d8dc9163e19bc41687270d4d439648d8dcca1c701e458c50e185aa11f419a50df827e437609c8b9ca1b70bfc78950d983ee019286bc5bf0bf5411639d9044a1ab1d4c42650d3932625244948c98a1a31ddc36f50cf83d22d1a787c2b303ba3c3a74cc4711d3143366c1840d03d60b22865c7770ed63f2436f824b059543266d9805b059d23de47b82ff0d220edc06486309d4f183475350c7845a2df40fe50c5819605fa861d0bf05922b1c603824b03860a4a860c84d0e7a3c6a85fc22d0592070c60350bd89ea31ea85dcc9b026e2c4a85cc7411db542de483874d129d42d66038caea143428452050b398c223d459150b183b60aaa857ca8715a225da856c1e9045942ae164872505a1408635682cb05a218d481050a980f22e72853c80f150942961aa838ea11f23bc84750a39d4a251a850c3531631419e8338296860328e418089cca12b215c84a509f8276304284ec00706b628ea84dc895063d42663bd85af20f9424e8498830a12f1fbc65b9097049605c40bb800f1a423ad284bc7ef10ae32dc12582cb043e07a46908290a12b1ab4849c635196d37466e88cb6a12330ac434508f86aa42364b388baa1171a0435385b51b1942264b38994a10f19b4353508590ca41f441781c521062abc116889303d217ba841c097140642066908bf8a0ff24ac3ad507d9b9a21927cccf99061941ee2d786690d4e36364168d8ca0f318d44e1507780ce32b4040886d0fde2c7c3f38b830e6241d63968f3b0b62185a839cb83105e20ac58f89c310d941c668f83daa0db3edc832906ca0d741bc835806b00ee2782837c0e502760632836d033100e1b5a835c191031e0394078906982822782833c4cd04b941963a4884ea0c73c64565506181e2304282fc3db00ba0f5a057c00b001a02ba720c17b1c81417658c901ca0b7145424d81c308754166296857d20af0acc0ed8230a0ab16fc30b505392d226ca828cc5f1291413e402881702fa1ab2826c2cb05a24086269825a8b9b173449590211e5d131e4b584c6a09709243db8294a09311f41958a3f07120d4c5ce50478a9a26ea822cbdb1f6d410e19a833320830b64671503f87120c9c1d9503d947227f40de503b8e922a1281cc2d705aa304281bc13502863f243575035848e0a52819c84b109a1cf47db5031906a231a817c52f0ae140b66038beca057405427884e5148240a623490278a7215ca804d009052d40960778b18a04724d4810c9671365407e6908eb0a03b15d42b8847508d2406e2998a40a033351c80a86d6a02f245c4c850158ae215d429c8533202711d45ed50118b86171459182d9066a0cc4220830ea01f0b64198500d940e07927a9c47b1ea5402e50c8a7ca0132ee475c5007980e05c41ed4fff8a663ffa802c1c3051d400e606800f038208ca800ceb91d613ffe23b8a409ffb20244254fb3909a3ecc4274ffb902a1a4c58a85f5108d3fe62a683ba97532ea43184ff786d230327facc5b08193fce23685350ae53fc6175834c97ab2f540834fef8a5a23e44dd4fbf8a32382c7df85889fdb28fc7f5c46d1fd314dc2b94fe78aea15c423c846d1fcb14c451f4fe38dc21b7a7f0cf5d0dad3f7e1198b470e5607f27eeca6314593f6e2c4828f049230727e9c9091fa53d262e085c51e913f662bc8eaf1b053f5e09a81889fab24b45204fc78ab207a47e34fd388fa253a58ac693076e17041a98b149fa30d544ed4fcf84b632ba7e6c1ed106a0b427e5c1e9001d3f2641988350dbd3f1e0bb8caf04920a0c7e2cc1d0b113f0e7438ec50aae39ea7e0c1d9001205fa602c90912d6259c6024fbf88ce160c5858219049206c41474fbd8a5616227ddccf508193ee61238c0c9f6f1f1c3dd86d69f6b1bfc3c04fa99f522d1a7d9c7c70f76203c36b4fb190f63c0a7d7ca6115093eb619a83870ae93eae7ce818d02722c627d4c27d05953e9e189817718f13e96124840c9f470b447d0c4d305953e7e51f8a1f05cd3e762b88575087e14bc23c8a409f37001c4e68a6914b6176443789291e06)))) (q (q (ReplayFast.packedGroup 6 0xb441678c5103d208d4007801123b9474609782f100750f161e7834107d60f9c7c191c9239e15642c383c50dfa31dc8e882cf100a3f2442590d518ee1f3435981910b5e1dd40338afa98ef204c63b51d1a3a207ac15d82350dfa064479a806700ee475c8ee87bd0f92477c13884e709f2478439c868323a94786426919b148224b4238894ca3bf06c41198739158e213412b880f081a103c5ec51dd84e6212c13b884f101247728ebc7cd23ae212c13b865d109e1e4c8eec4f91005476e0d891d993de08ca8ebc7cd04e5475635986ad0cd22bea8e9c0cd005e003a8e8c6fd05a2474c4028fc921aa1dd48e851d3a15647460c891cd80ce08c237ec13503190f161a08587079e0fac1f38f832392473c2ac86fd0fee1f9436f81ed078a0a046278b470e4a019c7eb82d0878b07b41e28caf0e4a05dc0b88d91001d1bf62ac91cd0dfa4744149802f038a070c0968171019e0b3c65787311f921b7c86687ab09b947461248247049609f4096802700622d1c0f681eb0dbe074c20646fda39a15640888d21024605dc0f482d1195e092413e8b47045e420c02b87250f021bf48e88ebb081a0bcc21d51d1914a225c43b8d8507bd47362ac91cd0529473e2ac80e101ea03e447d87f9239b09241258eb1052e448c0bb81e9038a103416886df06361cbc75d51c98102121c6ac80f52391472e3778218a3931d5c07080f90ff23aaa8e3c17d05a12e3e3e48b8ea38b30ac16751c38d9246c66158866a1cb43944334f839f0615644a991b306820fac1f383cf2362470c57384db11f63562631c44d009a318a62ac217188611340268c54a38715648e0c9530b1946fe07a8cfea36712a42c651b18ab20f3c1a083eb07ce02144a981911b5603d43fc858d12b632027c1c95306820fac1f383cf0ab22cb42c68ae7092212a41b9897b09ba3e0c6ac51ab81ea3562860c72f0e6a0b427edc40b081200340b88371200e356c1ea4d69831a064401f815d00ea26764ea89f683a7247c0e9843a8c0f1ab430386b08d9701a403a8b1886830f3c2c585590b120d04365899d1ad20b4422c8f831ab230740f484d71f8f0f546ad8ecc9f07038407a80f904921fe4206842b052d35a64ce86cb068215642c789530b1235a48d64f29836208626b4c805107a307426b8ee51d99267636585590b1e254c8d682cf100a267441e8fc4933b156436582cf195e1cc42c484590b160f3c47d83410b1e254c8d68409095e089410e8d691f9226743fb8292933b3f24402884b1e6a1edc3e685af133a1c2a6b4c805106e36c463bd06b2182212a365c5590b1e254c1a083cf0b1646b409a817d02ee05c440988e9001e20f48d886930b7e440412481c11fb6348414988fb18a600cc36587b7031621140428f28868315642c789530b1246b42528757068233e40be43418ab2163c4a991ad0b1212941a091b7059d0d0658585590681162e2ac816b0b12162c5858c77068232ba63bc48d094a2c2c0b5855918ee0d0626b834107a931de0b582cf03fe327463b80551f0606b22c5c5590b1e254c2c4816b079e162c6b48c79119236141678caf08b23f1c1bd8fc5001a07fa7e3c4590ab205ac63c840906e212bc72b8f8387ba1a5a6b4c58b0ab20f3c2c4816b08ae35a484d4d8581b23e0a6b4c00d00c232bc26b889b91860dea2c5c5590b1205ac1ea8ecd08ae226c7e343cf8ab2146c1f183cf1b0a35a41ea8ecd1136162c2c484571f8f0c7c030805705a206b434b88bd1e45162e6c283e30ab20f3c6b483d51d9a226c17c851b0b16254c8d983cf07c635a476685591b0a0f5444d851b0812102c18f8009001a46e40708d59237e3f1a2c5c2f90a36162c7058457063e002400691ab081246e48dfc12b11a546e617a83a2a357146c8dc4d69879e0f8c28d855906ce3f146b491ab0b1d46f607b88d2a357146c1f191ab124246f444a8c78a37b23f48ddc813107946e68d591b3a3663f128dbc805107946ce243808106652eee2338bbb183936161e7855907c6233c43c8315111e31e21e7c3e30a3615640bb8171001e46cc17688cf10f246d4629858907460f3c6c251b5862a0f8c1a6888f1b0946ce0b5813507c6146c2ac91b102d605c40bb800f02fa04d41f1855908161024008851b0b12163c4a98921095e204c8d9818f031a2134035873d226d46ce6b681c11fb546c67e291af8102063a8d6c9210b1d46ae57389530b1546a629f8cb2a34f077c0ee8c54a34b1e8441b51a388ce253286ed11d01ee138c86e8190a343447407c8dab09c243760c6807921ba28fa8cfc0850bfd467628c8ca3227a08748bd519b9012203c54351998df21e028cbc52d07b546560f6910ea3271d245894ec182e23b0288cc173223146462428572a31f032c862918d801204b25b9cb93051a2dca8c5c5190b12360c0e1828f021e08ba8c4c0770315461e563860b0f461a9a8c2ce9921e1460e4d5898e88a70bec2295181864e0eda8bfc6f90f0945f610f917b9ada0a3a8bccb930b1145de23882fb125a114a8b9c73d22e545d615c8c4ea2e724ac4078722a2e3120419a4f6990d23da4436516f81d208dc13b516d90321b5a8b5cdcf10d21db46e6516992ca32528b3c05b001d459612589c2a0372c6429c901aa2c742dc85c910d15093cde4178f36a2c345841744ead82f23ab21e2cca3078a0b2a8b0ca0d1441) (q (ReplayFast.packedGroup 6 0x204439d884698d332a48fe9201240631a42b4827498d332a413a84e314822c6413980b705620aac405881118d1480e3a3884ea40347f48ffc84f10961c3c3a3880b17b147f63de87c923fe14c48fe51ff8f7a1f242b884e323fb290454388110e7621328fdc4e323f314c42b851f7838607048fac40d001e12c405a8c10a3e71e2c37586d6a3e322e43198f3306c947be40b8d090e7a212c8f4c7b90dad475e68b822e9f07038459b828923ae3e0c68e8b7c9f07137c59b851105060a2428e852523ae3e0c070873923d207ac684877d0ef647b60c8818d1fce01b403c91eb826e2e728f4c0e11a3a2d1a8f3cd2f0595477e07081909f070384233845708b2124c22a86fd1f06477c067837b11920ff463c51df87fa0f528ebcb370a3a0a2426f810919fa2db40f78b61168d3e0e658856c9b0b14ec2b64c2397963b7a3c2c8d110f10f3e09a83c581ee0632181c8eb11d205f20fbc1f7134207dc28e8e7b0a160f3c18183c5183a07ac11891d50f07019c54f43c583ee14741e783c518460f9a1e2c1f70a3a39ec1e7878301ea1e0c6ac83c48f0715640b591d508ae116463c83d5195e0f264648d8486070c0c0fb8e7b1f061b7436d83c907d638dc3c28c2c879307dc73d83031f061b6c36e851d0a2e142c1e791df0f0630746f791d70792433441947838f0a1e0c8f2d1ab1145475e2ac8c1d03d6475c6f751df83ee14741e780f51f0639ec8f286fd23bd47961e786db0dba0c0c0fb851d0a2e39ec28585591762118422b91ab1bde0f0c8668fc905a1477e2ac8c7907ce47943d691df05a1479665791dfa35607aa7c1c1f70a3a39ec1e78f8308b207ac8ea91ab078947562ac83eb0b21474646684369f0707dc28e850b0ab23e0c1688ca302e2096a7c1c3030e722b8e402884c860707dc28e8e7b0a160f3c49083031b9a20ac7c191d101ea2b8c65b8cff0ed947462ac816b07d632bc2c8825b08ae03641ea4ae3860620bc5a7892110da3e0c6158dcd0dc220ac40283cf03ee39ec1e2843d0a3a142c26f855901ea47445718d5918392b8e07a88e90b222b8c1188c4f00ce06c40c58135028204ec657823504b609e40c186bf0f820e3c1c882d9207212ec7bb51d183ee14741e780f5060620bc5a7892110da3e0c615882b1cf60f14285855915ce30b46af8ae3031608c409a861503063f3a7c1c1f71cf624841e2851d079e15647c150119236258a181c3cf03ee39ec49083c50a3a15641818f8388b207ac2c88c23a3560faa4c1d0ef150e25ee5169010860707dc73d8921078a1474285855905a2328c0b8825b0fba0c0c43343c587ce308a181c1f70a3a0f3c0b580f5026a32b40c541f78ab207dc18183c51d820b421e2c1f706820fac1e7898301ea0f142ac89210b1a119c1f38f83100a20bc6e68c2b11d22d3c5718c1d0ee212c4436918d00ce021411686bf0e1232044bd88d8a31b062c19a8333009204ec81c8447125a26ea181c1f706820fac1e7898301ea0f142ac89210b1a119c1f38f83002246346e68c2b11d21b845718c1d03921dc4258822d00ce028c0c58335066642e4024813b05b240e41818447125a3c1c4da518d83ee0d041f583cf130603d42ac842d8dfa0b420fbc34107d60f3c4c180f5078a1564490858d07ce3e0c22c81f70012002c2168a55095e07ec20486dd04b6295e37e82ce94ab07b4112854f969e219a216c00908b203d42338921105e37346158b4f03f6072460e849b044a0884258886d085a0214364818b066a0ccc2da8049027640e4385892d12062522216c00b0d7e16cc8e841f786820fac1e7898301ea0f142ac89210b1a119c1f38f8303ee201461582bb11d22b8c60e81e90962003c1b884dd12ca26cc4dc892d0a9e295452b8a3b14520b5419a832f00d643a20fbc3c50ab224842c6845913060d041f38f8307d60f3c0fb800d18a2307404081fb0e56219c6d587ec83ef1164007817703d207dc16784af169e1024216825b17771ecc6404983878a1564490858d1f060d041f583e7079e1fc48ea91df048e260c14b8bbb08b20aec43388690e5607ec8c6867697770f143f8855906820f9c1f58f83124216348ea8983052e03848ef82470492020423383cf23ca003c01e817705a2373461586e103162eec199813b05aa0b5c8f351e5878a1fc42ac834107ce0fac7c189210b1a47544c1829701c2477c12582490102119c1e78011024647946e68c2b0dc2062c5dd8333009204ec16a91e785b22c645168ab721d224644a451e585a2219c434817d0d92270a4c1d1df049609243f8842b095e11648f281cf1b9a1b7c168886710d205f43b086c9127e23344c151e595b6478e64088bf1305477e3f88d81052a0a4c640842b005e22fc25781d708161b6c4c151d58ab230748e7c249052647260e0821d1d8232ba63bc171001d0f161e7834107ce0fac7c191c90ab20f142c68c1d239e31dc12491df052608748ea51df84921fdc3f286df03da475637e8cae98ef0f3c1a083e707d63e0c8e48559078a163424d8c1d239e47543db87cd0dfa31dc7e691df09b625f465782cf0dbe088440290d50d662abc8f0c5dd114d477e63b893f119a21e468e8191010a1acc2ee8aaea3ab0f3c1a083e707d63e0c63b91d4a3bb201442551d787920b428eac3cf06820f9c1f58f83239215641e2858d183a473c0be884b100a) (ReplayFast.packedGroup 6 0x94c1678dcd0e12292c4e291f592c640fe448893c949711c423e91f4907f021c042835b00ce119c1198329065620fc525840f082211f44e2903f10da21ac3828e9d8e623a7281fc9c50d7a1b0c81f852d08ba23a42068551214705541dd503f8b1a16441f88391020207145c9851d08c636b241fc087010a0d6c0338467046610f423889c5207e103441f85092146076241fc59307d6428c0ec923110da21ac6e387df0e6220fa918c8eb0d7a055461f50a38db21b6c3829230a07f271420484312465292e043808506b6019c233823306520cac039807f2146102420381c3039610c421c903f0dbe1c340f88731001e02d458c8a4b14821224921892109d6490443286c3248b1f5c667524180fe01cc042923f00ce217c92080cb1e19490e43585930d7a0fac1f891f782aa428447683b6a07f076c042807300fe019c36e81fd00b647dc3ee87db0f42490443585930b1a1af41f583f10a5a055485084ff020240fa920d23f197947de8fb9233138a48fc0d681a50d7a1b0c07088250fae48ec61a523f87d60fc491ed0a11e2148ce2c9858d240315941f551f79242219c3d58c80a147021c042835b00ce119c11981db065601cc03f9233038a480436f87df241a428c28e8921052a21b40d08d88a147021c033807f00e60214195835b03b648cc2338233038a480436f920d0fbe1e248fb81ef19fa003c14a80b509be2c644f08a4b148212244b58545132226544a28941120e428c41186d6a3ef2e4c8fb840d052a018402d84b101c2046c5208b19071a0d3c1a983eb0aa20f52919c4670466076436c86db0dc21c14919923d10ca20fc78481a7035a03841f583f1214213fc1c4523d8d7a1b0c412883f11d21f5c43389c5247643dc4c78941136548ee3a085c1247324ac3915233924248c64368867107e1af28fdc4df097b04041c8435b865201cc03f808700ce119c234848308ea0d6c3be8231046612f48fd81c903961c248fa8ca12461489607081a6a3eb07ac0f491f484b3003c12c81e8a3f7021c033877d046606c4042823100e601fc8fd8439038e4894919523783da1b7a91ac9630e6a1b7c3d387ad10cd48ce3be9231937e48b64b19227912222a2912c77d244a1b0c650920ea44b13dc3eb9227132a07a400780b5163225ac52051fb810e019c3be823303b200bc0d88085046201cc03f9225245a1af491891fb0fae13dc91351fb99521df49198b1923f62902919c1db01d6052c9198805055948ce4df88670f6e09ca918c77d1b9a07b40f5840d0962290458c80eb0c3e48bc2a7c9bf0a9d48be3eb865ca45b48940d381351a5a1f5c27b922717e205ac4768c690775489e65482749a5b1df44df8d8f1a5a21aa912c1db0efa1b0c0d3813518d2483c65482aaa41f41f40f68b1e98d314fc29e816a955726fc3f68d8e897b021c042846706b6019c241877d046208cc0e181c100fe01cc2348475240a484436f920d097a0cac6348aaaa41b093c128920c98d3076c0708cfd023607bc20684b107220e34520856924162c6406082aa95571df463487df052a1e245554c698fbe1b0c43287a91bbd2aae26f8aab24122dac0f7800f016a2c645ce89e1139a2adc5208a7d13da14c4081896b132a26443e88917150a21c42cc88230cb626e447486329557137c1c8838b01da0d3c8508b190ace2904258840d08ba11841ef888f11510d6e23a848308d20cac042807300fe021c033846718d20d6c90292110dbe092c9079225168e07ac0f48cfd051e0a4426f8b3716d61edc1c8838b132a03b4555522580ce021c03f8073240a484436f824b010a070c0e084bd175e08c465790cb180e1b1c0d381ad07ea046a907c46700ce021c03f807308d211d41ad8483240a484436f8789241e31a40428cf91da12aae2618c10897b07ac0f491f686b731a423a846906520cac042807300fe021c03392250f9a1f243de84bd244e047c9158aab11da48a478d89e117b60d6c0a683b6a44f13cc913922f245a29044ef81bd04e148b6279922ca45f13cc0748b19148248b625d8570a44f489c07080e915562e7454292298e762034426522789e60e2225ec7bd0f9a099c132920b0712047c9158aab11da0ed41db84bd017e2e2a912c07f00e611a423a9225241608d4634832906560214043806708ce48a491384e30ad2290458c80b5245a045c00791dd21fd48b603f8073163202fc0428067076648ae1f28bbea44f489c8edd1db04f5489e05c9226a453482c279838901d2489e58c8a41097a15c2912c47500e64894279827704ea03a400a884ea44b31a423a8469010a01cc03f808700ce119c91284e31482277c58c914b016a489c070811704e6003c0d890cea44f2aac0758273240606f2912c46723b609d2714c10b1c51488e0f482b7001e045c0d2514b9096452c427522182d62efc657810b022e3f2a90fc16d059d4876409884aa4372d1c11886ff0ed61b7a90cc28f03d62daa90bc8f921420ed290ad21305220a540e08b37175e07ac165521399fa045487f50a186a24282634c46700ce021c03f807308d211d42418c69240a484436f87891a12483e39d920ea42307143bb8232a41f1ce43a3823104661b5c0e181c113c22f6c05a84b1241b003c0f7840ca41713040628c10a413046c2928294a40f14ec0aa82b0a40b1dac1188233240307c40f991f6a3fb))) (q (q (ReplayFast.packedGroup 6 0x3cba082c08506b6119c58a8e5b07e20fac41f8329065601cc03f80671cd604740d381351ff223b41dd83b70a5a10fc1a990a10b1a273420b89ed02093fe609a8ed111d63fe2735c08506b6119c58a8e5b07e20fac043832900ce47ec2c6925524a239aa92ac52d11da0eec09a8155034e360c851ccfd03d233ba735c35b08ce021c0428b151cb60fc41f591fb0b1a14b441f832b00e601fc0338e6b168e33bc0e08d831e1223ac40b81a701c20e441c689bb082211148504e6b88ba3ef40c9810919fa07a403181f11a22428c119829309a609742068e6b0db61e0448e50a3838a1b7c800c8d90c7e22f43554fbd834e2fc402d8f091bdb07047ef4b15810a0d6c2338b151f7a0fac6f64fbd962a119c042835b010e3ef4851883f06520cac039807f00ce400435b91fb0b1a164c22e81a10336494492a8d83081a205c26984d1052a0a3c3db8d111d1207040f885f7001e195c92bc61901bd49560e1912304661cac68852518a5a20fc0428329065601cc03f87cb242e494422288eb187e26ec1da92538182205c00389f502b14946850838b071a13a40768c10a42f105c2088996a3f720fc1ad832b00e601fc5c9843d242d400685186c711da0474800858d09be0e441c58bfd86a62ff2800c52d08ba0eec5c9815503da07a48004b1588ce02141ad80871f7a428c41f8329065601cc03f91fb0d6e492c58a923ea49f1f245424b1588ce428c4768b1503d639ec2c6852d249e11145f14b1591da20540aa8b151095493e1da83bb2142055420781eb18421032925c7cf09fe0e441c58997132a03a420b88b709862c6451a8a4106ca10fc222924991da2f8a8fdc467010a0d6c7de90a3065604048fd84ff072147ee233808506b6021c7de90a3020220fc3e68329065601cc03f924923f607ac8ea8e7b0b1a492c926c5f70cc147ee233808506b6021c8518101107e1f34195807300fe47ec2c983eb07220e3427c8353249e19842cb8b9ea493119c85181012492137c1c852498e76119c2c6859324960faa7dec83f010e02141ad832900e601fc0338467168e08c439c8fbd07d60fc4924924d0b19493e1398c890cc147f6139866123fa3222926c52d2496070c6c188eb102e0eec1da8845137203040aa835106aa1e3c58c86b715a21f2c4bb524ba496103c29689c111d60eec1da80c12142001c22289f51376204c0ac524b9382360a924c08508ce019c043832906b620fc7de819b04621ce45a38577086249245c9840d099a2704657524980ce119c043808506b60ca47de857703360fc41f5843d0816021c042835b08ce019c1188739168e1bfc41f832b00e601fc92492170d6d49264768431249207644e0800b1971492626f851d04fe32bc1c5881502aa0d4c34992319e92211290bc4df07220e2c08090a10a3a105c8fbc7cb132d041626f851d0722265c3e581049f7b2d1c2c985911c8610c429684c9034a103409a85551e2323ac1dd4e9d8f96211272dc087010a16442c980671e1a06b4721924708ba0b0c02d84311fbd390e5a382310dfe10c401781d9051120fe043835b06520cac0338467107e08c43be847108fa019c0438085168e08c492486ff1d3a0fc46f88c2f1bf2390c72d86bd005e3d340d24e9d810e019c0428b470462492465b807300fe3ef442a86bd1d3a475485092171e2214b46d94fbd810e492465b808500e601fc7de83eb214223ac91883b7076a47dc09a852d1a5e0b42924c087196e0214039807f10c2215c7218fbd07d615fc85088eb1e220ed42a68db29f7b390c042807300fe019c78681ad005e159c78491f7175d390e043808500ce0fc470d8f0d035a2ef44748117026a3fe42b3483f810e02141ad83290656019c233883f0eca1df465b821f08e211f4721885d10c224847de83f11e1a06b408b810b22cd3ef6042807300fe49247de83eb214223ac2a683b49f7b02140338f0d035a016c0fe8cfd0816101c22e8fbca4930214033924902d60fac0d6524980e601fc85092411e22137c12582929c87021c10f8cb70efa1d9404290a31c8607ac8ea807f00e642840438d2f196e49244348f110fbd4926850885b1e22092c5c982929c87021485181db1c8548fe1f58e369c87021c042807300fe3a7491888252476390c58f8869247e137c920c08500e601fc1c8838b01c242841f58f0c9c87390c5a78869247e137c25e851ca47f36c42c98f1121420faa721c789247e137c27f8db11c8548fe1c88ccf01da1f4458952319cee3a6c74b92410fbd428e1f885930a26491a74ec6c321460fac71b92411bd920fe043808506b60cac039807f00ce119c119883f0382071c0e4923f248e0fac1f88e9d0d8604041c8838d09be13e42c690a12462360a74ec86d1d3a21aa851c8eb0a9a428c35e52478b261644264924388ba103291fc087010a0d6c0338467046620fc01781c9038e07040ed8329065601cc03f89c508e211f4921923f1952069478681350d7a2094156524383da07ac6c18dcd0dbe103412b84b1059e290409a816b06062c641db835307e2292e61b8588907f021c042835b00ce119c119832b00e601fc41f81ed03d22ebc00780b51632292c20781c3039610c46e686df04aa0b3c92189c50afe11c40d28a4101c2042c2738390a487164c43383f1169e2c7c920c4ff0979292e0f4800f03d607b42338d83081a) (ReplayFast.packedGroup 6 0x284a6bbcd770d5d4a6e3e687b71bd20a5a94cc2fd065d4a5e2798570915f22bc4bb529588ea13bc2b75293a27e290275ac00919fa3ad2948c7b915094a3e0c6818f01ce4a360358b9ca5170704005800916da33f47ef8297051e102c3d3825ca51333f40d3528783be07845daca3b17694a163a3873b21ee2652605c07318154a0e34586910096175a940cf09034d056e05f815aa4ff290481c8b1901fe0e4293ec4f1148149ee2788c10a4f3039c58c527780ee03cc0c850f59212253a458cc8b026e04f4330865d0b2e166c6308b1911622c8c6dc892921e949d62aa8588a4e70204773526d8b1e164c22a926c9c2b11bc70a4ba5818a13045d2527185b20e32346c54b0d1947ae09e91ea9f0327447c0526f84ee09cc20d8b9ea4db13442b2526b8ea6467a934c59b0bfd499e09e926580da0622931c43503b1496e001800524b547c606491f0a4c317642cc85faa4bf08e4155525d8c36197292dca0513c208dc13b827309f206f24e0c2391381496620a8bd8a4ab08ec543525380e23982928c4ff180930ce11a8c32a49706b48b3c2330462032c0179166a48306b40d5809319f948c67778cfd012605a40d648ef91de31828fdc1ab0212395a788c1631e1204547a54c059552265460289969bd31f2c3e6851c9b3723d48234c3392ca366a5fec4a90b26313c1198055248e11740fe84331bd127062738276907f12a42c8468d8a8a290233fca39147e27f45ce861f01d619642cb85f3037a1a3405f827886b723e47bc8a3f173a053430f8690854705b40d64105820a20fc1ad832906560214039807f17fa0a8c1f888eb0cfe270423e90a1076a0edc2a18a3f173a02dc1c649c191d619fc4a991fb13820e2c1da83b7082212cc05b8c10938342841a99217139a1f3c3e58ba085472ff4082883f010a0d6c194807f00ce30cc0d2813524820eec1db82a312a615340b688130d221a4c06485f524610a8e5fe83292482019c042835b1866069409a883f076e0eec21f84671e220a8c039807f0ea611f485089c0a48323ac5fe4f11826a14b478849c18b12146c28c87cf138247fe4229049902605b2619cbfd107e021c042835b06520cac039806708ce038482491ff023e046c08b810b0f9a003c6198739046208cc0f481b123f930ce3e685890a5a2114407880911d60eec1da80c1186547fe0708bfd107e0ca4195808500e601fc8fdc8eb0cfe0e341c884112141412607084df072237b68248c3697fb0a8c082883f010e02141ad832b00e601fc033846707d62ff46f68f49a456156408592210b12488c7214ded88ce019c043808506b601fc039832b107e04141518bfd1bda0fac7a485890a3630dc3e79049034a05bc8a7c8151095412608b810b1c8607bc0074f4988ce019c043808506b601fc039832b107e04141518bfd1bda0fac2aa8551081a39ac0d2811f1e1b1f347824e6b8ace059c8fd4ded87d6146408d8589034a2efc2aa856702ce37b25fec3eb00ce119c5fe8d7b0d8e05bc0d280e119fa0e341c8834f09be16242aa8551081a33bc0308e5b8d0631ca6bdc3eb023a1adc0d28bbf026a159c0b38815038208cc5a38fdf0e7211742c484df0a3a23a434986910722211405e8f4897fb2ff435b924b12a607dc3a989c097fb0fac3e681010cc20e442fb84df09fe27042c542a3907e021c042835b00ce0a8c1f58e591e1a06b40b7816b0ace205458a8114854720fc043808506b60a8c1f88e1b177a3c3440a811f02362c563e6884a8547041441f808506b60ca4039807f00ce23ac151867f162a254c23e90a1076a0edc2a18135080a069c52880e10a06412258ac07f00e60214194883f020a23ac33f82a30656271c58a8411242e0e2c1c887cb17f92c561ad832b010e12249208a4709d228ea33fc43f088a30fc1da8be324a626ea151c83f020a23ac1ad832906560214039807f010e19fc03387cf09fe492c4ca8f5f0716130c151467f9cd6254a082c83f010a0d6c194832b00e601fc0338467162a396c1f583f1020a19fc3e487bd11d6453c1a98b9d150a1cec6bd467f810a0d6c2338b151cb60fac475867ea3f7071c7ef467f8cfe0414042835b08ce2c5472d83f107d620fc0438329065601cc03f8067229e0d4c1a882a3800e27d458c82a3148210fc1dd813502b2069c070884b23fe0a8413942a3882a10448fd813502da0eec42582a304e947ee0d380e104f5453e1da83b70a5a04d42c681a709be03841c44e6b88e211f491e49bd8b1a453c168467f820a02141ad8467162a396c1f883eb107e0ca4195807300fe23b433f87cd020212f427c838d13ba42842e18445111919fe735852d06b602142338b151cb60fac47683290cfe04d41dd467f86b6119c58a8e5b1cd615dc296808507d601fc039832b107e0fc4082924b010e019c0d381191e2e47ec5a382310dfe0764207843901c223b433f8c8112ca0e348508445102626f28fdc1db03d220547fdc155056535ae203845d1ad539ae03f8073065620fc042835b08ce2c5472d83f1020a492c04380670b1a137c73d84bd1cd6069c72181ef1e2d39ae09a807f00e60cac41f808506b6119c58a8e5b07e20414925858d1cd639ea7fcc1db08c939ae21e835b010a119c58a8e5b07d623b408283f1107e021c194807300fe019c1db835306aa428423e8ffb03d6204c90d86910f12)) (q (ReplayFast.packedGroup 6 0x8c2985c065001d497e3d8825c84c703dc13180f524bd4bce1b383d6a4bf32844694ff790ee22a21cfc8e9073d364e4be86de9ac327344f2808c99a714c429b8a3e873f20946b04361a3d6063a18cc53b16ad098e07b80e101ea234c1b0831904c64c2c9788cd30af20e7c25292f107da0d340508f2d19750e7e978839f19a712941f692ff07463fdc1a647d58fce2c7c42e8d92853b1f0c3ea8a8684c7334c07b80f511a60d8407780e304c624ac411874503c20a7458c87230b924bba14ec26303c2208c07b80f511a60d8418c829d04ca0ab41578135028a14b434192f2853b098c0f08cd30e8a208c98a81bb04724c4c109426381ee03d44698cd304c63d7414e4e7f920e265a14ec0ef01c6497c40e823b053a2c6409e81dd05590a7607b80f511a6497c11d881d1cfe098c07780e3262a077c98782b10a8a0a7298ac263055e1a340da8274a4bf334c07780e3194e2a1c54291eb173a01a498a8a87194e497c989820ea62b06ec0da868d05554c4e239847f148139fe07b80f511a6334c07780e30f8609ac6538a87150a47ac5ce8e7f00d21a3423f820ea61f051409e91eb098e2a143e19088a61703dc07a88d306c20c64795530783ba0aca982c5c50d25497e2a2925e9e07241c7d78f02872b0e5444783d6904320846144cd381ea03dc469836125e90a7614e81dd194e1f0c66952ed938a296458f430987720eec1b18a31154a0c244ea5163904626ea73fc7c304ca1f5465382aa863303dc07a92ed11a60d8407180ef25de050c4698319138a153447583cd077627540038b9d1462289c1dc82f711060c34201844106c622e48b1431982860fb473f8c37091a0e7c3c28319069a4c0e033818e9cff050c1f68e7f251b020c0c74de585f20d32647c5b10d0118be31a868086c3323c13180ef01ea038c1b0887112ce237c7ae8f67132224246f2892b12822a14946862e9bcb26cc4da8823260918be199833505d2286c18089cd139e151409e804d1bc90d8607b8c8f04c64bb407780f501c64c2c1b044c793aa278453b93070dad0d865ad818f1dce04d409e91eb13aa2c645188a7706c218bc886930f2606458c238847d1952131c5205303a626280c3419302a61f121c673930ea6271ad4905907b1dea270a985c0f7191e098c97680ef01ea038c0338085030a01ac0408cad26164c4441286911ece3cba988d20b20f71afc30b8ee520f54c2e35f88dd11d623a4985530f993e2a12986c33321d22522985d30323c2180c83d53098b62028c30b4d93986e144c2c18b7703e6364a983c62f22194c16543868ca3c31dec50191e10c2d4c0e35a920b22094c062fd85fd0dca16b2263c68d098d323e97680f501ee323a97dc1451831323e6498c8f18314b961f18367074546d65408ce314364baa649c8d11659323e4e281431be92f766658948872f1a0c649426384c6038407b80f525da0e5c0348bdc872f137c97283ed072e4bfc1d1878506d246d21cbc3ed094a162401e83cd0d7e0e5a1e6c06d1dcd0e5e3bd80ad046211740fe87310e66219433c861684c7098c26f80f701de03d407180e1139a275458c8a1b151628c41cb88d309d613f497c83cd191e0f8c6f983a305a61a3497d92ff87c612941758d730b114bee97689c5125a03bc07a847125f64c04157894d1292208c97f530188e2113419752ff920e1d6a647c1430a8e0ecc22682aa879b038c0778b1901ee03d446992f904c6077c1e68c8ea5fb234470043b387660eec4598362991f038c0778b1901c203dc07a84df072e234c97c81df09fa0f8c1d18785191e0c546b186830d1a336a647c0f501ee038c0778b1911a64be40ef826925f90e5e07b80f525da038c0778b19139a286c13484df11a613f497c88d1072e077c64792fd88de02041074c8f991e3b7c239820e879b050c2a382aa872f0d3c1cb81430a8e23ac1dc4397872e1e141c9836906ce37cc60e89c50a96162449683cd236a11c497d86bf0ef6280c118889303b6185c66d907aa5f702144e28335129221f417451b5981a46d297cc4eb09fa290297bc4e309de290297ac8d11dbd3cb644787849d2b3cb474a52f387c231e4978c3150f094bbe4508784a5db205c7ab92dca5d70ccc198841305d14ba623a8574a5cf2134425873b1e354456355910522294b9609e92dea5c703d446952e18a1e103296fc06b031d4b7607a91bc9837222c0288c1aa5b713dc46952d98f9e234a96bc6b30d4e482e2ee878495bf1acc46888790bba1a9c31a866915bd40361dd83b905f60bf4905909d201a0aaa96ac8e9104a1a4a969c6f300462f62968c9d1151a1d72967c89511513e4e2e18f92a46f0b3c168824b246d4b3639e8844a5970ae46888292a307460c4a352c98bb61b7a963cfc9258b0b1c0e58c4e8c9300342ef8648a587177418f52c18436475a151c0a905454afe0b9864104aa1ed41678553130133b60b98ceca433086c90c52bd90521f7c43252bb985621aa95cc92b0e3626ea95bc80915094ad615b9106a5631a8435292b0a56700246b68d110a4a0a5414b824b039e1b7a892c4ed22494ac6165845d059d4abe004809f19fa2fc2956c2b7051d4aae5438ad0a5533d7c6dd8244a54f0b4c1c852a58b5618cc5398a5aa5474a8c43287df0dbd4a8e3f58864a017402c31952a18fbe4a7e1258290a53b091452fc5ab14be) (ReplayFast.packedGroup 6 0x251a9b8c0f323113dfe47488251252172c4dd852d0a9615149b4846717b93d4607c818b188201dc0358007163229a43469163137624a42eb440187ce129456c8d7326d245e412f8f50840f1dec35c8207263e1002103c77b26ce1ae49b88f7f15e6081c0bd8ee50be21922579c6b9105a176c77285f115e54dc635c877b0016003410386d90bb64dbe2de8616a6db1a0c357536b911601444e9527581c203e477d851907c6123c93a53698a320f8c2c443cd8d720f329b3c6b925794d1607080f926894d963ef87eb0dbd4d7e9af80f9031a49dc6d58d59026a04dc09e808513c24d949b18f1f810a019c07c8cad0d724d9c330865d0b2a186430b8f1f0bbe431c10381b109fe09ea9b3c7b70fae219495e882d1b1a081c0e28009001a04b4719536595de254c78287c523dd4d8e40b8cbea6c3196c32e86eb0b554d7e07c853f26ba13b4270857308d228fc0c6927723d54d7629f8570a6b7259c4da53598b36165c69b8a871e394d5e23d82dd0669498658c89e1164629c4930535588ce43c29a9c7d3036e09ca9a8d2d30cc14d3e54387d30b2e1982828c5990cb50b8e171842120a14d363a785fe9cbf1d3c72f4d9b855613046cd479d8f3a26e29a5c88b0bf54d2601a834ca68f2c6451a53418fae2652928c7d724a14cf63eb827aa65713e41c853278de21b944a3532395a625da98fc5df0bb6081a98ec7b70cba1fba806c231046607140e086df03e2003a7bfc4a5200608c411981f11d79304e4968441129927b645e88d688031fbc35f877b155e0f366c68864828724846e5410791d615340a181070771081e95e81bb9d7a431a083d323040e4c9c0a18f7f06a206ec1e689cd13da0634131810683773dfc260840103764c8c99388eb0a9a050c609854d0562208c8064c1382863b9c6098d609eff23ac2a68143077606ec9918309264e23ac2a681431dce010c4ea80071426281c0c682631b364ae47bf531b838a08ca97ec2fd05f62c645ce8a3f146a11f4821836283774c8c184932725fa0d540dd8081090e410a6cdc2ab26560aca0ddd31f25fa0d4499183090a9a050c6cd8069009a06ec50b818705560acc131932a83774c4c0dd81869b374c7c97e83510a9a23ac1849323264e2c649898d9b13c2458c7cc892d2636207436b87511299366e98f92fd06aa0d44184886f11124ccc56888eb0a9a366c4da881d12ed4bf610392fd267a4c8c1039327263a15340a1818701c2098c3f7851917aa0a540ee9340a68b146414a5341846a0aaa99ec54d23220c220ddc2ab0376083a99bc6bf17063bcc41489c2a6674c4c5918307111229044848948a647050c99142078286063499388eb0a9a050c13180e701f2081c77383bb00862c644ea8007146a284c50383b92666100c26184c1136a26e4155871903c94cce1b188b7136a26e438c844f103a079412182aa840f23ac2a681430772039c184932711d615340a1820705560acc2609332840f039c0ef81dd028649cc7738205040e0eec7cc888912990c2618492731dce020c4515333903a050c0c68ee704c601a45d15205900a209435a8868a16306dc0da8a429e67310c2fe8a8314d21762184c1430612098c0c64a59919a2cb2194c40703962e32184d327263a23ac2a68143266642c499b87df0dbe0eec19489c5061229645c94329831e15c42b98067008613c4233844124090c2619481c30a9a050c475931d266e1fbc99983b921621f7c36f87b70efa4c9c4e284a914b236b42c68565124e1cd425889bb136a08c440e8825116e019c6e5818b01f2039c799830916ef166432b43298286063447581430a9a4c7499b87ef26660eec85887df0dbe038407c80e7051e08d45bb818f0ae215cc155804309e21394194844116612dde4e284a916ee16342698564a66f4c743be854d267a4cdc99e854d263a4ccc858877d264e23ac0e19341138a12a44338dad0b1a1cbc9a1c45f207d4d060a183b90776063477385730ae202ec021841108821394608533da63a153499990b111d6137c99e81c30ae21df44e284a910ce36b499fc805124e26ea99ec77d170e12a428a8c4f267a08ca858c77d02861fac0e28d9901c20a5c1488235099a0f648588c4ea67b271428c924726770fdc1a55337852e0a4c066822f08ce15cc2545333a63a1df43f889bf1b1e219c99986b5105220b436f81c51b324cd607080f90a4a0a5a999d31d0fe21df44df88670a9a393c99a86df26661cc477380670462119c2b95335a63a1fc43be89bf10ce1eb499a931d0fe2050c99b82952673137c5ff533781c2063299ac7f10efa26fc43387ad1b1e12a428e8593052a19dc1ce86c907ee228a999c4a90a3a164c3f88d8f0dbe1cc490d834b0c2a0fdc36488d29c9f1b6472753318fe2363c6e586b5105220b436f81c50b722fd2997c01f0bfd4cb644985eea657207412150fb919a43ea612c8651b1a1b843b68c2518c14ca611d881d0561458e4959162a64b1104226820e9e6722e41b18f330c651c8639081e4a63b4c9498e9327828606340098ee6a64b23ac2a6814307724c8e05d818ca63b050c2a688eb102e4c7c98d931d05fa001c503884d24e60acc990c71503c94c7e475854d02860eea98ec81711d61534599931b1f32010c773531b889e26ea98cc4d701b2097298ac1d70dbe32dc98a5317890a020c638531583e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3fcc5a784ef0f6a437431a53d799460b2c2968d83026a4f1e0c685711fe6038c5884e0f86ae30ac041808500ce4f649b293d7196e4f1c6518ebf0926098470753c783d607a4112821f081a0a4c14893c70a122dac00783f90062336e66d834ca7af019c04193d926ca30ac042886727ae07ac20693db059e13249db821d0c5d4f6e0f481eb02e63ab480181c1094a12ac14989c9166d4f6661581ed0eca4f5e16593d3a21e3ab29e6c3c50d6918be615808300ce4ef4317936526363afc0e081eb03d2003c7d5d3c7081918be0338083277a0d5c615806d00f218bc5a793c3279a1ad407b93d310ce2484828846d08f243747d553d3810630ac9e18357043e328c9df8d82a79b4efc74d462f80ce020c9de8c2b279a32dc3b8821f03b20b2c01b802f026a063407b86b5163e18ba9e6c06701064ef49e88c2b046207ac0f4840d27a61b7c9e688650f4637529e6cc2b0d6a03dc9e68a56a7ab13fc1f68588a7a730ac0e48ead279a0b3a9e8c357111e22f41d253cf8d6a1a029e6c52d16ae154a9e5c8990bd94f2644783a4a78f05cc32082cf09aa1ed275fcb4722320b2c0e08ebea63732dc98d86dea78b248461053c3994a26fc43353c189de43729dfcff320a214f423c8571252e437446953bd83da1d9411853bb985607b4112883125460f1458f53b7a6ca0a4a9dac46718894e3623390518a7a15ca1abcc2b01060214033817d06ae301c7e682d1059e07ac0f4840d18a2135c12b800f196e1b7c0e482330d060f6c19d83de86af05f46158083010a019c24f8357168e33bc16582d1046206c42188435046a15649dd8765196e1ec43d387b304aa1ab49db86b50fae13dc13a4357985605f404181ed03d20d5c9da4d15979e4eec3584357810607b4042849f00ce0d5c11993b90396190436f43578c32020c0f48085093e103c0be8c2b00ce1df465b821f0c8218d43d8800f059e0bbc296855906ae0f849c6834c86af05f4042806d010601e403380f90cb641442ca803b025e345427a856d071e0e4423682e7143627341ab8a38a7770f4c1e3834ca77308cc11881c71f954ede24f817d18564edc0e3821f086a10e400782d119020c4c430834d078e1ab29dbc49f02fa2d1c0f493b58d062f3c3584d1598561fc49d78fa515b2148c68a4fa5980e0b4416781eb1f494ece2369026a76342a40788b9ca15306340c8803f21514ebe0e181c5180e4eb67e49236a52304f40c78041056535263c789b6916706444598077031a3424782938f23d61d2494848b39d02205c6a4853f020e06347f58571007e04dc27084ed1ac228fc00b8a33071a0d9445988b713714eae3c6879b04e54ea645e88d4a74f26cc494892b0bad18a65ce862913b54e9609e806903114e8e494892d125617645348a6f000e28ec2d08b2311be25cc4dc505f87ce417c1eb800f062a2ec40698879186e103445f84dca7370bac6b9939a9a9335241e853a1831a064403a91ea913731e406a889a9a933a046a48d08a73f0e341c7841905cd4e763e688d2a7371a0c5f6539990ea4e5e4968bdaa72b0d9451b887482570024006812aa72727849735391826a0f52868c76b21a10f466cc83d0a71f1cf4408884ca5ff1eec405884a9c6f1ce468d82311a870d340308cdb912a0c821e8c3e71a860f4466d8c0d06d24e3c71b8df125fe0e8c6bc8f04a71f336c05683d1270b1d4c6844cdb87a2350c66d938f1a860f441f38e37113e205c65f87849be33d6428c4cdb914612946f889c71163233c21b43d1894a350c1f3938511624e3c97788b1094a350c6f883e7270a4e3c3bd8233036208c49ba89210fae0f442c484df04f50f460ed84a507ce14b42aa8d7305d60d3421b831307a20f4c46081fd0e62336c303538f872a4e3618a82f6872b0f9c252834d05d64bfc6b9839505ed22c62528d431be20f9c9c28067181a0da44588589186e2ec47eb83d4916330341b480b5015a019c49083e70a5a35cc2bc82eb0746043c4588112a71729bc58c859b0bf617fc3a085d891631f5c330859b0b2e062409e926f054222c267dc407086233ea9c2c9c50efa164c2c88bfd086235ca71bc9531c6d4c3e0d8827a9a870f9c2528d430b12164426f9385138a24841c8838f05a60d3c9c58bb1062645e468e8fdf0362064400b827b04e23d740c687d7017e0a7c09a930f07b623748b1538b894a34741a6538587ce12946a185910b12137c40b938b138e4e249c28e7aa7170f9c2c889531eae34749c353899a3621326a1cd7307ce350c71b892112a6205c0c880671e0a213439c875315b22c3c21b4d439ae615541f384a51a8613fc1c882d30322019c1a6831307a60f447ef81b10396071c007827b19e61f3c3eb86b51b1a3e326a1cd1d1ae639f429684a515b233bc0ed895f138e21744308cdb1cfa12949c385510aaa15e46b981c315b233bc68c82931fbe215c02d925f1a854e1e1f3858922f2137c9c2cbb127070e44169834ca7031fbc35a93810e7232dc2ff86350b2a1a029c0d1231ae64af44328d8d038a38cc14880d902ea0f529bfcd8d26fb1ad4432537b828a062a9bcc25d051d1e1e1f18519094a4bfc2c48d730f0e416a632c3e30a3231929bbc3e30a321fbc0938c65a2460a5c6b981c10b12129460e8c6525c94dd63bd8401894a08cc0e08400a6e7001c58c8a691646175c482892b0e22) (q (ReplayFast.packedGroup 6 0x12a4696886d10d61fc43f48b4f0e5e365448e89629af71df425480a90d8a34b41184925895224946bd877f1af23c448fec9630e1236b2788c4a91af61dfc05482310e6a118c44e893c9be322e41a986309bd71adc9404d7b85320fcc1f88ff711ad31be11881a310d5249614c83f307e212a42038c6f0b1a10cc21885151af224943be8dea9af312a43bf80a9046531be203840924020a62492c4ff0f9e24925fec61917912cce35b81a6924b265c4278903107f1ce49164299895224949f38299107d27ce39c884c853324944e2881727ce3d5c14c89250952070c4af8232853324949f3840f080e10242548067160e02a45b689f3138a205c7ab91791726070c0848efb0a5a159414787b7049e211414c873b0e8e090492588e917c626e487b844f1593111419949f3895224949f3883f907e164c218851517fa1ce457f877c924b12a44f9858909be24944a989c51af23c445998ac9035e37b472191671be2016c3b5852b081607f2564c925138a254c25489f30b12137c6bc8f11166604d447488171af6228c36386911eae18648bc851915924844637816112be400a6bdc925138a254c25489f30b12137c6bc8f11166604d4474883b102e351c96a86911eae18648bc8519242235ec3bf86c1046208cc3e581f304fe0a344ca86df12ca1ed26bdc619102e3d5c09a88e90d8e170c2e085c518de159c00881c11af62df416c87390c5221146c3c7c7150931be41d88170a9a31bc4dc81db03e6259415a8eb91b0e1b7a599c13511d2205c04d8b0701522db42b380b50a9a0eec17f82fb1666351c1dc8691279a2f8c45c89350c623dee53d8ac09e2324946bc88e9138a12a44f9858909be205c4a98f111a8e3d5c8bc851923f610f48fe81a500ce02a45b686c726b231bc9f782f906620ccc16a8489148e3dec51d53ef88ca31e41ea8937119223fa637c54d02aa2f8c63783baa7d70be42325359887a23a410d81f308c23ae41488b0301b21b7c1ea86e10a9a436c5f151fd8b12067c9ac4f118b122c1c8fe4d79895227cc2c48925138a205c4a98d79160e3d5c78881a526b337c47214f1182d2058c78890030d6e1ce474e51fd834a390c7ab8df1a2f207bc67e4d79924a27146bc84a913e6162426f881712a647f492587cb1be2351c84489951eae21144b591790e761d1c21e8a8721ee28d416a8c41071602ec1b24b338f96205c4ca899716662114471873b0e8e4a144888c98a4971adc72c51fd924a27146bc84a913e6162426f881712a615344758f5722f2146421e91fd27d62cce40b89bb1a8e1f2c4228997250a1cec3a38421082e3c4c599832ea3fb205c070811d18821f2c94288449af312a43bf80a923f927ce4928953138a12a42968d7313e61dfc054823103b6117420684b1114635e48fec6bb24963bba6bcc8171eae28560aa88eb056a0eec89592d50d2226ec063879b05fe1c7450a49f3924a35cc47585790a5a271440b8953095235e44dd89b912d227cc0aa8c3f21b61d1c3e3884493e7205c4758f57251626e44b38969137647f47848b6d23f602d435b87cb108a1cec3a386d7147a27cc53b86330cba195c00f8599167e040c0a79358a3fb47f440b928b1e1247ec0d286b701c21f2c4228c4119161cec3a390f7126232628fec8171c3632fc35b4d79924a35cc4af89c50af2205c4a984a9160e08c4119845d0362103426993ef069a00d412f93f31e12386c0d286b701c2042c08d8d79001e00f48fe53f39eae37fc08d86c727e319cc14a53ef80c2227c19053ed8dba1b6c0fe800902d201840ec81a5069a097c08d4925924a1ce4684877ca7d71adc78881aaa1b705549e690db07754fa60aa8690924b20fc6b984a90b2613242b2845f248e2ff44b18709124a36546c453e7880e10242548e7b12a648ca7cfc919150e2ada322c387065d107e3fc87e50c89008e011841f10fe3e7a9f2c6d717b60b5425e525d8f724972478c61d11e21a429f1c8c111b14f86127810905290eb61d683ab0d214f7e2cb8f92a7bb0bf41db53db88d24f6629a856aa2871aec35681351a6e23844738f1d10ea29ec5ed863305f6450a9ebc46b147d3a3e74783d6a7ab1d5442653d189023b7a9e6c8ed0b82203434953c791da0ee29e1c4f311a54efe54f88d29c1f22541a64dd585d60fb4317c34d112a0bda1abc35701060214036807900ce18bc11a8dd5094a360c91793bb0db6095c3d387b1081a10f40f58231168e1df40d881d9006e00bc9e780f71c1e1f5c13c84df27a9383e3c48921190a163426f8279071e0e443e9835521420b8e20982e29bab18bc1ab8c2b0106019c6ea93bd245e383c5a793bf27854eee91793bd196e1b7c1198231039207ac12c8253081948be9de824b2635383e317823509ee48bc70786b4a45f13dc03380830c5e37549de8c2b245e2c7c434883113921df2917c2351c1f03dc3eb82769bab4e341ab462f86ae30ac041808500da01e4707862f08ce129425593d71baa04d416790dd8a5a15ca6eac083279a4eea317cdd50106019c31782329bab383c1ab93d11856020c03680790eca1df465b93d703d607a4112840d21ba0b3c09a93c7278a4f644308dd50c3218d407b922ea7b30d5c041808500da01e474b8c8501ee1f5c27f8f5f1552265c1c88b190842288417353c78a7a4f1a86ecc2b0a5a360c26a8b570ae2) (ReplayFast.packedGroup 6 0x19f4784809f0b621adc2ee86170e7248cc0ef816d02de04d44758b2f965e332c46983530a9a0ee2919c4870425078633e8f09013e16c435b88790bba185c5968739086e121c0d881e10dea253a0f0cf09023216c404f803b10f21adc33e8b0d165a177430b917f0cda480431a89c30e7210dc008816f02c605b409a8f451c6623ac0f0520182da19f4784809f0b621adc2ee8617161a0464596917f0c6a270c39c816f026a202c90087911091480640591558a9a0ac2178c16d0cfa3c2404f85b10d6e21e42ee8617161a0464596917f0c6a270c336873902de10dc0088163026a1b8437f803b1e8a38cc47581e1101645520f0c48705a60cbc17d833500de253c9199201165e4a040f086d719962f6c469840f05e14a062a682aaa403329c9008811055948ce11b8ca9194e06d410952018dae4a644f0518786a60e328bfc6a70d0238c4392917e95bf2f6c569469b947a24bc552467d8d6e02a434d867d034d1a966bb86ad0bbe17743d6800f10f2230c06f467d8cfa1a6c31a86b71e2e177c5e486db1f923bd46bb86a51dca056a352c67d0d361adc78b85df1aee22f421b467d958e1a9433e8adea2733b9421b46a58d4a1a6c05486b70c2e177c78b868115f644e4599c8c111ad1a9605486b70d4a2b1c56f8f170cf6177c30b4adf8d3602a459946a58d361adc31a87a10fc21ab44f691388d371adc78481190b621a6c9848ac70c6a1a043d08b0d230d1a6e2ed8f09023216c435b869b0d0205b475c816f0d4602a43528adf0bba058c7a592011e7e0fca900c3f5114e134286dcaaf0d5e1aac6bb86df0e62436a89cc6b7023e44e286dcaad0c72003c2ef8065112a229a7a3cb471fbe11841a649f987ca05bc0d248398ae63d1c2b841ef822a026c0e08eb5052e08d426683d9168e076c156415b89a242bc86d81ef02b639541f283e9102e134429f816f034e02a442687470e7615c42b98f05082213842348a4117b62a1c561878f1109056e0f7883921b6205c268853f0212045408d8cfd16da159c01e81ad215e0fa42b88573109a1044270846708d21ce4520823113f2076c159815b055d07be41c84d1215e1aec35b92010342067c08d90af0a7e15c42b9841109c2119c67e8109102e3c1442686e30f721ce439d8a87201a08bc1188a41038607bc23493eca15f205c29f88e9109a15c42b98be313723c1420884450e261e3c25c90aea403436c40b84d10a7e05bc35d8c7f109a1cec3a385710ae63c1420884690f7227445438abb148212e44424c7f87d22c9e58381a49073134491988391e1a1ada41cd0db09a248cc0b788170a7e2c9c9008c7f11ba492c7868838a49729349734839955a1aac35685db1072180c340520189a214fc9004b2789a248cc86d853f160e2c9c900cf0d240148ce4748c7ea4034a5c08f4c7f902e14fc42685710ae626ec4dc8f050e2611143c787c918fd436e3908b07095623ac40b84d10a7e27cc11881db1a120abc2b8857313763c143c884b708221c4c22290af8dc6290a800c9f3113d24f61f781ae913f12ac9088ad9046236b439a8463113e24f2526d0150ae64a542718a4c9f7b0bfc17d89349e8f13942788a4c9af7262c4dc472191d6205c268853f0e4240542b989b9082212e4526c46917b5285625a83b48e43134429f8a9311d6205c4dc8f05109a1c844dd86e30e261d7a390c84b109a1b8c3c7873b0dad1346254829907e20fcc1f584d1138a254c2c288170a9a23ac6bd928b142a3de44dd89b912d23c843908a190da21cec499871d21b621142fe87cb00ce04746f54a199f6e1b5c3a388448e432934390814913c20b5c03f8331066a0bec1d4848909f60e2a390ca19141e153461f83b906a6090c39082b49e43053c7a34a15853213442c284a91af64a2c1f889c507d60fcc3bf80a9046248440ed8a150d763c240d39289023a177c9b74a1591d6153440b8155187a28526bdc4d112a63d644e244d189a21ce46848d7a9b8325646404925880624cc85744d1924a0a641f984a91b8208c46c88c4f0152134428b851d03b2246c91644d185320fcc2548dc1046202a45b68197033a068c6278d911af624941f583f10b1a14b440b88eb208e26e449389631fee247448d8f211152365444184d1081610f41bb8fbd052a236406d86809f7b1edc68887f905023a2438680df0e8e24d430c8f13157e195c4b8859913b5134647588170b1a14b44dc80b51df648cc3db8d110ff20a0474484d10e1a1d1c06f86190cba400432b4dc19af6249414c83eb07e60fc425481db1b823ef4254892508c611744b189a50b193ef673d858d0a5a205c475884d05660abc8238f05029e0524389826704ca3c6c1c882d713c13c463db8f049b83076c6bd892505320fac1f983f109521474945858d0a5a117478887b71a221fe438681f10e6a33f40078963123a103425884d309a2205c475828f1d12086c7de8155142a1a4415a87471b813ef64758817137202d47848fbd01be1aec30c88a90e8e197432b8883200303fc2cc8d37029e3c1a788c4a9124a14742c6845d25160a641f89201081a3c442698f09052a06740d0810919fa04748068063200148060e19123033a08ca788c4a9124a14742c68d7b05320fc420684d309aa20ec14a819d0212047480693e30f6935ee14c892507e635ec78886c307e23fdc46c4f118efa))) (q (q (ReplayFast.packedGroup 6 0x1adc7c6862d001d058e26387ef023a058c2f68d8d1856149c00581cf0b6a2dfa293c1630bda363426387ef023a04a40f086b71bd627640598e45038a149a4ecc4c7023a37ac0338f0902c6371c2f68c2b1b1a3dac3f78b0d03c21adc5b689d91d5239222f6c4c7023a2c3435b8f8d0bda3c240078deb0c5b016435745ed8bda3e342638dc7023a04a435b862d02de3b4477481ae9da31fbc778802916ff39249e7462d9f1a131c3f7811d161a1adc0d386ad005239222f6c6b7098e1fbc43288691f1a3dac08e8b0d03c205b476886af212a0164393837f001e073c293c9a1052d058e26387ef023a2c3435b816302da30ac768941703563e34357886910ca016459d800f139200a42c2829682c7131c08e8b0d0d6e149c78481630d461a7c5bf41638a4e05a40b18f09098e1fbc08e8b0d03c21adc43290210d4e4f3c3938ef1006e17b40d7862d052d408635b84c70fde219443485271e12058c08e86350c6e392459d8029139206bc46b83f08a4f131c3f7811d161a1adc0d385271f1a1ab43578e4900b225be014800e8a4f1adc263811d034e06ac58694170fde04a40f088051b1a25bc5b693e713b218dc72481cf0dfe07440078ef300ae149c14a925f2632134c1ef88eb0a9a26e44b38969283215cc4e2452787361614723852707ea13241ef4e49852e0a44266925e93b31aac9e780590b6a003a4b7c82d1b1a1adc263811d034e06ac3f78129161a078400680b30c72071435582970bda18b64ec839a898f1adc2638e490c5a25bc81081a716da3e346508c2aa04318b40948d3f1c912cbe3a781b7043125be724862d02da0c640b7462d9c92131c58681e10d6e18b4a06896f034e2db404786391f1a1aac41685ed13b321dc46b496f8d6e3bdc724862d281a13fc7ae8f67025204d40b68f0902de0044475854d1ebe0eec8b182fd162518b635b8ef703c21d640948487010e3924263833506662ca44a6844f111227649ff81ab09fe0b5c1f58f5f196a0bf481c8b1913c2410c1c1896f1e3a29f445d89950f1a18b24ecc6b71dee04a424381e1010e39241998759129a113c7e990b7129e04d40b68f0902de0bc40088ca9193e23ac8aa881d165e2762724c1e102521adc72488ab1ded3ba61fa88d29c934f0c72488d29d6f24641748a231571392609484c70d6e3924784816f283a0fd475b856b890215aa75bc09b035d39263f68b0d0d6e505c7248cb727f220c2724cd570251131e2638f1702323c240868b0d0d6e506c72490e70a7e2d5c4df4e4983c222ac09444c78d6e2c3408c8f09021a3c5c77b941b1c92131c4668eb6898f0fac2a688eb0252047c78b803d01c213fc7af90a507223d748b184c69d6f1adc5868eb710f1392635b8b0d1e2e046478481ad00b23922094c6b720420fcca098ee9281e04a478b5413a0421adc08e940ea11721dc17b502183c2422ca1294132842422c7748b0d03c21adca0f8f3f02da069c78b810d20425044a0ad4150d5d408625581e9204220cc90d5413a8423ba435b811d2846069ca0e94130ae1508e845942503c1508684581e11dd2508426f84f31e86047414b9423284b2c1c5ca94111f19508e08e86b7034e37aca0e91910381508635b85710aea1214583853d283d3ba635b811f07de3ba2a0fc16f07d206b2a0ec16d0a7605ba845d08b023a047c78b812907d21adc586810d02323c2479f941b9c1230aca0ac0632041422e84586b706963ba2845c6b71dd22c340d38deb211650545bf508b87d214f435b86350d3e422c4328cb723222cea845c3e90a7a506c1f74b7fa1162dfc35354158d6e069c0b48ee907d214f41f781e10d465054a0dd40b0fd95056a0a8864a8331d647b154178c6a20a4356437386e631ca69dcb0d0d6e3e3435686af1a76003aa0ac727179d3e3658686b702c63e32a09c4f51609504640293d4a81f0fcc774540d87e2386a6e3c7ef023a1adc490851d2812371c14b86ff1b193dae35b89bf1ed5502e27a85709def3bdc4e288290fb621a2a04c7ed124221a2a03d4030bb2501638b871d1375500e028804b0775500629e8b56a7ff0fc40d5426d8eaa120404382191aae09b442753fd8952486a9fdc7530eaa12a40f4921a9fa30eec1dc82ff1fa1131e16b84c6a7f313cc9ae53f784761e3c13b53f582de0f940d453f3861e278c43a53ed8a7e15ca9f3c6b70902121c77b5359900a2f2294cc4850ae94a060298059179148ce3e78eeaa403076c109517f950e2adc5428a3312d6259c1b2838b132e108448b4ea384ca099c65a49ff88160fc461b836d07451d9e18f83de85e307744ff41e18d6e078417887670ce2069a718c0fb1cd91d9e0f082f10d6e2c3435585df1e2e069a33ec6030cd21aaa178cb0d0d6e3bb43068ea283c31adc0b68f0902de027c08c85b103c218dc46688d10d020bc433e84ff1d721d9c424467d914616c434087b7002204d447589970a9a0ee41dd8d3705fa0bec48890a085e305b4784809f0b62078431b81190cfa1adc586868105e2340e58f8e311093176c30b42f18f6e1d5c40b884883c33c242d88119013e00440b68b0d0cfa1adc596843710f2121c2ee86170e7245fc31a89c32402078491982f1194e253c3768d0310910bc60f08b2d086e21e435b867d161a3c2408c85b10bba027c30b917f0c6a0bc436f870d24021ce4243894f02da) (ReplayFast.packedGroup 6 0x153aa11c53d11d644ac3eb84f713ba265407e896b284550963be81c91b9a23542a754238a7a23ac895853d09ee1f5ca08856d132e2774488846901d63042a09ccd903d238a491588eb03d61df45de8bf116a6069c1f884f7026a2ebc1628c69077600440e481c710ca0bec17e9413081a1edca0884b10772265c4ee8911147e02ec5ce54138d86483aa08c4f711d614f43eb9089132a15b44b5846908ea28fc71c8a3307760ed40608362a65713dc4cb8903245909d60f78275175e504ca0881e9001e042c0d283f1265648ac6a084f7262a234aa09d32b1026504c4f98232a827101c204932b04ea2ebc0f7942504624ee40f6810b28420694a098255059e1ea4a11542590261ce43b5821f0592504c35b811ea8470e4c06f5421a1a2507636f9415839608ca995c1ef02521f3413a8baf19b24caca0881e903da07ac007840d0216094c1b6922b034a037c1f886410a7a1b7c42586e11012203c52686d6a65707bc09487cd04ea2ebc20484072656003c9dc81e921a22d1c41981b121fe0b4411a941301c209caa09d22b034a157c1f8532b880e102413a81ef02521f345d7810b245606941f890570abe212c1198fcd15c2072c12a86de9b8f157c16742759b8e045c99581ef034a05b413a9159186e1f3c0f5881327cf2d8c11846479182191a9c9c7cf27394cae08b8dc7034a09d42c48d8305864b660e38b469b8f0fc413ac1ef022e48ac66c9057046608c40e481ed0dbe09d46e38813262a4b64425531590262c526e3c6bb1b8d09d63c485630e761d1c88386d6817309ec13a80b90489441e29e8a4c8ac72bfc2b150578e722bfc39ac7390ac74e7442741ef823607bc1f883e50ac607041198b4721a21cd40f5824b220d1cd699c928a8ac707bc1cd811b0ac6069c39a815b20ae3ac414a81e9255b092c90d5057a4223be4868877f16e21e9c3f186c71d7e087c1474ef9846608c40e1828103d207b40f5800f0dbe10343d1836d01bd1cd6908877d046208cc0e18ef9052a1fc49b2885f0e6a275a77cc2330386483480693151df1158e0f783e507e2046c09a8baf1e1214ec9568563102a213439c90568ac73c245d792110efa08c4119805b0386060406a80d3052a1f7c98a840d104a158c8b484dca55b0e6c0f7c11b034a07bc5d78f09255a016c118873918121df2956c1ef02360694007932b01a6070c28f828e83df046c0d781a5026a07041198b470e721dac3be877f255a14945b581eb03de2fec09441ef8d8e205475c81eea55b070494592aca657046c0d28cd9175e159c00784d10a76035417a8b870745336666c93930216003c2558b0707de4f9c3be932b04614f9e0ad93e6a65701849955411968e08c43bb81d8a7cf4e4c66c810b001e046c08f84ab160e07a411887391a8a1df29e1c3bb1e9315cc2b884110882138c5cb4cd9a7263d2458383ef034a04d47848baf02b61344255877d0462076c29d8cd8a7273d242558b0707de002408b82ed1c1e0d3417c832108b611844758d91034a257c09a85910a7a0eea91ec3a30a5242527a4c4ab247a3d2458383ef27263d040d289f9026a159c1768e0f11461e14363877d0462076c29f8cd8a72712ac58383ef0216045c007831326570e841a6523d960e0fbc915810b0236045c007831303d20d345a382310dfe498a7a4c4ab160e0fbc14c8f4899b707a40f58c370b12360c1758cdaa2b30a645a65103937e1df44b18233123a246c0ec5095919e21e2821c9530d7a1dce7b48cab0fba2cea303c12912a6410c3b991031cf6181c46c477392a62b9c5af84d50aa63c4464046078252254c82190e70f6e181c5738f050aa5181e8218953118222f4881909502da2d543b983f310663fdc3035095a0864254094510388be155c4b18cd58e7234223b9c87702da2d541f98ff70d7640c43b98cd4a1cf320445f88d8a12b254c40b8f05109a1edc6f481cf190222fc59650438a5a24748218d731b06201447584d1109a3e343a581cf0e7e2cb44dc8f05115a1e3c4928a871e262b44444897706a20ed2821d0430a5a35cc6c188eb09a2205c4268f8d0e96073c39f88a3165a26e478288ad0f1e249454288bd11823c4c303886f026a3f42821c9530252256c8108f051bd21632810c129243e163411a84df0a3a37a408082769f1b205c7b5c8eb208d3b4681c923c9d53344459b8c809bd739a46eb85aa9a7713e40da827a967337ec2d54b0d85aa4caa423cbdb147e1b5c9d5862322b1114e2a3846f03be114a35bc7cd108d04a60b1812916fe0782094cb390252047c08e86b709e6058c0868f1703c21ce43aa8b6d03d22d8411846b782520464784811d021a3c5c0b18b0d03c21adca0a883316721d545b693fa9673058c35b8b0d02523c5c086811d02323c245719414825307840b18b0d0d6e04a469d816d2206371c3aa8b389b8f026c5f84b39909a201459c86ae9a7707840b18b7f902e21343a9875502b527660e7884e8c5b34240e7c7530eaa1342094cf091a7604a400681631e12078435b8805109a1d545b681a68253058c0e781291e12078458686b7001e02d431c8f8d0d5620142df85ed0b2a17ec03f8073272517b65cc8680839f3c240f08b0d0d6e37ac03381cf0bda18e435585bf0e5a3ae434085950bf517b66f581cf03c2058ca088b6c8a4f1d5468444c789024fb20e7cf09161a)) (q (ReplayFast.packedGroup 6 0x36c06981ab0ac2313c0ed8c6d26ca1cc43998bc902aa209415a4c6d873634622b0c53b0efa070c0e282810436103436f8865105a1cbc475856102aa4fac1dd4bfda2da02ec5b6810b19b2058c8ca89f1083e1df45bb853b0152026c86b81c304362ff409a81971e12035447691b907762dac286828d05f23b5c2b08c6d1375435e627828f05222dac0f9936497fb1df405a8067038a086c8a5886b10ca26fc3db93650fde23ac3868f211ca6435c40e8b3f0bf6195c2df8bfca1af1c344758f6b1372249c4b48737167e435a729c155104a4b547298f6aa29720146c688ed02aa0ee4348834f24ad2dde5b6810b01362ebc1239219189e0b2c343c1c51b99107e0b189f101762db4085809b0d0e2ebc123841f2432432c62782cb038a3f2220fc813017602a48b68cd902c62db4085919511da1a1c123809b175e27c4047914b108a1ce439d8747252a4c8c14781c3043632c45f18c95124e275c3fc841f05f62dda20fc3b5069e037c467841e96ef0bfc7de8f131576186c4b88b771505275e4e589d6a6472dac14681eb189d4a5605d8b6d048e026c5d7810b011e02a466c8eb117f2482426f8b6b043610f4658856d08ea4a128a5cbbd0f6e0e6c758468781762dfc0544163a2da02ec0548cd916da042c8ca932302c614f42b88d8525ee1a1c277812917b61f34973884f0e8e466a343d229252a2f6c78d914a87674f2c5e4416399b202ec03380a916da45b4085919507664c8c05a8b5311d613dc29e856d08d211d45ed8a3f148229f45508ac31466058c343896912ce0d8c3198631076a0bfca114687937226d43c987191f7a209c34383baa647138c81743b3a2da02ec5b6810b232a336429d8d8526460ecc2718570a64714ec94a4d8588d215ca1d9d16d01762db408591950a7602a466c80b500ce28fc5208a33264604a418c8a331b0a053c17e83b29b0b28345ce80fd0b3617ec2ff87110e724d3c0f28d85101608ec15753238a7623b40aa83b906c622e44128690a2db0fc414c8bbc85bf13dc3e78aff0e8e1cec36b89950f2a4b9a0b1c4f70a7a4c8c0b1912b173a0b7c9da868b0bf6207c2cf916ca76b170c2e08875053a422216fc5a105be17ec2ff8f671102170437386d6a6471f5c5bb9410a32b0f9472a4d85937e32aa4f8c4a90176361466c8b6d0442026c04783d90946125c4f8819708ce4fb412993229b0b12a466c80bb01362db404783d90946125c4f8836d0442119c08591b909be2d7c2668d851a5b2ebc65749f186da0f942b381ef16be0bd466f41ef98b6040e6ad83da817707bca098d2d01761af49ef8103095213dc23394248207504c05d86bd03de258472240bb83de504c3be80bb02061b0c4f851298d861df44f8c96110d9040e9da80bb03de12a46968cd907b212c4233811b0a1a0a5c14a81c50492094436f870d11d214fc41294270ada26ec0aa84f122a60eec5ed8ac31f7902eea0993b50fde34b49b2870d02361edc0f784a90efa33641ec84b10946119ca1388ed0206069c0d781352252454c29d80bb0ada44ac1dd84f105fe2f6c53885d725a9040e9b2870d0fde14343db84b10d8a21448ca80bb03da3e8a05dc53b02aa15b489583b922a613c461a8a3f017628cc4f8810306c6166c30e8656a32b046c09a819b232a2ebc29d83b9069e46e28cacf4d2329509e286811b07ca0d9c0d283a30ace0b4c01a832f27520a3c17c84d307ad509629e856ca76b07bc25493b51a594f7e1f28e5519d733ac0d6516981d6187c348868f0cb2206c9ef4d2da8261df44df8d2d10d6219c35e854f284e07bc1ec850f0952119c9f6922b03da23b41169169175e3e8a8b4c7f10dba002c8268135033600d41d1834f0a7a0ee2696d42703de0f642879413137e1df42548497100a50940049429045a1cc46968b4f03fa1af49158dcd123645a46405429a84a504c0f784a908ce0724a16542583de0f642879413137e50bc10e9431038a246c3f4942919022ebca12543183de50bc10e942707b2143ca0989bf19b212a42518dcd03b236343f882951b1e093412884d7001e1b7c8dc872d0a7e23a41f2819b00ca05545e3542f83de504c3be84a908ce08b43988d2d169e1b1436185b917ea50b69f68dcca84f07bca09877d0952128c233811b022e38a4a15854f21ba509aa15c6d903e20764116542783de12a408d83d92826143c08b8e29284e1df44029429045a076c030805b1a5a1af40d08a4d18b550a64df84a303b21c146c78e4f0d79509e4df877d16a62ebc0f48fa3045a21446e687091902509626d84d5195d504e0f783d92826047c08d81171c521f340ad8baf03d247747d1541383de12a4233815b20a248aa9cec6bb17e14cfe4b284db09aa2b844dc5323996215ca13ac53b0ae507be13a815b03dd440e40a8f569ff74e744254ff791224252526c53b1ff507be3be823104ea13440f78a4d194234b2526ccd904ea13443be823103b607bc36286c30d7a14fc47488251fee21cc30e8573149a1a2c4dd84691586170449a4ff78a7e23a441282af16ae29344dc823b04724c8a13accd904ea1df411881e91c52440c99f8ff70d894cfe43b877d046207a411993bd17e2069c2f78baf006e3fdc30b510384ea1df4119823103d238a459681ef277a48ac43c888319b223aca0986c30d7a50945d781a507e214f4a119103267e) (ReplayFast.packedGroup 6 0x102c0f74ff7a6e24a3a335c6b30cd53fbe004942a9e0721ec7814fdb8d7e41da7e2cfef1ae536968918da49f1713fc9a04f89828a4b52194c6d906513d0607c92249e6303dc99a4ef7902e481277ac81f24753bce2a491768b170fac2c54d6b88aa35aa753c6151d4d3bbe409904e9d071afc84c4e778d6a424a6b7c26319e527fe08589fe9a6305f49d74cd98d6a505a661c50725c931b697687ec97fb314c8b34bb58d7648c25bbc6bb255d0a8e35d82a296e7156c7ed4b678d863e2259ec6c51ce12c0e00490fe948b1b6487e4a238d7a39da143c28716e527c635f907293471ad4779490f87c63cc241fc6b51de91cd635a8ef68e430fa47a046978d763bba2b0c6c11f15143e5af8e8286df036c92f436d89b634c2191c03524c50b7e26d8d6e853313c45b342278b3217fa0ccc92717c503761239219195d02ee12680dd0176058c0cc81a3015233645b68067044e0a642688815109a1cec3a3856110964bfc7db8a87107214b429b853b0a620f5452082f908ea0cca14cc163017602a412682270d8e0a6406e8199034633644f88b6d021602d403389cb11d20b7c28c85070a2630dc2bc90cd03d642ac36c8d9485bf204c2c4852d1b0615644dc840f1ef216e44b4896705f629045ed8a7b143218c466142278532037412680bb02c606640d180a913e22db4085809b19b204a416f89cb06461464123828f044e462a191c9cb0f9602d4033832306da16242968d830ab223ac1b782cb0436143c2dc82ff05fa0bec97c8a6f1632501c2cd85fa8b730cc41da82d30a530d3c1d1450f881e26544cb896b120610ec1698331066a0bec522848886df20cc86892c686db30dc2bc81eb195d0c8e3e580b5046a0364129825521a20c8c26f8513186e15e44ca8997087a07ac1688d47189e3654402869703621b84422900704f21cec07e8a19150a43dc5ce8a2312220bf49754323a3720e8c7e2843522e90b7e126936301b90a6612680dd0176058c0d18b6d05320b7c19193630ac204a2191c0bb01ba09345b6816303460a6416f836901b20db40cc810b06460dbc4028f570176058c0d1829901ba06644f88b6d021648641478caf044e070c8fe845f0abd0dbe16582cf06de4862191c0bb16da058c0d1829905be03641b6824d01ba06644f8810b064614a457f8407086610c439c8bb923e90dbe2968b568647147c5b59219083e0b2c22f8db521a2089c5b88b0285330a6470942df99b202ec4f88163049a037419184df033202a45b6810b06de0b7c5b5843d0a1e4d8c0948815109615c49148fb70a62404c2ba450f83d6091c20f82cb01be117c3d490d11b69107e0f58247195d0b7e12680dd0176058c0cc81a30152023c66c8529081612c426481ef20a211a423a8bdb05bd0dbe219851f0f9e20fc4274323834602a45b6810b0136019c8dc83a30b26103c1698435066a11a419187cf09ee2d5c7ab8995109e12fc3ca870f25250c8e5b6810b051e0a5c12393630ce5037612680bb02c606640d180a913e22db4085809b19b20374191836f2372243c46990d10d8e190406f8735049d0dbe19180dd049a02ec0b181a313e2456466c819916da042c04d8525083e4344111815b04aa037c3d482ca8647037412680bb02c6068c4f88cd901522db4085809b02b626848dc83a311a616e44cc899f086a1b1c5fa8bb90dbe3f2412a86410f69037612680bb02c6068c4f8915919b206645b6836906da036439083230abe101c06e432396da042c0548ae1195e486488392e681bb093405d8163034627c48ac8cd916da0da406e853d01521c8406c836d033210340f582cb100a267c925920881bb02ec5b680d906da0da466c816313e209340cc850f081a0c8c06e896308be118c3908cae81bb02ec5b6836f10f2223c44980d901ba09340b181990152234c4d186c724121ac43e691dc864702ec5b68163034627c48ac83690646261626f8d40864702ec1138b6d01b2093408583228a1f02ec5b680d9049a27c40858521121e089c191d057051d093605d81630332068c4f88b6d0216026c66c877d049a2ddc1919159137e107c1b680d9121e10340f58caf1b2a117c808441f921e46e420f850f12c60bd4448923c921f24747fb8962864702ec4f8877d049a2ddc0b186c30d7a06640d180a919b2023c5b680670fae0c8c4e2885909ee23a44ca8997211225ac4c28369134a14b4603856d081e11a45ed8ab9121e21bc2e189170b2e17ea487cc07081e25ac296856d08d22f6c5618a3f121e276c49a85990b8217ea4d2c2d107b60f540f58d5a921f25ac2968c070ada26ec2078469103e28fc87b890f13b52616a08886f28450c8e0b186c3017627c43be824d16ee1f5c0d18cd901524cac617424d82c61af43be80bb0332068c0548cd913e22db4085809b09a20c8c126441f934a46e2191c53f11d220942b08b570ae226ec4df8b3d124e0c8c4b1424d8efa093486b81c3083e137c5b58525087a158429f882501be18642b6847511d21a2c2e185c1137226ec4b58bb48ac30d3c1b488ed0a7605541dc441f852a46e442f93650fe20db44c2840c849b036412681c304fe46e2126c0d9046a1df462781db104a093468c8b6b08ba11841ea81550a760ad2126c85f0fd60a1c91a83230745058e05d89f116da042c8b68163232a107c3be8b770a762ff411a824d049e)))) (q (q (q (ReplayFast.packedGroup 6 0x1024124825304ae480c9c384a526aa4ebc3e7932ca75f092407a823504a6095c901935508124e1c25293b526594e1e5638a0326564b9c11886df039209629aac553049213342c78589094a12a49c3823526aa35f49d753b589fe09da9d7c191109601dc404880f04e609dc42786e909f22f626bec7cf0f921ef41a0819100ee063486f8d7d15094d561249393109e154c266858909521cf43a482490b1e12949c389c706820644425807710124d52937d26f0cba030c0c6538781ea03dc95bc9c711a5480e12484cd0aa6480c2c484a5270e12a2901c249099a095c1298553081610249d785872406303494a83e7256e03d442787c90f7a06444268079101e4d5654290df03193f8e7e68fe2a407154c12484cd275e095c1298085153e480c9aa53af8b1a46cc2529387810a2fa43e787cd277d4d561f683e30492095c12984090b0e4adc4278f35109a038c077880f1e3644744f052b78e724fec9738233001e072436f520380ce280c6068a9f266a4d1c95b939324054d1e6068a0304b24d06058805305a14cd640291dd0f9e43544a952b780ce004495b933181ee0642996c3f703ed4ade1f1939311a6213c39d8c191eae437c95b532b94062b1c119532380a605fa973c6d925cd4bb658f87e725cf07b46ca52e59c2637cc43387b710d615ec97292e701ee19ca973cc1d04924672972c4a9183a12c423392bf0d723a5c04290b903163a646ed8335199e04e409f938b0832290295fc8eb095230742588467028e062c61f806b00ee02147ed865d0cc2186c30f861d13c22c647b18a9314821b943ad89091256252230ad20511d624842c6852d0c2a1ce465b877b195a1e240c585ff0bfa051c09c813f1d2e501459f4615924221ac4338b4f0fda1fc43ee81ed277a364430a8aef1d5a060c82646158d921852957c7710fd2219a902c9211b9a20ac3f49205183a48968f192250b194a964b5896706c931260338fd7189232bc09a923b80ce062a624c1ed03d608840f4821b044648ec2c8858d09be2e4c61b8e7b07ee4a9435f8a030c1e1f5c0b882cf1b9a214462452a580ce1b240588b1f002200b44338dcd0e16240c4c8838f031625ac4b380c102824d1c1b2523b80ce3f5c91d929d828e062a7ebc8591fae0b3a94ac3ed14954a4e36f8cb728294a3e206825304ae30349dd4fc1894a08c45a387391a5e32dc3be877110c248ec92f858d19460b4421882551f81497e0a388ed0a5a360c20783bb03160ee4609807900da428292bd3bd263648bc4158fab194633bc6c14fab83d607a45c9901e943b129411881e903d64ef46158a1d24ae4c6c9b28ad9245e3eac8015257894a08c466d86b5046606c40f59257252613fc3eb8279071e19747b384c1201647c292bc4a50462336c35a823303624ef43db8b4f0e0a217c400923b0f12402e27f8279214a3d7c32e900b2551287661584a5046606c41188cdb277a3a6c4358865254627143db8705163e13fc36f8aa90f1209e492586610cba42247ae82e3018e009431982e7143a29da91ed23d094a4ef411986b910621c1436f87890462336c5778c2b254613fc95d89c5163e1edc0d88437115a09e492586610cba2aa47ae80c7004a4a9291ec4a5046207a49de925f247a1afc741932d0c2d48f6252823103d6497c94982330362336c0f493bd251e2c9443389c514be1b7c6198ad9245e2e4c91e8eb0986713fc3eb8f8b04f230cc32e4a5f83621b840e581c50392103427f87d7001e314413c8f670cc22aa452f92a8964b07a46e682bb058a07140e484ff025e1f5c0078b2524ae1972949c9211cf6219c163858ca51f12941188cdb2496005c012818b0cc2051c3eb9374a4bf12941188cdb277a2d3c92f885f2476051c947924b002e062a947d25f10be48ec0a388ed094a08c466d93bd04661c1436f87a70f12373458f8b4f26ca13fc3db81b103d209e49258f5f0cc2062c954887f1ac2284c0218a1d07760b9c296840f059e0764931c00b02fd497e25293bd04661c1436f87891b9a08c466d8b1f169e4d9427f87b7036221ac4e2827924960e3c330865d1eba2aa406384c1004a4a725e3c52d0afe360c2ac843511d62f1c1a64cdb83d612941f68c3719b615642c4524b894a08c40f493bd0722137c27f931b26ca2b649178eb1105648f66c18bfd059d48ee2ac83e7094a1642902cc2b0a1624842a9858f1b9a1fa441581f7028e0fdc469839d078a481291ac6c90c3648c63ad89cf151530866e687e90a16248464088bf0aa6163c610840b08120fcc1f8923111b21b0a918cdcd0fd22d4c43684af1a5d489648f8d82a40b0a5414b82490e12478a8fac51d0b1947862ab840b03d6328c3d391a199460b44069825aa163270413b827b047642c28c5ce7b21cd45de79188bd07b545d608388fc85bf0a4c68c82de8427084c10c804103cd45b61c18660a2d30d4429783b8a2cf07b40f581e91a222cdc67e8eb0a2b3187432e514b89f24ba2898c8071095441e427818f0e8e43fe86f8a84a1fb4d946e68866a19b143412481c5045a0a3c85dc1e91ad904ce43382cf04962cea097c12f001604ca84cc14b22d123de43988f6a1274e1c9b44ec99d723b2283bc26321753efe1f68fbea0e74d542525057890644c2827c4ed2341404e35c91e0a02320cc95f5007937e4cc2614c81f18513b860158ee083df) (ReplayFast.packedGroup 6 0x200c0a98b9d13c22a1453287890f3216ac36f868b0cae16fc3608aaea43f1f3c09a8baf02da0044476880315c22112401c7cf132e24247ae873d243e201c51e8803142602e290fc7cf243d4b7e3e78d2d194632bc0088805026a05ac0b688ed243f3d7c4cb899515521a4434988b50f323a548c3c101071e3d747b388f91eee15241d58ccb24a2172c3494341881639ec3e784cb186e133426f831f0aa60d0490f81291f921ffc3bb913502da0fac3418ecca26b0404330865d1ece312c6c9c1b120152e7e1c88b0d04f20b5c5cf4a578dce23a409a816b175e1a443498c3f1ebe004438890f727ca244474a434188160de473d431f86820c7c07a8a5706f2344c0fb437990263d5a18fcd9314ae0c7c1a091350aa6102c5c98fab195e0de48c389c7095245e489b83f72313070476051879f5632bc2c68ec507ee05dc8e48d21051d0de62a98fab195e04d4651880508162e4c25881f70ff223ec34c88ed052a04446909189007a062c61f8693010a0de426e8965274e29a451d800705aa461a6c9c31f068244d42a9840b094a364c5c98fab22f2328c65783e7226e071496f87f9052a04445fe87250dbe25f426e8379919a0de296fcd93226a12942058b93063e3eac2a98caf14ae45e41f38ca30b1a0d0496f823110ee257a96fc80511da04d43498067181a02b40c580b501aa4f342e285c301e213745ce8965157e26cc4dc8877089624d289bc28f18a62d1a6c9c4a50682364c54f92df00ce06c489b82329b27364c34c52df81ea4ace27f87cf04f51a662a98698a26f0d0407a8a570e72344c57f81f69b270d0407a8a571a2637bc0fb4a5786820c7c89a85530c4203d452b84a51b26142c89b91db831a04d41678805109a1d4c8e84d9381ea13fc3e78a9f00ce476a52bc553226a0c7c3108a57059e20146c98f5703ed364e1a080f50aa60fdc7ab884b0a1635f489b4a578682154c89a831f0c4203d437e46998a1644da310cfab194632bc41a8fc90d3e1a640bc8ead1d7216d46908680863f44d41a08553063e0b3c09a839381f2063218fc341063e154c89a8a5708162e4c1c98d931d7a463c6d886212566271c76352b38aa60d042058a5717260e4c89a8ebd1b26463c18f8db10c420fdc43b5203a40613728cec661131e24142d54877894a1d9e4e3858c8c43102c5c986df0aa612a4908933b0b110c7e2058a57172644d42a9834107263af46c9918f05262dc46d8919d02fa32bc0f4831f0952162411783e7019e13744bf8877118a1d9a18fc341100a46741c98553226a05f465781e914ae102c5c98d931d7a463c6d886df0dc20a4c3e580f9096237bc744873d0ea63104330865d25660c7c310834f09ba0f7c5a2897e8c430e3493882d70b56296c51c89cf125a18843cc89b311c62a02959c88310ee25fc26e834f071a49c416b85ab14b6273c3108a80a3bb185c699c8931a6546762a991350682295c2058b930726364c75e918f234a0a4a8c7c1c503821b7c09687ab019e13726c9cebd03da1c9441a8241195e0a4c8c791c917f90e4e2a991350682295c2058b9323ba44dc0fb8393051e0a4c68881ed106a463c6574393a33a477440280f9038a07047e488ed03161a4c34880451b260a543db8d110cc2211438680190725364e8c7812d195e033c0f68d9309b947761678ca303da344414982950382032c096519d826a051c1678fcd1f9234440e2829294af0d0407c91350aa62c544028a56a32725947c54def894a0f9c4e38dee9d7b0a5414787a104823af28a3c61b0c3e2c4a1c9c61b0c3e464a1a0c5530a0e0e4c2c785890952271c1a0499b9126229a1a0c5530a0e0e4c2c484a9094a44d41a0899b15164d541674a8b900a47744268d7d0f7a1f2439e80e301de4b7a4cdd1350aa6102c4cd8caf03da07a468892b32606003a4cdc5530a0e0e4c2c49135233a201425484a50b1e0d0447584b1026a266c26e834f076e0bf4545899f05292a2e09a80e11ada049c0c5817926e20214349869111e2186c30f89d5000e2b345348977274d266e2a98507072626642c74393a26a154c1c9899b059e328c89e81ed15164d546b68d11228d4d5609a91bd031944de4a991b2951744d41c985531336328c89e9137059e04d44b283e307da12c47ab87cf132a263c0c78c19031a213c27e86e700d601dc071870f139a2e7450d8a8b147e1d7c17d8471120a0ba419751378a0e3eac6b6828f228e07143d287fa9f5707b475c8faa933747744cd913708161edc9c993039ada3bea901c8bf12fd266e901899aa4df35b4708499ba26e0e4c4cd8d6d228d266e89b800f07261eac2a9913524de07b436f81c90a0e4c0c56385b30e1647743e7899aa60720142a9933521aa46ca937c00f100a0f8c657813502fe3f240e4930313e608b289bc3930f5620141f183ed226a154c01e81e9195e04d4029817927fa23b43498691240649bc426818d0e7a03bc89b526f900a25948a380e1024e062c9b8861f010a278453893a6a40720145cc43938a0e44d42a9839309b944d62588409046a0924129825724064d549c38467094a12a49d783e3272649bc89a80e301de212c42787490e7a202496fca8521be4b7c5ce5135958e280c11a827304ee06c420d822d03da07a412c86df159600442d986e1207a00ec1699134a4df03dc0c8884f00d601dc3a4926ea75f)) (q (ReplayFast.packedGroup 6 0x162e1e28326875b01040f68b1f169e1edc09a83270aa612c40b5815f02da2db41d685890b1e1294254885f17e62ef407083bf89fe23b46708dd7132e207c8c343ad83360eb42c6822510d50eb62c3885d04650d062a98ca303da44f419380410812087410f821b0b1216349e289c506822c7c38286df03b21e94005803709ba0d3c1df83ad07e213fc080838e875b04d4193804101ee05fc50e818b010a404a1a0c0410aa6328c10e858d278a162489e83410db6072400783a781aa480a1a0c0410aa6328c10f8865033608749e2821b036207b489e832708121b7c0ec800b06821ad435f817f07c60f9c07a80851fad0d060cd8135064e010407b8c330316336c1f1808502fe1ae2193c0410aa6102c5c98249063e26a416781ed26ca4edc14a821d043e2ff218fcdcd105e0c7a0f1c1e3175e34b416781ed1b9a0c7e0e293b68083154c205831f00822e4c12481e3175e34b416781e922ce33f475e8faa83c70454708404186820c7c2a984b10b16010425480bb0d32162427f87cf11d60fcc8448d47132a265c4b2832703c6201442286e707120d3c26e8c0f04ae0aec5b6921a87133d7c1c7838b01f6040421082d90252245c71c8ab11b3a0eda0f1c4a90aa6078c0f681e90756026c167825721a21b7c0e48232864f1f3c27f816d1026295c42241e38aa60b44651819704ae4ff2020c58b0aa60c7c258832707120fcc1f888eb00821ce43a4873d0ea602a41d385cf075a078c168822d026a2ebc0b680371026447c30b41e3896202a42e783ad03d20eac2e987cd0202078c330865d02da165430c86170d5a17c444983a48ba716c457d45cf89621024233847d08e24b9c1198231148207a454387890dbe07241d5cbaf001e094c16743a787120c7c1f9858b11d6010439e87490e720fc42588409100a0e9c233847d08e2250c9738a4117b626cc5438f1b0f121e6441b8129020219721d3c31f0b1623ac020875301520e241f9873d0e921ce41f884b108120eb41d38587046608c416281a7005e076438383aa875b1aec0f186c0874f0c7c2c588eb00821d4c054838907e61ce41f883a702521f3408086610b2a0eae4cd8616874f0c7c2c5832711d601043a980a907120fcc1a0873d0e921ce41f884b10812078c1d5883712fa0e9a1d5c6d903da41d21d3c837234a1b6c49f41e38f9a040432e925d161a198430f8a87139e46145208a5b00320bec89385aa80830c7c1c483f307e20c9c2c58553068212c402082fb109a204c0b6812903c604045868a40808312c41d3847d08e2290402083b7026a21340f1cae11026466c12b8fe2808312c41d3847108fa2f6c5698a4114de28341aa83530756174402085cf03c640e41988105075a3c6c1c185d2875b1b5440789771365078e1d68bd68083078c1d680410661174649589b10c51173e4a3888d10ea242c8cd88450e463c6a1d6cab905b221d4494888d128e173c2e88919160204a4378916c87570d4c1a784670962102499f83bb09ba303c12b9387020a0cc42fe804b20710e9e4a6894f06660cbc496801716c6108443e8d37076a00fc8504389864e162c2a98341063e12c4204858911d6119c25283890756253c4a68929125624b41d38333065e005c5b1842107762904060803f16310e9e1a7855306821624252858b063e23ac25882fd07520e9c99f84dd181e095c5b683ad02da04a41518fcd034a1f3436f80e1108a1b84645880523362c8c168835524450eb62528813108a1a443e68f1b019215844f088d300fe41ca1d5c8eb0e921d4c151856110260eac17e83a9074e1a4c3488be30c36319a1d5c75305460ccc1978017075644ac1dd808b018227921d5c3ab075a1a4c02287fe87130e241db83b506660cbc2a4803f002e2d8c3a982a3011605344f2c9cd13c92d8e4a7894d084224ac4d88bdb0c533c6c422438985fa0bfc17d838914822f6c5378629129a24ac78d88451026466c09482a30b2e2bc2314ca6f0e921cf43a9919b150e175c15185610c361a2a1c4c62916c6253c39c875301520a8c0d280e11bde38a416a84f9071137be0f48d5b9fde0b225b1c41d0846108419a8067034a03841c481171c52047c0f487cd1a5a08d413c4629826a2ebc0b6801110261a4c34887ff108a253c4a687bd0f92243438e862915091ffe3a4873d0ea6451c2b043278b16154c1a0831f09620c9c09a8baf02da00443ff880391da1f3c1f884ff10060e0e4098844864f1f3c2c58553063e12c45b183f109fe0c9c1a784d7071e0b3c65780fb020220140f68129259a2114476933a864f1f3c2a98341063e2d8c1f884ff132a25944cb89091eba2aa43b3831f0682154c6078b6d09ba0fc42c58f5f07e612c4233918507060e3c1c580e102020c9c0d381290d8223b43a98c0b23460ed4225903887073d7c8c2823506aa38e4197838305ae2e7c13c80411de640f25b1c55306821ffe4e3858e8b17154c1a0831f07d6162c2c4858f138e12a21a0c31f0aa612c420584df099a30dc73d84cb06824b7c0f487ff02d60fac76683d51ab637ba3ffc40b1cf60d043e78c37099a137c18f85530962487c167880526aa04a47e487ff16c644d29aac553099a12c418f84df081630dc73d8341243e0b3c40292df03da1f3c47692cd108a4cec07d839105a60b5c25283f31c6d4cee3a980a90f9e2aa44ca8f5d1ebe) (ReplayFast.packedGroup 6 0x1b0c3eb810104f118ee1d68041068234bc6e6805f064e154c31d858f0b22137c110821d035a069442886c301c21f5c32e8c4b0cc118ee1a082bb03b60eb40208d2f105e30ac402805f064e154c25883f10c7612a48d98b6709961f5c08086630cba08cc30c8b6d033a037a331c40b081240fc8fe463b87e213fc1f583f31de618ec43687b7163e265c55491868c771b143618ef524890eb602083411b9a1b846978c2b064e12c449093c50a161a6491f8c210fd23b144368467094a240c3848b3d07e2068c3618101045a076c77a8ef3161a25245ed89290dae1f04572434180be01042a982d1059e07b412b86df0682248495743418aa6017c167804104ae094c5b68cb705a207b457d86df03d2003c0e484cd064e0d04762886710d60fc438081a109fe00ec16984bc8683154c02f82cf0082095c204825316da4eec2548cb7064e133c252846705a207b457d86df03d2003c0e486e103b6161c9118e57034a32f457584ff0d8a1af4019870b1bae240c77a90d280bf0c9c020813500be094c12b84d7099a0afc15b8cb7068205ac5d7816d16da0eb46c8822d27fa1b7c19184a5005e1c34476863b1242161c33183a28c7718ec762466389fe133c670463b833621aa267c7b70fae297a1a0c04100be095c65b82b7057e094c11a8135064e154c2048341138a2484181863b08ce198c25280f509fe133c58683911ece3d7416b87a510ca1edc58f82790e1a2f62331c3410aa60c9c02f825304ae0afc15b8041196e18ec2c38467060624844e284cd09ae04d420584090b16133c331822d0cce3cec8dc87e701c21e944324667824a00d41d14663857e314c9a3802b074518ee6c893470461162e2529294899f03dc65b818b00ce4eec11684670f4a21943828800868304d42c580410682154c02f84cd0b1a129412b8cb7057e219c97287ec8683154c02f84cd0b1a12940208257196e0afc4358135064e03d44f286bf010a062a02fc135064e01042a9840b0812017c26f8c371cf6133c1a08d2f196e1df43b2877b227a328c0ed8223043e295c07a863b0c522c7c3da886901ae199c331800f16034a9c01d463b8682295c205805f186e0c9c07a8553008234bc6518223044a076c65b877b0efa39ec26784df026a10242c2885d0f6a0e440c5862905a632b431d8e0f10f1295e02083410eca34bc02f84cf081639ec61b813502d605b452b8b1f0d863b2c2c2886894af154c0208d2f194608943be8cb7064e12c43eb81010e4616441df83f28e4721746a687b4868301042a9834114ae328c0f6872315f72c7c52fc6c310c9295e6e682c507591c8e1a0815f16da05b45d7816b0816017c73d8c37026a0c9c0208553194607b43918bfd046606c40e486df14ae16147a5885f020230ca52bc86b03361642391c40b186e0c9c0808e7b0fae12c425283bf09510d0602083411b9a1c8c2a98ca303da219c58f89e5826a162a4cdc61f0cb924fe033923d127e16aa391c55300820d046e68ca303b6102c02f8c37064e03d473d84df026a10242c28583138a0e3c1c88f5d03160b4c00b8067046606c439187d70c5245b413c865d155248f42d580c7127f01ac5f5472380ce483c35f80850c5d0d06205805f186e0c9c07a8e7b09be04d402084090dc20d042c189c507223d9c0c5801700ce08c411981db03d20b140e487051d5a003c43280b50e461afc77a806d16251c8e07a862914bd0d06205805f186e0c9c07a8135008210241a092bb0d720e9e1ab818a8683102c02f8c37064e03d4020855306820e9c3828c4f04660b14624886a874f102c02f8c37064e03d4020855310ce21b41628c4904610d06205805f186e129419380f5026a01040c580850b1627c202fc1350082154c1a08dcd185634bc16283ad00be163425283a7045a019c0c58053064e010407a80f71be627c40c1817e874f01041a08dcd1a5e0b141d6855300be163425292052366119c615882b026a0c9c0e4870510da0e9c007817711f21e9407b88ab13e1017e02083411856373469782c5075a20ac40283270aa62714490885910a60c0c39181c90e0e017c00780cb01ae035434084dd0fae03dc4b2897f115a19744c789b30c3633a202fc13500a6017c1188617094a02140c5869101c203dc3ffc6190d011c8e09a822d189e019c0298c5308ce12942c3818b066a03d43ff43ad82be2ebc5b681c904590d0609a83270082154c2588ca303b60d041d685cf138a2484181872302d6057c5d7816d16da004449f87390ef608942c483f307e213fc7798f5f18163f4c768493f8466219423384a50d8a1b0c77a87d71de6338485b92f918762a1a391c0410aa6328c1d685cf060624844e28341227a04d419387230b12119c252822510ca1e9407080f501ee1ad435f8085066a1ffe16983a3198603540bf47a58316021435f86b90fae198432e861b0c3a3d8c37292350e22207c34947238082154c65181db227a04d4193840b0b0e1c8c119886500ce062c07a80f7252a0f8c35a86bf03064c8a391c587008224844e28135064e154c20584090e7232dc3bd88610f1218a4391818b0bfe038407a859507c61a0431e817f1ced1c8e656806d06ae01e494a83e71dea13fc7af8fe08c531f5c07b865d0cc2062c2cd859700da0d5c77a91468b9f16341128866875b0d042a98ca303da04d40208b1f075a))) (q (q (ReplayFast.packedGroup 6 0x36ec895825903b63bd47798c3514821f4c5434259968e0b2c21c8bba824b017c490802d183a1b6c3b887e910da489473d855703d63a1c0d1823080bf24840168c1d00be373441587e9244a39ec28d85571d0e4cb40168c1d00be34bc4908dcd10561fa49128e7b03d608c42ab834b1d0d017e490802d183a017c64282590b1a360c09280e101f24b743f68eae824b24841a08125005a307412c858d1b06017c61883e7190a4abc1d383270e7232dc3be885b24be3a5c1d684cb05721ecc283cb4709af10e464044cb996e0eb43b283e7059607a410f93b7025e0efc2db800e877f190406f88cb0f690eb6606822304aa0b2a193c05f124200b460e8c3110ce2d3c1a593bc824b24840168c1d04b216346c1805f057a049419383a78ef602b491e432780be24846428c3107ce00b460e82590b1a360c15e8125064e05cc1a086c90fda219c39c925f0ef90d0679b8b4f10d10c9e1618d83005a307460693b9168e1ce43be877b038e497c75642599242017c6188c85255e00b460e8e7b0a3a145c4d3857703d64b746ca88690082328c3bd813501a630347e083a680bf248402f8e7b0a36155c9968e8684af00240ec405f80be24840168c1d0b1a360c2ac82bd024a18520e4c1c3226d049607092dd2009017e490802d183a01046c185590a2e185407092dd0fe2448a020c02d183a26f2016c5530082017c1a0802d12424f1428584a5240a2954168402d86820c9c02084b1081204940e489c50b0e0eb426583e311d600b40a38c3f04ae03dc0c78067195a021497686bf1d06185c449878484af062c0338cad00d6021403b93bd04a62c7c35f8e8310ca20141df42538fae197430f8b9d163228fc97c8e22805b01040e4812509960f8c1d68587138a0d0402f83270aa612c42048c2b238a3f34168825304ae4eec0ed825900ce0044013802d09ae03dc3eb8ef30316437c7128a3e89af2c7c73b93ce8997132c1a0832701ea049402081c90b0e102412b8d1d2775132e19384ff024a0d0407a804103920eb44e2838f069e161402f8553059e137441585f112fd0eb609281c90b0e01041a0805f064e154c2058409252a0f9c94780f509fe23ac8e282cf195e051c4028d2f1ebe0e448528f6703161a4c3488067002e01141198b251e5d07261a083270082154c2058409039212a43be91b325ce30dc07a86631a3a08ca0e4c1250682017c19380410aa6102c20481c909be133461b91c5059e32bc07a88051a5e076c1d683e711d2051c7af8391214a3d9c0c586930d22019c00b8045247a18a479743ad8082154c02f81c9099a0b3c6e686e11a5e0d048e2840b186e0c9c07a84df0322375c042807713e20e3c1c887d722da266c49f41c98682017c19380410aa612c42c68467094a0eb44028c2b1a5e132c6578235039237cc07a84ff11d246340338085045a27c40d887d704f1072602083ad18560d040a385530b1a12940e4832689970d0402083ad1856154c2c684a5064e0aec26581470393072460c89f08393129407b81c889970d0402083ad185620142a9858d094a119c19384b11be603d427f88e9071e46341a7808509ba464c4f843ad8aa61634252834100be0c9c02082d1059e173c0f68221044a08741298257163e4b9412c86df01ee04bc27f8701160104960208553024a07be254812b938a1642092c34100be0c9c0208553081604942c78e130b22137c26684cb01ea12948e282cf195e20140f48fc7025607263eb92be825723e40a389f1010a43ac74c8cb4824b0d0402f83270082154c2058409075a04ac0f48125094a4a542c4928f01ea132c8e282cf1a5e48f492582d3069a383c84583211e45049609581e903da076c1d680410682017c1938553096210240e48c2b238a094c12b84d7099a4eec12c8cb70dbe269423380111de6049407a84ff071e3d7c586918500d64282092c125010a16cc809412580223b846ed83a301c204940c587d721be301427e8a3e839304ac0f481ed075a01041a0805f064e154c0e480f501ee141c58f8589044a08742da8c19028e0d9c0f745b58d7e41f435f8e831a662aba0e4c8e903d207b420481c9059e094c12b84d72776096465b86df134a119c10e814703161e9404285b323b9072647488051b9a34bc42c88530392062c1df80850b2a3a0c3eb866083931b840a3814102762dcc007801103922e7458c8233151e28b423384bd12061c2c2d985b521721f5c61a44bda61a25244a7808520fd04ae1d680410682017c193855308120b4465788051b9a20ac6158d2f10b208d412984d7099a4eec11684a503620724383800f025603d427f8270825723a48dc80e102560efc0a388d11e450efe349818b0b7e021430b43ad80be154c1d68caf04a6280c4558c0c875b019c1a083270aa6102c1108589153e30da1a0c05f064e01042a984b1068230ac1d6863b138a21644f28e57035a06ac7658bbd016a094c58380e10fae13fc6578b73077e076c25e81531de640e24f2c041068230ac31d8859138a0eb46e686e11a5e017c193855309620fcc1f8858707d613fc7b3869900ce02a45b68e9921c2094c5ed8caf0dae076c77a469989fe3d7c1188233034e076c0f481b101c23c5c7798b0d0fae2e2c13c463b875a01041a08d2f1b9a017c19385530c7632bc11a8253099a2db4762822d07e206c438284ff10da) (ReplayFast.packedGroup 6 0x16242e78615989e08c46c881c50386003c36f840d218235922e7c51d005a30745b887250dbe1bfc5a38297181a4cb41ce43bf9e4a224445241d9995e04d4402812580be00b460e818f00ce01064f982308043017c0168c1d024a47d42c68e7b0a2e07ac2e786db1b2a1ce40ec87cd16f600b460e812523ea3f0c010858d0a3603d437e804083b3017c2e786dd005a3074092858d0a2e47d473d81eb0db636541df87811f8600844d3851b03ee4cb40568e43168e0764004800b0b6218540208ca302fe1ec4314c6b30d0118563d6883302fe32ba2e7c3bf1f8600840168c1d024a47d42c6851b1cf607ac02f91a1100a4cb49c48b4704621bfc5b745b5a61e313a1dfcfc3004200b460e812523ea163428d80f51cf607ac1df8d1d24350efe0168c1d024a163428d91f51f86008402f878906824cb45824341876607da092c1251f8615dc6c18341087216d464087ab0f66259445f81c700be008419387890db6156429688eb1372204c75682cb03d2003c1d988d301ea0efc43c818d0cee224c447903687671f341d945b59b06017c7e180210aee049419387890ab21edc3f083b381ee0dde3308191031a213c42580190dca203c87f43419b063f0c2bb8125064e008402f83410fc21edc0168c1d06ee47621a0c1250db61b747e1802100be00b460e8341057209546278b4714061e042da434180be3f0c0108d830aee049419387890ab200b460e83410466019c2da83b30e921cf42ddca850733064407790df031d0d0602f8fc30042360c2bb81250db61b740168c1d0e720ecc1a08b47058616ec3c0891d087632041cc88bf265a3b7a2ddc73900be3f0c6c18577024a0c9c2ac84cb9a8a33e435986350f6a1ab45e4897909950ece02f8fc30042360c2bb8125064e00b460e80670b6a0ecc056932d0b6f46f40c845b58aee360c48e843b06864cb41cc43278496070c3f28292824b3f0c2bb8d83005a307419381c30b66313c0928ac68b6707b49654125805a307402f8d831f8615dc193850700ce156429680210e7204943db8d110ff21c3447585ff0bfa21142cd8597280620245428b3f21be039c0c54027804e04b2092c05f005a30747e18577024a360c193850700ce070c0109225052e345c36f8c53181a1c9c0708559265a049c367929d0c99141e0e18cef046607b415c90d1158e466414943278ab23f0c010805f064e1ce48688ac70766021403c8c8501ea2134404880f031a213c86f924e8767156442681911026203c07a80f701c603bc642911d233e3e6c2fe43279f8600842bb8d83005a307419386df039648943f9823306ef03dc68e432780be3f0c01085771b0600b460e86d903da313c118843900ce478c3fe93be824b1c945b892250dbd00860168c1d024a163473d81eb087a145c26f91f507e20fcc8ea805f00421b6c6ca8739069601048f08ca3175e05b40cd8193032e1ec44098326869720143d687a90f4232bc696819b0326065c193cb47006e1adc3404021a34200845b78d9480431b64370883702da04a465787cd020208d413c8b0d1b760e44010903c84b32dc462787051b2904961f883f3005a30746c18577024a1b6c0e5891f244a10ec37c823301360bca092c02d183a4754475805f1b0614b41f883f3064e04943db82591a221b7c5db87a70f421e8c0808b031b7619841a5837707630b0c96c8bae86ef0fc48ea88eb0cba19843c48d83081e14b416581db06ee0ecc4568355116a45641dc83b50762132c5e443b391d60fc429683f30766181c5e48ef30b7e29045ed917314f61b5c31985a50b46030c69b43b390262f8c4dc884512ee1c4c37292aa86ef19843c48c8b0b2e0ddc5f184d722b2317c48e437787662fda1a5c0a916da065c0ce8c8b0b3602d406f834f06ee0ed44568ce284b31edc47586dd03da0d2c0548b6d032e096426b8129106a1ff488c44d790262f8c42289270e721d4c4b14259815207b436e87b708722474627875316e2211488d88130ffa04a2092c327005a30748ea88eb00be15dc6c1852d07e20fcc09286dd0e1a07b48f18439189e2d1c39287690e4e026c5b68197033a446c16585bb01b61a045e487cd020244ac61a4125864e00b460e91d500be15dc6c1852d07e21b7c092825916da065c0ce8255077e0b1c3d584d7189d0efe47583bf102626e44b287b527c618f212cd3b9046600340af8439034e439c78b41258dbe0c9c0168c1d23aa017c2bb8d830e720494054834104b207a416182b922ce069c0708f170f9a19744228619102634143da8bc9118a132e2ee83a484b32d1c12c81c7175d0d0616387ab0a0d0c9e6c1802d183a475402f81a309960d0416382310e4a0c9a265c1a30342066c0168c1d23aa017c6c183f10f6e0d2c36e87a70f46132c9dc80df11860dda265c3f10e72211440986bb0f02181a1a5c7b70dbe07b41188cef0e721ff41c181288683068c2bb8d83005a30741a086df23c607b421c8b468683068c0d0819b0aee360c1f8802d183a475402f86dd04b20ae419393b9046610e464087af1196037a193c1a122461ce409286bb0d82204c35b412591d615dc29683f10f0224743038c811026386202fc05f12423f0a02fc921005a307402f91d5024a37341a086bd11da1b0c36283f307e2066c0d081a300824ef42968d830aee2d3c36f840f2246219c3c481010efa)) (q (ReplayFast.packedGroup 6 0x496080802109fe00b460e8d830af2103c02f83910cc23d9c4cb82d310fe240c378843b122e06c4558827914224aa202fc9c7004300b460e805f0042254c0fb812505de0d0426585b7168e08c41a587391b0615fc1d88cef038e06943e68131019a17264228805059516de2db805f004207dc475834105de04944a9802d03d6459c20681010f9a103c6dd865d0b9215fc37c86fd0c762b34567840514f224b45f189b5116a18ca31dc6f90ba218ec7ea89b48dfb030c61c46f990121e644dc463b8ba226e4409880f269e0a8a2e8c8b512ed17261a082ef024a459c080805f004207dc3e686610cba36ec01681eb081a103c73d81ed03b616dc4a984cb183a16241f98ef3148217240af85d10466072c36f825515c20b3c31d8fc88ba31f3439c884515c220244078255269e2b1a2e4c40f03b63bcc51f8a410c3207a4265800f2772004439c8845100a2b84409880923360adc2cb93270b461aec8a189291792276c2ee88ad074916de02f802112a607dc09282ef0682132c0168c1d0a5a150c2a485b7069607ac73d85890ba20fca1a5c05f0042254c0fb812505de0d04265802d183a08c41a587390b1217246f491fe8ba307ac8b3840d02021f3458693b90cc229045ed87390ba22114993919a86972d1c11887390dfe0d2c36f872505a24684889434b8ba61f341a5884520920b422e9c1c1049634b22dbc02103ee15242a1852d00be254c09282ef0682132c0168c1d0016057c2e483f30b6e174c0d386bb102618ec8b386cf848e34b231dc1010f9a2c3492e8661108a2f6c372873d0dad174e0af800d01c233f406687cd161a32bc570866117b607b40f588450dca103439e86d70f12173a2e4c05f0042254c0fb812505de0d04265802d183a16240d28e7b03d6390a2dbc02112a6017c3a980b5001a07dc2a4854306820bbc09285b7020a01fc039894d13c226c42e8851d1d12042475845b78ea643842ff85fd14822f6c2cd85970b6d132e475806701522db458390e11d321d4c05a85ff0bfa089c2cd85970996150c5208bdb0b6f2c648cd85c923d22112265d4031a6e275485089f7076a05646218ce30b821a1478388ba86830bbc092802103ee254c02f802d183a0fc45de851b0b1214b46c184cb22ce046c0e18cef25360d02265c52d177a1f341a083b1034a38a408581e927722d1c37f83990d763f243c086dd20990e663638612868323ac03380a916da2c1c0cf87530d8e02d42dc85ff0bfa21142cd880f18350bbe010805f024a04a4409895321aa017c0928129102600b460e80a90d82213439c823103d23c5c2e9913a824b04940f6802d03d6103417781cb0dbe07a40e3800f04aa06c402f84cb00420e642bf840f03b6254c2db858b01ea0d048ed45b7816a1e240fb932d1de6234c3e680f704e609ec25b8b8a85df0494265839903d639ec016840d03d207b460e85b70dbe247c21d82ef0466019c0158343032202c407b85af176e1c2a177c02d024a07ac2068c1d1cf607b42db86df123e10ec02f84cb00420e642bf81f712a61ce437c8ac7266a21341678813026a3ab460c82ee8b6f017c09284cb00420e642bf81e903ee00b460e863b04661ce496e85b7109a203c0c6884f026a04fc09c8f1b059e278412a8011001d16de6898832899707ac73d802d081a07a40f681c3064e344436f8d171d62247c00784358062416a1ccc12503d639ec016840d183a16241cc81c30b650e6601081f712a6017c37e813907321d4c5f4884d1a9e1f244078a85215203bc86f439989960e6403385b68733132c01081f700be04940f58e7b005a307437e8139027e10340f6895319b6173c3c48399109a213c4078f1b1afa03bc4f043998e921cf454284350731132e02f802103ee04940f58e7b005a30742c486fd05720b0c163840d03da254c07a819100ce0d045db85cf0f12132c39e84348b9f2b1ca0e443580ce1ce43a48233150a10d486f80771c6d0d063e68ffd0681049636781250b9e04d437ed2dd0319049602f86cf004204942bc857f03ee254c0168c1d100a4cd454580ad0081173e02f86cf004204942bc857f1b0600b460e82cb0dfa313c11881b1086a019c2e780cd01b22a7c1d145cf859608d45018c0d1e6a173c97146fd846a017c367802103ee254c0168c1d0e721be436e86db04aa1e045018b4703620c8c42785cf0d9e008409285790afe254c02f802d183a2334469887901ea35f470746f98e72096c56380b5109a2024407911d17d21f2478d8a8513c203bc85446cf824a360c20780210af214b40fb88eb12a6017c0168c1d03860c9c6778c4f00ce1ce456385fd0bfe500c0ec86630582091c60686b70ff23f6407081270316497c09c86cf274626ea367d4031012203c7cd82d70b3e0cc44e882ff14d2501a35bc5bf11d61b3c2cd85970c9a204c0a38c830d21198e1658b710525076615e81c8824b00840fb802d183a07641688ca301a6049428e8db30cc63ab40e08b4718a6267c14b466382fe4c8c6778b47046210340e28ab31e4918a6756817902463ac2092c1d905a2328c0698235026a00844a9805f005a3074092825b10261b7436d87b10f4e3ab46c8878114062d1c0d8802f006e18a42e7c7cd01ee09ca0ecc02100be00b460e81d90f5a173c99a8ac7046218ee03392dd0321173e0ec87ad057e00b460e851d048e) (ReplayFast.packedGroup 6 0x65c0168c1d033606740f681eb03d2103467e81c3051e092c1238b6d284106760cb802d183a132c5a385d327f9066e0168c1d0681065e0cd819d01521d4c0cb8bfb00410676010819b060e00b460e8767032e00840cd87cb060e00b460e84df033a078c1f983eb132a265c483890905de0d061a08b9285df137c3e581010a563d7c6dd83910cba10c416b8799168e0bbc0ed8ef283c700b460e8021060e066c4e38590833b065c0cd802d183a0fc45de8c371bda07ac0d28231073205b20cdc307005a30740cd819d0b2216240f18bbd186e21840f5823083c700840cb8307033a0d2c3eb802d183a16442c4819b277a0404295843125262d1c119882b0ef621840d682b70e46422c4c0419d833600840cb8307005a30741f983f107d606742c288eb03c61f5c08084ff1ebe36ec7ae8b0d07223d9c16b82ef1de6152461f92b9008e2c4a177cb8b207a09e20f1d22f03c506761f583f107e600b460e819b277a065c183858d033a48bc9b282ef172506760168c1d0b1a00842958431168e08cc0ed877b11d61e920cdc021032e019c054808f160e066c0f682230d9e1e541f883eb033a3a643d392bb1b9e23b42e347a78042161447585c70f474d9475847958d9e066c0f581db0152026c5d78b07011e2db40108197060e2fcc5de91fb019e033427f87d71f8e47147798ef5199d1b3e0cd81db0152026c5d78b07011e2db40108197060e00b460e81a30d7a16442c4834b10b2137c3eb8ef5059e333c06c8ef31349066e04d8baf060e00b460e82d10336068c42c8590833700b404d8baf060e0b446e68c1d1a5e313c0e5840d087a2c1c0548c2b032e00844748b6d1a5a03342658bf327fe171c1f54197860e00b460e819b0d863b2c367809b16da06740cb87951a5a0b4406d8dcd1a5e1f9c62787070d011e560cd86c31d960fcc010812907d623b41f886cf00ce3a6487080a903b607b47d5822309fe3d7457d8f67100a3bd47bc8a428d9f066c3618ecb07e6008409483eb11da0fc4183802d183a4ef458f9257097e13fc7ae81a71ece04d461e8c3f0c76076c0f582c5081a2194207877b14823bd4543463b8d86069c5d793bd163e08c45a38d2f196e00dc65187b10d01066e0948307005a30740cd8fab09962d1c11881c1175e42aa265c09b0d9e2db20cdc129060e008401687cf097e066c0548753070512fe0868f1703d2059465c419b833606945d78011026a15843a98307005a30742c484df177e00843e78129279a21144028807097e30dc0f58b470462468437f8f38897f1d4c3e78f5f132e3d747818a850bfe2bdc0228b9c833700843e78129060e0fcc1f883eb09fe23b47af899515523d740cd81a7026a2ebc0088803097e34da0cdc12903361b043a98845181620143ca880d059e2a1411a8b9d01f62e7a183c0210c760c1c0d185770342132c09486c30d82204c3d187a689970c1c1f8863b0ab223ac01081a10aee068c1f98d830a5a00b460e84cb0f961e9c08084ff1ece375c8528391132e3d7462f82d312062f8c6c9843a8f4f360c0168c1d0386448c28387a7051d132e18383f10c761564475802107e606840d18d830a5a00b460e86c50d7a4ef489584cb26ca448a265c1010fae171c61a92b91de50c1e31d802d183a360c1d8840f0ab223ac29680210996069407090a30f5e1f5c3d986c50d7a4ef494987890cba1984645861d0b2e317c6308f93136a207c64c90f7060e22323d9c021005a30746c184cb0762069485185590c761ebc3eb88eb138e049470947af82521b0c2b088130f471d4c3e78844899718ec6c1840f0ab223ac296802100ce02a45838e99099604a4361881317c626e47bc892b12d22f6c50c44cb960e019c2ac88eb004202a474c863b033e360c26587a30b8e3b1c42f91228f472c1c2ac88eb0a5a0084054863b09961af489580671d322db405a819f011e155c6c1802d183a30bc289885910be21842dc9303099e0bfc4ee8c0501fa1a6658c92f88997156401089c70996384a31dc02d183a360c1d886990c7606b234cc7a3005a30746c183b1081e1564475852d00420fcc1f886990252204c5f189b91ef224ac4968bdb21ee3edc3a488448d3323ac3e584cb034e3d046de865d0df2428c27f8f5d0d32375c852839118c21ce47b182d71026203c92c900a8f4700b460e8d830762156447580210f464ef494981ad105615fc1f983f110d221ac9b28b1f0f4e1dec16581db0f4b3bcc2e347a38ab223ac010806701522c1c74c863b0afe0fc479b870126ca171c58f47019ba221b231dcb0700ce1564475802101523a640168c1d1b060ec47658bbd23f6171e92887d709fe333c49482ff0b8e22321d8c15f16da0ec22dbc6ff06450d2e0168c1d0b1245e41a0c28704560bbe0f58eb51a590496080802109fe00b460e81250b223b142968d83086210cc20782ef099608cc39c86611ece2114409880f25a6402a177c021005a30740e38d78837b040427f925d132e245c5588ab71422277c12281bd04f1071e08084ff214a3d7c32e866119163d9c4cb84d70b2e18cc48b8aa314ed0496080802109fe00b409281eb081a103c02f8391214a3d7c32e86611ece265c43f80250de2245c5588ab714e627344e78a630c66054c9e685aa824b00840168c1d024a16242958431168e313c04d8b6d1a5a0954098c9c721a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x307428a81c319de16340e489c70262314c80441d980be03640168c1d1b06156428a81c303b20d0c18e8fab19de04c460683f71d8d0c761668d830a2a070c1cc80210e721f2c422881306390e6665b876504964eda18ec05f01b203e416680210ab223ac6c1852d0e721f2c422865d0cc2202440786fd06390d0e166802100be1564475802d183a360c28a81d9038614b439c800d016a091c68c828f0f6e2dc40708d210cba0b2c33081ed276e211437c8813101e0c7618e89030de2416c51e82d314ee365c1c6431d8e72263c4b3863314ee28f42cb91830efd0b3606c805f004200b460e819700ce0b342968d830ab223ac28a81c3189e07b47d582b901f20a4c14793b70f6e009c05a86610cba062c37c8147027e0c74169802520b627844818a7d1bed0c76033838d06aa0ea43198a7713aa166c19880ac859b00b460e819700be036416681ed03d607a47d5821b081a2e4c8bc831d0732002c68c870320b60bcc1a1439980be0364013800f1d6200ac1cc433d848e0a3c06582ce863b1b7c1258db1051e48dc0658026859b00b460e819700ce036402f8c4f1b22070c0e2840d059a37347e4834b001e091c20f80cb026a035c19e8287031603e418e80ad07131b346ef431d80be03640168c1d189e070c2068d910696003c20f8135038a065c1668dcd00ce00847e4817111da062c07880f9100a1a4c34880cb067a02d41fb81831d8e0e2436f8789138e0c7449389b312ce3cbc74a82fd201d0c7602f80d907ee0c74763438980be03640168c1d1b220d2c0078c4f0386103420f817107ee3b1c0cb8183059a032c19e8247038a37340108b65138e0c7618e8ec28697065c0068432867b00b460e8589038610340e2805f01b23ac400782810f42107c36f817116ca0fdc19e8eba859b313c1688ca317fa014c13f82811d61017e06c802d183a14641a5858907da017c0e48197071210e46278d91038a37349a082cc887307b40f487a2839334bc65b87651b66092c10f93b680bf14640168c1d069616241f680d900be07243bf90d1010a092c21c81e922f910e61258caf1b6604d45b8818b01c20a520e4c34b005a30740cb81c9001a07a4219c053076318541258cae839300b460e834b0712065c28c805f0b120fb49b480d91d620ec4058800f048e037490c8ca303923ab420691a512723aec18ec89d0639017e28c802d183a0d2c02f858c876300b460e834b07121464758819724de3644015824b03da07ac36f840d07331c0c82d4389821e35b45fe822f03d209f4657434b8a3200b460e8d83038607641a08c4f0cc6092c8688cb70ab223ac01080d90a32360c0e18341005a30746278b4703b204c4642873900ce14b4125824705822b1c93585fd28061adc09391230f6e3ae4422870d1012204c1a58f0323050d2e012859f06622a1417f8a6d0bb104c60168c1d189e0084331824b026232da1a0c1e9057245ea0ecc2c303b10c1e09f926483c703e43eb8aa91ebe0e4485286610cba3d747b3802505ce286c5398a81139a273c31988f5027e30a20dec27b0cc23d744cb842322b5067647790b28337190c3554197846608c40e1812583d6103206cc197017603641a0819d024a00840cd84ff005a307418380a91af23d7c11881ed03d610342079421277210c43c4825502be163416789c511d620143d488330f9e078c7bc899721121b9c1c4834f01be038408683910cc22c7401281bc86830674092819b032e02ec010802d183a0fcc5838589046610c42954307832e02ec06c819b004213fc7af819d024a00b460e8341046608c40f681eb081a508421887890b1a271418381e300fe01cc3a3873b16250d060cb80bb033a0494010819b005a307403383070b1a14ac219922c860f065c05d80d90042066c27f89c50f9e3d9c844899703c61d1c39d89d1139e2a1c5238ab122be485c2448441201e245a177c445137503660ce8125032e02ec010819b09fe00b460e816b07d607bc2c487cf0a5610c42038d79189e08cc0f48b6d160e02d47e3834f01b22b841c58f67132a211416c87470e7645fa0cec19712be06720f1c7cf09fe265c4228813101e04a41a0810108464d420cec197033600843be87cf0efe1ce409280bb09fe00b460e91d50b1a14ac219840f132a067442241c7848a09e20cec9af038d04960cd8021032e02ec0168c1d0a5a360c2ac840f033a07b4183834b024a0bbc3bf81c78f9e23ac0e384d7025104960cd8021060e1f3c0cb819d03d200b460e8d830762156405d857f11d604940948f171026078c0d2434b8336008418387cf032e02ec27f8c46860f065c0ce82c703da00b460e80bb0042066c27f89c50efa133c4cb890305df4d0c4b1419d9b0606740e58197005a3074177857f060e1df46e68c6e860f00840cb80bb033613fc0ce85591ece06c43e7830702520d06080900a860f066c01087cf05de15fc0cb85591b06067447584390a5a00b460e881303c6135c6ae42ef832e02ec01085591b06067421888eb033600b460e8ec5138a1f3c092812910264f9c0f1c55911f2066c01087cf1b06103c2968197017613fc03380a9160e2f8c422928505f62b220cec02d183a360c1d881970042066c5a38c4f16da1ce43be90d10f9e09542e4419b805a30740cd8d83038614540ce8cef16da0424695419d83d20ae467e828e8337) (q (ReplayFast.packedGroup 6 0xc744f8886d01ee31220f1c0d903de09146158147074e2014475802104ae017c0168c1d03b607ac0f4840d186e103c2c689c510a6078c5658ef303161a443498f7901c603bc30c8a3f063a2e742e28e8284b303640f782451856051c6e6882b04ae05fc02f802d183a313c1188caf072a0964383825b0306033406d831d13e203dc91d431d90b2078c34041ef848a095c0bf802d183a156418e838900ce280c04b83a706d205c41f181ef134a30ac2f88f22871308c49de812503d605c4206929304aa20ac167431d8ab2036412b802d183a021418e83a707110efe0a08b12874f036454f805e872b313c16881cb1b990e261f18a4a863b095c0bf80d9005a30740f5831d030608c2122c25702fe017c06c8021005a30743e7824501ea0e241df83a7030608c40f58c370b120e541f143a78712017c06c824501ee03d4010800b06f21acc31c8ead1eae20141d343bf8712036402f824501ee03d401087cf04ae05fc0168c1d1b0615641ca837900161acc31c8ead258e0e9e35492d70bba341a1cac08506850e2602f80210f9e05fc06c802d183a04940338a0307120d0c2ac438981b2017c12280f5063a30dc0168c1d02fe0494501806700421f3c2c4834307c50c760168c1d02fe049402f84070aae07ac6c88d95001e1b6c0298fce824b08c49dc8124848b03640c8806702fe00b460e82330362017c01087cf04f6036412b807700d6019c0bf802d183a08c40f5840d277202d44ea8a13010a07b42e78789046606c402f80210f9e13ac122827284af017c06c8021063a0e24642839500ce02b412b89c50f9e0d0e42581911012203c077910684af0e5402f802104ae346c57f425781b20e2464283ed063a05fc02f802d183a23ac12b80e101ee0efc1a183a70b124a543ea851303d6365462786db0e0e468440288590ffe1a421d3c3ed0a5a360c2bc83b905d614a21a1c395014230341c48ead18561ad431c86a90d5a22643c24257863a0e5460680b500ce03640bf805f00420e9c183818b026a051c61583ad077e322c12b865d0cc214b42cd834313c22a8212bc389005a307412b82d08687165c4758c610f26209c38783430bf90efe06c831d028e30ac09a8395181a0e240bf86b510ca1aa458f85e70f090eb63db87d726f90e561c4817f005a307466d82308713036418e817f00be00840168c1d09fe03d41c482310466076c0f681eb036210349dc81cb016a1b7c3c483ad074e28741ca814707223d740c58307002e278477a86d6875b036402f80f5256600821cac02d183a05fc1c48233046207ac20681cb03da036402f80f5074e28746e689c510ce21ac3648b1e871303643c1805e863b05fc02f80d9004200b460e855907ce162418e852b08621e0c119431d87ce15640bf802d183a4a540f58bb1071208c20bfc0210e72017c0bf831c83b3001c4f08b1913ea21d478e88e502b905fe0bf88ab03b10d0e47580f70fae078c645859b0b2e437c630833d8e2e2a120f1c0f7031505fe0ec802d183a078c0bf83e7067a0d0c94a8bb1072a0e26606817106d20f521a1c1d9067a078c0168c1d02fe0f9c2c480210e72017c2958aff1a5e32dc1a18223181a0eb40698ca2868710bc317433d80421ce418e805e82ff1ce402f802102fe0c7657f877a82ff008439c805f15fe05fa12bc1eb252905fe0ec81e30042036439c805f005a30746978cb70ee20c740bf840d0b16103c27f80f51ebe0e441c7830706420b320bfc40703d6328c1688255264605fc12b8b46863b1dc43b28cb71a5e078c0ec805f005a307418e833d190a0fb466d886119460b445a387b102f20c8c5e7908b1c1e0e94353433d996e1e240ec802101b21ce402f84ff01ea0e441c78f5f214a3d74183832105c60b32190c079004a17fa166cb192142288449682e710fa251a0f1c02103b2036439c805f1b0615642ab840f059a13fc07a839105a62bfc3bd925f03c63a5c2bf81d900be00840168c1d196e1d9435a8b1f063a0d34707908b064240441d2817928350c7665b8d2f181a05cc1d642cd8aae360c0ec8021005a307461b8c8507da0bac4e38d2f196e1dec6ea8c0d075a035406583a283b300843be805f0f9e27ba098c0e32049017e06c8021005a307402f82cd0e720764098831d0f960d0c868824b071207ac10f840d172636c4147833d0b1a04b44ab843487132dec6d94343938e21142c6880f1d410c760ec82cd03920f0c0f58b9285c3009421942878dd639fa098c2cd03b23eac1e1873902622b8c1684131863a0a1c0168131081a0b340ec8fab0786017c06c8021183a0d0c2c882e10c4205f40b9827f07ee0c0e6068b4685c30e2418181350786204c348861905c2092c123827f158e2d1c3668f6485c30c0c09a83c310261a4430c838919460a4439286ff05c10e266298e4285c30c0c39c88450f8e04d4348869309be351c14881c105c20e243bf42e1887a1e0417083bf001d0b861818135016a05c41fb8c3d05c229dc3188489915a10da170c405147a1734170843381e20e421e1cd2f1b6632da1a1c31d050e00b4098840d1f56076416680d9004230744e3877f21a21ddc4a8824b1b663c9431087a91a420e2218ec02d026210347d581d9059a03640108c1d0b1216340e489c721a2254412587e31d7632bc310829500ba43141e141319f5607641668021005a) (ReplayFast.packedGroup 6 0x840f98e7d07ce10044a98067015a205c09693690b12137c42687470e76351c02f41f3825a07cc0bf84a900a600840169369045e039407882450dbe1c3412bcf050f8e3edc3dd89e1150a01ac77e424583e605fc254936901f208bc070805321a2008436c81c50fea313c5c68e330522118498c80d313da0f7a117c51d238107ce010822f00a605fc86884a9032206340338d5f010a04d40a29211201a08cc36f81c30bb607cc3988d73172616349af86b30d5108be0bf84a9025a4da2103c7b9109505fe016802100a6041c1178d090e7205fc68d840082ff05fc68487530e723c1437187b7271e041c10382450d66095c9848ee504a9095e35985db0bbe1b7c0dd85af140618e4340417f9a121d4c0bf42558d664414501800f02f6436a122d06b073e1e3436b42079a121d4c08380e11166081a117c22f0042041c0169369094a3c1468487b70dc631940708d6d024e063401e927723de04dc4f0422f8042041c096cd730386145424d802d00423c1468487b70e7202c68918d19045d014e01680210dba041c0298d730aaa126c0e18cd51719014e0108107005a014c3c4812d183a4da47828d09271e1b8c3a986d7147a2a1454b80b1138e1f640bfc0f9116502c69b4858d1cfa147405891eb031e05fc0c6412d804200b440b810700a61424128812d138e37cc7828cbf0f6e0a5443b8eff01c2081e6908cf31dca3c62058c0b10e922a1403b8efc825b094408387890fca25f414a829309ba033c0178367025a3c14684938f0dc607be51e8baa83c745d43c2417f80d64502058c84d109e20443e386d7150a3bf403b806b23d63e3c4f0405380a61b740168021102e32fc010802d102e041c254851d12a602c42c6405389521b7401087e300a614744a9858d020e15546b981c3123a0b7c7544053804200b425486dd020e205c02980b18aaa35cc0e189f31719014e010802d102e041c0bf84a90f121b6c9b489f300a6163428a8b93040e36b42318d5f1b2208c40f180b1140618f40c78135028a1acc35586050bd902c6058884d032200f439d80e501e2278450c405389521b740108053080e070c5c64053804212a40bf87e303de16141228295052e093c3d887ad0382003c9068d5f0462078c02c805316b61ac2122c10701c209140c681450d05091669080e1020e06440c68085028a3c620f7c021020e12a40bf91790b12081c0f7831b08c2357c6278d91046209fc00780b10c7a063c09a80df06ea2cb20f7c589040e137c8bc840b0042041c9b4802d102e1f8c3c486db03de08cc11881c103b6369400780b5048a078c03b806b13aa284c12a818505660ab42a2824284ab0e3c0c6834f2721091663c80d507ad081e0888289045d07be033810703c6226c1eb41e3831e05148ba8d0682ff008401687e30f120f440708107102e39f4632895f0802019c056884d0e8e1cec02fcefd150900b6010810700be008401683d104c6038425283e71cfa3b4c0bf885d224631946b9917908162ec484582f7111e3a3a0bfc021005a0f441318e7d12420f9c76980e1094a10040338c0d02fe15546b98efb06521fbc07c878682ff008401683d104c60f9c02f80e1094a45e49b48bb101f2063c0a2938080bf008401683d104c602b40839374805b00b4010810700be24844e2817f028a23a44128d6f031e06341cf8f8900ee01ac05e800714d24e9c4b3879926e63cbc7a88f7e82ff0084016810700be27143bd86b902fe081c0338097140605d40f1819124ea214c9b285db26d9078e35c87ef1a4218e41e685af0d0105fe016802100be24844e28263020e1dec0c8806700ee01ac0c6813723d6001c58c8a8f144e05fc83d920b0bb6177c27f8b0d218e0e447ae90770d1a06c419584bd104624ac752827a82ff273452d8b190fae06f433092f908e224b44a493271312467202fc021005a041c6f9805f04c605fc0f18aef03220f3c78f41e39ade00820bfc02100be098c0168fdb26f64cda02fc02d00be1afc3f78e7080bf008401681071b9605141c98df2805b0084083808500be00b4010810700be30640a2813502fe02149af819107c60384632885d03c6119c2be8c1d06660be462d41e382fe00840838c650fbe4da46b985510386435c119818304b9017e0108c19026e04f40a2817f020e02149bb8e970e6a24840c880f1139a2c6452d90e100be11c452084e912d626447d88c9680bf42e41998335216e306c16c805e82ff00841318f3481b338e4198405f8b5a17ea016cdab1be5008612280d904ae05fc02f8021005a30740f788eb03c6019c042807700d608c411993bd024a07ac00580b5081a278458c840f2526072c53e87891056095412c80f70fae19743308395026a3ab461f831d0a8629021cac61911d60b3c296831d0d7218cc35688ad27910c763eb81470c3a0eec61f8ce325f2354a0f1c24504ae05fc02f80d9005a30740f186dd03da4ef44178d91063a02c40c1805320990c7618e802d048a078c60e93bd03de036435f8a03031e04d40a3863920610c7602f933101b1078e12280d904ae05fc02f81e326620c721c4ca7d0c650c7658f886710ca271445586be84b31afc90741e3848a05fc0168c1d1b9a078c9628d8283c703640f782451856051c6e6825702fe017c0168c1d03c6313c6c8823104b21c1c3828bfd00a64c8c06b80d30162))) (q (q (ReplayFast.packedGroup 6 0x1061a990391be23cbc53b8405147a13ec23e81b9084900d6010802d09a2040c01a804107e20184101c155104a23ac2a68f2107760bfc1dc8259187a1a448b189b906a61e640fe4061806a008401684d10082040c47583f10a9a04a410188171ed63c844958929137201841288a850452052461c422984522e7445b80ff1d2509463a487c5108908a60fe835109720e3c1da838b01fe4102030c02d0082040c4758021040604a4195851d00c24a2c78488170a9a1ee437c88450cba073c07080a904a107f64bb8acd13aa2a9451e890b0b523c2a020c0350042040c2a68061005a13440208d89124223ac40b8f21208e458c494892d03fa04a45da81cf108a1f143dc8a8514da2bc42cc8b3f13b605241af83b883fb153440b89b902aa0ee434880c909861be42e88acd15a2282450b81e504860ad2020c10300c20084016804103fa164c4908817109a212c39c81cf0f9a02a4094815520b107f602080350042040c2a68061005a13442bc85170a3639ec923843d03fa08a403382f7040620940aa88f921c230f434889b917b61e6456985d085ef008401681cf063908a6010802d00c2040c0208e7b0af2145c92382311ad6390c39c8009001606bc0d28181063a1af20fec0a91ad6390c004800b034a060434b4041806a040c0308021005a134474385891242146c40b884d162a073c3a4873d065100d6030802d07e600d474389a10b1100d617b8229005a2c1c1f9810300c2008401a851d176a4a2c41d804119ea08c456381fd0aca116c1a6861304be37fa0fec7e527c2134c26a82950f6a191c08e4041806a1474030802d00424a2c1f98d89160e040c22e85651a861024269825f133e482201ac10300420bdc1148817005a2c1c1f98061008211742b284091a8600d41198fdf00b60dc201ac03506461b640fe825f00b60e840d24041960e010217bc02d160e0fcc08180610042248410185930b22362428b8e7b1ad6491c7a68e43034908a6010802d0c59040e1148021005a48fc1f58921102e0bdc58a802d02062c1c1f580610042147494584010ace0dc630981ac82070084016923f1242205c1f5806109a2040c2c4852d1ae61554207822901520bdc73581a5035a038435d88e91e1a046c0e18cef021233f4119932b03b600f439c87890fca0a4c11a8be322c626e442282b5125a1f140a586d713c22f6c16b84b9072108a6016923f124218b40104103804200b491f8921102e0fac28e8b1505ee073c4264061805a3074252848f00c2026c5b6808f04520fac2a8856706e2040c1ea4229805a01845b680b5004213442528067183a12c42339185066a0b4c4ff406184523074258802100c224841018df3104a23a42a6815507721a444dc88b701921e642e88363146e2b4a030c021102e01841148ffa85ef1b0472c422980c21294010802d09a208a417b832b102e3c1458a87c9109a073c39e86c10652396217bc4a5004200b42688c1d0a1612c42338921167a288c91f882511d205542a683b925aa26e41a98965230a32042fa8d50845301843db8c1d09621294010802d09a23c144908b4f0fda48fc38681010a9a23ac586820302aa4b548958229104a3daa114c929125a29045378ae50bad080e01686bd1d350186010802d00c21fc468888171d121ce41018cfd051607c41164203804201843f8802d09a2129440b8e890e92073c39c8d110e1a1fe460e850b0962119c10183eb0af61534475933f045204d40aa82518d76069a114c3b9069e137411a828122220ad2101c697034a23a409a92d50d22186c30e89d1147a29a45668977274e0114028833280c33074285849b094a00b4010825106ea4c6417b858700c2046c1d18297006a46e2030c02105ee24841288375005a30742698587094a134428584b108ce080c030811c840700b40108297034a07040e28229043a159c78486df1076394a030d3190406205c11a80e119fa045413e803d072a159c1ea82f900c20cbc11682d505b21ce45638845129e42e43e287b91f3d0e5640b854d1f1a458c496839307720ad41a981db03ca46141168a07158e01fc0034393829240e419783a907190bde60e837509b6134c28584a5004200b42688e8719020fc4480829705ee04721bacc1d0a16008401684d106ea15f426a8e7286eb00b460e850b052a0a4c114802106ea2664743923f03421534475933f10d90dd60168c1d0a160a54070920909621294233802109a239cc26e8921069e0e34938838f05aa140c5288aa3080a24b44a689490e922462128cc1d0a1612c42528021005a13443c4897d04a20a5490480e11ce624842be881709ba0d3c1c6838f05aa140c5288a4f080a2b142a5892d136e22bc4dd432b805a008426883f307d60fc418e81cf0e921cf419481010f9a2c546dd914f10162a1c51e86d714ee496c586865d0c6629041aa88e105f6151c1da4329825220540aa88ed10961ef451e89d10d221a4c53b8a6911ee37c49ee85d6863b3514604812885ef17c446c40539a8a04a2016c05300423c1401642df83e605fa13fcc530c2d09661aa88e10771014e029802d161e21e412c802104c62d040c84259805a014c3e487bd0042098c1e881f3048b4e3c54241f3831a064403b91ea82ff4e3c425884f101640ea096c13d026e2c6202fc2631b31014e010810700a605fc86884a9005a) (ReplayFast.packedGroup 6 0x271446d8d88811720944768155260a022a145c04f02aa146408d81a51e9a0a2c412854d05ee0c7642f830b9a460a5217bc519004237e42c78b0b0932143c26987eb03ae0a3a16dc4a7138a164a145cf4d0236146414589c51bf249b424e91b88517046c28c8021039e37e42c7850f08aa1f7c257840908560a3c069825c839f0104490404f809e0fc408d81ae809f098402781cf0516038408e819d02aa008416d89211b7a31042a6822885b7121c0aa81b910d221b47378805138623c43c48f6304050ad616c8e388517013c010805d009e09840e788ed02aa0084145892100c220942a68e3f1ed63c844948c3d07721a4c114835326e601ec870428b804206e4434886d13861db43d68295052214540eb41b9a6ca1fac3f78761037221aa130c1151e9a069a0e7c9c5009e06743bc886d10d64d943f587ef03731cb49b7419d804201762a6808711da055461e8c3f22560eec1dc825906a643c423d8e39214229042d08a170bfe08246cd404f87e606b40d78f4d023633f402e819d094e2714027419d87e606bc67e803d0a9a23e44128155033a3dac4958929125a0eec71d92d4833b0fcc0d78cfd007a047408d802101171d642a688f9104a05547b583bb125224b41868a27187a096434889b915122a0c51d861b0ba211fc594404f87e6164c1a6851504bd00d6665894f1fa604145ed85ff0b2e1b5a017c8e711160eea016c01f13c1008601a8021005a134401783f1009e37cc4e381030d86008401684d1006a00bc0278df3138e0fc408186c510be022c4748825033a06e40708e29023600f43eb89dd186a170c8b18ef5054a4b520dcc02d07e200d401084d118ca06943eb81350ace1a4c34880110b8a170430f861b228e2cfc61a89070e9a3d7413486f6833b00844128035005a13440338b6d033e02d463287d7033a05440dc868b0bfa17ec30d8741167d06e60a887d70d0a17048868b3f0cad067634986910b8a170430d8b3f186a17fc07e874d228d040e72a93df02162db2027c08b11d20084412854d1372008401684d1011623a44128035208e24b4494854d12ce25ac017804102aa1a4c3488103006a25a4010802d09a2259c04588e9104a411c67489290a9a458c0178041160e12941f88a7110ea1b5c02785d70b3a2204169862e8207278c51b80b1077a014418640b181920d8a027c021011605542a68825009e0aca020c1550a9a23a44128f2107760bfc17d83b90d261a447bc9163137222d40648363146229ac20289d5154a175c16d85a11dc500be04588e90042209401a802d09a200bc2a681551ed638fc4958929125a0ee41dd8c3d0d261a444dc94030f32333405880410452310427d865319c102c617c8353006a008401684d1094a0fcc583834d061a3e641698a2714ea2a0c6f885a71dc500be0458035004200b426883eb0162040c72a80e1037206742528b07035a059c2b38031005e3d1a0dcc02d07d639548fd816719f906764748c41104a13fc3eb8f671eba375c1c886611eee0a2c16b85ab14c61a32058c02d07d600d40458021104a13440ce80b108ce307425881b9138e3d5c72541b991d2209436286c3217242dc0dc8c610516152c27d8bdb21ee1b5c3df861b0d220a7c3cf40b1811600d4010802d09a206741f581cf138e218442c86c510be1b0c0dc82610516137c2c48d73038602c2145c8e9104a0a2c4dd916318c224b415a428b904a15142a5828b0da20ad63e88cce851723a414587bf056a26cc4c8892b19950ad64c389ad1292251c23e874121ed0a2e4ca9089199e25a47c98741217204142fe426191d206e441284ff099e04047c58f671eba19844b58f7718ba166c2a5815104a5073e04588e9006a008401684d1033a0fac4128e4b0b2213fc7ab852d1eba1b1436181b918c1067601683eb006a00842528b07033a39f44208da10b2233ec130419d805a2c1c2528035011623a401084d1138e218436286c3080208c408087d709fe076c77a8ae5186a333c2e1892906162232045c035004200b4094808b160e0674a0f93630d790676016808b160e0fcc25280210a9a23ac0e7940f035a04d478483bb00623792045c02d0116073ca06408b804200b426880350252073c145854d11d6458c790808b056a1edc3e587d10f7e2a1454381b9033a3f44402814910ca2cfc5ce873900fe17fa0dcc59921e5022e09488eb0a9a458c054808b03723d0440b82511f1a31044dc892d21ed0ad62a688eb1e42458c15a881d05ee263c4cb9183135613ec3a6894908e243da17bc905120e2a147e88149167e2e7407f8660856b15344758f2122c6411c7bc89b9125224b466784fb045228fc87b814914da2e743a6859f15e1073e0168129006a008435d86bd039e205c74e428b805a05bc1f58129006a39548fd80e11f1613fc3eb896b12d20e3c8f8865c811704a4054854d11d606e40d38f41188236f4114814f0292022c1da838d05f640e2045cc4101520ea414580072142279c0458e9885171dec16b8331065e0e4400c846709fe43cc119828b184908a647583b9077630fc12c82fd1c7242842d390f2837323ac09a8f0907720eec12c8c3d00220d4c17e92fd000e279c045406191d20182081c02d07d63962030c8250a9a055489590471ef2458c4dc8e3f077230fc4948969199a0d4c020869518ce274c9b985a921e5)) (q (ReplayFast.packedGroup 6 0x373c8b5876126c90e4e60392f3081909060a0818a845301b487140d188f242a451f40cf886a00cc010820d025204043eb84ff01a2033c64d89c122de0e3c7ae8f8b23e222dc32f83651bd6298c51a40cf81a208340948f0d07d600cc4e280ce81a3083409480210482034458a8d4510161092068c4350066083427f8f5f004204a43eb8e6904822c640a78101188236ec2a68229138a03441de4241841a00cc21a8129004213fc080839105b242945918dbb188229044988452841b04a4106839304824d8c1e8447d81fe03b458c44258e961cfc54343d1841a0e4c12083d1025210d428e86070b1a3c143db895b21cd09061e8820d072610d4094816d0482147430391f515ce09241678fc90fee246c873424196ee05b45da820d072604a435d87cb0482024c2ef81a701c211f439c842488fb1974422861926b10906007824719fa04a43e580211096201457091190aae15dc0fd824105290f465da820d072604a42bf858512a61f2c782816d16ee0f444228739084a33f4007824719da0a5414787051f91109635d81290126177c0d3861701c234a21e8cb7702da1aec094880508fa2b821c9c9c51b9508360948435176a0fac0198021090e0f440a188eb091e15342528393026a30f41dd83b9187e08a417e8353207243847e9890909f6083421243938a9a23ac09486bb034e126c0708cfd257a31046de803d0e7208a44a6892d072512962a688eb00ce3bb419a83331d323cf405a82d905fa40e469b8f79054243e224dc9c30d7604a40d38af319fa4d942ef8c250c2e0b642ca8ee2891f2ed46e5857f0d7604a40b68c2b16ee471423ecced0496003c2ef864c87a310d40198bb507a20faa238c543097226e21e8c12907a200843ab8487129a253c4268bc1109e2fec3c587190f8a37a44e78a870dae2ac4507892d042606c4211829715fa2904070835124e10f46740802080670fcc5da80ab07e61aec01983d080a706cc9d540338d7600cc018940e806704a421a80ab07e61aec45180530d2e507c0d68033026a05b421b88ad08e2185c39c876113861db43c488290c7e1a9c46e854d07760be41a68467093212347b1892312422d3c8c54471804204d4080860b0d4621ac43289210f6e23ac2a684ff1b7a458c64d8f5d15520eec543933280a70084451875700a5117e289845d91860e8a21ac3f1080110ce493898f1206258a068c80500421f5c65f8c2b0a9a13fc734827b22de2c346eb89971e1e368c0a78bd2819f1a5c35d816f035a3bb406780d10aaa0f5422b859081a31a5c35d816f035a3bb406780d101261a0c63992c30d55100634b86bb1c4e045c77683d19e1206b21dec6bb15da21ac434848717221d844e18b4f0f1213fc8528f62874f019c04386bb034e03341d387b10c9a176c1d043a7979240c41d0c5df03f50e56240873f0e962a1c2b985750a6a14bc520841b0832083c196804d04ea31aa1bac73f0e9623b4037807b228e1a440a68b9d040e2a121b8c8ed06e22a145438a6106ea18748af43758cba195c07f8b3886e3186c92e86910cae02dc07f81531bf638d217bc021023a158436082f70f6e3ae442287390eae0c745d781a71dda024c123832b0a5a15dc2bd857f17c60a3c4938adb12c50cae5d781ff03f234b218ec6c1013e16c40d38617026a447a17bc6c1023a073c0d38135175e1a442d887fe839f158408e802100ce3bb404f8ecf048e06c456d82950b0215dc28a8b930b0a34b40eb81db08c61bfc4b184870eae0852027c021009e067e0aa854d1d16055440a88ed0a9a0ee4684884b0e96067c15841a391721a420cfc7911749067645e8b2c80c30fcc03080ab0116013c01088151cce32fc25389531b11022e08e86c1035d0186027881527aa0082027c04f033a0fc4045806111da019c0aa832b004106760458061009e019c010819d1dda1b1404f9241016a042406980d5033e068c14a828f0fd6075c2048407085615948bc41a38042068c2438e3d05fa3cf44f041a39726147436289c51b861de402e849108be2dd2045c06111da013c033815500420fcc048809d172a02ac67e8825011602d41f980210a320b6c1b887591c2e1a4c36185c524d22782030c04f02aa00840d18061012202745ca8cfd104a15340e7851905ee0dc418e8e1686e3034c06a8295051e0e8c3f5832385d6075a0e7c04f00c202ac0d1809119fa2e5404e802101170c8c0d580d701161fbc37d40618346013c0ce8eed0d8a027c920810901a603540cf81cf0fde017414a80610a39073e0d1804f033a027c77681090d8a490406980d5033e02d40338374833f146470f419d809e00840598371033e067428c8395039e37e42c7850f08aa1f7c257840908564de21cac519138a37e4936849d074600ac8dc4371809e00840598dd90356067408d41a3809e068c1f883f311da019c0aa819d1dda02d41b8837582aa23b41af80210a9a30fc895825907760ee481c82ff10ea4d5c51c90a124fe293c07f85a70a0622044c6866086e30d7c01087ef187e43c4243805d938a1de4436404f82aa008402786c30d8a23b402e83f307e2021c410828b0656397c36b432b86be0ca4195846f17b50d7e2a08b2086570cd419982d905ae0bec69b854117b50ca623d8e8c8517186c40d869080bb013c362802105160174191c6c50d860084045c08b094e) (ReplayFast.packedGroup 6 0x1d5c2d3cd571145167e2358fe880374874006401381020664240800d0a56063c0c88d57097a02dc5ea84e509e2109400d8013264a29022abc5750ae60cb429a85370aad162e2958191031a01d42c3c13b1631155e36083e51c5d0cb627284f117b5004e009801d0659151e1f08fa711aa2f2c22e83db0a830bb463b452b80d22f92281c65d0cae140c32b887b131d140e07985aa89b70ffc24d84d389ca49f2265c9771369126e1ff85711ffe15d21d7c8351a210e5651c8bac86e31204451419f891e03cc073849a801b1d5c3aa88a3001a02040cc8481033e063c0248332840f212c330865701e6039c1b8419f801a02040cc8481033e1d2c39f818f032249dc6ab8573016e2e742598007150a27d43dc884b1016057429a83af147e1064196400d840e1ce43ab8755033e1aec1ca8009001a024c2ef81690c2e2cb42de86db0c9a201442587cb119d0e563ab8755040e228c71486bb072a4fd45f88199090209d21cac4d30eaa019c3ab88a3072a132c425439590120e52269c755013e3bb40cc82070eae228c26984d789be355a269c36907ca3c2471491b9080e1a0c84d8c7289971d541038757033e1f2c5cd4395872a0662228c2771cd20e44330865d10fe16ac3cd8fae87ff11ac81342079a96067c0cc874b0e7e12041ff8a872336081a1ffc5750ae6138427685391481066e596868303350e9e07f8e6c86eb030c1b8c7931625067e3aa87570252067c1b88aad06ea479412743758eaa04a43ab80e11ab2228a127c5dd0bb6177c3598eb91a0e1a042d785b110f21b7c00788bf049e1a9435187b486e30dc40cf81290eaa1acc3ab88a3165a02049398637153e1a0c88286a70d5620140bd8d21001e16c42f6437183321d5435987570e72228c59684810c6e0dc44028fc9173216bc30b8681117a3a9a1b8cbc320a205f218ecead055b3f245e44199833209940cfc7570eaa324a0ccc7570332129c12b8081153e067a029ca63150e014c2d542658eae0664253825701024cc40cf4257833e095c18e88151eae155c18e88e90eae06642538257102a067c57384b10e961cfc7828f1b0f7a1094542837101d203ec1328ca7173a0544156437195a22c345ed868d03be26e4157897704ce3dd218ec257033e3c340944257833e1d5c0cc8ae70922127425384670eaa1d2c39f8d8304ae10d4094816d0f9a040458a880510122b847d189cf046a09cc33083a714b606cc59c4309801a057c0ff4257833e204c3ab8755165a0786587884a833f06640cf875712c1067e3ab819909222e4c573849d094e067c6c1824903c2020412b8309051e075c0048d1f03fd0c263ab8199094e078417bc08123bd095e12b87570332129c0f08081033e2b9c124849117261c148ef828e84af1d5c0cc84a703c202040cf8ae7049212445c991df052907863ab8de30eaa08344768199093a067c6c18dc307e22b9c12484911726129c233874b0e7e2b840f08da70f6e0bdc1ba837083c31b6436d883716b9067e3aa8757033e08340278de2833f1d5c3aa81e1033e29643ab81990a56129a0f1cdab0ff1067e3ab8199093a0c246b984a701022b9c1f1819f16b61a0a0f0c757033212741848d73094e0204573936316b607841f181e3033d07863ab8199094e020439f819101ca03c412b419f86ce41c20ccc1991a961d540cf87cf03c20c74228884b102610d218ec19f03320de43aa8757165a07845e583e30332067c6a58b45086a02047ac84d283c3067c0cc87551a9646ac1bc854103c1067e3aa8757165a352c0cf820d01020c74265819101c2347c1ff44cb863a352c3aa819f041a02040cc8757113a14ac9b184d687ff2d1435986371dde19f42f6431d9a961d540cf820d010206643a5873f020e064418e83ff094a12a4542431d8102063c09f81390a92150c1d78503066211ec00e8c10833f06646a5819f0102132c63a84da833f067c1f5881311d206643aa8739197e047418e419f902623a40cc87551a96067c65f82f683331d5c39c89530a8e162c47485871bc6013c117852d1b0624740cc89628b0f1d5c6a58755113a151c2c580810b0e16765ad81f68b171d5c6a58755113a2cb42a3820d010242546d588cc8b0f254c0838db7265a42522a3c7550eae2cb42a39315119916064438f128af71a2c34980c30c61155e3ab87551735151e3ab8755113a42546a5875712a61d548d581e10c0e1f3458a8f05100a4082265c74b0e7e020483784ca8a831d543a5873f0f9614ac10684ff162a040413b86610f2e3ebc6f5452b810236aa228c74b0e7e02047ab88090b750ffe040845107fe11ec281c74b0e7e06440c784a9027e1b5c5428a0f21be13760f384dc88a323ac040874b0e7e1d5c2288843233628d45298ac10322063c05b8503136a26547de8a150a01140e4b5896721ee0d8c8a64451810223ac3a5873f0322063c4dc89bb109602dc09f90f71f6e2784237845109bb006c107431d8d8206ac18e856689b72d6c1bc84d489af0f8c43c86831796134a26ac55926d1134e68f8ecc89a30bb41758d730d064e6c1e5905e821f043c28c83ed06d205d49cd83a2899706440c784bd01e20efa25ec8070f76212a254c7bb1ff9129624780e501e2126e86f8b9d00d2063a247c191031a01d486f4453902632fa15ac329066a0ad419943d1827630d43df8b3e877b)))) (q (q (q (ReplayFast.packedGroup 6 0x1fbc2168ca10b69179e27b92988b6b1f9c6e6842d0fde19e43f684f70cda19cc3ed8b1f0f6e1ecc2f385b513924a6479b45e789ee05f45e485e70e661f543c245b589ee16d497a47b38fce373433c842d163e1c343f687ef0f6e02e43f08b8313921eca3f0c7ef0fda34fc21647b389ee1f8464940b989ee02140c880ef132a265c7b38d57203a25ac8ae8a17017119e63f6842d0fde13dc3398b1f0fce19e46e687b30e4119e621687ef19421fb2216c673163e1c343f687ef0f6e10b409483eb0fc61c840d581af026a159c0b080671dda004401088e9104a4b5434885c30b8a19e43958759090e17fc7cb894f0c4e3c0a395c9c51be919e627f916f1ece4224797442d8cf219cc3f387db0fda1fbc58f87b7085a10963f787e70e56098c6b780210cda19cc58f8cff084a231a395cd6f1b1910b66e68559004210b41f18cc311a246840fc8c371c020e8c1b4825b1a3e0b3a216c559004213fc07a842d0e561ccc3f282cf046a09da3f2c17119fe356405286168fc71b0c0b583eb03551f5607a87d48fc303d40f687d596f210b23e3c3d903064ef23dacb290b5916d607a85b50b16136a2daccb703da2d842da47b396ae355c0f68b588f5f14fca0547a784ee09ec64d8b428f4b22f489c8b2c863b1acc09486811a0e16bc2d8889922ea0c72373ceef0bd918360ce877f0d660084094866d0cf2228c59688cd11a213d430686ab26123ab408382548c1b228c3db86b30c1a093c6818f57109e2d5c373901c833b067401088a3165a1e9446688d10a7a502a3d2c6b3155a1a0430185b104a91e8e00687c70dde07dc69c82128f2f06440728be1276107c60f8809500c91e5655686b30db21a9c40280131b191e1e28f845c8f070c4c6118c72802b15d413d841500291b9e8cd89af0dce264a3c0c363076d1bce6df86f314fd01be17e806f06651dde040877184c6061a3b3c26303211d96275823904ed1d5e3bc89c50fde1afc4364755938a27c20eccf1d11c204b409c813f03b11d2e2b485390a660cd420c8a3e867b0644427884d01ca1f1c5f085fd27620cf23a0c3f30b211cfe26f88eb130a39ec28e851b087a145c3bc8b3b0f121df439c8f5f0e7e14b46c1810720861a540aa8825056209641dd869300a2222c3a0810106e232d47cc4741919a3cbc76f8ea31cd11cfe26f89851cf6147428d8491087a1d8c5a78779137e1cfc07a810120862d9c77b88cd0a9a055415989551dbe4b3c7fc473f9ebe1de43be8739137e0e4467f8dbb208616441f98c0b20711c8e3be89bf0e462d4c5dc82330dbe2d3c48d870b12c6489c30747238dba1df4415854e8e3313040628b8a8e0714f492446fb947e2e5c93b90df1fed1be6272902e8da343443bb90cb106648dc10f83408d9f447400d86b7831a064409c82288d2b20949f4447b8ace31fa20bc47b075610449ae43ab8d2a11ec23a8477082e104423386b7160e4ef41d5882b26361f5c4cb43ab881e11ec23b86b708f21a543be846708ea2c1c11881eb081a02ec11986cd082610441c880e1020210e40e084c907551ade23d846708ee11d423c86950efa1b3435b80e101ee03e480186cf242e1edc4328eb10a1a2dac0cb81eb015a1b2488c46b7882610441c886b70d9f11ec233847708ea11e434a877d0d9a373490b87b70fae400c6b681c517f11ade23d846708ee11d423c86950efa1b3420792170f6e1f5c35b86a88d9b02540f482308d6f400c6b68eb10a1a2dac0cb81eb00ce4a7488c46a99f4a190e0bb86428d2b105c20891f68cbf00646b0464382e2400a23dc4130822103c233802108fe11ec321865f004219f60068bfa8cbf360c4e28591190a197c1f94643804211fc23d8643242d198e006884e8cbf03e41c846438f6e1f2c3eb89c51cfa190c45186478042020c7734643938a39f403086bd1ed118f60be8c2b1f4918be8e187008c5b1664440462ba7660cb4310c5710aea14cc23c8bda8c2b170438785fc8c271d3c8e54607980e473a302d34b066117d680e84e509e244ca2e9c18d0b9300fc1c8838f0aea15c420980170182406a26ecb55185a39ea212c135031a05ba1b8c07d24d108f6369891915622a044e68a3912e218ac11e879e80272134006c7570eaa003421288131146212c04085c9002606440a0878f001a23a4409837103321d5439f85730f1a14e434584dd0bae221c4d944dd89ba29c22e7c13b0d2202f40c644dd884a00342e48141027605141b8873f141e13744f04013884a00342e481410276204c009874b0e7e1b5c4e789e1152a064407780f30fb2212a2e4c18f08490dc60cc87550eae0dc22d4c53d17c51096009842511a600340cc90af0b52066400688130eaa1d5c4518b990b9213cc6ab45c982d61d5421286c10026003408e85c7013e3bb41238ecf052a148c0eb8c070db21b6c41b82ce8b5306643aa87570b520fd445145c7823a069a2d4c199084a00343aa90af0ac11096006881303321d2c39f875710961ee421286d70b8e14f456085a90935171e00688130332212c3dc84250f9a1edc00987550aae42bc1f2816b0b4d16a61ff8573110a12e42dd45a7823648240d282471dd9155e1ff91250935006e07992788027006c3e7873f1f6e1f2c0cc87550eae169c2dd85a909ea155c00988a28b7711dc2358bda8b4f06643aa875709ca169a2d4c1990eaa) (ReplayFast.packedGroup 6 0x3ec1a9814d07160edc1c783251f5903ee01c84f5018a0fd476586c3025213d49ed88ed0a7a204c6a3912b0ada3de423a903917b60cc41c58a1901d30ea49e640c5823a00e49ed83f5025223b4033810500e601fc0d2856d026a14bc062835323020e2a062d039139a2e841c84001807202e405d84f5025205ac31386c30efa23a43f387fd1ece00042ff85fd1816170407d80e90f8e0e3c5868805018a4b4c267827881f713d42ba8571203a11a429980fa800300e405d84f51ece04a4474877d000203a405e87b30f8e0e3c6eb868f100a03141ac84cf1f261ba413c4001807213d47b388e90aea15c480a901d08d214cc5328a7d152603ec00085c50bf61b942d688710eba18542bd40fb963240e407d83908ffb1b0c3f785c720fa2db40e28ece8fcf04a4474803900ce041403981a70ada038478b81190a5a14e4299839103d240e468787c68c4f02e431380ba8fc348dc7d284a32421189e094803909ea351c31347c7817a1a443d9c0c1016e0e3a05ec0bd01920e3a313c8132452405450c40b98072189ca00862701721df404287ef0d1331d43d4462781721df434487ef0c4e1ea401c84f50f5702143ff819117ce44bc80e47a98d6a20c2344c0b9007213dc344871f9e6a038c0778be720b91a263be86b5185620c40be8b1f0fb607b48268fa30f8d189e3be81270fde189c2868b6b07b2065c0f5855d030636441a5800e8c4f1df4758829508720a5c12481c307b2301c1a545b58072021479a818f17ce04ec5ea801d003e0cd419885fb0c0a11a423a830f0e221a245138a2b14762afc4b59056817302e401c85b50a7a20e47d945b580721d1c39d88eb0a7a15cc234847521ee20e488589b8817300e405c8813109a212c39d8fb71072405429c832c8173021405c833d15fe08060938d3104021544148843b8496434205cc0390e761d1c05c84f5203108062a8843a81731cec01c82010f6e02e42a8c17d0fea34c475c8fc91772128c7d242018e761ce401c82010877049c698829122122fe414b8249001e2dac1ec81eb1b2108063e780b8807308040108039090e1d640438d3d0bfe253c6fd802508420f263788f5a8073080401c83c90876142e4a983210fda1b0c434886d16761eac39f8dc0887700841e4820112a62d9c094881327a90f2601c820112a600841e483f724e613721e4c20111a5075604393d518323cd409f81390bfe17f4427801f0e2e27848f940398402254c01081f7079204a41f58de306ba1fb436188691e4e393c0ea80391a6a10ec2c782f38b22142c57341d591a6254c6f183eb0252008434088cd1e2e0464086816703aa0bcc21d858f1c8e3c8a21dc5510aaa35cc5738e7b123a10ea22cc7c9150d0f2610081f70042021c1e48b5b0e690f26100835d83ee0c863f0802084d703c409642018042021c13583c90eb2121c100812911da34f43ea8ddb0bfe43bc7e9894f004a3c0c7d88f9712da189c52d88bb06ba28e2100c26b004249cc01083c9090e1d64135808704020c846ed8f3d00de28bc2fe8b29129a42dc2d6871d14b6299c4e687ff0bb1080601083c9090e1d6413580871ab2306469e80e3003a04fc10c8217129e27841008a651f610c863d980210792121c3ac826b010e1fbc0938519052e06c410a87d500de0cd42fe8fd316521c7c0f3832122c10f2613587b3138a0f240948b67009e23b40aa88250a9a0eec99482b10772208434a9047046e068c3188f7b1f790f263d9826b0042021c63a8734853b27143f781270a320a54125824916762b9c43382c10b1909ae3d98021010e0a743ac848704d604a41e48f3d066617fc6218c0b1652253485b84590b590f261f581290d86008408f81af035619b40598ef10b6a1a044688af50dba1b6c3d4837f15f509ae010829d090e1d6413587b3010e1f8c1e48cff01e23bf410c8329216e28040df47e384c633fa1e4c021090e1d6404387ef024e1464755429d84d61ecc0108087138a0f2436181291bc61cac27f882511d23d9c87787e31c2a17fc2fe87fd053a2a1c37889968fc7021c87788e90e721d3c4368a850f6e29e484489830af50f263d9826b25f61cd2135c7b30ab209ac36183eb02d61f8c60f8f17023e046402a8057197634b41e483d484d700843f384870eb2021c13583331e7a17fc2fe8b29129a42dc62185ad00a211662278a5b144a0c3a135c0210fce121c3ac87b3010e116410c8f551ec22ca44a68487125234f479a82e904d209ac50d90891501116601084870eb2156404387ef024e14649b48297085606c4257843d08b21fcc10a8333181643bc6468f868fe730ac8e347e78fce1ecc39589c50e6a156401080870bfe17f460587f28fff039409d818a8ffb170c560902312f51fce5b3819120d6063c83780f501e2299409a8b190fde25ec09988711b9a1b842d647e780421ecc39589c50e6a021c194874f0e861ce45b3906b032214ac8378ab915861b5c07a93b10fde219c40288e912d226cc4dc844b147e24d4259886f202d1f9640b80128fc3066468447d585f6367a3ddc55900424da457384910492327462d4707824e0a5414b824b0c961a043838ddc867b0cf43dd884e8f6700840cc8087109a17fc57f884f0f161ccc0948f35031e2f8419e801f016e2f52399c021033233e233cc6cd1a4119b61f581ab035e00ac2b345b58fda)) (q (ReplayFast.packedGroup 6 0x11b43a983c9865a3eca0aec00d19f100b6016803980022c12016c02d0822137c27a84f709ca0f24093846700022e5c804843d0386103412482951d721dac0f6823113ae019c606872f18ea3142016c039001a020c05b8191109a203c88e818f0bfe213c09c802d23e502de0068083032221344078be1031e17fc42780b723e627ec0ae47838ff2221201cc0390002119c3c188eb0ad2137c43e884d109e202440787b7110a4f0c3e4826f027242a4542488590ee03ec314821f219521f601c800108ce1e0c47585690822137c39c874710ee138c27993c31e922e5c09c83b5088a26d44dd88b7233628d41b148778ff21b3480f4783899e1ba627992da8da31a0c3c140398822137c00084f509ee139401c83c9810600342dd808f909e21347db87170bf900e60938467172e402421e81c5038607042068fc91d5a09247d186d1243200a64e5889e800300a401c91a9000100a601c8001090615d401c80010052120c04780870eb234f44a785ff083221f401283c8811f1ba401c808f005221dc3618ee91d9521de37481290072000404784830ea6253c20e88618ea615cc4268ff317d248a429788070d131bb4521431b8d86069c78b84bf03d2102420584ad0461023e34486e9025200a401c80010906023c04387591a7a0ccc6468c0b0bfe253c609830f004a3f747d840c5890603142998572818b1d640438d3d08320312047c4df02d6234c2798f43023a459c14b82951d6207140e1824b0492023c36f8fa5081a1cb418d8064908714f48c8483b810a31d2374c6e900720004419c53d19651ba634480390dd200043ac80850906464425987e7106613b441cc797147d20ce01488d290372e2416846e98072000401486e91006120c04283350ae606445f38c190e96007405b8b9c90071fb473b8c2b0d6a05f43fec6830d591ba6000875319f2000426f808500721ff48ef86e88ffb120c042875319661f9c2598b6306691f9e22383328d1300e463d8000805300e4000802918f509b60b5922b01ba2db2014c26d025200e4000848309be13d427b811f0d121c1c36187ef052e09d41f281af035600a42b347078ea63022344c26d007213d408f84f709be04a434486c30fde0a5412388d10e0d1a2601c826d025200042418753129e26341c1426d807200040428689066231ec773826c8d1300e4000868918f51c7e8298bdc8d13021401c800109be13d427b81270e3e1fbc14a8297049606c43f38cb70d121eaa3f3c085090631c23d5c2971d6207140e181770f2337347d2471f8ea6213c4c68ed48dd305f469882970c0b3ae465982a98a5a3f32000c6050552000401c86e9098e1b0c55546e985522dfc000462789ea2ffa30ac5c10b8624d2302c6050552000401c84f5098e02ea154c2a90c0b00049ae803885530aa40008085007216d619888d309da138477e8a3e869712dc3c88a42855300040428767007200040428ee70552355c01c8001010a0cc477382a909ca13c451f8c19032245c400e91ea855300e4000935d05521fbc3be80390002137c27a8127052e071460c814526fd0aa601c800106960cc460c92e90ae20aa4298884d208a212a1a5c33104d903a6515808501d10cc629b8d8484db13c42728085147e28ac074cc19032204f48f5801d003e0cc4302830e800300e400080e9069616d413685ac8b6b00e40008d3f01d10d2e01c800101d234fc04393be81d30004043803909020d2c08e80e90ff216b40068d5709be3aaa074c039069604740948001010e120407488ed0faa0ccc87785b50d861fbc29e856d09be0cb414a8ac304963ef459d8ed7137516d604390ef0902003425e8d57043217fc27886f281d300e41a5811d02520004043848102d603a436181ab07ca34f427a82d705aa0b64199856d0a6614e451f8a2b14c24c042e185c5061d03a60748d5686970d2c00080390763120482841d5801a07521a5c0010072355c01c834b0002120479a85731a7a14cc29c838708320e521a5c0010072355c000803909be13d409380e90fde0a5414b824b03622cec3d48039010e12042da821881d313c4272808709020034062cc550665000601c8001018a04a405d85ad01d213cc1d840e98072000406285ad017604a48b387f9023a0d2c1a183f511da137c59b843d092e08ac75a8baf034a32c4381806716da44ac2b680b508ea03a41a883b5064a0e2a074ca3b20722aec198838b01d23ef206cd03901b116b64df8b668763204c425884d0e76405478d434b82d604a48b387f9023a16b41a18b370a22125c2ae841f21560ec21a1ceb1052a023c125824907b2486a062c001010a03141a58343137e1df463a89a2868700e429e8571010a0d0c1378f34869700e40628d410002031401c88d3010a31d43fc84df09da138407d8629038a3f2491b852d0ae63064234813f02724ec451f40c5800200e4062834b137e1df44d185ad09e61c7a2d6c9bf0efa1fb44338dcd038a1c8c07d8497166d0d2e0628085153e0314000803906961eac267c7f902fa34c407d8b370a22125c0f5855d083e0d6686583b0869700043fc80c50072137c07d8d310386301c0428cf90e723cd40708fad11f63ac4233824903d20d2a07dc29705263484125824903d243448a440c58002234a05cc15d01de2672000c039017202ec0009401007204a447684f5018a) (ReplayFast.packedGroup 6 0x8c46908eb103da3ae207dc165005a000407d875325320cf44268bc100ce201480f817703d233d47d240fb82ca03ec0068083067907360e881cd0dbe291400740fb800212ac07d80011026213439c86cd1a422e6475840fb9a62154407d4165805a000409382a90fde17ac94c8d4107c2049c3f782950492037c5848c0702ca10345d881f9056e2ecc49b878483f309242068c07048e07e415d93ee8bd70a541238c0d113513a6997819083f30b3c168824b049210340fa81f9001e3ae474f42a985520c260168d40855300b414e92990ea6049c0008cf9055234c4233828f052e091c75c8c0d03da2d1a14ec00125e905960be86832059037e1f082eb08ba3b7a016c00109be00b409480df00420fcc6138165124246ec4a9416582ca00b400080df09fe38b436192330041059601680df00020fcc09484df023a300436181650ff209a614a824704922e5458581a5057a16220b2c4df02ca23b41f98c27138e00840cc84df094e1624409852d1af621120b2c0210ab217ac5e28b0b091a2e54124830881bf00b409484df0002037c3618e2d09ea13b427084f31e8616b408e8295052e049424288e90e42091c0d887590a7a2e542e390b9129a04d45d7892d07764f1c0088c63214201c410a40df8dd200b409484df0002047406f84ed1e860a541238b95178a09a43a98125090a21844a74125823a0a541238b950492092c14b901f0c2607143c1812502ca0c5c36f872703e109a6000802d023a137c06f8f4309ea04a40ae91670685037e08e8e2d07de037c0d28b95048e4fc206fc0df07de38b408e8baf02be0bb41d1845d0ce644841be40df87de38b408e816b034a2e5412383690cca037a016c02d00420a7413492dd19fd09a6016802109d21d6414e808309be000427f84eb0f16064413480e301de447410c88c796324c4a3c5c5eb25e22c2c487817702e22b2c00782ed198513a601684e90042020c26f8001094e271439a85eb11963212274c02d0042066414e838595fe46fc469429d89be00b414e87f50f161e5c3f780210eb2020c00088eb0bfa13a449084fb028e231c3ff8c8d0b8a062c2a480f1070a3e641db44fb8d6a4242274c29d005a00843ac808309be1fd42fe878b0f2e239c27d84e9028e231c3ff85c50316152483048e789be00b414e87f50f1600843ac80830bfa16fc517859518561ad447381231a423ab47048bc32791239e016878b0fde137c14e87f511ca1e5a2d0c6b5185616fc2ca88eb0042020c296940311ce03840918d2103163ab4704813917922f0c1d286191106423ca038a69000e168454148e78fde239659993ce91c3154c12489a9052a0b3c02d8d208f2f1fbc00083ed024e0a541238249161616246c182eb21160df41d1478b805a0a7401086eb8eb22384427884d0f161d64041880f0f2e2a143758a2e91c3000495b8c848feb00843ac8083000207dc1f385eb08ce2c2c24c82490fea0cf43f78295052634840d8876b11b3076c10a47f5824e0d9c14a828f0cce1fd40eb48d18ab207dc0be89c723890a7601680210106137c00084a70bd622f439989c5053a232e2c6852d118f051c0c58385278d22f600084a70bd6008439a819908be2c14459c84d1012203c2528d87109d117e00084a707da049c2c48d8305d6117c76f45eb8ab20f9c2c4402d8dd200b2100c17706260f84100831303d205dc04a8065277a224c2f548398efa219a314c24b052900b641c8629005a13b427083ff113d00b641c88b30c5200b43f784df024e0a5c0d8902711a6139427888bd0e9e1d0c27888af01062f9c574820e916720e4314841108d622cc270889f913e28fa459c62908d6104441c802d0fde137c0938297116622f427288d2917b06c451d8a0701062f9c10890ef03cd22ce3a7874308d615a420888d3115f23a419690f70dae20644dc48398c52020c01687ef09be1ea439c88af090a20e40938eaa9073023c04193b309c220e2457c7ef0f521ad426f8b53167613d41258127052918a601687ef09be0004314901f012a07a467a81c911360384689489b852a184c249922e839307a43d58c070ed6072413e822c913312ac3be86cc8c531fbc3d48629196e0e6410f88858496479a016c6e90059080624f8783180e316a016c2010ea633e4016487789660e52047c41b262d00b6047802d04020ffc46984ed09c22212047c08f0059184e14a829704923e52016c2010ea600b467c86128f07124c24f840c8c27184c3fc84df000241444698d31055213b42708d17052634844428c0d049207a421e8fba8c271d4c4a7898d17d10aa60be8d31052e3ae4154857284031ba410084df0002184c0ae87f9095603ec43b81c321a2087c125829501c23484689876b980e05dc65746138c26023e041800d011e00b4041800d0ae6112410b461389ea049c10084df000212ac80481c309be204c309832d19f21cec7db884a8c2710f4206904b10950806374802d09be0004100876b07fe234c27684e117b62a6c0068083109e21343c586130fb11dae2558782811f0cb4047420189ea00b4100800d07fe0f22100d051040100b6374876b113600b42368411113228fc51c8a4f0a0a227e5f3906f2761226e016846d08221dac37488851133138446948858ea62f6c5388a9b17d221343c587d9101e21f637586ed15e224a44a3476b805a))) (q (q (ReplayFast.packedGroup 6 0x1ccc05c402d802a00b40008039024a16b405c83e90a7a15b42338485043e04641158f17032612fc0f486cd1a5e3e8a115c119024a000400a80b9005a00e42d683e90d8614f4475856d08ce121458393bd08f20b847168129034e18ec09a8baf058a0ee41dd801115f608ac85041198002005401c81250b5a02e401683e90d8614f4475856d090a119c583821f08f20b8471681290586069c78b811903d21b346b5911723cd0b0e09a8baf058630f41dc83bb002208c45208353163208ae39c85c5008617f210fc6c3043e1fb408e89a10bd50496092801502ba04a2092c039002a04a4016842f0ea610c409291571f3a2fa49148458824b000400a8b070ff2459c0928b370a22124c0cb8b4704563ed43929214886310bc0008015160e00b41f480a71e2e047418981e90aea119c5a486cd0b6e0d32217c00100722c121c2c9c9043d0c264768a3f148227a454385c10bfa17e400c80891632010c1dd4303921211e44a742e188da4f62044c03f00320222160cb330d01037e49a896b136900e61848001002a0fa401c80b98d86307c60080911e2d00e600a81290002057405383790239005606f8021002a1d6405c80390106447467f818f145e17f407180ef13c229947d889471256051c7cd40158072037c0108083002a00044e28a9f190902e606f802100020054095875907ce156401c8083017233fc0c780f5026a4bc41ee40b98042020c67f8be1031e038c05c412b87ce1564253812a81bf00e401680df05820b360e68f9c8583037c0169299002a0b0406f8039005a0a1c40142c181be00b494c80df0072005401689c9043e1ad4143cbe70ae215d49d9853308f228fc5208131031a04ec854421f9e6e2c7c38040df8612037a0e6d11d02621ada06fc03901be2a7c14e40fb9632136a06fc039005a03ec00080830956019c00a8ca50466226456581cd180e10c406f41cd913212ac9de8b1f0f524bc40e44015802a00840cc83850071005600a8039005a234c091ca9f01f703d42e940bf87c20c4c0bb834d07ba016e1758c06802b00e400a87cf17d1005601c802d00024bd454f806d01ea2a7c3e78aff04ee063405f80148073000401c8021010603ec3f7805b03ee14744908c8509f6051c09187590ffe062c67885fd11f603c42e2824b04922c648f193131aa1048e01c80fb0fde016c49080010a3a129c5a993c5045e19dc6c18295123a092c8f1405b81f600e40108083005a087c0e68519172610f402d8759145e17f417081230ffe33c42e28b19262643d452041238a2a360c28c87ef059a048c1418ead2389016e10f88eb0072073428c8b93087a14546c180fb0fde008404189c50e6a051c3ff818b01c203c402d88051b9a1a4c37085c30b8a2c645ce8ac10b822a1449a905280b7219c0998b3b0ede4a846d981d700b6498a0e6c21f01f600e40108083005a0b043ac8797145e17f41708287039a1ffc67885c5163227349898a5b0f69073610f803901f60b043cb802d004228bc17080830eb217f43f78001185616844708ced039a103418181231a423ab40fa82d0860700e401080fb0fde087c1608797145e0b362ca88e4839b103c0e680e1060e062c1c8838f02720b320e6c295052e092c0e642c1843e03ec3f780390042020c00084a7138a1cd42c681470316038414a824b05820aa659d8866843f03ec01c8021010600b4000855907ce3b4c3fa87590a3214245c98bb1145e17f417082870b7e087c3ff90ef0b8a2e744e68a8514b625a47d88990843f05f461586b519da2f0c1bd83d481f700e407d851d00421ccc37588bc81f703ec01c8021033200044598c850a32271c22f40fb807200840cc8083000202dc3fa833d0a3102de01081990106129c19e84d480c7020c63a4039861200e40168001016e03ec94c8001007202dc07d8083005a018c10f852503221ffc5f380f11632126a146c08323bd087e05b8063000200e407d82a925e907261f0834d0a820f7207dc7ef039203ec84b86cd200634845fc8431038a373435441c98fde127c5af8783099a47241488d2103d21daa07dc7ef01f634841448095219d03ee07d8c0d17f205c421881c50f2103ee91793bd05224c6c21881c51056301c87e821f194502de05b815d01f502de05b80fb81f61d4c67c8039000205f469881c90a462cdc603849303d6107c18141c9800200e407d81c91a6205f43a9802d067a213403388051f4a15c42178cf515b214b40f4923719da34845f7800e839305f45b5851f0622157481690c1112e229207dc039000212ac07d828d0cca07242918b37180e0c440f5893905910a3675c828d1771072633281c9012a3034690824717f210c410d90b48ccb12ac0bb81711a42400c00790d103824a7a0e4c9cb1026400207dc0011a62154407d80952102303207dc001095634c45dc817d24222d1c7e486df03d23e943f08635085e345201cc3090cca03ec016800103924a6401c4665861203ec3fc8001056e003467c80b6856f407c1898177012a07a40328cf50ed63e9412582490e5a1e0c0cb86df0dfe2d1a07dc02d1a8203ea0b2c3bb0ada0be4233834c81f703ec0b2802d0002072494c80630553020c5f381910ffe44bc26d40638fde05f461587a916761d8c1258cd9107e0b2c03193ca83931fbc80f809503d233d40e440fb805a350407d41f98d9a) (ReplayFast.packedGroup 6 0x1a0c00080d31e323482069c0010efe04640698aad049d034e00086b32612095200ac001002a034c28480fb0b5a15841f483e509ea355c5b3800101522584098450980021d5207dc0150002034c1a3850923ca142400087790d7e0ef43f789bf1dae13d447487c70a56133c07d450980021de435f8b5309ea048c27dc0010d7e1fbc84243478002324a06ac0010d7e2d4c27b8c45203a119c06a813180021de444e810f80021afc11893bd03d2483c2f78aae81ab019c0c78191028204c2069c4fb01a6043c06a834689f71ccc00a44cf80ea03c40c8445fa0de06340a08d6081ab00043bf801501aa1b040b580a9034e3c5c0f482310946301c6ad40d590263d5c06a44318ba606421a3c397002a204c0148347079333e4425906b0dc600045498a9b0ebe1b543ec4347897a0d1a1cbc0010d8202a408e816b034d0d1e474881319f241ac4258a7d1f6e1c4c38889b312ce15ea014c0010efe02b425581f9032e00a4288426b8002158212ec00d15fd046600088a281a7034c087c00d19f20052069c01500021dfc46980d302ee05c45658a03001e0de488781c103d64ad206ac81311d20004425884d0f7a1f247c087130e222f8c4d986930d1614cc2e8813b15a229ec45a863081a700540698379024d034e4e580010efe005406a80d3180e3e9408781ed0e5e36d48968cae821f20dc75c82c90f5a07ac5b5829481ab0de400a40d38a3e070c2519008802b0054615817d00021acc3418aad0d590056341801500420664069401580020054006884d101e0ffc42780d50aae28348cd86ef042612043d140d5802a00341ff92f51aae0f2446940d380021acc4268aad1ddd005609480d30322034c00a812901aa133c27985d281ab13d42e940d3802a04a400080e101ea15440ce40158d060004831860c8003097408c800101aa034c0108015020e04a4361810f1ca2502212ec00101aa034c00a81070a15043e06980d5023224843f686c310d90006069800107ce043c1a3825d021f035408c80d3004200044908e7d0fc6005206ac10f02520054135815511da03541cb882101a6000403084ff1eba3d7c2a68f670d2a09645d4439781a6043c00a80d5025209ac000806122060fcc25382db138a398c3a0426b81a6000408783f304d60d1e36187211e2e024419ec167035909ae069810f072e04a2087c0d501a600840418015020e2d6c087826b0eb233fc0c780f101ca04f44e68a5b145e17f47d88f9b1256251a135c00101a60f9c0108083002a1d9c769410f8042020c0cc833c81ab234c06980d5186e10f426f8021002a043c094800104d601844768155023e0fb42a68825068e1d642188c290d8606bc0338f5d1eaa43dc4dc434781a6035461b8015021e04a4000826b00c2047c1f691030d86271463693ff035e21b40488de081ab043c094826b002a047c069800107da10c436193ff035e376406a8347074510c60698021021e04a400a826b000248cc030426b84d6043c12ec25d02510e5e092801484d7043c08f800104d5043e087801501a6191a087c0d30042020c00a810f028a1dc408c8015021e05140698021010600041f681270a323b4c3f78759052a209414b823503620864158837f88ce14b49b4410f802a043c13180d306bf33fc010410f8002034c9788021002a049c28c810e853b13ac730425d802a034c092c02103323022087c10f053a046435a87ef052a04941cb825c824b1b7436d837f2579046606980210332342400a40d3802a000409281290232034c38393f905862ffc06981250252000400a81190e0e4fe416188ed02aa0d7c29d93c709da20947b589b90d2a24b43cc8df114f62902069c8d30232049409480150002034c27a87070d8610c41f492991cb110c621880d3802a034c18c80d309ee0054092845f0d86047c00083ef02323954266c485174d12fe242849b89ee15ba069c12508be047c00083ef002a09ac99c80d288bf049408c81290e0e005222cc3ef08ce1214583847b00120bb40e08f468233000408c8b048863189c00a42c3823a09ae36187208163209434a8f790161034e09486c30fde0a540d781ab01a63762092c26b024a0054161826b024a00541b3c4e109da3fac51f8a411dfa3e44114426b84d6234a185c49f1fe10b1618983e102f60b143c183671cb50b160bd809506260f841a6908b0d0621e41758f1518e617a41b3924300c909ae0928015054a09ac27a82c3a3da03c40728fe7173a01b477e42a581061d64242818f042e0a948c8426b84d64d7400a426b89be13dc093826b002a051429f8825215e1fbc185426b89ee049400a89c9270a0b0a115c86f1f310496092801526ba08ac0418b5a845700042558015024a08ac3be826b00ce2d6a135c23103b63372092c015024a0b14041818f032209ac2ab442f825a063a162c01526ba049408c84f3045626fc161c6b51c8908ae09284e109da13cc00a853f0232205c1158efd0ae634247828a99147e11143a38d490fb108ae00a8817024a1384276853f000201e42b98d091e0a2e5c22284430e761d1c4db82b30f1e47ac542421f801a3022092c11911a5007e29f80830322063c2cf84db0ae204f40968a6f09e2007c2ff85fb0e861d3c2ec90f711c6221c4da4119802a1ebc14e40b9862a31ca01cc199005b33e40944015802a04a4000802d07e6)) (q (ReplayFast.packedGroup 6 0x1edc0e48d211e32177c0bd81cf1791072600086b302c61a042d785b11c821aac35292c881a7034c00a81c908be121400e857509ea0d1222fc3f304d5072606985630392003400a883d171e353c407855c839300742b180d3002a117c0e4867101a600548db817d00021acc3fe445f88be07dc2428d0c8b3f154421b457b80021acc0b186ac8ac707240708d210ac6344c00080d3001a1acc2ef817900722b8c5e445638392348406980152376158a127c0990bc6093a2b1c17700021acc2ef80390d5615865a284368abb00742528a848393034c0e48001086e117c466455191821a0222fc01d001a0054426880d099e41bc29589e120d9093e189817721b1072601c80010d66034c00688a11782341c3408603049d034e0e4801d00420ab4069434580024742069c00101a61b0476580ad023a44ec2d881c1068a00ea15bc0f51a25093600086b31e021ab42ed8ead1d72323a069c1c9003a0084156824d19f20adc01c80010d66348406985df033a355456342b783920074010853d281600e40b182b71e8615c215bc0010d661a0487d824e849b072400e8021055a1ce4069c0d30393072400083e90ac1072600e82b70392093467c80150e7a1ce4010921d08be15d478d84670cf10ade01084df09e63d0c15b445fa76618821cdc53317b509360e48cf9003a00840e48001243a1edc126801500424ecc39e8739000202b456c82b7180e137c13a85750ae2065c23c85330a222f6c83642bb95b21aa213ac78304924724148424d89e603d40c88b2b08bd078615d822c8393000401c81c90d661a0c77780011e3234840f0843683930004359817d02c61ab47e485af0dcd007600e80e1023e04646ac824c83530f848168c0707aa232421b411382ee05c405281c8803b3cb408981a9102a007401081991099007608981a9102a004c0d480150736120c13a801d0aa10e6e00e800101521b0449e41a9803a14241cd800d003a044c00a855d035220f44068807085a3b520d4c015003a0e6c24280010d820f940b590dd03520f6c1b48eec8abb00043608e2c8737000400e86c10736044c00a80a922764c2471681a70e721da42f885631d910f267f5832d07920cb48fc8bda84df10741ca401d8232044c0ae855d109a00543a4873d0aba0074089802109060004659857511d2212c2e7826f028215ec2eb8a6914da001c03b874a8af721bc4458887065e0ccc4a4841900ee2634662426f831e063403b806b04de2f522aec8130225007600a80210906044c2ae884b109a1cf43a486930d16173c0a0878d0dae278403b8191003a0cd22aec8e90225154600086c1232914261f8826a885b00346598d571fe6213c297841d0d11096e1b4825a87ef23b40a3868e879311e42ba439b8736003467c81128737005408c80210906000446987850bc217942ba84df09ee3ae4758881706620cb4819424d849a00821a3c8ed028e1a4a126c1131026005467c884b0e7a234c3158fb68227005408c824d1596044c77280010bbe038409486b3033a34041a38d590cd50d1e00a8001107a280a126c163023204a400086b3049a18d431c81f90cd20d1c30b8739158e21340408d1f1a010d1e00a800100ce280c0c7883d026a3402127c0010d6616bc2d88fc91d5a1aba126c12900021acc96b88050bda16bc2d88fc9020e44540fcc0012415073e00085df01321acc0948617086e16bc5a281071f9106760bd810702f1058e00087a48233000497740db8a3e0bac22e843681a7000405680211a82414426f846703f100e60008abc805301d40348f2e802b005400088eb00521edc01c802101a604a406d854d02aa209402781190fda228c1a384ff1cd2265c78789111a6d046606d8f110051036e06981290072008401487b70a1206641c140d38072008401487b7002a041c284805d8332213a01cc01500520d1c7a18d408053000401486c10072017406980db002a15347a7811881b7000401c877900521b0400a824d015204641fa81af035a44a45fe40d3800200e43bc80290d8204a400a85ad0a121584432882b1b9a16bc45183f5023e1a04460839b0c96036ca008294807300a406980390041035613583f300021b040e785c681a700a409490af000200a43608129002a034c0ae8ecb07ea0462069c00100521b04094815d02c500a600a810700520084284800d02320d1c8d583f7116614744a98b548053005408380d30052046400a8147235e00043bc80d509f5034e00a80010052204c67c800d10961b8c3818c950e261e3c7c04029802a14f40148107000204647a7819d049e034c69082ad89e63502069c00101a5093e0148015020e00040ce8acb01a705e404b85df155a2abc1564029802a041c00086bf0d66204c0a387330a7a034ca05815d22020f2401440d380021afc35988130026005400086b3028e1afc4698015102623ac000869319f212f41274015802a154400080d30ef21afc02e8b1f0cea19b4216401581a600042a88757004200546b7855d163e176c34187948abb154406980010d7e01722a8c00114b20d1c3d7801481170fac00086c124823dc4045454187ce21042c885551cf5142e4b5836481a70054069832084ab3dc40d740d381a61f9400a40d3802a42bc069424f81f6212a098c3310ae24ba47f240fb8e221b8c7c040d3802a034c9fc834681a7) (ReplayFast.packedGroup 6 0x400e86bf002a026408880af163e19bc2ed903118a641ea088c0990002007435f8039015e2c7c33d85db04fe40c2069c01d1856000435f81ce813300740168015013202bc63e87ec815f00743d440998072007461580010d7e15ec0b181731d5a02942d88d03279d022e40c9052805b00b4045811d015e0384679402d8116047407080991ab200b2057c08b1a42047400e87ef0002177c0ce883f13861ea417b868301320054000801d0d7e022c69085df023a02bc0ce883f13861fbc2f887a910ca0bdc402907b00ae050c6e580210102121c08881271ae215fc2c283df26320dec14984b10362058471e80d3193e4c94444871e82c3020447180d3841e0ccc19491a6815f00040458d210bbe04740708099003a02bc3bd89c3107e04d46f340af8132022c00a80011a42177c088801d20f6280c05784c7185502be00e8001011634842ef8015013241ec35f86712501022e00e87ef00021afc069816103a202bc045804f077a373428481ef124102be0b0801d0002074401080d301321afc0408b5b077a215c04c8161003a00040e888e90042034c40287ef0d7e373441585af0aa21a043258619015e415434541d182c2007400080d301321fbc00a8c2b1b1a0bdc0a181c90c6e18e434e869f1c92074445388951ae6235c1f18c7883df16bc160416182c207bc069801d0fde000435f8015077a373441589c90b5e154434089a1206a192a0f7c0d3003a30ac0b0c01523520262069c099003a1fbc00086bf02c2034c43281ef085a0b0c04541ef800200743f786bf01a621944e1873910d2026400a8021090e092c9508295036216142bc826b1b6632b446c40d38132007400080d3064614ec0f78f4f0ef50c8e00e87ef00021afc00a83bd10ca270c125829513922682069c09901a60c768d4801485870514656818e83df00743f7817b800205de35f886482c300743f780f180021afc43280e58002007435f89c30c6a0c7434086010d4d035600e801500024c42069c1ef0059026600080d301aa038408e8d21020e0264679839702f5035600a8177003a000406980d507a62094474842d058639f4490816119e62d6c07880e500d227847c4839f14e24e9c4b48967005105860bb801d07a6034c21681611c9e0f9c06a87ef0a320a5414b87ad26320e8c3338322885b041c0274161800200740bb87ef0d7e21944e1878928120f4c47480d3104a005406a82c302c233cc07880e516b601a47c4839f13c217340148a7110e6175a0b0c01d00021d843b6817701aa14640b08da91ae62c2c9b443d3803a034c3f78129020e0a9a1cbc001003a1afc4148d8d0bbe270c2d7861685ef041c09442a7807207220bdc001003a1afc2ef817b00722f220bbc0d5000204648e88015090a2d420b0c3e10002036a069c01d0fde000435f83bd02c2034c22f82a7100a215c6e685af05ee348404c861702ee16fc1a341778ab20f9c189817707b90bde000801d0d7e167a153c0d308be000400e86bf077a058406a87ef10ca270c12582a7028e0bdc690809921920d2e2bc857d178e0a4a17bc24b25420a5428a85791cca0026167800924c50a9e000801d0fde1afc43289c304961d8406980d50ab20f9c6d982cf02ee05c47608d2103f602949508bb1091a4d22069c0150002007435f80d3077907be00a84850002007435f87ef10ca270c12581ef1a4205dc167824d8a5a46420f7c24b052a137c2ba4161803a1fbc00086bf0f5230ac4e1863502c234840e7c5df02f22f220b0c001003a1fbc3d489c30c6a30ac18e824c81ab00743f780010d7e00540108e7101a727248e8402d800200743bd87ef09f61ea200ec02d039e2054009802d039e205400e80d3002a00842418b9901aa0d2c686800101521b0408e81a702c2159c2d881c11c921a020e7c02d01a6005409482a70252008406ac01501a6120c016801d066232cc2ba90bd0a6213b42da8a41147e01dc0358b1901ca07ca016c1cf001a00b400e80d3039e46ac0698015039e121c006801d17820bdc1cb88ed107a2034403894f129a213c376842d0aba07bc54289d1139e03547e98b29140e27f409a8baf1fa2004422581bf04250e5e06981cf001a2f0400083970d8205ac08e85c701163bb412384d705290e5e0e780d301020e5c68f83d2872f034c00a8487072e007217bc0d3002a073c243800d003a04a404082f7047e133c25282190652280437781be872f02047d68d5885ef034c0e78129010200740be83d307fa0bdc1cb43d381a600540e78487001a1564426880510350e5e0be81cf01a604a4040801d002a00345e0848702c6072431b8639170235c20e7c021002a034c2419051002a034c0108483003a34340e78021003a034c00a8397217a204c00e80d3002a00044748cf9243a1cf43a481ef0f1e1e3483589b30d161a4453889290282175a0e7c01501a60084241801d1a1a05f400086b301a634c42b19083039e34840f48f190bbe01941e98aaf2759158e01080d30c0a00520e7c021002a0004841829117f20a5c1258ac726562df421384ac81a7034c2b18129039e04941a5c129003a205400a884d0e7a1d245ff8feb240e212c276834a8ac7034c08381cf81a61f940698021039e158c1a24243942e090a2b1c015271e0f2483641cf8042034c0e793f90039073e01c80010d66034c68487391e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c01780290746016c2a340298a3e00a2017c00116ae0f3c8cb402d8002103c233849f010633fc3ac8a2f01ce03cc07b821917c22f7a014c00107c2301c81683d7026a2ec41e28b6a803b000430e908c802b1d6459440018002005400e86bf005a00e404588ed0132008401487ed124227c40aa802f00ae121c737886d1dee153446682f1138643b48aa916310f21e2411b888304b207f44dc405780520d12017c8d300530264010808b005a00540148487005e13fc7188f5f1eba3d9c0378edd162500be04c801d000200bc045802900420054243803911da00b435f8509023e0fc40d7815500ce20942a68c9f19ce0eec17d80570f6e4554670823b150e4be202bc0990002007435f802f023e0fc40d793ff1dda035c3088680805f022c0148099004200e40a391ae805303c40148057021900a601c808b01e202642848147000200b4689818f01de038c24480990a1200840348b19146a00e400a808b028e0004476802926e600bc44585430f0100a601c808b013200841fb83470f2600a2078c0990002007435f80f10156117c1f981af01c200b427f8015193600e404588ed02aa15348b188251c7e0e447ae82b3077626e4171844d21ed03c60458039056e00b2057d3131362253204cc08b002a03c47a280af01e202640458ee904d502be00a80f1090602ba087c7511ec503c601680f1003a044c045853d0fda043c279856c822703c4469410f800202640558039003a1afc00a8467090a1dec118886503b6201408988a1021d044e0458a4d0071043600080ab003a1afc08f893c81e3000404c80ab011614f400a802d09ee27242b680990002007435f801508ce12143bd8b3d10d608c43988b1e815f31140164099805a00e404581472202234c0458107015e0262072ccf704e1022e000801d0d7e043407880e50a7e00b494b808b11a5043601c80e51ade00b2072c01d01161fb401681f701ca09ac1f483e509e6355c13583e902d6007401680010d7e00543bd80a920fa219418d8c07058e072c11640e5811607dc01688d301ab13cc091408b8002007435f808b01aa03943d780f187d603c40868f1701eb3bb419e40f18002007435f8f7281cb0354016808b09fe005413583e918f60faa06ac02d011613fc01c88e9002a03d46b78099015e14ac6ac838f1ece3d7483784cf031a162c2ac83e7069e2e7409a8a35150a3c8c40f892b115a142c4d9408b8002022c1f2826b01aa0c7497740d587ca047c000801d0d7e09549ff408b80ae022a069c9292731022e01c88e9002a00b404c80af01a6121c0408d5919ce063c07780e302822e7458c83331dba2a1451690e90115034e2ac801d000227c401c83e125e21e2c2c1811307b902be01685e700290266000801d0d7e00541c2802080af00b41318cf30073000400e81290132015c01c8921020e27c201cc0af002a00e404c802d0252008402b808101ea13fc71e82fb05fe32d2057c163003a015c09481071856000435f80d3015e2c7c2ed9086815f007461580f080af1a0c02b801d0fda00040578099124220a44e18ad6815f00743f680991242000435f8863138618d487d86a680af026401081290072020400a8487005a339c02b80f509fe39b40578c9f19362a148f58de6815f00b402b84ff025203d400a8099004200e40408487003a00044f88c2b0ab223443f9823503b609dc10b87390759015e34180390002007407288291386035440280af01320f8c00a80210252020401686bf023205845658c53007a177c02b86ab18e631e430c834f0a5a3394093811d11c6331a0b0c119003a03944168b1f015e02641f18021025200e4040802d03921e1430c869f11062254639834f19ca049c08e813d0eed049e46f908c823b00b404c8021002a04a401c84870102327c6738f7c823300e4000801d01ca20a44e180d5100a00b405786bf04761f0c4b4811d1596314c2ef81190d550476057802d047600744168b1f100a072408cc6190f3d039634180af0252026400e80d3084a039400e8129015e0264212817a81a7034c000801d0d7e2b2c6298cc881a700e4000801d0d7e482c06a90790d4d02be05788fd0f0902be0be801d1856000435f81f90d5d00e6000801d0072270c41480af0072000430540398002007401c8b1f105a176c057c1631e0100e600091d10072000400e80d31b1a30ac37080af0232058403380a518a602d40b981270b7e00b409480f509fe326c0bb811d0721049e00e8c2b05ee000435f85612209047601684ff024e0b9408e41778002007435f88dd0d5616fc0bb41618132046400e80d31856000435f8d8d0b5e0bdc1f386e1100a185c2df86a10d4610dc46183db0a5a35cc207816102e605de094802d0132008407a801509fe326c0bb81b304e208e414d820f04224c4c3a28a8682ef04a409b802d01ea13fc64d811c82e700b409480f5030d0586016812901ea13fc64d81610252026401080751e1e00b20b0c1290132008403a81370239049e01681290132008407a84ff193600547ae8187023a06cc138829f0542318208ec129027a00b404c8021002a41dc088cca70e8a208c91c4099822200548d48098822300b404c853f252e0462069c001003a05da057c01d105a0bdc58f82a6813300b400a801d000230ac04c877b138612143ed863501ca034c6868aca8133) (q (ReplayFast.packedGroup 6 0x18bc000445388a60002145c28b00010dc61b88000874f0e9c00045a5a6c600021e8c3d10001168e8b68000844f089c0004027804e00022d0d19d0001167e8a380008b37211c00041bd837a00021bbc377000116668ac80008b2f2c54000425384a600022bfd0e7000104be09780008af7426400043c5878a00022bcd18f000115de46d80008ac749740004561a6a600022aed2610001154647880008a8f3514000453ba69e000229ad361000114be9c580008a2b4d14000451195e60002285c6490001142694d80008a0f49dc00044ff97f6000227dcf41000113a6798800089af322c00044bb9fee0002252ccbf00010d6e1ad800088cb19fc000445fa78200021e7c3cf0001113661a80008893277400044419b56000221ccaeb000110963648000882b1b1c00043df8ff600021ebc80100010f4e46a80008767322400043ad8c9a00021cbcc4d00010dae1b580008727321c00043858ca2000207bc0f7000103e607c800086f7193c00043598ca600021a2c65500010cf63e9800086471f44000431d8b2e000218dc7c500010c5e30d800086231f0400042f78f7e0002178c7b9000103b6076800081d703ac00042cd8c460002164c61f0001039e0738000858f168c00042c38b320002160c62500010af630e800081ff03fc00040fd81fa0002079c0f300010ade2cd8000854f1694000410182020002150c7cb00010a7e3e680008537195c000427f8cb20002137c65b000109ae3eb800084cb19740004263967e000212ac5bd000108de40c879c84234ae477a42078fe237346978f83038a0c7c0b991d683fb000447c8147185201b461a41f990321a420f7c74d120e2ca44c7894b12ce034a089c3c3045a0a2413e811283a300a40708cff024235b40f481d1185604a475681e39f461e0a0e8c02901c24a720b8c0010f7e1f444c586d7272e26d2014c001023a0084041802902e20994427884d0f721f1494d81b103a20844221871b223a31aa0e7c9c510ce04cc59d85770c5105de5b4850082e3000408e802102ee000408e8021010605c44e28dab190905c6000811d0042020c3ac8dab1f7e0fb46428d831242048c46a411d800200a40b8811d0f9a072e425800110120eca0d9c5710aea09ec29a852f082a2e5a08ec1cf005205c40d981cb09be078c23381ef109e212c39c800d100a04743668d11200607b4118911900ce31d20f7c0010366078c233802902e2072c26f87b70f721f1408e8083001a07ba0fac147278d07be426880f031e2a1427490de83c7414401441d18106003410c41cf800200a40b881b30396137c3e5884f0e72003439d874709561b3408e9003016a091c14781c50ff61e2488e8b3f040d072e26f8be90f6e414423384851d62184c14a829703ea1b3418b8fb50e4e1ca40f882bd08c907262b9894f0a5e09ba0d9cd410051067e3308000830f413c0004171805214f40b8417b800205de07b8cfe82e305dc0b8857115aa3b7a0bbc0290a7a05dc0b8857109be026427284f1005215cc233817b087204a20bdd3d7033e00020bbc1710ae2137c04c84e509e200a44768147077600042b986cf08822902031c0010d9223b40a380630efa0eec2b683ab08822e5c4b58f79132a1edc76b4171805214f4000802902e20b342b9846d278105c60b8802902ee1fc48c885eb166e124c0f5812882ef30ac8c8817b09be17ac21c81770252446442d8783181a4f4c7d1417b800215b4233812903da07ac095936501f20fe41c882d31a86303410d8bf882e300a40bd853d02e105ee00080f71a2505c60008171005246440a393c711da1fc42f584df0a4a15b417080f922d20d4c23c8a4104524a720b8cb5700024644364817109be05de2f5936513923cda0b9c2490f0505c60008029028e23b42b682e1075630a40b04163800216642cb8c0282c3000466787d121ee26d44a08990825707ac5b58438825330ac88c8c0d245e3afa091c2eb0f0d046628682490872044e18f8ca2817b11747024029805202f4016c001005a0082077cc9d07a902f6000802901f2048c08980ef1b56019c04180bd031a04d408c87cd249a351208cc119180e148c193850681df048c0148039017a03540774113824600a40688039017a044c07741238052038e27a80e28233043408f81190239047e6888b7103c607b48e6411d9d62184c14a81f5012a4ab208ccb370a220c440f58939083e0b241ac4113800203e43a980d117822134402818d026a3e9420385230c25034600084f301f206342b88575071e1ecc25d843f01a103be3f885eb0a462cdc60381eb07861b34077410d859e3ee43f040f1985605f416740ef81de400c0b8824717f21a1c16740ef8fd61f7c6e69237196e190a071c00101f2174c6d540d79772344205ec0290f06156c5b084df09e602de12491c9051d026600089bf01161fc46e9824b0d922cec8d8408b8fe20a5202dc7011e6e4d9202bc0bd06c900e6000802d810636aa014c3e1005207dc84a88cf062a00bc76f888f112200e4207802d069a019c02b8521181a0da41d14057800212143ac929919fe464410b80f7096611241ca403987c2301c5f68393026a4a34188402f87c20bac176802f180e3b047fa402f9762301c1f082ed1d8240b41ea868317962b72014c0010052008446a908b0256099457f80b6805300041f093a911aa) (ReplayFast.packedGroup 6 0x30141cb832d0a07299428145eb91d2000c25e860324621d6c4b483170bd62a322e4c0e102560ef43bd80030dc2241c6e690fd129217244938c070e6e070c304822c8c07120c495881f136625244c48c7a8c0303cc073853d028e15b4895915309ca49ea2e4c77b01c203dc06e812b0b9100962418003033e09941648025048217bc4f08ed516522994706424180d60902012c077004a0cd22f7c6e5059227842cf8a650e2616ac48289488bd7297428143478dca48c43878711068d12f6150884f0a6212f4283873d20da2a1425d813b20d117964b389690c650e8635682cb17924ac41d045e38ef64c7a2f0cc7d0005083e39c89c30ec2092c165820f276d0a060dd92a310ca07b49de822d03860a04256845519451726168910f1d81167625d8a3e836b06d46544579897615562788cd281bb028c5018ec101b90d061a08c4e8a6f2cdc149453186364192284cead05a233b47e544cf859209ba211c783032d107665781ed0af10e060068081043109361c0832e8353003410b417f9db61b5a046c3170535017e21181be802f0234426400380be000c083817f035214f48c888eb1fe615cc659857108ce11e405684df002e0e5425884b50972065c1dc81f513721dd45638135100a092c193923724863afa00bc0f909c21104689818d148228fc09c8a7b21be006400b819f04de0e341788d96827b0bc4898400380be000c292813d035205fc126841d276615cc659857108ce11e405683950962065c39c8775158e33e47e4832702fa3e92247cd1705260a5c501824b1ada2b1c856441d82fe14e4299805f0352000c45884830aea0e5420e8419129e252419a832f0e7a1d2449489b100d6212c18782f119210d961f0855507b9093624293b3232215d429981e7801a0e5420e894b136220f20f0c00d107a0236427831b2335000e07c817f03c2464465985730ae211b423c84e1147e27a40c68191007e000c04641e181f205fc0f3818d032200fc9d985330b9213b451f8a4113d22984001808d1632030406192710a69000e00181e083cf04f40d4817f099e03e46ac818d090a15d427084ed02ba4ecc6b48a390182030c50d838d273e21fc137413d827a079c07c836502fd04f60bf853703ce03e4079848f027a47ac09688b119a63f9c5168483083a1064126448f82fe079c07c8537031e22c424184bb00d615d4669801b083a1064516824d98b20cba0f3c17f031a06440f3824d06cb32cc45842df84a20bc454342759fd615cc2b884790729093660a824d048b3fac8a88fe683cf05fc0d4818d0322079c45881f305be0bc418d824483cf14c40f3824d826e47ac0f0c019002e07820f3ccd309da3f9a0f0ca33071a0d9413741a98352017c3f8817f03c2079c2e98d1301c203e429288330bd5079e0bf88430351078608381a88377373418f81c503c106a60d4817f0906017c3f891a90376174c86e85730a6614e4283857509be1eac0708191031a019c035813b02262e740f48a3f09da35b20ddc05f02fe06a48d484830fe209340408191031e15cc07380f309d2050429c81b103ce2e7450541a980be1fc40bf81bb01c2039c07980f907c2149413a85eb052e12140d8824d0a56006c5ce8a0b2766079c0d48ec105da123a13ac05f01f2149407087f102fe14fc11f877b09d20a540e28235079a051441282b08377017c3f881bb0a121dec0568ad9180e063409a8fa5105e20ac1038275263514260dd805f02fe063409a824d0b1606a60bf93b32322155c2998a41081e15540d4448f88ba3802126c7f1049a0dca107c1b12401079e10c820f0e8a079a1b9c6b9185603c48b288648377017c3f8817f1a3a08fc3bd818d026a05149b383cd0db206ec98d83130f0610dc1a48b4506e508fe29f919082ff05fc0108081090e123c0cc823f1ab203847948508891f05fc2ce80210102017c63a814282ff017c28e859d0bc205fc24780e101f20fb464280db0b122c2c124899f0a29036e1f680db1b05123e010805d05e20c6c2478a85101e20f20bfc0211b32039c0798ee700d22e7441e817f271e202c18d8a848bc3167402f8143124210b464280f91a2516761ae80210bc2020402f859d0285178602f80210bc6248473e405f80be178414f823f0042120c2ba80f7053e08fc010819100d6063428385e525ee2c6406182648bcb14e465945e180be03dc2f28483235217bc3008573032214cc29c807700d606342f0909e8c03017c2e987dd0a222d3a2f7c0f71ab1174e35c85d28bcb03dc2e6cd590041017e02f85cd0bde03dc14f805d0322063409c813f0bca3e722f7c0f7053e01740c8818d027204fc7f992f70bcb2c6400c819e80bb017401045cd8b9a1792260c4f304ee0e3c13284c10f3647c22f6c29f0cc517a614f8f048bcb0d7402f45e3833234240fb45e188f213bc2ba45d38ef620c22e7c6b90ef64aea185c5550615017e02f85cd81aa22c22e3c52125c1155618a909480bf03dc02f81f71a260f3e49086b91856424443587dd1385017e02f83e71ade171c73d855517621a0c1e78c788b8f017c490884086cb22e41b244178bb61cda000c41700010eae1d580008b7f4cc400045bd8cfa00022dbd33d0001006e00d800088fb11f400045b58df60002228c451000116c636780008b5f18b400045038a06000201ac0350001094612880008b5b))) (q (q (ReplayFast.packedGroup 6 0x5d636982f712d21682056c0250912017401d93a5032201d40c68137139a296c36580030a6a36e411582f7033d02960ba819d001d028e02e823f007501a61f08bb107962dac1d1405d80ba03dc07c80e100320094001806907da146464289c701b61ae46158ced0b12029458582490a2a0b3c147885d26ca3ab401b884880d3017407b80190076000c4e485bd1b95017601d80ad000609ac00c85e7031a064402e813500ea01a435c8c2b033e099430c80c30d5a40c45e48d690d9627841d085dd14ca08d41d28561115a16844b480a2815b000c05682a1003230ac3db86b910ca270c3b0876d1b9600ec01289c903ea04d4035863f086d07d61258c2b0316019c1a591c51b6605e40fd8407091a11846d384df0a3216149c140ad803200ec0018265031a16f430c813500d5028e4f08b9d14ca08ac1638d5305762a1200cc03b000600640a28b5b11d2209403a8069031a3e241cf828b01ce0af44f08a7126e64e9c49485cb12d633442a589ba8033028c001801904d60c8c17b87b7007600942958045015a087407080e701e603e428a81f51c06135210ec52b1a2606340c885590276019c03a909313c2119c76e86d6815b22b41e940198006028c01d852b008a294c056821d01ee0f140c8819f027601d44f08a6504560b1c6a9801905774be42398edc84572c8c2d58929264d087600180a30076011452980ad0a56009410e80e101ce03cc07c81f509aa2c2c6618337005d07d60518519004a0fb451a800311d200ec0a380db0b122c2c258836303ea0edc2a4822b2665087601d8003008a028c52980ad0a5600946898191033e09942ac806700ea0c5c84984670bde3d8a056c8e912ce0af4844801d131e099425a890901f203dc28040a38076000c05680a28283011426d40ad890a01142ba919109ca13c44c68a4108962522051c03b090a000c29580450aea464427284f11482112c4a689490ea21d144c4801901ce03cc4f0859f0a0500660cf8265032200642cf40458a56006c2c5403b8006008401d82a104d60114056403b8076008400180450146328401080ad9392372a022c045007700ec0108025015a000c0a087b705ee0a84135877b0ba623a421184b11392219c402882f105606ec98d84df08ce15b46b38539125626b472641418042000c0a080a307ed0506012821d01ee0f140c8819f0276050432f421d804a02b4051877b0042000c10e846704664ef40e289c921f908de6b6812a843b028c3bd8021004a02b400185730aea14b426f84f709ea06ec2118249023242ec65140a3909e00ee0108003014600ec150826b0d722724722403b814600ec01080250006087436989070dca067c14d898f0792039c45a8388843b1ce40568021043a0f24549875b0e1a1c4c11b894527d908de0108997129213dc23393672635087639e83c925fe1b5a051c03b008b00940a2818d031e039c0798d61008a4b5201dc739004a02b401d80e101f203dc211840b049214348668613051e07040518fc91d5a3e8c10e8ef8814700ec07b80e1004a02b439c842301f2143420586130f6e43342588ad901ce008400180a3023204ac9b2852d180e08c4386814711da119c0fa83bb0ada13c40de9231068e241c14d8949057a113c62b41bd862e20644b482370f3d028e39e874907be1e241ba403b8042000c01d83f70076000c051826505ee0c8c91887110e1e23a434540a38042000c01d8739004a02b418b80a30f6e0c8c13592310e1a1c3c38989c911d2219c4d9882b130e4c6c233894881470b2418b8021000600ec39c8025033e1654372834724621c3438980a309ee0f140a081bc814702b401093650146240c4e490fd038a1c2a051c949132e119c26f81bb057500ee010800305421d242238264804b000c01d848701020cd419980251fa62ca44a789070322013607380f301f203dc1748a1b144227344ef804d037e0852035cc2b0d7240c4951916507410096001803b090e020419a82d3004a49cc2838441032212ec07080f70a3212f2012c0250076003435c8739010230ac0c880f725464af4288403b804a000c010848300d6038407980f901ee12ec01d894d124e13fc35c877b185604ac20b92a2807701ac07b8003004203cc25d80250e721554001802100d603cc25d802501c203dc1e685790e720a844258cb30536201429685950a12028c0e08b7d046600ec21484ac879b1ce43708749079a1ae495e851126c912ee6598c7b09e2334c8f584ba8af301ac1ac873901ee00840128003088e155635c92bd18561444951444790961cf43c983758c561b5a035c021004a000c035837507ef27242e7437583e632cc2aa8c7a80d70a8442785311096141c0c8818d04ca1cf40358374804b000c0128021090e020419a82d3088e038407c80f70a320fdc25ec3e3091f11741e943058b3e0c141cb43f7888e03e407980e700060094010848701020cd40378ddb003627845108a7107ee3f4c59482e887ef1d443a2859f0bae0fda223c5cd004b000c223848f217a0092247c145196615e463d4447890602042958d57232206441998097803613942788447148100962418003097a1dec4e485e1004a1edc4338dcd038a123c26f8b6b0ada2df4296853d012e35b406e4025800612f42f088e91392120c01286010b9217ac76a8b29129a24ac494892d199a) (ReplayFast.packedGroup 6 0x37c01090b72172044407d814100964ef49179365263616b438087890e7210947b18a3d01e2237c4b38a9d0a5a209c4dc4111800614fc9f68feb0ae200042728a3f148203a407380f304520d82074c003031a04dc85440df809a000c06f80c0809b121c02640df8186000c15281071cf9030e001808301ee09ac0cf82b701be1d94132926703124c4c0618b1881bf000c3ac80de8097000c23380e9022204ac4e489c70afa00840418759009a2c2c014824901c2062c51785fd217204d40258118825704440748467000604ac01090b9028204c40428333025a50946ed8e9905fa1394278883b028f2904297801b0272062a096c021000602142338335066604b420781c3084e0e646e785ad084a4d940be8fcd0a5a15b427284f5028e039c0798c1b060217ec50d817585860ba20a3c7b70006062c98e819f0092030c15b8c168283000c3a984fe826303a4001802901c204ac3c184b1093e119c01090b9022204b429e856d09ea13c40e888eb02e207f41ab412d800618f460384251b9e08941e1412b81d2119c001804d01830a34014404d8006020c00a875906660cd451783710bfa42e485b8fd318260144621804d21ee062c06081d911be4fca08cc3d12389030600180830bfa0dc4199833500a201340c583d11e66306c06080c311750446074800301ee0d7c07dc0f700b903a623380fb27da008407489c70b0604640018759010604449b288531d09046623393ed01d2160c4e3802101f62174088c0030eb2020c10c8371216e253c0d88909052e06fc0708a0123d60622074c46727da03ec083800300421d64041821704320dc485b894f03be242473e81bf01d2280207dc467000603dc13580df033e17dc2df40df84d603dc001876504ca067c93390b9216e253c4a682b70766242449682730b3640f206ec27b0046067a05cc4fd25f238e41608b18808b0e3c8f88264804b07dc2408025008a0e047a78d5714a6106c2598504810303cc040800d031e437c427884d06360bc4853404780424a442b88b9d072a282c25b9321055d00962408081235e06a40238c168007009407c8003022102de29f8b5b19ba08142b9403786d202e200cc3e31da5002624b84a307b22dac60380b68007000c0048037020e14f400c80a39e9e15cc37c83ab08d216d201bc03708a600dc2d2802501ee03e407080030b7a1dfc69880a30ab6301c1ec851f0681028e698877f02fa037411987e102620f6201bc009004a03dc07c80e100061de400c80370282028c09580df0ab6301c1ec8dae81bf1de406e811907b205d2051d35d028a0cc427284f10b3900de00c80030ef2009407b86b9014600dc61580c7254500de01280f70d7239140018779001203cc06d80670bc6258430b8233242200dc12a40db831e04b48f585f481471ae400187790012009407b80a302fa30ac9b392a30bb6066c1d640a381e6039c26d86cb085d002601085bd0006009407080f901ee028c08388eb01b603cc3bc89c51b96373c0a38c3f001214b46c193c7077644ac207909d05fe006c1ad8abb1482207c06f4009938a03dc07c8519004203842c6849d15ce092428a828f0fd6214400481d681b7146425383ed01b61622051c021004a03dc07c800307c616f4769403fa03a40a48924017801a005c2ab4025807e23a40dd88130032028c0128003032208740408ad1027a33e4425831b01f63e043458713057a2f8c4d9853312ed01d63bf817d1a6201d450182470442313c5dc81eb1a2214da110c4a3044242d203acd31046608b45be84a307b207b459b8d110c0d00fe00c81bb014601d40128003031a0644283803f00ce02043bf822b0a7a04e458c81f50ae6119c2348475032e12c42da422b80ce00fc60b8299045634c41194299826a125c25183d904562cdc7d283af0c0d08ae061829f04c906ee03a8025000600641158d59137e1de43f888671b9a374c0e2872317ea125c3078b37037508ae00c8025000626fc05180751ab2173c0fa821d831a141c120858683eb40740fa81f38ae615d429c92f680ef301c1b2407580ee087400c81f327da11a423a8a3f157e14fc40b884d00ea12dc25c82af0e2a415a10ec32100ef009400189bf19e61ae400c80771ab2391203bc01900ee028a0fac46925ed01de0c8807700ea0634198812d25ed04460018b9a804b00940518111003106761ad8a711632207c2eb82c90d1d05d60cb92110466156c6e69189246d0446120818d0a0e04ec5ce8b190be902b627a8390804b028c0128003003202b46ac877f02220a846ac817509520dda0bacd3102fa038c0c880670466128c1ec8fa5026343347e441118146006403a81f3066213942788a3e815b006401280030ef21ae46ac8e45257a02b461592a30bb607b488c8737140624ec80640c78c7a34c42518bb8815b000c01286b9003235647228779257a064403385e30c2e2584806921100160952051c5cd0031009601280191ab201740104025804a008427b801900eb07cc098405d89ee09ac2db827704ca3d9c4ca8c4516ae0a6406384c5087e2e2a01dc917131d00966ac80199146000e02e8019004a028c08383e70006038407c80f70a3210dc5a2845d09a2358a001c05d003200ec00193a5274206340c8813700ea001c4ea89cd14d229dc52d80ad10de21c42ea81750c66099419181111509)) (q (ReplayFast.packedGroup 6 0x36ba047c0290efa007c0478caf038a09248a440c1800602de04285be813300a43be801f1a6218f42518c4e812f02840a380971aae001a04bc01f0006021401484df012e477c04c4097800e12040018085031e06441998f4f0092025a050c0070006007c08e806d005222646b684ab0efa01744df80a10b5901760038003003e0474070805c8143007c0148b530efa2ff45a78851177207b48e982ca80db007c0038003024e0472023c41306a22e5a01dc0850881007e01d801f01f2000c023873b0e8e3c141788110808f342401dc01f00da011c01d801f000e0284279935d000d028601489bf00061fc401684251b1d00b64df87f10efa219c255802c80db03e406f4057871e09942cc8056808f001c3d7801e8077007c01cc0390005007e003853f003e205c03680e701e603dc01d87e50b4a3424050846908ea011a050d3ed000d01b60018191010a00ee00f8817094a04ea00fc0070052000c00f808501be03cc07b80db0fe226fc01d877d10ce21b42748425038a363201dc4c7000d00b66c690070142484200fc029179a041c1f080070a7e00a4016803b01c2007c9f680010ae2137c2728b9708863374036818f026a3b7c5e58b4508ba0ce4639406d81e6039c003853f000601b40c282b3055620745d1401f800e000c05b801e8077001c29f802901821df42558d1d0462076c01d832305ee4fb400080e90ae22924542898b0916208c49989b6807706440038029000601b403c93ed0002067c13280e9031a337418e8ab5026e278453e85e509ae00ea060c007000633cc00f402d9942001a00dc355273d001e001802d004200a400380c10036254c64281231be9049e070804c8247075400140c18642001a041c1231dbd006e01085bd000f008401489c5028a05043958dfd0182146400d800708ce0eac237858d0a5a0134070800311d600a44e28dd3084a30ac0108083031e16c409a8a41039e25ac3db885b086626d200dc141000600a44e28dfd018214641ce8098800f00a44e28141000603046e984250a3205143958021010623ac69e87d51bb601bc199812701ce03cc00d8007144229a40bd852d1b06501c20781750bf505ee07380f3173a000c01489c51ba610946158021010616340bd849115ce05e42588249135207ec51f85150e1a10643db90890ab9049e0018145005227140a0872b0182374c2128c2b0a320084041818b026a04e41d4817b1b06103c0c487b710ce1ce42ff8371044e0dec09391b48313000c26b819f056e2c6a0bdc9c50b1a45148e240c181ee03020a0c021028a49cc0a0414782f6000a0a2c029138a05040838c84828300a4395413b80522f32098c1e90d9a2d1c13e86ff1f920b2a096c809047904ae15b85fa81f7216c3148cb6814b07a411b408f9b9a48da040c2d1195e0f54415825a8097058c2ff40318be609ba014c04b0062038407c80f70a4a00a404080a501f61fc4045808f052e1eac12382490382070c1fd91b906fa0bd422e40fb810200c40018753109e0d148cf408f8052000c0408483010a00c407b80f9009646443f38d57011e21da052c02923520206014803101c2000c08e8107006203840018029023a03ec025803101ee1fc407080030052047407c8525047e13a414a81c1046a02045ad803101c2000c014811d047e03e41f0804b058a1a0c052800f006e4252040c029047e14fc01880f301ce000c0368185173a282c15582b11fd62f42014c0210052121c09580030eb200c407b804b01f214940708107010224843f8808b049609244a7890323c500a6095803101c2000c0838028825700c407b804b01f2149407083e306ba24843f88df90a1e163a018c03101bf3cd400140318322037c06080310256000c04180671fe6344c014804b031a16c409a8f9d224a35b40f48cf506ae1d4c42681c9100a119c7d4412b9fe6000c0e6845f1f39037e6cc803081a3081c3f8812b1f4a30342918d268063064406880df0096000c04180670052063409a812b0ea6213442788050f6e3e9429181c3093e33d41938d1903d207b400786df0062074a095c2071f4a148c0e1839915b103460c8800301a2046614f8be881a3000c03c806d01be0304068804b031a4ecc08c813b16220a1a08cc0030106019c1f0830b06ad037e00180df0ea6213c426831b05e22044088c0e9150903ee9c2800281bf06340018145026a012c06f87f1009a030429f91ed09be0d9c16282750d0635b42588297052a42540e2836f1126363435840df8182000c8f684ef09c603a47f640c39242309a060c35f0005013667f80028097037c4e48021009a000c060800301be272401080830882037c4e4802101860134001810707ce020c025851926d235cc175811126f6012c06f89c90042013408383e7018614649b48d7305d6044429680fa8223038424740fb8006037c4e480210106499c0c4813701f6237c4718393026e000c041852f164503ee06f89c90042000c8b18a2f05860c74131881d18c1037e00180df0042050408880fb00b61094095808509060ccc08c94251bb63a6417e84e509e2051a08cc0df004204ac24180030282044407d805b084a012c08c8d3102fa04b42d68c4f03da4d92096ccb704462212095c00301be00840a0811101f6016c21280df00420444001802901f60504025812903d2038c6b641198006) (ReplayFast.packedGroup 6 0x217c13440858006021405083f1004e13ac27e80190042023c0438e3d05f628e450d80988143000c1f889c51bf902663ac8487002a0dc41748d3c811f000c1f88085004e137c01082db00c61d647488371011e02562398e5c811f13ac97c825301d62c62042c0030032153427584fd04d6137c1f8802111d6007c16d89c50b2649b4233803b010e34f479082d307461f5419980e109ae067c13282b7017100ee00189c5019e1de4362886d10d61e8472783d6803f000c475854d004209ac00f8487007610d43ac808719ce3984037916301d6016a00fc54d0042007c3ac837100c605544128f0e80c7000c35e8e171c3a503a00fc00311d61534010826b07e2033c05586c5035e458c0708e29007a00ec2398bdb037a1b5c0cf82a704a5006600184df07e2007c00c816b0ab21eec70589c70053000c1f8811b02d6069403381ab09aa119c2ac8e0b0f760084013885910be1d64168829703b606c410a40198b4a007c00c800307e2007c08d8079104a0084014806d0eb2121c00a88e900c642dc6304079800605bc35e81aa80db000c3628f728053000c00f811b09be0fc4390806d11460b6c20a802880db000c00f8f2b07e200844e3800700122094474875900c626e44dd896712d225ac496941908fe05da031c01f0a5a15142a5936902ee119c87a401f8006008400f872b004b095c57f401f8006007c26f83f10ab2162401284670b1e13ac27e89c7000615640b583f1004200e447480270eb22ca44a680d3115a00741a78f22804f000c3628e2e804b000c0b58b0b121e0c4c19f8e291789007e27584fd04d6007c012802704d63c140018021090e09ac1f8803b086a05bc35e8759010e06ac64f8ce701c238a401e805a80bb35dc1b5405b84ca38542cd403b904a23a40de89bb1372458c4968967021e43da01cc003115610d2012c26b1e0a0092014c003094e0fc40b7939b19be2e541a68edf062638a422e40258006007c01083f10e56001c004882511d21d647b789bb1d220dc44968698803f13ac27e826b09be007c01280279e0a1caa00fc00307e209ac00f88a313b20b6a012c0030042121c2a584eb04d60094067882511d23b7438f8929135a263c482890719960e5c8864025890e13f43468759010e339c64f8a87053a0b34886401f80060084135801f04ae213a00fc0030d1a14b4010826b07e21624233800700121d640f78f6121723a44543859f2219002600180ab0d8a33ac0d74007800605bc35e8e168007001c00480f9086200e40138007001203e401284df09ea00ec21e800300b6070c2068d13003e0924012805b038607040048ec1180e3e9408f841d0529000e00480f9004a00a40018f35095500ee003800909da1384013889f0005009e00180090076009a02dc01f004a00a45dc8d1100da0a5a013c05b001203e4013800300ba0c6c1788063101e2a140c8818d00f2437a031c05b000e14f42b8805b000e00240018187000e14f447582ef20a1017602d802700ba202400480f906ee009a02dc029004a12ac0038003003e047401c802702fa34c402d80630f6e0a8459b806d852610ec8eb4063803e009401c8029095634c45dc817d00b6001c001811d00ba20140868063166e34442d990cb23ad018e00380e30011017642580268073002406a8006801300e40608009000e14f40018085004e00a41fd805d11d63504828852518323cd423a8469027204fc07080f3072a2c642dc84b915820bfc4dc89b5101e24d2004c0090072000c042802719f2487479a818f0e761d1c17880e701e60efa02dc01f004a00a40f584972196313a004c025003e016c698803900ba037c00f802500520384274800901ad01760018007004e13fc252873b0e8e20248cd902b0dad016e0608039800e00e4001801f023a03846898029004a12ac0038003003e047402d8d6d012a05e4098405b804e0a7c0e580398052009425580070006007c08e805b02fa00e46b68095026100e602d805d0072019c2df405b8052009425580070006007c08e805b1ada025405f405b804e013614f921c8073007c0be83e1004a1a0c185902c804b001c01c80250a7a3d3c036402580b601b402680f301ce009c0a3801f0049016e2de80278006018c04780850142001c07c80d501b613d4620818b1bae1ecc0138dbd214a0c1c9ed80d8804f001c04780a10006018c06a80db09ea03e4042818b0f66375c1c780ad003e00a401387b726ca4c742d189950e1a031c18b831d22fd009e003800300c6023c06a805b0142036c27a80f9010a062c3d98135071e0d3c1d38dd718820ff4014877d003e028c42c84251f4a34c404c8409094607a40cb89a503060ae401382908147001c04784f500c600a4050877d01f2007c418907d04821b845ce8b19156a28d448b92a51321018e00380a30a7a007c050802909561df40478003023a04bc44c900301f20fe406d84f500c630ac0948ced03da07ac05693650abe0b4c26492c11a85028e003808f003e0284014877d000604742558bfd025e038c068405b805202843be801f0006016c2d68425018e4d92050c039011d025e19182f70dad023e0478097014202dc06d8007003e00a429e80a281b700a43be801f000626fc3f885ac816f000c05b80a0811f00a404b877d003e028406080a501b6301c0478ec11b22048400440db8946)))) (q (q (q (ReplayFast.packedGroup 6 0x5aa060c003177d02fe0018b58817b000c76740b980062e4205bc00302b102d6001815e8163000c0ca40ad80060682052c0030325028e0018108813f000c0ab409d80062cd204dc003013d0266001809a811f000c04e408580060692041c003035901f6001811680d3000c0d740358006002c05d80011a7e000c000800b001213dc05d803511d209ac012816b005e019c5ca80b5008214b4603840f00d211ac0de899521de25ac7c290f680d3126c000404180062e541b483e522ed00be001816b07ca2f147148313005e0d341ee84a1180d00d600183e501761af46158079003238ac71480350ad50026001800b0176000429f80090052009441288e900d2120423584770082019c03e89b880d34fb400040418006046c1f281a50ace0bb4034834d16123b7c286845c8013000c00580bb000214fc27b8025001201042358477104a09ac4ca8f6f12d62904027807da1de43dc038c31d2699013e03e80711631002600180250012000400580bb0a7e13dc2b586bd27ea2e5405a80410006002c05d800108ee09ac27b8f67211226544cb896b0b7629f455c863305360b0c18e891680872b0c43a893526b5010600084f7174d00260018001001602ec29f84f70ad609ac00c882511d20024047892f137500660018e2902ce0f94368400b8006002c020811b00320004021853d009d018600180a92739013e00182a108a62fa4027939c8087000c00580410236006400083e502d60694021804f85422fa400191910151010e00180410236002c00c852d0b7a09b2020c01900020a84a008be90006002c1f2801904ba0de4151402b8006046c147824901790066000800b003200ac001853d023635048288cb309be119c2428e2d014a2c1c07d82308077000c36283bc8057000c00c811b00160f940b5806d0052069403388e9000200ac01d82110ade11b423c81608077000c08d800b000214b413684850eb20054748821706062ba2015c00311d2046c005800109e21394015821102e206f401d8cb3014d00ee24287591d22085c04a90b718d500ae001811b0a5a15a413690b90eb23a44692401980025004001802b07ca000427b801904d6002c25f8bbd0d7a23a4108856f08da333a01ac05516b100ae00180010a6614e41f284f7003209ac005802b177a1af44748f671eba2aa48448997132a301466790b918be3e4c4848945135e32342fc888d00860adc232402b8bce000200cc0030016000436280251c5a14f4241856c80171694000853f13920064015800b11d600d4412815500823dac479855125aa0eec9e3892d280602c41868039945228c201ac0030d7a3912005c0030002272400c802b0072046c29f8029104a23a410889b91376259c4b4896b125a33a401a8c61150e43dc2d784d306060b74554873908f61edc433800b03823ad43d69066806b000c08d874d216e00d422c403980061b146e5802501522cf413081b8805708fc00040298006046c1f28078804b000c1f280828033000c000853f003212fc01286bd1c3632cc1f7402584d613dc29f882511d208445548f5d132a23cc64c401980060004362801901520c649ef4019800213dc26640018006000200acef521de081476e40018042000412b84fe8003000c00c83f10042000428c811b004a00a401380a100c21d64243808711d638f400a8d3d05fe0bec169845d0746301485b8e21069e0bdc73c801d0d7900960018001023614641f8802100561cac04180790eb22094474802506460bdc01c821113723184543896b26262ca201cc0030002146401583f1023601e4412802505ee1cac04180210eb214b42a2854b26d2119c76e8eb2804b000c1f88001023601e4474872b010600640108aa9132e42244ca890712d231841bf94188013000c13580e1009e38a2000c00300320fc40108001004e0284004816d0d7a30ac0d68e27035638a402a9281209a007e3d882ca80131d641358aa9132e26548448f671eba25aca0c8ce91f2611cc66885fd040a3bd2000c26b00320084004872b007623ac2a6801f010e3c844cb89950faa25ac01280eb01fa2c645208001084234f2012c19f04ee09ec15b81b4803f000c004803b07e22714553872b0a9a23ac010826b00320b6c0318c370a2620940aa843d037a265c15990ed10424b547e285c3250e244c2c0400984d600640048997132a24244b5801e8013000c004802100320fc404180250071020e00186c500da042c07a8e288013000c010826b00320fc403188e9004a1b1400480ab1c2e15340d780cb0302458c070804f807a1e9a012c8e904d61d64554899521123d9c748837112d615ec46394188033000c012811b0042021412b82a10032137c0278099138e028c041808706e217f42ff8227108a1c5c18e88131012466c5428a2114da4bac17f82fd0bb1020e001811b07e2129c2c480831b05028e001802104ae0fc41c186968133000c08d83f1185e163c6c18553085610a405e404f800600640128021010a0a840278eeb0869023e00180e11c5200f42244025800602140128020810b000c26f8019010a018408d83f1004223ac01580270142021c24380151c7a34f417f82d3083211741d180991c420d3c50d86bd003a2a02015c00311d6046c1f8804f0a9a1af40d781ab026a3c241dc802b0a510186001811b07e2018c0308c851c5a) (ReplayFast.packedGroup 6 0x27408680030ad902760008023020601dc00a800701ce044441288e9170a03ac2b7846d08f2084466389bb1372250c08e814b096208e44b9840d013a0abc0b18bb1010a076c2fc8cc1030d052e5208405150e2b3418e833d0ba20a6a08ec23b27ee02740708084822300040038023002a04442b64103800e000401180e701f24a64081411b925229040698a6f05862bc2078c2eb01aa03a2003c00701df00045e6400789be00040118015000e04343f882972322029e0e0818e800f009400388e9002a0844000802309c613bc2b993b323224bdc20280a7141a2b344128f6f137626e44a180e5026a05440be8b1903ca038415b82af0bf2099c342827e81cb209499485d10d21029e1008187014d03660278e60819b0dc458c4077818e01da020c2ed01b100de06580e70d0605e446780e9006e21e2011c0e7124204c42a08b5f10810056296800101ce04c429f80cd002a0474299853902820104072802301de0404188833d07220e3c2ba8413024e2e5c38c86d704e2082c87740ef8f6e26fc06688e9023a04cc4028dcd105e1f1c48d80ef069e0e3c07f83590d161a442e2809e81df039c1ed83d51e4623145d88ea8804726fc5a980e7019a23a408e802302261fc409988051b9a1f1c370891b01de10e404880e9048e046a077c8e901de015c2cc84d70daa17043a18a31146a025c34d804f18862232011c101072203bc02b819f04ca1b5451a80230592285c0e340e580020104073852d026214fc06680150a6614e40788479090a28fc52080a7022628cc4ef80e100ae0e441c78311067a1c6407240f18002039c29681310a7e047402080cd11d200540a080f1071e0d3c8bb4137824e1b5a078c0e701c203b407f843902fa019c3ac85ff129a3a441c289b1013e1a42077c057033e0994518831d062e28f2066c0e700f203e4078818b019a03a200ac00101ce14b4098853f023a14e40a0804109be13cc27691250ad2044c3f8801d141a277c00a89bf026620ac6e6891b23c63204205824909b203ba00ac759002a0dc44a782130dea06fa098c9210b2246b42468e7a808314b407380410a3646b2020c52d01ce050429f80070082069c0c3831307b902660878099048e061416781ed0436469405e41278a720e6a089c0eb014e03f40f48cf5180e044a08dc1ff195e0b3c24a846310b221544b140a381ce04dc05180fd01d2046c041409f933a027a08ec0e7018e037a088c4671a72039c07b877b024e2ff406f40b581da0d4c1c7406982ea02d408a816f022201a206fc0f70156020a064c14b0d2101b607b806d02ea044406c40b793aa27dc05b409b822e03d40b883f51a6202a40b685df03d208b4032877507824eb204bc38f04ca03249ca409388fa09940cf86fd056e2c62021c13101f900a618980fc803b03e407380790316024407e40018aee0002008c10702ee028c07e80e9023a020a005c10d01bd00260d481a68003000400585bd0175000600080090a7a002c05d88eb005206b4240856d09e2004404387d521de376c19688af00861d3c11340118002002447580290a7a002c05d81ad090215b426f801d012e043407b801101c6024c04d816f048e06aa0cbc19703ad0046278853d11d644ac09a81150776454c00882ff065a067426941ad8002002429e88eb0052007404b810d001602ec0b2809101d2023c1238b8703570a3c14a870503ae4d940cbc409080e157c0cb41658216021409a8115278e0bb41a7816509be0e8a04bc00b0176000441281550d2a136c90386f905160b24121403581ee02ac03440298002002c05d801d021a03e401483b1001100a6085812f01d201a200ec00928020002004c109001602ec0008009018e009401a810d0052021447480670352120469e833321de0be40d7856d0a5a14e429980f307aa0d3c5e5801d11fe220c04b89690356089c9ab81ac812f26544c8809708422f6a0d7c001001602ec2408d3d05a6137c24741ad8e9e43da0d5c163269a32620d4c0c701d2010460382eb0a3e0352001c00308b102260018088834f000c5e241a580062c9a0d0c0030611066e00184348067000c019419780060caa081c00302050656001820c8327000c1a141918006169a0c7c00308f5063600184008317000ca0f4189800646520c3c0031c5102ee00180ba830b000c696418380062dfa0c0c00322cd05f60018c7e82f7000c4fc417980064fd20bbc003281d056e001815a82eb000c920417180062ed20b7c0031dd905b6001928882d7000c945416980060a8a0b3c003241105860018fa082bf000c90a41598006446a0abc0032445051e0018b02828b000c9154141800631a209fc003244104ee00192128273000c784413780061c82097c0031c4d04a60018e1a824f000c72a41238006378a090c0031c55047e0018bbc8127000c049411d800605a208dc00302cd045e001816c822b000c5d7411180060452087c00316d90436001811a8217000c1f7410980060f92083c00307e5024600180908153000c05440ab800602aa07ec00319f903ee0018b5c81f3000c35e40f780061b1207ac0030d75029e00180a681e7000c68540eb80062c1a074c0031729039e00183e881c7000c0d340df800606aa06dc00307e10366001856681af000c58b40d58006337a068c00319ad033e00183ea8197000c0b740c78006)) (q (ReplayFast.packedGroup 6 0x604019801104622d1c0e281c11f6a3f2491b87271f4644642af800f08b607c2008c02d0012005401080030a7a007494b8001030200cc3a984670f0615b485c894d096213b44948010806703ac08b816900c2010c07e833b0bbe0192016c009000623ac00a8021003a03ac08b8001185603e427d802d169e174c4188cb70f1200cc125815e806714f400084f31b760e441c7856d05c2104c1aa8a4117b614ec569892b099500b607581ed03c64ef200ec1170216047c0c681a501f2046408640158006210c00a401b858222ea00ac00311d600540198759000200240838c311242151c04a8371107a0784298880f101228b451086d7141e281400d801d26260d4461e83b5009202dc18680ed10de4e7a00ec94f00be084a00dc543015d005600188430216002408b8001190a0054086808501d2091c4cf8166802b00cc031829f1dd50046496800311d6290408d89eb14de0964a038af1011217f2004c00311d60054004801b006a007400080110fe203ac2a690511a82119c26f84e102d600e440288251046207401680f902723fcc122886502da44945368739007a2a1c43e80928073002400a800311d6006c01a801d1a82138482884110a9a3dac4dc8445224a2e5c5379163198e250c0178af102360c744b88a86806b205c0ad884d1f1a250c828401d802a004400d800311d6153400087f10ef603dc06b8865100a00740aa8f6b077624a4496892b04b2006496a828b28064dac6338f9905ca242c1538880803b03dc3bd80eb02e24af4416834926350056008801b01d6000c47580090a9a0004085810d0a4a02ec0428135002a0eec1dc834f0746425417688830272209400c92d5192a068c7b585c5098624b4186803906c50056085801100120054857818c8037004400188eb00121534000801d0fca1fc401a884320a226fc00d8477104a055482382b322d20eec9438209040a310a01ac0090022000c2a680012322035a00ec0090022000c3f2884300021fc40b38235137e006c4129206802b043408580348023000c0048f3f0022042c00a8817104a03e40944015802202ec004800311d615340008597002a350482884e309de11b48b190471372250c020801d023501064b8814a802b042c001877b006a037c9c68bfc8023000c0048f3f002200240018001002a2094411881d1146414423b846b1a82138c97b85bb14de2a1c55c874f067a06dc18e86f715e221bc48a401580060024008804f114611ac23b88eb0a9a350427192f7147e00540208b9d16620dc4157874f0e864952027c00920a2000a020c1491ed9004600180090a9a4642004c003001210b4008832101f100560a79306800b001492940098642008400181070002248409880090202005425382db09be39ec21e845b114636ec1c882d301ba0d343db8311067a019c00d882502aa43bc7b5858125a9006e07c8f68802b000c004802111d615340008015104a05547b590ed077624a449682b3265209644dc81dd12ee0c345148acc802b002408080030002248401088eb0a9a03e40198e751b76458c04a801b07220e3c1aa8014803700840008921006603e473a809506e2000c0808dbb020e137c27c8593147e119c50f894d023621c400d400980022484010800311d6041c2a6851b00c60b6c2c9882502aa119c5858f6f096222c43ac80d915a203944dc40038006039c00080090082013c06381f70146027420a8017015603040c080fd19ea1dac1278283050a430a04ec0090002013c0fb80410006005c06380e701d603040c080fd008633d40b9876a809f000c02790af009e0494001408d97b605fa027c003102e0104073804f0026056a027c81721aa05c2020c003009a000c14f80090202000402084c103ed008e0808d3a801303bc0008023021a013c004800300460004467804f043e04340c48415086d013e073810d119e21e418a80cb0d0631cc1b480e902f5008e001804d00060a7c5f480410046039c0b4804f090a07ca027c00301ce07840b440418bd2000a014c3170ba1008e0008023021a233c43c831500522c2c9b48d7501a100a66618041121d008e001829f0042066467c80211dd600ca00ac10121620c4419e82e31485000e0008023002a000c2b8400780021fc42338b53137e26ec4dc892712ca4f444b188c1167621547034003800e000402789bf0006008c26f84f30fe215fc3f880c7137e247448d8c071b9a04ca003c001004600542b8800711d200540018001004620944dc89650032013c4df80e709be13cc03687f11902247404680eb0efa12ac119816b04be029c014834c811b36042ab8573046a0abc10481dd019901de00089bb1372130c03b404f8002008c00a804f0ae101de51f801d143e21c445b838f071603fc173404f80060004011800711d2005407384f300da084401788251032044c2428759129e02544a68e91224a24a423e84490dda2a1a017c4e109da00044dd89b9125a449400e82bd12e21a2c54385c5063a11f4137401d925a2f6c56980d312ee0b0c3c7808c80330b240644007800600040118015252e0072001c001000600640038077005e14840784007800e00049ae8022806f2f6c5208ac3009e43bc49a401981f2006401b4003800e0004011801501ce000c29082eb01aa03a42b684671c1e4252001c103000e0004011801500ee) (ReplayFast.packedGroup 6 0x11200fc003000a006c00f803b003a120c86e81f50aea4ecc02082f9066600f4033807300fe0b0c0a28b1901c2133a020c109018e0f5462d83690102043c0ab813e807b0ccc197807f169500ee00e80051086000c017c483018a15d200fc109018e30ac07c812f00f204840c3805900aa4a0400f83ac805b000c4198004803b000c00284831a1a0014001848320a2009200dc0052352000a004c5f10a150016010800503320024001848700023b744a78095129a24a400d80870bfa0dc41138329066617fc028802c8037008400480050332000c2a38487129a3b74000819511d2342440981f704a2001c422806f05e2319c34582bd0b3e01ec8af4015862e07e2002c001124200240018021090e001400a851d0fe200bc01d4015800600842438009000200140fb88eb1dba01bc0808dbb161a0054043875906e2461415a87d52142010400d4015800200144908021079e03dc00a80b91cde1fa46e64015801204040018021090e3b744a7894d003a24a40cf82650de221ec1cb40058012000c00089210042121c002851d0fe20054017c759129e240c2bf4015828610b4067806c800b00240018021090e040400a80870eb23d4c64f801d1382339c002805a802b000c00480011242009c1018014804f03dc65589c30fba372200ac0cf01ee008400481010006000449084871dba005439c8751017239bc65587b711d2270422882650b32137c18b91ad147a14b456689771afd00560018021090e002476e8101161a253c04a8015003b000c0108095090e253c76e800902022c340008311067a3e7c04684e71bad005608089c1033e0994520887b0de2014a004c0030042121c0008009002a066400e81f700de3b744a78095129a24a4013808706e2089c69e85ff084200b618e8f9f05e204b2013c0030042121c0008009002a066400e81f711d6253403780db0336204c12888450f6e0bc40c88c67026a1a4a00ec021000200247408015821a146c06d8921235a1fc42878d8880130084004800f8332151a004c0030002146c06d8021090e24848d6859308aa12bc2078009004e021c3ac8d3d0bfe0dc4113894f063a3ada004c0db0002146c49085930042000c8d68455095e103c204852d090e159401280870eb2327c04a800911d220947b7894d1252003c4dc897512e6012a007c0d914810026065807901f2061c041868300b2032c02e400785be2112001c00900060004475800f002a007429e8007009a057407580bb095606041188b470efe070420a81150b5213ec016856d071e0e442228046805b000c00780010012005400e8007009a057407580bb09560604118877f10261ce4422831b192a23ac2d4921b0f1214f427684e1005a0d5412c83b5029a113c0d0402d92ee249456f4007802a0024000802f000e03ac255805e800f00040178015001200f40008009002a0074001853d005a137c2b6802f0fe226fc4758007100a1cfc433403d8fe226fc48d8dcd12b2219a016c001005e1fc40048015005a26fc2bf80338fe226fc48d8d811b9a092c154402f800600040048015003a0ab4016c001002a26fc004802d021a14943f8808b0496092459d90e523c500b600a80bb001200045a980f700060074007802d1032207c6a084ef09c614f447580010ae60ffc2dd8ad315722b0c36b874f067a06dc18e86f7122a21bc4388935099500b600180010012005400e800f1a82138c05d88eb0a7a26ec64a80010ae60ffc2dd8ad3158600a430a868a803b041c2538b4c802b003c00188eb002a00b429e801d1026005c2d48cc704a224b4495803d0ea600bc42280b50ada0bc423c81a113a201dc61e8a27006500f62d4892b125a204c128853d198e013c2b684791286211417889d10dae29a45ed928306a20d641c7401d8012007400087f1007a03ac02f84930f062cdc3098249063e04ea02fc1810fe248bc1188d2f02bd00f6000801d0fe2000c016853d001223ac00a800f090a15b426f803d01ee00e402788051dae270c3b6824b0116369c0528409080e371a027c4e109da14f40008cc7192a26ec496892b008744945ed8a6f15a600a4941403d91d614f4242856d09c213b43ac8211129e0254748802f224a2f6c04988190dda05fa01cc0f700d100b600e800311d60054007800900020084083851d0186204c0068251108a1edc178802d0a5a360c5f1840f125a24a44958a87145a29041a88c3d00670ed40a9830c805b041c01085891616126424682491b4e1b64015c6db106e03ea00ec003002a002400082ad0042041c61885ed1241005600480030002042c00a801d021a14940d2811503820bb4015401d801e01340018015004214f4004810b023e03ac00788eb000205940c3807d016207a400e880510a234bc42c8dcd137208c4116870912ca124c2e38c80803b00841688fa31ad6157a00ac0031086042c00480010a36030c006800f02160024000851b19f2030a007c0030012000408b800f0022005407584ab003a06048658230803b02ec010810109e60a7c0d94015800200240078011001a00542a38017020e129c4a98db6802b003c0048117000600040858015003a04342928085012203a4047824702ce0a3c68887f7032d00760008009001e17b4008401592a63212008c0f916a5003e00481170006000400a802101d614f400e802d252e))) (q (q (ReplayFast.packedGroup 6 0x10643a5812714561b5c1878049002900360028011001a056a008c0030012001400680bb0002001c412853f11d200644dd89b9252e035c008801d003e008400d844d080611f45608023926a220c45440218f1e1b8c968401f8b8a054496a401d800e209400c8003001214fc605801d09c225d42b68263020a17fa00ec0070006302c4128019001214fc000801b0f1e098c2ff807f020a275458c856d159a4494014844f0c8a09ba00dc0070002113407f847d15a200a4345829b0b860c741618f068023001c47488250b822084389892f0d1617e40a8800f86f60e14224400d8012131c0014009800e00140008021001200340cc88130a8e147442287b7002208bc007849d15ce1b641248da6802300840068199000e204c000800512a6002442287b711d2151c28e852d1b0626e448e89651901003e010800d0332001c4098001000a002442287b70a8e14741178491093a2b9c124802b1b4d0036000800512a6002400181f7000e008405084dd16a603dc056808721de1f541948071001a14743f880330116320445f836c801b04046dd8a4300170c4418b82648013001c09280070002001400481550a9a10b44128021001643b40068f6f000e040400181550a9a23e441280051ed60eec17d82ff161a00da006c00b000e0004002800911f205542168825000643b42a6802101ee2be43db8b4f1ed60eec3868fbd05f62aec0118a3a8017001c0008005001205542a688f9085a20944a980210006036c28d859308ce2e6c0438f6f1a7a3c841dd882105fe2cbc99485511db100264a980cf001235cc28b8dc48013254c17991ac800f00340038005001600040048d410176137c2798181003634440084009800e001400580bb0012205c001800f007e007439d8747150e0bc4425401d909a002200dc1172196058441a81590461004608b90cb032600bc07e827d038a3f240a3400d800e0014005800f001200040c18011017615cc2b8846709e634c45dc800c8023001c0048001000a002c29f852d01963f3400680bb020213cc14f85330b2e2024022400d819606046988d11219600ba005c00700061204828801101960024003800d0006120400780010212002c2b9810d0a4a21344278085100a1edc05980bf052e01544b7400f8036003c0048007000600441fa803502d1006e003800f00120014000801102b601d42798571000a00040048003000e003c008815b00ea032c07a80a909f6452c14f85390a6629042a3859723361b940cf40118012005c003400f81ea00240038005000602ec24087e5022e002c0ba90510211002e2f68009800e00140018001002214fc7a780f9137e1df46554007800a000c000802112a6001c04380090652002c0cc854706e2089c2ff85fd0a3a048c18e88eb1a121f5400784670b1a14b469b9403016e4284076838d064a0ed2007c0030042001400089530332151c09187d51a1223ac1948ddb00de003c40788090de631ac10a400f800a00044a98123004206640018845068a32d42388d8a8017254c07c87728013001c002800100120084000851b000a254c06d852716a9002628d80db12a603e42c98cab12ba2b9a003c001000a254c0108195001e009a002c0050006120c8288003003a00243a9801b000a120c000801f004a253485c892d1252002c016856d224a29bc003919b063a204c578402d8002002400d801d003e00940058003000a120c3a9894d125a42e429989b1000e28b452082d521c20cbc03990e88017031c084810d0a4a002c01d8415021e34c469540258232002200fc01f0071007600d80c7001200140018001004a00e40c080a90076026c00e8739221e42fc11682310386301c7d284ad0e5a107c22b930a803b0024409825111d2000c00284831daa2534422892d125224ac17889d1003a29a42b69283005a24341cb403b821a051201cc00900060014241800123220ffc6ab8533002e079a012c009000a006c14f921d003e01840b480e10982042200fc5ed001100760018005090613b4270808c8013000c002848320a2002400d8001003a1fc4063801f0302009401781c503861e42017c22d017a043a012c885196d007e001802f0009002600d8001003a1fc4002800301ee00e400483f5021a059c1258247138605bc43282bf01c5002607b801b003a00140018001018e00240c0877b01520a04116828901c500260018005003a00043f8801b001223a401280f709063b7401d856d09be13b4270801f10323b5c39c89c3012a3b54046824b0dda1bc404580e1033d007e00284e109da000400f403b8006001400e80010fe2006c00484831dba23a401280c701ee45ac296803b007a41f476b86e1005a0b54194839100ce0384071402d800a049c538802c807b270c42b824b059d00ee00285390006120c76e80f70036000400e87f109be13b4892812714de00ec370876d1dae00b636b8317005a21bc941403b81ee3734107907c805b2ae400180050906000436b8919062e252449492828013031c01c80f71856174c1b9806b10ca0f1c4e180090c8205ba00fc8f3137626e44968042801303dc071800901f9007600180050906000400e801b007600b400f810109e62c342b690b9024e14b429c8533157228fc519803d00ae0c4419e86d6807b375c0638c2b01f23f345a788650e7232dc76a878915fa) (ReplayFast.packedGroup 4 0x1dfc2cb8181195e00468968230801f001c0058813000a004c05d400b801a00240038005000600044df800b100a206440f800f002202ec41c87b70fe213cc080856d071e2c340cf84690e324b4c13c4011801e000c7a78008801f002c402800d0012001400080bf001e1df40f6854e801f0044003800b103e20640018009000200340028b5301ee120469e808700e20b5409b400b80060024000800d000a001c4748b5301ee00644dd89b900363d3c007800b15a22b0400e80290806008a00ec68b0b8624d4234844f0ada0cbc19983870061003e0038001001a0014474800316a603dc00c89bb0b821c4c497868b1816003c2fc401b800a000c00480191e9e02ea00cc003001200040068005000e23a45a980f70a7a14e42998011002a006401f800b96a603dc548800b00e6171460585fb063a1d72005c77d16a603dc4df847d089a1edc41c8dcd0dc22a1c0058181038a00ba00cc5c10d261a2c1648019013e01fc0954019857a17040398c0b009217ec389833305860dec1c2888d0ad2025a00ac4811a7a021c038833305ae0b6416a90ef060a28fc348868b145601242e1830e8023002400180050176355c004853d0212000c000800d000a2d4c07b80bb010e001c474848106660be4079852d02820f545e588ff110643bc0388d3d0a72)) (q (ReplayFast.packedGroup 3 0x15cc2b88003001211a4003800b224a33e4914813d227d000600780070016204c00280030012004c05d89b917c600040068597030202a43bf910f0462045423383d90ada12c412484ed195e156c1fa84390ac600445ed8ad300521a2c132871d06361602008c00b000a000c00480071026003c00980bb001a00042cb81810efe02a4887811504620f641248caf0ab6119c2b68be3089e09341da400f800e23a4003800b1026003c2cb800d00120504296800b000e00140008181013232bc8558010801f005c00780090a6614e429e80070016204c00a8002802f003c00481410a5a001c0058813001a001400080170152) (ReplayFast.packedGroup 0 0x388e9000a002400580071026003c00980bb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok650782 : (runProg 6 (evenMask 217) (s650782,get4 s650782 0) p650782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  intro h16 h24 h40 h56 h63 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u120 := (R u56 Z2840 56)
  have u184 := (R (R u56 (R (R (R (R Z2866 u24 24) u40 40) u52 52) u54 54) 56) u64 64)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s650782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2380,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z567,Z3417,Z567,Z567⟩,(R u25 Z1257 25),Z1846⟩,⟨⟨Z158,(R (R (R Z2548 u52 52) u54 54) u178 178),Z158,Z158⟩,⟨Z704,Z3699,Z704,Z704⟩,Z1411,Z1972⟩,⟨⟨Z267,(R (R Z2835 u120 120) u127 127),Z267,Z267⟩,Z944,Z1521,(R u105 Z2148 105)⟩,⟨⟨Z352,(R (R Z3153 u121 121) u127 127),Z352,Z352⟩,Z1100,Z1643,Z2270⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2400,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z599,Z3495,Z599,Z599⟩,(R u25 Z1297 25),Z1879⟩,⟨⟨Z181,(R u116 Z2664 116),Z181,Z181⟩,⟨Z739,Z3757,Z739,Z739⟩,Z1435,Z2020⟩,⟨⟨Z290,(R (R Z2993 u114 114) u121 121),Z290,Z290⟩,(R Z988 u81 81),Z1544,(R u41 Z2186 41)⟩,⟨⟨Z395,(R u118 Z3199 118),Z395,Z395⟩,(R u118 Z1140 118),Z1728,(R u105 Z2303 105)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2435,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z640 u9 9),Z3560,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1343 25),Z1912⟩,⟨⟨(R u1 Z206 1),(R u118 (R u113 Z2713 113) 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z766,Z3856,Z766,Z766⟩,(R u25 Z1464 25),Z2069⟩,⟨⟨Z307,Z3056,Z307,Z307⟩,(R u116 Z1024 116),Z1567,Z2231⟩,⟨⟨Z496,Z3303,Z496,Z496⟩,Z1179,Z1770,Z2338⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2478,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z676,Z3637,Z676,Z676⟩,(R u89 Z1381 89),(R (R (R Z1950 u40 40) u54 54) u166 166)⟩,⟨⟨Z247,(R u56 Z2791 56),Z247,Z247⟩,⟨Z900,Z3903,Z900,Z900⟩,Z1502,Z2117⟩,⟨⟨Z329,(R u116 Z3096 116),Z329,Z329⟩,(R Z1065 u17 17),(R Z1603 u127 127),Z2254⟩,⟨⟨Z519,Z3327,Z519,Z519⟩,Z1228,Z1799,Z2363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z2385 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z575,Z3425,Z575,Z575⟩,(R u89 Z1273 89),Z1851⟩,⟨⟨Z162,(R u49 Z2590 49),Z162,Z162⟩,⟨Z714,Z3706,Z714,Z714⟩,Z1417,Z1995⟩,⟨⟨Z275,Z2959,Z275,Z275⟩,Z955,Z1529,(R u105 Z2153 105)⟩,⟨⟨(R (R (R Z375 u16 16) u40 40) u136 136),Z3165,(R (R (R Z375 u16 16) u40 40) u136 136),(R (R (R Z375 u16 16) u40 40) u136 136)⟩,(R (R Z1116 u24 24) u150 150),(R Z1653 u80 80),Z2276⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z607,Z3501,Z607,Z607⟩,(R u89 Z1316 89),Z1887⟩,⟨⟨Z185,(R (R u116 (R Z2677 u114 114) 116) u120 120),Z185,Z185⟩,⟨Z744,Z3771,Z744,Z744⟩,Z1439,Z2025⟩,⟨⟨Z294,(R u63 Z3004 63),Z294,Z294⟩,Z997,Z1549,(R u105 Z2199 105)⟩,⟨⟨Z402,Z3207,Z402,Z402⟩,Z1160,Z1732,(R u105 Z2313 105)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z2458 u16 16) u64 64) u176 176),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z647,Z3585,Z647,Z647⟩,(R u25 Z1353 25),(R Z1922 u97 97)⟩,⟨⟨(R u1 Z213 1),(R u113 Z2720 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z771 u80 80),Z3867,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u89 Z1474 89),(R Z2079 u120 120)⟩,⟨⟨Z314,(R (R (R Z3074 u52 52) u64 64) u188 188),Z314,Z314⟩,(R u116 Z1033 116),(R u63 Z1571 63),Z2235⟩,⟨⟨Z500,(R (R Z3312 u120 120) u127 127),Z500,Z500⟩,Z1184,Z1774,Z2342⟩⟩,⟨⟨⟨Z146,(R Z2485 u80 80),Z146,Z146⟩,⟨Z688,Z3644,Z688,Z688⟩,Z1399,(R u118 Z1956 118)⟩,⟨⟨Z255,(R u63 (R u56 Z2795 56) 63),Z255,Z255⟩,⟨(R Z908 u17 17),Z3909,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1509,(R u41 Z2121 41)⟩,⟨⟨Z333,(R u63 Z3108 63),Z333,Z333⟩,Z1071,Z1607,Z2258⟩,⟨⟨Z543,Z3355,Z543,Z543⟩,Z1233,Z1810,Z2367⟩⟩⟩,⟨⟨⟨⟨Z35,Z2389,Z35,Z35⟩,⟨(R (R Z587 u16 16) u140 140),Z3441,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,(R u25 Z1289 25),(R u116 Z1860 116)⟩,⟨⟨Z173,(R u116 (R u113 Z2603 113) 116),Z173,Z173⟩,⟨(R Z719 u80 80),Z3730,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1427,(R (R Z2001 u40 40) u167 167)⟩,⟨⟨Z282,Z2964,Z282,Z282⟩,Z967,Z1536,(R u41 Z2172 41)⟩,⟨⟨(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R Z3180 u54 54) u64 64) u190 190),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z379 u16 16) u24 24) u40 40) u136 136)⟩,(R (R (R Z1121 u24 24) u54 54) u150 150),(R Z1657 u80 80),(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2417,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z616 u80 80),Z3521,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u89 Z1320 89),(R Z1896 u33 33)⟩,⟨⟨Z190,(R u49 Z2693 49),Z190,Z190⟩,⟨(R (R Z748 u16 16) u143 143),Z3842,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,Z1447,Z2029⟩,⟨⟨Z298,(R u63 Z3017 63),Z298,Z298⟩,(R (R (R Z1012 u24 24) u52 52) u148 148),Z1556,(R u105 Z2209 105)⟩,⟨⟨Z459,(R u63 Z3230 63),Z459,Z459⟩,Z1167,Z1751,(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2463,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z654,Z3601,Z654,Z654⟩,(R u25 Z1357 25),Z1931⟩,⟨⟨(R u65 Z227 65),(R u118 Z2770 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z775 u80 80),Z3871,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u89 Z1484 89),(R u41 Z2085 41)⟩,⟨⟨Z318,Z3084,Z318,Z318⟩,Z1044,Z1581,Z2239⟩,⟨⟨Z504,Z3319,Z504,Z504⟩,Z1191,Z1785,Z2346⟩⟩,⟨⟨⟨Z150,(R u49 Z2491 49),Z150,Z150⟩,⟨(R (R Z692 u16 16) u142 142),Z3651,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,Z1403,(R u118 Z1960 118)⟩,⟨⟨Z259,Z2803,Z259,Z259⟩,(R (R Z931 u81 81) u114 114),Z1513,(R u41 Z2125 41)⟩,⟨⟨Z340,(R u63 Z3119 63),Z340,Z340⟩,Z1082,(R (R (R (R Z1630 u16 16) u24 24) u64 64) u160 160),Z2262⟩,⟨⟨Z547,Z3376,Z547,Z547⟩,Z1241,Z1818,Z2371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u63 Z2396 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z591 u16 16) u140 140),Z3449,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,(R u25 Z1293 25),Z1871⟩,⟨⟨Z177,(R u113 Z2613 113),Z177,Z177⟩,⟨Z724,Z3746,Z724,Z724⟩,Z1431,Z2012⟩,⟨⟨Z286,(R Z2971 u57 57),Z286,Z286⟩,Z971,Z1540,(R u41 Z2182 41)⟩,⟨⟨Z386,(R u118 Z3186 118),Z386,Z386⟩,(R u118 Z1134 118),Z1724,(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2431 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z621,Z3553,Z621,Z621⟩,(R u89 Z1324 89),Z1901⟩,⟨⟨(R u1 Z199 1),(R u49 Z2700 49),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z762,Z3849,Z762,Z762⟩,(R u25 Z1454 25),Z2061⟩,⟨⟨Z303,Z3035,Z303,Z303⟩,(R u116 Z1019 116),(R u63 Z1560 63),Z2223⟩,⟨⟨Z479,(R (R (R u63 Z3235 63) u64 64) u191 191),Z479,Z479⟩,(R (R Z1172 u24 24) u151 151),(R (R Z1761 u97 97) u114 114),Z2331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2469,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z666 u73 73),Z3613,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u89 Z1370 89),(R (R Z1946 u40 40) u166 166)⟩,⟨⟨(R u65 Z237 65),(R (R u118 (R Z2783 u114 114) 118) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z896,Z3897,Z896,Z896⟩,(R u89 Z1491 89),(R u105 Z2101 105)⟩,⟨⟨Z322,(R u116 Z3092 116),Z322,Z322⟩,Z1052,Z1587,Z2243⟩,⟨⟨(R Z510 u73 73),Z3323,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1197,(R Z1791 u33 33),Z2354⟩⟩,⟨⟨⟨Z154,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z154,Z154⟩,⟨(R Z696 u142 142),Z3666,(R Z696 u142 142),(R Z696 u142 142)⟩,Z1407,(R u118 Z1967 118)⟩,⟨⟨Z263,(R u63 Z2807 63),Z263,Z263⟩,Z936,Z1517,(R u105 Z2144 105)⟩,⟨⟨Z344,Z3139,Z344,Z344⟩,(R Z1091 u81 81),Z1636,Z2266⟩,⟨⟨Z557,Z3388,Z557,Z557⟩,(R Z1251 u120 120),(R (R (R Z1839 u40 40) u52 52) u164 164),Z2375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2381,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z569,Z3418,Z569,Z569⟩,(R u25 Z1261 25),(R u116 Z1847 116)⟩,⟨⟨Z159,Z2575,Z159,Z159⟩,⟨Z705,Z3701,Z705,Z705⟩,Z1412,Z1977⟩,⟨⟨Z268,Z2946,Z268,Z268⟩,Z945,Z1523,(R u105 Z2149 105)⟩,⟨⟨Z353,(R (R Z3157 u121 121) u127 127),Z353,Z353⟩,Z1101,Z1645,Z2271⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z2401 63),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z600,Z3496,Z600,Z600⟩,(R u25 Z1298 25),Z1880⟩,⟨⟨Z182,(R u116 Z2674 116),Z182,Z182⟩,⟨Z740,Z3765,Z740,Z740⟩,Z1436,Z2021⟩,⟨⟨Z291,(R (R Z2996 u114 114) u121 121),Z291,Z291⟩,Z989,Z1545,(R Z2195 u171 171)⟩,⟨⟨Z398,(R u118 Z3201 118),Z398,Z398⟩,Z1142,Z1729,(R u105 Z2307 105)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2436,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z643 u9 9),Z3561,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1344 25),Z1913⟩,⟨⟨(R u1 Z207 1),(R u118 (R u113 Z2714 113) 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z767,Z3857,Z767,Z767⟩,(R u25 Z1465 25),Z2071⟩,⟨⟨Z308,Z3062,Z308,Z308⟩,Z1027,(R u63 Z1568 63),Z2232⟩,⟨⟨Z497,Z3306,Z497,Z497⟩,Z1180,Z1771,Z2339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2482,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z679,Z3639,Z679,Z679⟩,(R u89 Z1383 89),Z1951⟩,⟨⟨Z249,(R u63 (R u56 Z2792 56) 63),Z249,Z249⟩,⟨Z901,Z3904,Z901,Z901⟩,Z1503,(R u41 Z2118 41)⟩,⟨⟨Z330,Z3101,Z330,Z330⟩,(R Z1067 u17 17),(R Z1604 u127 127),Z2255⟩,⟨⟨(R Z533 u9 9),Z3328,(R Z533 u9 9),(R Z533 u9 9)⟩,Z1229,Z1800,Z2364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2386,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z579,Z3427,Z579,Z579⟩,(R u89 Z1277 89),(R u116 Z1852 116)⟩,⟨⟨Z163,(R u49 Z2591 49),Z163,Z163⟩,⟨Z715,Z3725,Z715,Z715⟩,Z1418,(R (R Z1998 u40 40) u167 167)⟩,⟨⟨Z276,Z2960,Z276,Z276⟩,Z956,Z1530,Z2169⟩,⟨⟨(R (R (R Z376 u24 24) u40 40) u136 136),Z3168,(R (R (R Z376 u24 24) u40 40) u136 136),(R (R (R Z376 u24 24) u40 40) u136 136)⟩,(R (R (R Z1117 u24 24) u54 54) u150 150),Z1654,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z612 u80 80),Z3503,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u89 Z1317 89),Z1891⟩,⟨⟨Z186,(R (R u116 (R Z2680 u114 114) 116) u120 120),Z186,Z186⟩,⟨(R (R Z745 u16 16) u143 143),Z3773,(R (R Z745 u16 16) u143 143),(R (R Z745 u16 16) u143 143)⟩,Z1440,Z2026⟩,⟨⟨Z295,(R u63 Z3005 63),Z295,Z295⟩,Z1003,Z1551,(R u105 Z2200 105)⟩,⟨⟨(R Z403 u80 80),(R u63 Z3223 63),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1162,(R Z1736 u33 33),(R u105 Z2314 105)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z2459 u16 16) u40 40) u64 64) u176 176),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z648,Z3586,Z648,Z648⟩,(R u25 Z1354 25),(R Z1923 u97 97)⟩,⟨⟨(R u65 Z221 65),(R u113 Z2725 113),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z772 u80 80),Z3868,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u89 Z1478 89),(R Z2080 u120 120)⟩,⟨⟨Z315,(R (R Z3075 u64 64) u188 188),Z315,Z315⟩,(R u116 Z1034 116),(R u63 Z1572 63),Z2236⟩,⟨⟨Z501,(R (R Z3314 u120 120) u127 127),Z501,Z501⟩,Z1186,Z1782,Z2343⟩⟩,⟨⟨⟨Z147,(R Z2486 u80 80),Z147,Z147⟩,⟨Z689,Z3645,Z689,Z689⟩,Z1400,Z1957⟩,⟨⟨Z256,(R u63 (R u56 Z2796 56) 63),Z256,Z256⟩,⟨Z920,Z3910,Z920,Z920⟩,Z1510,(R u41 Z2122 41)⟩,⟨⟨Z334,(R u63 Z3109 63),Z334,Z334⟩,Z1072,(R (R (R Z1627 u16 16) u24 24) u160 160),Z2259⟩,⟨⟨Z544,Z3357,Z544,Z544⟩,Z1235,(R Z1812 u97 97),Z2368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u63 Z2390 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z588 u16 16) u140 140),Z3445,(R (R Z588 u16 16) u140 140),(R (R Z588 u16 16) u140 140)⟩,(R u25 Z1290 25),(R u116 Z1861 116)⟩,⟨⟨Z174,(R u116 (R u113 Z2604 113) 116),Z174,Z174⟩,⟨(R Z720 u80 80),Z3732,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1428,(R (R Z2002 u40 40) u167 167)⟩,⟨⟨Z283,Z2965,Z283,Z283⟩,Z968,Z1537,(R u41 Z2173 41)⟩,⟨⟨Z382,(R (R Z3181 u64 64) u190 190),Z382,Z382⟩,(R u118 Z1125 118),(R Z1658 u80 80),(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2423,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z617 u80 80),Z3522,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u89 Z1321 89),(R Z1897 u33 33)⟩,⟨⟨Z191,(R u49 Z2694 49),Z191,Z191⟩,⟨(R (R Z749 u16 16) u143 143),Z3845,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,(R u25 Z1448 25),Z2057⟩,⟨⟨Z299,(R u63 Z3018 63),Z299,Z299⟩,(R (R (R Z1014 u24 24) u52 52) u148 148),(R u63 Z1557 63),(R u105 Z2211 105)⟩,⟨⟨Z470,(R (R (R u63 Z3232 63) u64 64) u191 191),Z470,Z470⟩,(R (R Z1169 u24 24) u151 151),Z1753,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z658,Z3603,Z658,Z658⟩,(R Z1366 u155 155),Z1933⟩,⟨⟨(R u65 Z231 65),(R u118 Z2780 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z883,Z3872,Z883,Z883⟩,(R u89 Z1485 89),(R u41 Z2086 41)⟩,⟨⟨Z319,Z3085,Z319,Z319⟩,Z1045,Z1582,Z2240⟩,⟨⟨Z505,Z3320,Z505,Z505⟩,Z1192,(R Z1787 u33 33),Z2347⟩⟩,⟨⟨⟨Z151,(R u49 Z2495 49),Z151,Z151⟩,⟨(R (R Z693 u16 16) u142 142),Z3661,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,Z1404,(R u118 Z1964 118)⟩,⟨⟨Z260,(R u63 Z2804 63),Z260,Z260⟩,(R (R Z932 u81 81) u114 114),Z1514,(R u41 Z2126 41)⟩,⟨⟨Z341,(R u63 Z3120 63),Z341,Z341⟩,Z1083,(R (R (R (R Z1631 u16 16) u24 24) u64 64) u160 160),Z2263⟩,⟨⟨Z548,Z3380,Z548,Z548⟩,Z1244,Z1822,Z2372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2397,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z593,Z3488,Z593,Z593⟩,(R u25 Z1294 25),Z1873⟩,⟨⟨Z178,(R u113 Z2614 113),Z178,Z178⟩,⟨Z735,Z3749,Z735,Z735⟩,Z1432,Z2016⟩,⟨⟨Z287,Z2984,Z287,Z287⟩,Z979,Z1541,(R u41 Z2183 41)⟩,⟨⟨Z389,(R u118 Z3189 118),Z389,Z389⟩,(R u118 Z1136 118),Z1725,(R u41 Z2294 41)⟩⟩,⟨⟨⟨Z87,(R Z2432 u127 127),Z87,Z87⟩,⟨Z622,Z3555,Z622,Z622⟩,Z1340,Z1905⟩,⟨⟨(R u1 Z200 1),(R (R Z2705 u54 54) u181 181),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z763,Z3852,Z763,Z763⟩,(R u25 Z1458 25),Z2063⟩,⟨⟨Z304,(R (R Z3046 u121 121) u127 127),Z304,Z304⟩,Z1020,Z1561,Z2228⟩,⟨⟨(R Z480 u9 9),(R (R (R u63 Z3236 63) u64 64) u191 191),(R Z480 u9 9),(R Z480 u9 9)⟩,(R (R Z1173 u24 24) u151 151),(R (R Z1762 u97 97) u114 114),Z2332⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2472,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z669 u73 73),Z3632,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1378 89),(R (R (R Z1947 u40 40) u54 54) u166 166)⟩,⟨⟨(R u65 Z238 65),(R (R u118 (R Z2786 u114 114) 118) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z897,Z3898,Z897,Z897⟩,(R u89 Z1492 89),(R u105 Z2102 105)⟩,⟨⟨Z323,(R u116 Z3093 116),Z323,Z323⟩,Z1056,Z1593,Z2245⟩,⟨⟨Z512,Z3324,Z512,Z512⟩,Z1198,Z1796,Z2357⟩⟩,⟨⟨⟨Z155,(R u49 Z2530 49),Z155,Z155⟩,⟨(R (R Z697 u16 16) u142 142),Z3668,(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,Z1408,Z1968⟩,⟨⟨Z264,Z2829,Z264,Z264⟩,Z941,Z1518,(R u105 Z2145 105)⟩,⟨⟨Z345,Z3140,Z345,Z345⟩,(R Z1093 u81 81),Z1637,Z2267⟩,⟨⟨(R Z562 u73 73),Z3390,(R Z562 u73 73),(R Z562 u73 73)⟩,(R Z1252 u120 120),(R (R (R Z1841 u40 40) u52 52) u164 164),Z2376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2382,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z573,Z3420,Z573,Z573⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z1848⟩,⟨⟨Z160,(R u49 Z2586 49),Z160,Z160⟩,⟨Z706,Z3703,Z706,Z706⟩,Z1413,Z1990⟩,⟨⟨Z269,Z2957,Z269,Z269⟩,Z946,Z1525,(R u105 Z2150 105)⟩,⟨⟨Z354,Z3158,Z354,Z354⟩,Z1103,Z1647,Z2272⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z2402 63),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z601,Z3498,Z601,Z601⟩,(R Z1314 u154 154),Z1881⟩,⟨⟨Z183,(R (R u116 (R Z2675 u114 114) 116) u120 120),Z183,Z183⟩,⟨Z741,Z3767,Z741,Z741⟩,Z1437,Z2022⟩,⟨⟨Z292,(R (R Z2997 u114 114) u121 121),Z292,Z292⟩,Z991,Z1546,(R u105 Z2197 105)⟩,⟨⟨(R Z400 u80 80),(R u118 Z3202 118),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1148,Z1730,(R u105 Z2308 105)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z2456 u40 40) u64 64) u176 176),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z644 u9 9),Z3581,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1345 25),(R Z1918 u97 97)⟩,⟨⟨(R u1 Z211 1),(R u113 Z2718 113),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z768,Z3865,Z768,Z768⟩,(R u25 Z1466 25),Z2074⟩,⟨⟨Z309,Z3068,Z309,Z309⟩,(R u116 Z1028 116),(R u63 Z1569 63),Z2233⟩,⟨⟨Z498,Z3309,Z498,Z498⟩,Z1182,Z1772,Z2340⟩⟩,⟨⟨⟨Z139,(R Z2483 u80 80),Z139,Z139⟩,⟨Z680,Z3641,Z680,Z680⟩,Z1392,(R u118 Z1953 118)⟩,⟨⟨Z250,(R u56 Z2793 56),Z250,Z250⟩,⟨Z902,Z3907,Z902,Z902⟩,Z1504,(R u41 Z2119 41)⟩,⟨⟨Z331,Z3105,Z331,Z331⟩,(R Z1068 u17 17),(R Z1605 u127 127),Z2256⟩,⟨⟨(R Z536 u9 9),Z3351,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1230,Z1801,Z2365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2387,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z580,Z3428,Z580,Z580⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u116 Z1854 116)⟩,⟨⟨Z165,(R (R Z2600 u52 52) u179 179),Z165,Z165⟩,⟨Z716,Z3726,Z716,Z716⟩,Z1425,(R (R Z1999 u40 40) u167 167)⟩,⟨⟨Z277,Z2961,Z277,Z277⟩,(R Z960 u17 17),Z1534,Z2170⟩,⟨⟨(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),Z3177,(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z377 u16 16) u24 24) u40 40) u136 136)⟩,(R (R (R Z1118 u24 24) u54 54) u150 150),(R Z1655 u80 80),(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2413,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z613 u80 80),Z3505,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u89 Z1318 89),(R Z1893 u33 33)⟩,⟨⟨Z187,Z2681,Z187,Z187⟩,⟨(R (R Z746 u16 16) u143 143),Z3774,(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,Z1442,Z2027⟩,⟨⟨Z296,(R u63 Z3006 63),Z296,Z296⟩,(R (R Z1010 u24 24) u148 148),Z1553,(R u105 Z2207 105)⟩,⟨⟨(R Z404 u80 80),(R u63 Z3224 63),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1163,(R Z1737 u33 33),(R u105 Z2315 105)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z2460 u16 16) u40 40) u64 64) u176 176),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z652,Z3587,Z652,Z652⟩,(R u25 Z1355 25),Z1924⟩,⟨⟨(R u65 Z225 65),(R u118 Z2768 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z773 u80 80),Z3869,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u89 Z1479 89),(R Z2081 u120 120)⟩,⟨⟨Z316,(R (R (R Z3077 u52 52) u64 64) u188 188),Z316,Z316⟩,Z1036,(R u63 Z1573 63),Z2237⟩,⟨⟨Z502,Z3317,Z502,Z502⟩,Z1189,Z1783,Z2344⟩⟩,⟨⟨⟨Z148,(R Z2487 u80 80),Z148,Z148⟩,⟨Z690,Z3647,Z690,Z690⟩,Z1401,(R u118 Z1958 118)⟩,⟨⟨Z257,(R u56 Z2797 56),Z257,Z257⟩,⟨Z921,Z3914,Z921,Z921⟩,Z1511,(R u41 Z2123 41)⟩,⟨⟨Z335,Z3113,Z335,Z335⟩,Z1076,(R (R (R Z1628 u24 24) u64 64) u160 160),Z2260⟩,⟨⟨Z545,Z3372,Z545,Z545⟩,Z1238,(R Z1815 u97 97),Z2369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2391,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z589 u140 140),Z3446,(R Z589 u140 140),(R Z589 u140 140)⟩,(R u25 Z1291 25),(R u116 Z1863 116)⟩,⟨⟨Z175,(R u116 (R u113 Z2605 113) 116),Z175,Z175⟩,⟨(R Z721 u80 80),Z3742,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1429,(R Z2003 u167 167)⟩,⟨⟨Z284,(R Z2968 u57 57),Z284,Z284⟩,Z969,Z1538,(R u41 Z2174 41)⟩,⟨⟨Z383,(R (R (R Z3182 u54 54) u64 64) u190 190),Z383,Z383⟩,Z1126,Z1712,(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2426,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z618,Z3524,Z618,Z618⟩,(R u89 Z1322 89),Z1899⟩,⟨⟨Z194,(R u49 Z2698 49),Z194,Z194⟩,⟨(R Z750 u143 143),Z3847,(R Z750 u143 143),(R Z750 u143 143)⟩,(R u25 Z1452 25),Z2058⟩,⟨⟨Z300,(R Z3023 u57 57),Z300,Z300⟩,(R (R (R Z1015 u24 24) u52 52) u148 148),Z1558,(R u105 Z2212 105)⟩,⟨⟨Z471,(R (R (R u63 Z3233 63) u64 64) u191 191),Z471,Z471⟩,(R (R Z1170 u24 24) u151 151),Z1756,Z2326⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2466,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z659,Z3608,Z659,Z659⟩,(R u89 Z1368 89),Z1942⟩,⟨⟨(R u65 Z232 65),(R (R u118 (R Z2781 u114 114) 118) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z894,Z3893,Z894,Z894⟩,(R u89 Z1486 89),(R u41 Z2090 41)⟩,⟨⟨Z320,(R u116 Z3086 116),Z320,Z320⟩,Z1046,Z1584,Z2241⟩,⟨⟨(R Z507 u73 73),Z3321,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1195,(R Z1788 u33 33),Z2348⟩⟩,⟨⟨⟨Z152,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z152,Z152⟩,⟨(R (R Z694 u16 16) u142 142),Z3663,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,Z1405,Z1965⟩,⟨⟨Z261,(R u63 Z2805 63),Z261,Z261⟩,(R (R Z933 u81 81) u114 114),Z1515,(R u41 Z2127 41)⟩,⟨⟨Z342,(R u63 Z3121 63),Z342,Z342⟩,Z1084,(R (R (R (R Z1632 u16 16) u24 24) u64 64) u160 160),Z2264⟩,⟨⟨Z555,Z3384,Z555,Z555⟩,(R Z1249 u120 120),Z1827,Z2373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u63 Z2398 63),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z594,Z3491,Z594,Z594⟩,(R u25 Z1295 25),Z1874⟩,⟨⟨Z179,(R u116 Z2662 116),Z179,Z179⟩,⟨Z736,Z3753,Z736,Z736⟩,Z1433,Z2017⟩,⟨⟨Z288,Z2985,Z288,Z288⟩,(R Z985 u81 81),Z1542,(R u41 Z2184 41)⟩,⟨⟨Z391,(R u118 Z3195 118),Z391,Z391⟩,(R u118 Z1137 118),Z1726,(R u41 Z2295 41)⟩⟩,⟨⟨⟨Z88,(R Z2433 u127 127),Z88,Z88⟩,⟨Z638,Z3557,Z638,Z638⟩,Z1341,Z1906⟩,⟨⟨(R u1 Z201 1),(R u118 (R u113 Z2708 113) 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z764,Z3854,Z764,Z764⟩,(R u25 Z1459 25),Z2065⟩,⟨⟨Z305,(R (R Z3051 u121 121) u127 127),Z305,Z305⟩,Z1021,(R u63 Z1562 63),Z2229⟩,⟨⟨(R Z483 u9 9),(R (R u63 Z3237 63) u191 191),(R Z483 u9 9),(R Z483 u9 9)⟩,(R Z1174 u151 151),(R (R Z1763 u97 97) u114 114),Z2333⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2473,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z670 u73 73),Z3633,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1379 89),(R (R (R Z1948 u40 40) u54 54) u166 166)⟩,⟨⟨(R u65 Z239 65),Z2787,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z898,Z3901,Z898,Z898⟩,Z1497,(R u105 Z2106 105)⟩,⟨⟨Z326,Z3094,Z326,Z326⟩,Z1057,Z1596,Z2246⟩,⟨⟨Z517,Z3325,Z517,Z517⟩,Z1199,Z1797,Z2358⟩⟩,⟨⟨⟨Z156,(R u49 Z2531 49),Z156,Z156⟩,⟨Z702,Z3670,Z702,Z702⟩,Z1409,(R u118 Z1969 118)⟩,⟨⟨Z265,Z2832,Z265,Z265⟩,Z942,Z1519,(R u105 Z2146 105)⟩,⟨⟨Z346,Z3141,Z346,Z346⟩,(R Z1094 u81 81),Z1639,Z2268⟩,⟨⟨(R Z564 u73 73),Z3412,(R Z564 u73 73),(R Z564 u73 73)⟩,(R Z1253 u120 120),(R (R (R Z1843 u40 40) u52 52) u164 164),Z2377⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2384,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z574,Z3424,Z574,Z574⟩,(R u89 Z1272 89),(R u116 Z1850 116)⟩,⟨⟨Z161,(R u49 Z2589 49),Z161,Z161⟩,⟨Z707,Z3704,Z707,Z707⟩,Z1414,Z1992⟩,⟨⟨Z272,Z2958,Z272,Z272⟩,Z954,Z1528,(R u105 Z2152 105)⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z3164,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,Z1112,Z1650,Z2273⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2404,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z606,Z3500,Z606,Z606⟩,(R u89 Z1315 89),Z1885⟩,⟨⟨Z184,(R (R u116 (R Z2676 u114 114) 116) u120 120),Z184,Z184⟩,⟨Z742,Z3769,Z742,Z742⟩,Z1438,Z2024⟩,⟨⟨Z293,Z2999,Z293,Z293⟩,Z992,Z1548,(R u105 Z2198 105)⟩,⟨⟨(R Z401 u80 80),(R u118 Z3204 118),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1159,Z1731,(R u105 Z2309 105)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z2457 u16 16) u40 40) u176 176),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z646,Z3582,Z646,Z646⟩,(R u25 Z1352 25),(R Z1920 u97 97)⟩,⟨⟨(R u1 Z212 1),(R u113 Z2719 113),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z769,Z3866,Z769,Z769⟩,(R Z1471 u157 157),(R Z2077 u120 120)⟩,⟨⟨Z310,(R (R (R Z3073 u52 52) u64 64) u188 188),Z310,Z310⟩,(R u116 Z1031 116),Z1570,Z2234⟩,⟨⟨Z499,(R (R Z3311 u120 120) u127 127),Z499,Z499⟩,Z1183,Z1773,Z2341⟩⟩,⟨⟨⟨Z141,(R Z2484 u80 80),Z141,Z141⟩,⟨Z681,Z3642,Z681,Z681⟩,Z1394,Z1954⟩,⟨⟨Z251,(R u56 Z2794 56),Z251,Z251⟩,⟨(R Z907 u17 17),Z3908,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1508,(R u41 Z2120 41)⟩,⟨⟨Z332,(R u63 Z3107 63),Z332,Z332⟩,Z1070,Z1606,Z2257⟩,⟨⟨(R Z538 u9 9),Z3352,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1232,Z1808,Z2366⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u63 Z2388 63),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R Z586 u16 16) u140 140),Z3430,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,Z1288,Z1857⟩,⟨⟨Z172,(R u116 (R u113 Z2602 113) 116),Z172,Z172⟩,⟨(R Z718 u80 80),Z3729,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1426,(R (R Z2000 u40 40) u167 167)⟩,⟨⟨Z281,Z2963,Z281,Z281⟩,(R Z962 u17 17),Z1535,(R u41 Z2171 41)⟩,⟨⟨(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R Z3179 u54 54) u64 64) u190 190),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136),(R (R (R (R Z378 u16 16) u24 24) u40 40) u136 136)⟩,(R (R (R Z1119 u24 24) u54 54) u150 150),(R Z1656 u80 80),(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2415,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z614 u80 80),Z3506,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u89 Z1319 89),(R Z1894 u33 33)⟩,⟨⟨Z188,(R u49 Z2692 49),Z188,Z188⟩,⟨(R (R Z747 u16 16) u143 143),Z3823,(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,Z1444,Z2028⟩,⟨⟨Z297,(R u63 Z3016 63),Z297,Z297⟩,(R (R (R Z1011 u24 24) u52 52) u148 148),Z1555,(R u105 Z2208 105)⟩,⟨⟨(R Z405 u80 80),(R u63 Z3227 63),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1165,Z1749,(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z2461 u16 16) u40 40) u64 64) u176 176),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z653,Z3598,Z653,Z653⟩,(R u25 Z1356 25),Z1929⟩,⟨⟨(R u65 Z226 65),(R u118 Z2769 118),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z774 u80 80),Z3870,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u89 Z1480 89),(R Z2082 u120 120)⟩,⟨⟨Z317,(R (R (R Z3078 u52 52) u64 64) u188 188),Z317,Z317⟩,Z1042,Z1574,Z2238⟩,⟨⟨Z503,Z3318,Z503,Z503⟩,Z1190,Z1784,Z2345⟩⟩,⟨⟨⟨Z149,(R u49 Z2490 49),Z149,Z149⟩,⟨Z691,Z3649,Z691,Z691⟩,Z1402,Z1959⟩,⟨⟨Z258,(R u63 Z2802 63),Z258,Z258⟩,⟨Z923,Z3915,Z923,Z923⟩,Z1512,(R u41 Z2124 41)⟩,⟨⟨Z336,Z3114,Z336,Z336⟩,Z1078,(R (R (R Z1629 u16 16) u64 64) u160 160),Z2261⟩,⟨⟨Z546,Z3375,Z546,Z546⟩,Z1239,(R Z1817 u97 97),Z2370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u63 Z2392 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z590 u16 16) u140 140),Z3447,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,(R u25 Z1292 25),Z1866⟩,⟨⟨Z176,(R u113 Z2612 113),Z176,Z176⟩,⟨(R Z723 u80 80),Z3745,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1430,Z2011⟩,⟨⟨Z285,(R Z2970 u57 57),Z285,Z285⟩,Z970,Z1539,(R u41 Z2181 41)⟩,⟨⟨Z385,(R (R (R Z3184 u54 54) u64 64) u190 190),Z385,Z385⟩,(R u118 Z1128 118),Z1723,(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2429 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z620,Z3525,Z620,Z620⟩,(R u89 Z1323 89),Z1900⟩,⟨⟨(R u1 Z195 1),(R u49 Z2699 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z761,Z3848,Z761,Z761⟩,(R u25 Z1453 25),Z2060⟩,⟨⟨Z302,Z3034,Z302,Z302⟩,Z1017,Z1559,Z2221⟩,⟨⟨Z472,(R (R (R u63 Z3234 63) u64 64) u191 191),Z472,Z472⟩,(R (R Z1171 u24 24) u151 151),(R (R Z1759 u97 97) u114 114),Z2329⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z660,Z3609,Z660,Z660⟩,(R u89 Z1369 89),(R (R (R Z1945 u40 40) u54 54) u166 166)⟩,⟨⟨(R u65 Z233 65),(R (R u118 (R Z2782 u114 114) 118) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z895,Z3896,Z895,Z895⟩,(R u89 Z1490 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z321,Z3090,Z321,Z321⟩,Z1050,Z1585,Z2242⟩,⟨⟨(R Z509 u73 73),Z3322,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1196,(R Z1789 u33 33),Z2349⟩⟩,⟨⟨⟨Z153,(R u113 Z2511 113),Z153,Z153⟩,⟨(R (R Z695 u16 16) u142 142),Z3665,(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,Z1406,(R u118 Z1966 118)⟩,⟨⟨Z262,Z2806,Z262,Z262⟩,(R (R Z934 u81 81) u114 114),Z1516,(R Z2143 u170 170)⟩,⟨⟨Z343,(R Z3130 u57 57),Z343,Z343⟩,(R Z1090 u81 81),Z1634,Z2265⟩,⟨⟨Z556,Z3385,Z556,Z556⟩,(R Z1250 u120 120),Z1833,Z2374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u63 Z2399 63),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z595,Z3493,Z595,Z595⟩,(R u25 Z1296 25),Z1875⟩,⟨⟨Z180,(R u116 Z2663 116),Z180,Z180⟩,⟨Z738,Z3756,Z738,Z738⟩,Z1434,Z2018⟩,⟨⟨Z289,Z2991,Z289,Z289⟩,(R Z986 u81 81),Z1543,(R u41 Z2185 41)⟩,⟨⟨Z392,(R u118 Z3198 118),Z392,Z392⟩,(R u118 Z1139 118),Z1727,(R Z2300 u173 173)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2434 u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z639 u9 9),Z3559,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1342 25),Z1911⟩,⟨⟨(R u1 Z205 1),(R u118 (R u113 Z2712 113) 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z765,Z3855,Z765,Z765⟩,(R u25 Z1460 25),Z2067⟩,⟨⟨Z306,Z3052,Z306,Z306⟩,Z1023,(R u63 Z1563 63),Z2230⟩,⟨⟨(R Z484 u9 9),Z3302,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1177,Z1765,Z2337⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2475,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z671,Z3635,Z671,Z671⟩,(R u89 Z1380 89),(R (R Z1949 u54 54) u166 166)⟩,⟨⟨Z244,(R u63 (R u56 Z2789 56) 63),Z244,Z244⟩,⟨Z899,Z3902,Z899,Z899⟩,Z1500,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z328,(R u116 Z3095 116),Z328,Z328⟩,Z1058,(R Z1601 u127 127),Z2247⟩,⟨⟨Z518,Z3326,Z518,Z518⟩,Z1200,Z1798,Z2359⟩⟩,⟨⟨⟨Z157,(R u49 Z2532 49),Z157,Z157⟩,⟨Z703,Z3697,Z703,Z703⟩,Z1410,(R u118 Z1970 118)⟩,⟨⟨Z266,(R (R Z2834 u120 120) u127 127),Z266,Z266⟩,Z943,Z1520,(R u105 Z2147 105)⟩,⟨⟨Z349,(R (R Z3152 u121 121) u127 127),Z349,Z349⟩,Z1095,Z1641,Z2269⟩,⟨⟨Z565,Z3415,Z565,Z565⟩,(R u25 Z1256 25),(R (R (R Z1844 u40 40) u52 52) u164 164),Z2379⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p650782 ok650782)
