import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135256306548920) (lf 57349) (lf 57349)) (node (lf 102815008776331) (lf 3211639) (lf 102815008776331) (lf 102815008776331)) (lf 12416524441) (lf 53332287332377)) (node (node (lf 79791760605869319544422404) (lf 17249050849) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 125906229469349) (lf 11953940565911115702276) (lf 122609976598687)) (node (node (lf 112709673787531) (lf 3359007) (lf 112709673787531) (lf 112709673787531)) (lf 102816082649227) (lf 58829040082955) (lf 57731273269289)) (node (node (lf 11879456905) (lf 3244363) (lf 11879456905) (lf 11879456905)) (lf 11879653521) (lf 114912858317001) (lf 140203907735759))) (node (node (node (lf 4630814725) (lf 140204578791611) (lf 4630814725) (lf 4630814725)) (node (lf 1302559) (lf 3539325) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 123709622395033)) (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10847144912192706764806) (lf 47833655336967) (lf 15101305049)) (node (node (lf 1171471) (lf 3457321) (lf 1171471) (lf 1171471)) (lf 90673421238057828838834188) (lf 1495237412451287052) (lf 7181262891)) (node (node (lf 954848893111279748) (lf 3277139) (lf 954848893111279748) (lf 954848893111279748)) (lf 7852204085) (lf 132506252353681) (lf 62129856946281))) (node (node (node (lf 4764803079) (lf 140754468946140) (lf 4764803079) (lf 4764803079)) (node (lf 10671546511) (lf 1687630) (lf 10671546511) (lf 10671546511)) (lf 11732696719070832541742) (lf 139103322218653)) (node (node (lf 80396297311661228071944203) (lf 3326221) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 57727112241161) (lf 1035945575462789254) (lf 7047258181)) (node (node (lf 81605370723237347941498886) (lf 3162419) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11142328850567594819598) (lf 990906280989720716) (lf 68727060930605)) (node (node (lf 118208171532423) (lf 3318163) (lf 118208171532423) (lf 118208171532423)) (lf 3825655847) (lf 7852433429) (lf 1675407238955302964))) (node (node (node (lf 1122313) (lf 140204310388927) (lf 1122313) (lf 1122313)) (lf 1008893188419813520) (lf 140200551768223) (lf 53332689936415)) (node (node (lf 24740957888523) (lf 3293463) (lf 24740957888523) (lf 24740957888523)) (lf 828759099802157192) (lf 110514274869385) (lf 7047274535)) (node (node (lf 6420178585566483398790) (lf 3326271) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8781505959783715618958) (lf 122609573945487) (lf 62129856700463)) (node (node (lf 10330573028832560988168) (lf 3178861) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16577388695) (lf 5839052823) (lf 17114783975)))) (node (node (node (node (lf 1106053) (lf 69827377979499) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 3342711) (lf 1286173) (lf 1286173)) (lf 4228341803) (lf 12691760790363645214744)) (node (node (lf 92919001325703) (lf 17248952545) (lf 92919001325703) (lf 92919001325703)) (lf 125905692565637) (lf 117111478853765) (lf 1144037465621446814)) (node (node (lf 95117487743109) (lf 3490079) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422538) (lf 12175328519691929477130) (lf 62129453998121)) (node (node (lf 29139004497941) (lf 3375437) (lf 29139004497941) (lf 29139004497941)) (lf 450613) (lf 123709085573321) (lf 140203773485231))) (node (node (node (lf 11074084997) (lf 2072701) (lf 11074084997) (lf 11074084997)) (node (lf 34636696870927) (lf 3473791) (lf 34636696870927) (lf 34636696870927)) (lf 68723570810909) (lf 6376087627)) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 127005338443943) (lf 12027736550504854519879) (lf 9445746397716005191888)) (node (node (lf 17043571204103) (lf 3260715) (lf 17043571204103) (lf 17043571204103)) (lf 792728653582860428) (lf 121509793849541) (lf 16846250187)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (lf 3557072917) (lf 8855446076609772716176) (lf 202317723713644))) (node (node (node (lf 4764917767) (lf 69827243663423) (lf 4764917767) (lf 4764917767)) (node (lf 1302685) (lf 2080894) (lf 1302685) (lf 1302685)) (lf 12819292335) (lf 139103053652125)) (node (node (lf 13624254603) (lf 3408145) (lf 13624254603) (lf 13624254603)) (lf 10920724715757726105608) (lf 57729259987013) (lf 7315693605)) (node (node (lf 96216999387271) (lf 3309875) (lf 96216999387271) (lf 96216999387271)) (lf 131403519221927) (lf 61028197556239) (lf 59930162339885)) (node (node (lf 13745439023113) (lf 3473761) (lf 13745439023113) (lf 13745439023113)) (lf 4228309015) (lf 16443449557) (lf 16980549813))) (node (node (node (lf 22541666164743) (lf 9445881521099733975230) (lf 22541666164743) (lf 22541666164743)) (lf 55528357437477) (lf 1515697) (lf 69825364418639)) (node (node (lf 24740152582149) (lf 3424537) (lf 24740152582149) (lf 24740152582149)) (lf 58827026571307) (lf 972891882211819716) (lf 7986798663)) (node (node (lf 1224988445433233416) (lf 3260741) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318524526737) (lf 131406606491851) (lf 69826438291535)) (node (node (lf 14563877013) (lf 3375473) (lf 14563877013) (lf 14563877013)) (lf 31339638497305) (lf 14564384967) (lf 16577781943)))) (node (node (node (node (lf 1089541) (lf 69827243630683) (lf 1089541) (lf 1089541)) (node (lf 33537050976269) (lf 3219847) (lf 33537050976269) (lf 33537050976269)) (lf 8254873627) (lf 119311441666201)) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 125907840311429) (lf 193520556818520)) (node (node (lf 95118293049477) (lf 3309861) (lf 95118293049477) (lf 95118293049477)) (lf 59927477723179) (lf 129206509461643) (lf 7449976939)) (node (node (lf 29139004465157) (lf 3539277) (lf 29139004465157) (lf 29139004465157)) (lf 1499317) (lf 132505178595473) (lf 131407143362735))) (node (node (node (lf 13221601413) (lf 14020088513050675347516) (lf 13221601413) (lf 13221601413)) (node (lf 52228882882575) (lf 1245208) (lf 52228882882575) (lf 52228882882575)) (lf 1564735) (lf 6107521051)) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (lf 127005338427527) (lf 127007486189767) (lf 194620672491620)) (node (node (lf 43432789811215) (lf 3391789) (lf 43432789811215) (lf 43432789811215)) (lf 95119165653132) (lf 114912724033677) (lf 62129722712109)) (node (node (lf 30238247673863) (lf 3178841) (lf 30238247673863) (lf 30238247673863)) (lf 12416622757) (lf 185823505596500) (lf 132507191877809))) (node (node (node (lf 10134560903) (lf 14093884496544365527102) (lf 10134560903) (lf 10134560903)) (lf 1843359) (lf 17114325167) (lf 1826911)) (node (node (lf 11476885643) (lf 3522833) (lf 11476885643) (lf 11476885643)) (lf 101716168335525) (lf 57729259986953) (lf 16443547845)) (node (node (lf 113811198713999) (lf 3506487) (lf 113811198713999) (lf 113811198713999)) (lf 131403384971431) (lf 12322920488879339945998) (lf 69826572574827)) (node (node (lf 48929945346057) (lf 3162467) (lf 48929945346057) (lf 48929945346057)) (lf 7986405399) (lf 16443416773) (lf 139104664461493))) (node (node (node (lf 22541129293829) (lf 141304359002353) (lf 22541129293829) (lf 22541129293829)) (lf 55528894275589) (lf 46734412161093) (lf 105785658228184424664186958)) (node (node (lf 42334217707533) (lf 3277083) (lf 42334217707533) (lf 42334217707533)) (lf 10994736881380184383498) (lf 972891882211819656) (lf 16040911047)) (node (node (lf 149534722342920) (lf 3260743) (lf 149534722342920) (lf 149534722342920)) (lf 132503030849705) (lf 122609439662223) (lf 110621361578709332567834670)) (node (node (lf 17044376608779) (lf 3482023) (lf 17044376608779) (lf 17044376608779)) (lf 12416639145) (lf 16577650887) (lf 17249001717)))) (node (node (node (node (lf 1409392645) (lf 13946306040904549089338) (lf 1409392645) (lf 1409392645)) (node (lf 1279055281468375052) (lf 3391869) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 16845856939) (lf 14564368585)) (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546759) (lf 47834058006599) (lf 193520556818520)) (node (node (lf 6346382602072256233604) (lf 3309863) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11068316684945203691532) (lf 42336231399437) (lf 7449960523)) (node (node (lf 10182981059645284720644) (lf 3539279) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1482805) (lf 132506252353741) (lf 9372026984762365821102))) (node (node (node (lf 1105927) (lf 1711436585663037500) (lf 1105927) (lf 1105927)) (node (lf 10551960982613777399822) (lf 1409068) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 34638307647519) (lf 139103322218709)) (node (node (lf 5033287691) (lf 3490055) (lf 5033287691) (lf 5033287691)) (lf 31338833174565) (lf 127007083520135) (lf 15705358564)) (node (node (lf 25840603750407) (lf 3359023) (lf 25840603750407) (lf 25840603750407)) (lf 11142112669538808283150) (lf 8117504253868195217548) (lf 68727060930661)) (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 5973385285) (lf 140753663295664))) (node (node (node (lf 11208351879) (lf 140204578889951) (lf 11208351879) (lf 11208351879)) (lf 1843357) (lf 140200551866527) (lf 53332690001999)) (node (node (lf 1155085) (lf 3326229) (lf 1155085) (lf 1155085)) (lf 828759099802173604) (lf 12101532526851584983048) (lf 1892455)) (node (node (lf 96217938911367) (lf 3506491) (lf 96217938911367) (lf 96217938911367)) (lf 7010555477762724118670) (lf 131405666967755) (lf 62129856897103)) (node (node (lf 48932092846101) (lf 3309923) (lf 48932092846101) (lf 48932092846101)) (lf 16577405111) (lf 6376071255) (lf 69826975162455))) (node (node (node (lf 22541666230281) (lf 17249067233) (lf 22541666230281) (lf 22541666230281)) (lf 99517413531813) (lf 46734143692805) (lf 140202833862863)) (node (node (lf 42334217805837) (lf 3391773) (lf 42334217805837) (lf 42334217805837)) (lf 129204361732267) (lf 58829174317131) (lf 15503777959)) (node (node (lf 11879456911) (lf 3408201) (lf 11879456911) (lf 11879456911)) (lf 97318390276241) (lf 8781587041621250719886) (lf 132507192090799)) (node (node (lf 50029859659787) (lf 3228021) (lf 50029859659787) (lf 50029859659787)) (lf 12416622761) (lf 53332287348809) (lf 16443449529))))) (node (node (node (node (node (lf 90117) (lf 140753998905528) (lf 90117) (lf 90117)) (node (lf 102265185861787) (lf 3252619) (lf 102265185861787) (lf 102265185861787)) (lf 1531963) (lf 48933972287513)) (node (node (lf 84122371432583) (lf 17248952545) (lf 84122371432583) (lf 84122371432583)) (lf 125905424130181) (lf 117111747322053) (lf 140202699579551)) (node (node (lf 95118293049483) (lf 3408159) (lf 95118293049483) (lf 95118293049483)) (lf 129205167055019) (lf 58829979639883) (lf 62129454227529)) (node (node (lf 7674638247921714299016) (lf 3260747) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16174686377) (lf 123709085573325) (lf 140203907735727))) (node (node (node (lf 78582687194285503361908741) (lf 139654890217706) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 17044242358287) (lf 3359103) (lf 17044242358287) (lf 17044242358287)) (lf 68723570860061) (lf 15101272217)) (node (node (lf 7379382255801213173892) (lf 3391749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10847144912193109417990) (lf 56629748359175) (lf 15101305041)) (node (node (lf 17043571204107) (lf 3522857) (lf 17043571204107) (lf 17043571204107)) (lf 11068532865973856010252) (lf 12249124496039062568972) (lf 16846282987)) (node (node (lf 954862087519273109) (lf 3293523) (lf 954862087519273109) (lf 954862087519273109)) (lf 4094074917) (lf 8265082710607389065360) (lf 1657386792662171752))) (node (node (node (lf 1543626759) (lf 140754468896988) (lf 1543626759) (lf 1543626759)) (node (lf 14966579343) (lf 1835104) (lf 14966579343) (lf 14966579343)) (lf 12819325103) (lf 139103053717709)) (node (node (lf 9597722763) (lf 3211535) (lf 9597722763) (lf 9597722763)) (lf 57728185999397) (lf 1035945575865442438) (lf 7047258149)) (node (node (lf 81605370723245044522893318) (lf 3195187) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 91277957943849737030778894) (lf 1695823) (lf 62129722466349)) (node (node (lf 819742003801809030) (lf 3375457) (lf 819742003801809030) (lf 819742003801809030)) (lf 3825655831) (lf 12544308436063486509076) (lf 1675403389523623988))) (node (node (node (lf 13745036271623) (lf 140204310257855) (lf 13745036271623) (lf 13745036271623)) (lf 1351717) (lf 9371806279240076607646) (lf 69825498701855)) (node (node (lf 42333143932939) (lf 3326231) (lf 42333143932939) (lf 42333143932939)) (lf 1400875) (lf 114912455614601) (lf 7986864231)) (node (node (lf 7600770206283894702214) (lf 3350935) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8781505959233624260750) (lf 122609439695047) (lf 69826438324303)) (node (node (lf 10330573028832560971784) (lf 3244399) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 9076653869361651826838) (lf 7986667543) (lf 17114783959)))) (node (node (node (node (lf 1138821) (lf 69827377979483) (lf 1138821) (lf 1138821)) (node (lf 15944730714125) (lf 3449251) (lf 15944730714125) (lf 15944730714125)) (lf 4228341787) (lf 123709622509769)) (node (node (lf 110511187370119) (lf 3162371) (lf 110511187370119) (lf 110511187370119)) (lf 810742502202318980) (lf 125907571875973) (lf 1144037465621381278)) (node (node (lf 112709673787525) (lf 3522847) (lf 112709673787525) (lf 112709673787525)) (lf 1417261) (lf 12175328519692063694858) (lf 13282160193960349040680)) (node (node (lf 46731190542357) (lf 3391821) (lf 46731190542357) (lf 46731190542357)) (lf 483381) (lf 132505178595529) (lf 131407411798191))) (node (node (node (lf 13221568645) (lf 68727732019261) (lf 13221568645) (lf 13221568645)) (node (lf 52228882915343) (lf 3506559) (lf 52228882915343) (lf 52228882915343)) (lf 68723570745373) (lf 8255168603)) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (lf 100616656707719) (lf 12027736550504451858438) (lf 843877)) (node (node (lf 25839664226311) (lf 3309867) (lf 25839664226311) (lf 25839664226311)) (lf 96768634470564) (lf 112713566560397) (lf 16846250155)) (node (node (lf 17044108140551) (lf 3473749) (lf 17044108140551) (lf 17044108140551)) (lf 7852171301) (lf 712789) (lf 202317723713640))) (node (node (node (lf 4765048839) (lf 69827243532351) (lf 4765048839) (lf 4765048839)) (lf 15100797085) (lf 12819292319) (lf 1008927826794610844)) (node (node (lf 10403045515) (lf 3440913) (lf 10403045515) (lf 10403045515)) (lf 10920940888539839889416) (lf 40136939708425) (lf 7852564549)) (node (node (lf 113809185431687) (lf 3326259) (lf 113809185431687) (lf 113809185431687)) (lf 131403519221903) (lf 12322920488879339946054) (lf 68726792233005)) (node (node (lf 31337759301653) (lf 3490145) (lf 31337759301653) (lf 31337759301653)) (lf 7986470967) (lf 14832804037) (lf 16443547861))) (node (node (node (lf 40133852209159) (lf 9445881521099197104318) (lf 40133852209159) (lf 40133852209159)) (lf 29139809902597) (lf 2105529) (lf 52232641437727)) (node (node (lf 42332338626565) (lf 3473689) (lf 42332338626565) (lf 42332338626565)) (lf 32438747488267) (lf 7969930299079227113608) (lf 7986798631)) (node (node (lf 1224988445433233416) (lf 3293509) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 132503030849709) (lf 122609439694991) (lf 69826438291503)) (node (node (lf 14563877001) (lf 3408241) (lf 14563877001) (lf 14563877001)) (lf 1405154423445291048) (lf 16577667287) (lf 16577650871)))) (node (node (node (node (lf 872488965) (lf 69827243499579) (lf 872488965) (lf 872488965)) (node (lf 1279038238836817932) (lf 3277179) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 94905178124558541550600218) (lf 14564384921)) (node (node (lf 110510650499205) (lf 3227907) (lf 110510650499205) (lf 110510650499205)) (lf 30239724216359) (lf 1026937276696404100) (lf 193520556818520)) (node (node (lf 112710479093893) (lf 3326245) (lf 112710479093893) (lf 112710479093893)) (lf 59926403964941) (lf 128656552321162) (lf 7315742795)) (node (node (lf 46731190509573) (lf 3359055) (lf 46731190509573) (lf 46731190509573)) (lf 1532085) (lf 123709085556937) (lf 140203773255855))) (node (node (node (lf 11074183301) (lf 1711436586065756220) (lf 11074183301) (lf 11074183301)) (node (lf 10551816850382935736334) (lf 1277980) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 34638576082975) (lf 8255135771)) (node (node (lf 5033271307) (lf 3358983) (lf 5033271307) (lf 5033271307)) (lf 1035927981128999046) (lf 113812943986823) (lf 1892581)) (node (node (lf 43433863553039) (lf 3457325) (lf 43433863553039) (lf 43433863553039)) (lf 96768634421388) (lf 121510062301325) (lf 68726792478797)) (node (node (lf 47830433718279) (lf 3211609) (lf 47830433718279) (lf 47830433718279)) (lf 16443187381) (lf 1761493) (lf 140753663541456))) (node (node (node (lf 11208302727) (lf 14093884494345342271550) (lf 11208302727) (lf 11208302727)) (lf 1286297) (lf 17114325151) (lf 53332690034767)) (node (node (lf 13624369291) (lf 3178773) (lf 13624369291) (lf 13624369291)) (lf 92919941079177) (lf 57730333745221) (lf 16443547813)) (node (node (lf 96217938911371) (lf 3522871) (lf 96217938911371) (lf 96217938911371)) (lf 131404458746027) (lf 12322920488879339913230) (lf 62129856929871)) (node (node (lf 48932092846103) (lf 3195235) (lf 48932092846103) (lf 48932092846103)) (lf 93696104730989123407757334) (lf 16443416725) (lf 139104664330421))) (node (node (node (lf 40133315338245) (lf 17249067261) (lf 40133315338245) (lf 40133315338245)) (lf 10773132750418941878276) (lf 55530505183301) (lf 105785658223678075989245982)) (node (node (lf 24740957888517) (lf 3293467) (lf 24740957888517) (lf 24740957888517)) (lf 10994736881380318601226) (lf 972891882211803272) (lf 16040911015)) (node (node (lf 149534722326536) (lf 3293511) (lf 149534722326536) (lf 149534722326536)) (lf 11879702673) (lf 131405532684431) (lf 110621361574202983892762670)) (node (node (lf 32437673631771) (lf 3506545) (lf 32437673631771) (lf 32437673631771)) (lf 12416639129) (lf 16577650839) (lf 16577896665)))) (node (node (node (node (lf 4630618117) (lf 140204713140459) (lf 4630618117) (lf 4630618117)) (node (lf 10537361549) (lf 3416479) (lf 10537361549) (lf 10537361549)) (lf 16845856923) (lf 119311307448473)) (node (node (lf 110511187435657) (lf 3293443) (lf 110511187435657) (lf 110511187435657)) (lf 56627600613383) (lf 56630151028807) (lf 23623114840)) (node (node (lf 7526974222789667537028) (lf 3326247) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 11068532865973856059428) (lf 59928551710733) (lf 7449960491)) (node (node (lf 10182981059645553156100) (lf 3162451) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 4094107701) (lf 132505178579089) (lf 9372026984762097385646))) (node (node (node (lf 1006706695) (lf 139105067245789) (lf 1006706695) (lf 1006706695)) (node (lf 10551960982613777367054) (lf 1425454) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 69823216672815) (lf 123709890928797)) (node (node (lf 2885902347) (lf 3178761) (lf 2885902347) (lf 2885902347)) (lf 22542605918217) (lf 127008023109831) (lf 1876069)) (node (node (lf 43432789794823) (lf 3457327) (lf 43432789794823) (lf 43432789794823)) (lf 11142328850567594852390) (lf 936861435992506508) (lf 62129722662989)) (node (node (lf 10256777044238889312262) (lf 3473755) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1098979476296204436) (lf 5973385237) (lf 2007157))) (node (node (node (lf 13355835527) (lf 140204578889919) (lf 13355835527) (lf 13355835527)) (lf 1253521) (lf 105015642808479) (lf 69825498701911)) (node (node (lf 15944059559947) (lf 3211543) (lf 15944059559947) (lf 15944059559947)) (lf 792726454291169416) (lf 12101532535098123534344) (lf 7449944167)) (node (node (lf 113810124955783) (lf 3178813) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715651750) (lf 131405666967751) (lf 62129856897071)) (node (node (lf 10330428896601853558792) (lf 3342691) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819292327) (lf 5973401671) (lf 69826975162423))) (node (node (node (lf 40133852274697) (lf 2105597) (lf 40133852274697) (lf 40133852274697)) (lf 95119098552453) (lf 55531042086981) (lf 123710025097375)) (node (node (lf 81000834017446539126980612) (lf 3473693) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 102815948431499) (lf 43435877294091) (lf 1108016365720617126)) (node (node (lf 9731940489) (lf 3424585) (lf 9731940489) (lf 9731940489)) (lf 132503030833321) (lf 8781650092566125297806) (lf 140203907735783)) (node (node (lf 50031738740763) (lf 3277173) (lf 50031738740763) (lf 50031738740763)) (lf 12416622745) (lf 53332287348761) (lf 140753999134936))))) (node (node (node (node (node (lf 90119) (lf 140753864687800) (lf 90119) (lf 90119)) (node (lf 102265051635850) (lf 3277175) (lf 102265051635850) (lf 102265051635850)) (lf 4094124059) (lf 53332287234073)) (node (node (lf 92918464454791) (lf 2105585) (lf 92918464454791) (lf 92918464454791)) (lf 99517413499013) (lf 125907840344261) (lf 140202699514015)) (node (node (lf 112710479093899) (lf 3440927) (lf 112710479093899) (lf 112710479093899)) (lf 837765199746654346) (lf 50033081278475) (lf 62129454227497)) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (lf 16174686353) (lf 132505178595533) (lf 132507191861423))) (node (node (node (lf 9463472261) (lf 138555311341754) (lf 9463472261) (lf 9463472261)) (node (lf 34636696870935) (lf 3383707) (lf 34636696870935) (lf 34636696870935)) (lf 33538661785629) (lf 14564270233)) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 100617059377319) (lf 47834057990151) (lf 17248821469)) (node (node (lf 25839664226315) (lf 3162411) (lf 25839664226315) (lf 25839664226315)) (lf 97318390292645) (lf 1495254455082893324) (lf 16040943819)) (node (node (lf 954862087250813060) (lf 3342675) (lf 954862087250813060) (lf 954862087250813060)) (lf 4094074901) (lf 8855446076609906966672) (lf 1657386792662171752))) (node (node (node (lf 4764852231) (lf 2089087) (lf 4764852231) (lf 4764852231)) (node (lf 8191210140077751713934) (lf 1966192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12819325087) (lf 121510330736797)) (node (node (lf 10403029131) (lf 3244303) (lf 10403029131) (lf 10403029131)) (lf 57727112224777) (lf 1646665) (lf 7852630117)) (node (node (lf 96216999387275) (lf 3227955) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 61029271330891) (lf 68726792429645)) (node (node (lf 963870386017198214) (lf 3408225) (lf 963870386017198214) (lf 963870386017198214)) (lf 7986421815) (lf 14832836821) (lf 16980549861))) (node (node (node (lf 22541129293831) (lf 9445881521099734106334) (lf 22541129293831) (lf 22541129293831)) (lf 29140078370853) (lf 1564857) (lf 52232909873183)) (node (node (lf 42334217674763) (lf 3375385) (lf 42334217674763) (lf 42334217674763)) (lf 32438747504683) (lf 119310502109321) (lf 7449927751)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 131405532717255) (lf 69826438324271)) (node (node (lf 10268876937) (lf 3285391) (lf 10268876937) (lf 10268876937)) (lf 1515577) (lf 103367511432038939215052822) (lf 17114783927)))) (node (node (node (node (lf 1138823) (lf 69827377979451) (lf 1138823) (lf 1138823)) (node (lf 33537051025429) (lf 3162491) (lf 33537051025429) (lf 33537051025429)) (lf 8254906427) (lf 15101272279)) (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (lf 1026919682362613892) (lf 125908377247941) (lf 1144036915261587614)) (node (node (lf 112710479126669) (lf 3178789) (lf 112710479126669) (lf 112710479126669)) (lf 59926403964965) (lf 129206509478091) (lf 13282128667113555558440)) (node (node (lf 46730922074117) (lf 3457357) (lf 46730922074117) (lf 46730922074117)) (lf 483383) (lf 114912858284177) (lf 140203773452495))) (node (node (node (lf 10000375941) (lf 68727329366077) (lf 10000375941) (lf 10000375941)) (node (lf 52231030431771) (lf 3539327) (lf 52231030431771) (lf 52231030431771)) (lf 11658900734477227950124) (lf 6376087579)) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (lf 127005875314855) (lf 12027736550504854511622) (lf 876645)) (node (node (lf 43431850270727) (lf 3326251) (lf 43431850270727) (lf 43431850270727)) (lf 792728653582860428) (lf 121509793849485) (lf 68727060930667)) (node (node (lf 30238650343447) (lf 3359063) (lf 30238650343447) (lf 30238650343447)) (lf 7852171285) (lf 745557) (lf 202317723697256))) (node (node (node (lf 79187223900077411688054791) (lf 14093884496544902529118) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1302681) (lf 17114325175) (lf 1135030266232471708)) (node (node (lf 11476787339) (lf 3457297) (lf 11476787339) (lf 11476787339)) (lf 10920940896786378440712) (lf 57730333745223) (lf 7852564517)) (node (node (lf 96217938927759) (lf 3473717) (lf 96217938927759) (lf 96217938927759)) (lf 105015105904807) (lf 12322848423038629232654) (lf 110016824868412175078228012)) (node (node (lf 48929945346069) (lf 3514795) (lf 48929945346069) (lf 48929945346069)) (lf 3691307031) (lf 16443482325) (lf 16443547829))) (node (node (node (lf 40134925950983) (lf 9445881518900173848766) (lf 40134925950983) (lf 40134925950983)) (lf 55528894308389) (lf 140750240546992) (lf 69825364418591)) (node (node (lf 24740957921293) (lf 3522841) (lf 24740957921293) (lf 24740957921293)) (lf 58827026554891) (lf 936859236700815496) (lf 6912794663)) (node (node (lf 1224988445433233416) (lf 3342661) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 11879702697) (lf 131405532717199) (lf 61029808201775)) (node (node (lf 7969822186296669536392) (lf 3441009) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515703) (lf 14967038151) (lf 135805189939383)))) (node (node (node (node (lf 1409359877) (lf 67627146502203) (lf 1409359877) (lf 1409359877)) (node (lf 1279055281468424212) (lf 3309947) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 12819325099) (lf 123709622493385)) (node (node (lf 92919001325701) (lf 3252619) (lf 92919001325701) (lf 92919001325701)) (lf 25841275035655) (lf 1026937276964839556) (lf 193520556818520)) (node (node (lf 112711552835717) (lf 3211559) (lf 112711552835717) (lf 112711552835717)) (lf 59927477723173) (lf 128656686538890) (lf 7315742763)) (node (node (lf 46732801187861) (lf 3457359) (lf 46732801187861) (lf 46732801187861)) (lf 1532087) (lf 132505178579145) (lf 9372026984762366017742))) (node (node (node (lf 13221798021) (lf 1711436586065690684) (lf 13221798021) (lf 13221798021)) (node (lf 10551960965571011592206) (lf 1294366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 69823216705583) (lf 12765696389844702937114)) (node (node (lf 1812062219) (lf 3383707) (lf 1812062219) (lf 1812062219)) (lf 1035927981531652230) (lf 127008023060679) (lf 1925349)) (node (node (lf 25840603750411) (lf 3506477) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 121509793800333) (lf 68726792478765)) (node (node (lf 30238650327047) (lf 3293529) (lf 30238650327047) (lf 30238650327047)) (lf 12148056213) (lf 1753300) (lf 140753663541424))) (node (node (node (lf 13355786375) (lf 115457101795695841518534718) (lf 13355786375) (lf 13355786375)) (lf 15100780697) (lf 105015911243935) (lf 69825498701915)) (node (node (lf 13624500363) (lf 3277077) (lf 13624500363) (lf 13624500363)) (lf 101716705222821) (lf 12101532535098123534404) (lf 15369543845)) (node (node (lf 113810124955787) (lf 3178809) (lf 113810124955787) (lf 113810124955787)) (lf 131403384971407) (lf 114912858300615) (lf 62129856929839)) (node (node (lf 31337759285257) (lf 3228003) (lf 31337759285257) (lf 31337759285257)) (lf 12416639143) (lf 9003002018649834291348) (lf 1135041811574325428))) (node (node (node (lf 22541666164741) (lf 2105599) (lf 22541666164741) (lf 22541666164741)) (lf 10773348927599102173188) (lf 42336097181701) (lf 123710025162959)) (node (node (lf 42333143932933) (lf 3326235) (lf 42333143932933) (lf 42333143932933)) (lf 102816082665643) (lf 1663051) (lf 16577781959)) (node (node (lf 9731956877) (lf 3342663) (lf 9731956877) (lf 9731956877)) (lf 16174686383) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 50029859676187) (lf 3539313) (lf 50029859676187) (lf 50029859676187)) (lf 12416622761) (lf 9076798002144061472918) (lf 16577896633)))) (node (node (node (node (lf 2483200005) (lf 140204713140411) (lf 2483200005) (lf 2483200005)) (node (lf 14832345243) (lf 3473789) (lf 14832345243) (lf 14832345243)) (lf 1126004372998013082) (lf 14564368537)) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199943) (lf 43435608825863) (lf 15101321437)) (node (node (lf 7527046286980976582794) (lf 3408169) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 11068532857727317475340) (lf 59928551661581) (lf 8255266891)) (node (node (lf 99516339626117) (lf 3195219) (lf 99516339626117) (lf 99516339626117)) (lf 3825639461) (lf 132506252353737) (lf 9372022478413690945710))) (node (node (node (lf 1543577607) (lf 140754468946164) (lf 1543577607) (lf 1543577607)) (node (lf 10671579279) (lf 1638472) (lf 10671579279) (lf 10671579279)) (lf 69823216672799) (lf 139103322218701)) (node (node (lf 5033385995) (lf 3358987) (lf 5033385995) (lf 5033385995)) (lf 57727112241189) (lf 118211393151111) (lf 7315726437)) (node (node (lf 43433863536647) (lf 3506479) (lf 43433863536647) (lf 43433863536647)) (lf 11142328842320922066958) (lf 990906280989769868) (lf 62129722662957)) (node (node (lf 10256777044239291965446) (lf 3211615) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1499191) (lf 7852433477) (lf 68727329300565))) (node (node (node (lf 11208417415) (lf 140204578824415) (lf 11208417415) (lf 11208417415)) (lf 1843353) (lf 140200551833775) (lf 53332690001951)) (node (node (lf 24740152582155) (lf 3227927) (lf 24740152582155) (lf 24740152582155)) (lf 828755251310133384) (lf 12101532535098123517960) (lf 7986815079)) (node (node (lf 113811198697607) (lf 3244349) (lf 113811198697607) (lf 113811198697607)) (lf 8781442908838841073806) (lf 114912858267791) (lf 69826572574799)) (node (node (lf 10330573011789929414664) (lf 3178857) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16577454263) (lf 5973401623) (lf 1684415537855905878))) (node (node (node (lf 40134926016521) (lf 141304224686305) (lf 40134926016521) (lf 40134926016521)) (lf 125905692598437) (lf 46734412128261) (lf 140202833862815)) (node (node (lf 81000834017453136196747268) (lf 3490077) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 129205167038635) (lf 58829979623499) (lf 62129454243913)) (node (node (lf 11879456909) (lf 3457353) (lf 11879456909) (lf 11879456909)) (lf 11879686289) (lf 8781650092566125265038) (lf 132507192058063)) (node (node (lf 10404369013426366930954) (lf 3309941) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1515689) (lf 48934106505241) (lf 140753999134904))))) (node (node (node (node (node (lf 141837671120900) (lf 2056315) (lf 141837671120900) (lf 141837671120900)) (node (lf 102265185853578) (lf 3309943) (lf 102265185853578) (lf 102265185853578)) (lf 8254890043) (lf 12691792317210438565960)) (node (node (lf 110510650499207) (lf 2105569) (lf 110510650499207) (lf 110510650499207)) (lf 125906229502117) (lf 112713432342661) (lf 1008928926440472734)) (node (node (lf 112711552835723) (lf 3473695) (lf 112711552835723) (lf 112711552835723)) (lf 1053944578930204810) (lf 12175328513094859710474) (lf 57731139051561)) (node (node (lf 15944596496389) (lf 3342667) (lf 15944596496389) (lf 15944596496389)) (lf 8855234388183685070992) (lf 114912858316945) (lf 140203773485263))) (node (node (node (lf 10000343173) (lf 139654822969530) (lf 10000343173) (lf 10000343173)) (node (lf 52228882915351) (lf 3408255) (lf 52228882915351) (lf 52228882915351)) (lf 68723570810925) (lf 8265118743802991411352)) (node (node (lf 7379454317793767399558) (lf 3424517) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 96218610196615) (lf 56630151012359) (lf 15101272273)) (node (node (lf 43431850270731) (lf 3244331) (lf 43431850270731) (lf 43431850270731)) (lf 95119232770189) (lf 1495254455082844172) (lf 16040943787)) (node (node (lf 954862087519248516) (lf 3391829) (lf 954862087519248516) (lf 954862087519248516)) (lf 7852236853) (lf 8855446076609906933904) (lf 1657386792662171752))) (node (node (node (lf 2617434119) (lf 69827243663455) (lf 2617434119) (lf 2617434119)) (node (lf 10671595673) (lf 2064508) (lf 10671595673) (lf 10671595673)) (lf 17114325179) (lf 139103053717661)) (node (node (lf 11476770955) (lf 3375377) (lf 11476770955) (lf 11476770955)) (lf 57728185999369) (lf 48933166964805) (lf 7315693637)) (node (node (lf 113809185431691) (lf 3277107) (lf 113809185431691) (lf 113809185431691)) (lf 97318524477583) (lf 52232104534031) (lf 68726792429613)) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (lf 4228309031) (lf 14564368581) (lf 16980549845))) (node (node (node (lf 40133315338247) (lf 9445881521099734106302) (lf 40133315338247) (lf 40133315338247)) (lf 24741763391493) (lf 2105535) (lf 69825364451359)) (node (node (lf 15944059559941) (lf 3408153) (lf 15944059559941) (lf 15944059559941)) (lf 25841543503883) (lf 119311039013001) (lf 7449927719)) (node (node (lf 9346855575561) (lf 3178821) (lf 9346855575561) (lf 9346855575561)) (lf 11879702701) (lf 113813078204559) (lf 61030076637231)) (node (node (lf 12416393365) (lf 3342703) (lf 12416393365) (lf 12416393365)) (lf 31339772715033) (lf 14967054551) (lf 16577781975)))) (node (node (node (node (lf 9262121092) (lf 68727731871803) (lf 9262121092) (lf 9262121092)) (node (lf 33537051025421) (lf 3187075) (lf 33537051025421) (lf 33537051025421)) (lf 3959775259) (lf 14564384969)) (node (node (lf 84122371432581) (lf 3195139) (lf 84122371432581) (lf 84122371432581)) (lf 1026919682631049348) (lf 117111747289221) (lf 1843297)) (node (node (lf 112711552868493) (lf 3260709) (lf 112711552868493) (lf 112711552868493)) (lf 33538124898317) (lf 113813212455051) (lf 1925227)) (node (node (lf 46732801155093) (lf 3490125) (lf 46732801155093) (lf 46732801155093)) (lf 168229171806260) (lf 132506252353743) (lf 140203773452463))) (node (node (node (lf 11074117765) (lf 1711436586065756268) (lf 11074117765) (lf 11074117765)) (node (lf 34636696838159) (lf 1179664) (lf 34636696838159) (lf 34636696838159)) (lf 11658900734477227950108) (lf 8255135819)) (node (node (lf 1812045835) (lf 3522821) (lf 1812045835) (lf 1812045835)) (lf 127005875364007) (lf 118211393167559) (lf 876647)) (node (node (lf 25840603766799) (lf 3375405) (lf 25840603766799) (lf 25840603766799)) (lf 96768634470540) (lf 121510062301381) (lf 62129722712141)) (node (node (lf 47830836387863) (lf 3490135) (lf 47830836387863) (lf 47830836387863)) (lf 93091568025198314593222676) (lf 745559) (lf 141303419363505))) (node (node (node (lf 9597689991) (lf 14093884496544902398014) (lf 9597689991) (lf 9597689991)) (lf 1302673) (lf 12819226783) (lf 1135028616360984732)) (node (node (lf 13624270987) (lf 3490065) (lf 13624270987) (lf 13624270987)) (lf 10920940896786378424328) (lf 48933166964745) (lf 6778560549)) (node (node (lf 113810124972175) (lf 3473719) (lf 113810124972175) (lf 113810124972175)) (lf 96218744414351) (lf 12322920480632667160590) (lf 1957999)) (node (node (lf 31337759301641) (lf 3539297) (lf 31337759301641) (lf 31337759301641)) (lf 7986405415) (lf 14832803989) (lf 16443416757))) (node (node (node (lf 13745036271621) (lf 17249067261) (lf 13745036271621) (lf 13745036271621)) (lf 55528088969221) (lf 1613893) (lf 69825364353055)) (node (node (lf 42333143965709) (lf 3244315) (lf 42333143965709) (lf 42333143965709)) (lf 10994736874783114616842) (lf 972888033719779464) (lf 16577847527)) (node (node (lf 149534722342924) (lf 3211591) (lf 149534722342924) (lf 149534722342924)) (lf 97318524493969) (lf 131406606491847) (lf 69826438094895)) (node (node (lf 1269787) (lf 3457393) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 16577716439) (lf 1144050110474928310)))) (node (node (node (node (lf 4630585349) (lf 13946297033705294348346) (lf 4630585349) (lf 4630585349)) (node (lf 1279055281468424204) (lf 3342715) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 12550758555) (lf 15101272277)) (node (node (lf 110511187370117) (lf 3260675) (lf 110511187370117) (lf 110511187370117)) (lf 56628003282983) (lf 1630279) (lf 23623114846)) (node (node (lf 112711552966797) (lf 3260711) (lf 112711552966797) (lf 112711552966797)) (lf 59927477723149) (lf 1679437) (lf 8255299691)) (node (node (lf 46732801122309) (lf 3490127) (lf 46732801122309) (lf 46732801122309)) (lf 12483739828) (lf 114912724066449) (lf 9372026984762366017710))) (node (node (node (lf 7231862348606289805445) (lf 14020088513050675347516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10551960982613777399830) (lf 1376296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 69823216705567) (lf 123709890928845)) (node (node (lf 2885804043) (lf 3424519) (lf 2885804043) (lf 2885804043)) (lf 1384489) (lf 118210990497927) (lf 1925351)) (node (node (lf 43432789794827) (lf 3522861) (lf 43432789794827) (lf 43432789794827)) (lf 61027123585067) (lf 990906280989769924) (lf 59930564993069)) (node (node (lf 47830836371463) (lf 3359067) (lf 47830836371463) (lf 47830836371463)) (lf 16443154597) (lf 1744981) (lf 1153054011731607728))) (node (node (node (lf 10134610055) (lf 140204578889967) (lf 10134610055) (lf 10134610055)) (lf 1286289) (lf 140200551866543) (lf 53332690034719)) (node (node (lf 7453250302387237781643) (lf 3293461) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 6789194545579406164104) (lf 12101460469257547055112) (lf 134155788124324)) (node (node (lf 113811198697611) (lf 3473723) (lf 113811198697611) (lf 113811198697611)) (lf 131404458746023) (lf 122609573945547) (lf 69826572574823)) (node (node (lf 48929945329673) (lf 3260771) (lf 48929945329673) (lf 48929945329673)) (lf 12416639127) (lf 1761367) (lf 2023543))) (node (node (node (lf 40133852209157) (lf 17249067249) (lf 40133852209157) (lf 40133852209157)) (lf 10773348927599370608644) (lf 55531042054213) (lf 140202833862871)) (node (node (lf 42334217674757) (lf 3375389) (lf 42334217674757) (lf 42334217674757)) (lf 96218878664843) (lf 50033081294923) (lf 16577781927)) (node (node (lf 9731956873) (lf 3375433) (lf 9731956873) (lf 9731956873)) (lf 11879686313) (lf 8191291231262545068174) (lf 132507192090831)) (node (node (lf 32437673615371) (lf 3178869) (lf 32437673615371) (lf 32437673615371)) (lf 1515701) (lf 1777753) (lf 16577667257)))) (node (node (node (node (lf 4630683653) (lf 139105067163835) (lf 4630683653) (lf 4630683653)) (node (lf 990878240020267148) (lf 3506557) (lf 990878240020267148) (lf 990878240020267148)) (lf 33539064438813) (lf 15101272265)) (node (node (lf 110512261243017) (lf 3326211) (lf 110512261243017) (lf 110512261243017)) (lf 56628003266567) (lf 56630687899719) (lf 15101321425)) (node (node (lf 7527046286980775231620) (lf 3424553) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 11068532865973856059404) (lf 1495254455082893380) (lf 8255266859)) (node (node (lf 117110136348821) (lf 3227987) (lf 117110136348821) (lf 117110136348821)) (lf 3825639445) (lf 132505178546321) (lf 1974385))) (node (node (node (lf 2617319431) (lf 1153060609606975708) (lf 2617319431) (lf 2617319431)) (node (lf 14966579355) (lf 1671244) (lf 14966579355) (lf 14966579355)) (lf 69823216607263) (lf 123709890863261)) (node (node (lf 5033517067) (lf 3178765) (lf 5033517067) (lf 5033517067)) (lf 57728185999399) (lf 127007486173319) (lf 7852597349)) (node (node (lf 43433863667727) (lf 3522863) (lf 43433863667727) (lf 43433863667727)) (lf 11142328850567594852366) (lf 990904631520952460) (lf 68727060930637)) (node (node (lf 118207768879239) (lf 3244383) (lf 118207768879239) (lf 118207768879239)) (lf 4228325431) (lf 5704818709) (lf 64328208916533))) (node (node (node (lf 13356032135) (lf 140204310388959) (lf 13356032135) (lf 13356032135)) (lf 1843345) (lf 140200551833759) (lf 69825498701903)) (node (node (lf 42332338626571) (lf 3277079) (lf 42332338626571) (lf 42332338626571)) (lf 828759099802173576) (lf 119310502125765) (lf 7047274567)) (node (node (lf 113811198828687) (lf 3277117) (lf 113811198828687) (lf 113811198828687)) (lf 8781505959783715651726) (lf 131406606508239) (lf 69826572574767)) (node (node (lf 10330573028832560988180) (lf 3211625) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16577388711) (lf 6376054855) (lf 1684411688424226870))) (node (node (node (lf 40134926082057) (lf 17249050865) (lf 40134926082057) (lf 40134926082057)) (lf 99517145063557) (lf 11953940565910847266820) (lf 140202699579599)) (node (node (lf 95117487743115) (lf 3522845) (lf 95117487743115) (lf 95117487743115)) (lf 129204227498123) (lf 50032947060747) (lf 62129454243881)) (node (node (lf 14026940557) (lf 3162443) (lf 14026940557) (lf 14026940557)) (lf 16174686381) (lf 8781650092016033906830) (lf 132507192058031)) (node (node (lf 10404369013426501148682) (lf 3342709) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1515673) (lf 53332287332425) (lf 1153056760913395896))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27a2105c20b146609640eb4aaf8c2e0fb45574a5394a6290257fca490fc6200a57ec171067e2bee56288c695eb1ee452248f3938223ca577c13102e12bb62ce8a3c95bf28944804add916a231a54fc279111929ee50087de94db1f2441e489595de16c2449ca37054a28ea3dbc6931386271c45a88a9120223a456d47818d7e1f0a205c74f0f0215445204405852a0ce2114c893000d075e57a8a43041628cc05781ef0032061406c8253049228c451a8405043e192451f80f11472075c34d89c3116a2404114840b14da018c03c81c9000e28dc4498377112a23bc0fe8657047610c443d87b694db2b64521499b915623340b8488d88a21ede1fe846c88a3111c2268396881708a41058a3314862bd40eb869b138e22a44748249146a094c51880af0032088c0b381e1073e2b72114c20b1466061406c81ef080a087c5218af503ae1a6c4e488ab119a270c45a89390c9228fc0788a39049228d41298a31015e00641c68403081e102c114866304562924439817100c601e40038a37111e0fe41bb889108da24542288a3b067e29b419c477f946e09e41994229841628cc1248a350816290c57a81d70d36272445588cd138622d44808253146208a411d81c902e108a62058411071a0e2c1058a33030a03640f78405043e290c57a81d70d36271c454897b11d2270c45a8a230c9228fc0788a390c8e16d42eb8249146a094c51880af003204a409782230262059c0038a3b148207844cd888f06ce0f94446889111a625bc500819b0b7e07ec51e8229148a2a7c524887308a211b2114c36710fe162c3c287b683f7137426b86df0959075e57a8405041628cc0c280d903de087c3248a3f01e228e432385b51486092451a8253146202bc00c81d703f61dfc1c482290cae2bc2114c6971386272445a88ab144623340b8887b0bae04a409781310452001c51d8a41111e224c1b38891112a280447781fd0c662b7c5228a9f14921f8c2288a7a95bf1e143da477f8032082c5218a3304a628c41248a3503f62bd40578adc83f718041c581fb03361dfc56f4a19800e07f45768892880b082c5198249146a094c5188af5148602bc00c8a19080a0e9456e477d8eee1df435c4add93362234469819b0b5a18040fe869b11de272444a88ab1126233457e4ad795ae1a6250cca47041628cc1248a3504a628c457a8a43015e006450c48f5914223d256dc1ad04760efc0f04a19933622344698a190d2e1a6c32b860115be066c4cf838b15f528664cd888d11a627144e389c9114a22a44558a1911d2233456d8add0712066c2d681fd11de22544498afd800e018c09481709337222c4cd800700c604a40b888cd1156272434b869b0cae2b7a56ecadb15fa0eb4419863303fa23bc44a8893133e001c56f806315b92bf61c7819b128a16b457dc89511de07f256dc38b15b52be6501899e92ef264c512897695ef17b437d4ac78ef62b1a57ac20b04af28cc12b8a2e95e728e451b827b06652bc656f81fd15df267c576ca0311dd29ee33f8a7a941b283c5064aeb8f061ed24a0c941071d167e51e859f0f712ba6530883895bb05c40948223000e07844458897073e223444c88d3128e2b72573c8d51213299400348ad915a2422572c1b504752b8e2d8877f91a6283c4cd47798efe1de435c409f813e28da570c4110d892b7e2fd86010b6117ae3fe85eb10092b761c78adb833610442e0883295b31a6c56bc17115ab2724569c9f111992b461668acf91d624864f8892095772aec34d4a77911a266c2d849cb939629dc41a4acd8e862b2e3d48ac995521a5a563c7750d712b165128938958702440074ac191de2afe5018944957b1a5c55dcaa90f592ae64f889ee956f29043c08a44956b27344e54ab38c6607f2558ca0b11d121a633b886910da1c8c41249239162248a557c7eb10052ab65128a229557286c50c4093812628f2554c9ef154f27c44e44aa590d22922530ca611431023e047800e9547213c42886e30fbd2a8616184dc8d8b20cc41a86c50f852a7e428884f0eae1f7a54ec7090f592a6e24384f286530ca451c4a998392073426e445d8f8e1f243e285b5072e1e2433b87e308ba21b2548c83f0f922a5422bc457152118e631c85b4952f19dc3f18868952b1f1454a87890fc6219a432c8650f121f143fd4a958f8e16d230bc60d0c2d2a4e432886d103a2a4622e8396951f1f144214a8d830e062c5334a8b88ea11c4533c00714ce16c230bc6170b6905260a48145001d0bae1758135067d2a261bd87b88f1f1fd417047898f121e3c35c4a8791f624ce4f88932897313cc2788485090e1ae425c800e8c2b164c30a84f309e21aa424185ed0b692a162288a3a95071a4c2938a81938a29fe50d898a94fb05440c14a7b8f2621b253cc8fd14ef273450f4a758f6e2912539c6610d2529c64ec86b094df0b9419f4a6d8dce0a82535c6c50d9a0c8a534c007113a226a533c9a114cb279444b4a6390ca2922530ca1b1389297e4e28a5d943623e252dc69914b3240451289c294af201440187c90fd20e5a1fcc3f907e20e5a30ac60b0c2a16d252ac61f0c4628f4518807f03c50cb607f82f70659294e286853c855328dc1548a3a94a316042438575149f143c00742dd85ba28da2aac53f0aaa1502526ca37147209f419940cf8aea15f40678512949715f42bf85870a25) (ReplayFast.packedGroup 6 0x28fc51785871481160e51f8a430b062902083ca3f020e28e2080ca3f020228ba085ca3f021628ba2cbca3d145e165c51f4595948a28f42ca8a3e8b3328fc52285991485166e5228a2f0b3628fa30bc617148514be2978a3e8c931924519452d8a5a28fa29ac535147d191e5238647146519065198a470c82290a31cca470c72290a322ca3f0c8a28ca321ca3f0c86291a31bca3f0c6e290a299c533147d18f651f8a430c7a291a325c2090a2e1a3c325464d8d1e20a4326463f947e28cc31f8a428d4b1a94521467f949219fc5204675948219d45214677949219dc521468394921a0c51a45578aae290234ec69d14851a1e34782210a861a1a344c68f108a08843444681946a1a045204685948229243428a34847f08fc51a4243848628d233eca43149219f451a467b948619ec51a46a98d52290a196ca3b145e0cb451c47b38f6629123dac7b51489193e41482090a2e193a1baca3b06ea29121b9ca2f06e628ea128ca3504a2290a43ac87514910e0e5228383146d0e165228385145d097e517825f14851e2e3c587910d7121be43787c910092eee406838e8c93291c3248a3e9773198c34c4bb782e605bc03c812f06d92ed60b9816f00f204cc1b6ca3706da28ea310c62114612ece03d817290d7206c3c3886a90db21b433f85b490db15f443685f10b692ec61d48198975f187c3118a3d00f628c25d6c13102dd2eae0998b6295bb2b742a94ba987ee0fb41cb4ba582462e925d3c42b06652e9606d81f102d203044638a25117924fe14b829513b115de2878576916322c449f4ba3826219bc11d4ba1895e15da5cfc16f173b27cc467c9cd119d2e6e10b821501ce036c0c483e096eb030c5ba494b8c6e16d2480c217042610a40c588e992960e3a45ac12f087e2bf2443c887148522a617a844306b5075e4e189c7116a22a448088e9046a075c0ee4b99809e0334007469f85be0b64014828e8d17090c34f868a972f0c7c19182e505d209941348b34972b120c24285b50d7217bc37d4b93963205ca5c8c02502352de65bc8a3a91db22c44764b8f83e607c41f04b85835e2e124d0c9a10b61220e1d8828c813f027c51840a79106029a5c4c8d102e52e1e0fa82169707002c5c34ac1931a27c450e4a899012202c59948a5871e2b040ff459d8b1e2a22053c617014e0dec3da80a70b3a16861fe8b828b3b2e243a78599147e096451985a1145e03bc2c78a41014e167451e85b700c22b1c5248779147604cc0b588c9114a262c12883fd100a1f1c51a8a4712362e363a28b8b88e6149a5c4ca89014d2e1e00680a28b3b0dec2ce4b858b6226844f281ab112e001a4bbc55312ee136a5bdc1f503e22a2a4bcca7f12f1222e2a88b7b0aa520fe41f8a468f73013c0b145418a8228fa053c88b04ba0dfc053859d8b3a1ee25c1c7cb10090d861b08a3a911706042d087b888b7222c003445581de05ca1fdca3b08aa116a1f9c3f307f60e5a468c8b111a12e0604c808d001d0d761ae8a3a86c70d8c51d4b17847608e40d58a1893af06b40d583e0913322644eb40a9962e08e2053c0a90012029a5bfc1bd0b62236c508899c93b31ac44ec8006923704c43378992913b0edc146489b913a135c44d8475000d2286450891a96fb0e3c0de89431422236a4c9c16b118e22d44c985530aa2126c5bdc49916e5219e1718419067e1d3c4334b7985ea0d625bbc55115bb05b456e899286d70dac5224b75804a003a04ac089012a003a5b9c4f709f22cce2d886b1166626825b8c67d10d52dbe3b087a696db21ac5244b6b81b203c4199c33314712da637686e109b52d9e3a58427064510ee149843b06812d9638382ce96c70b9421a833e96c30b9c19f49d793ae1ac24eac9d50d6119ee33d8a4096bf12642a94b5d89ee13ec5454b5b8f521eb441c88350db61c5c35f8a6496b3190c2da40978116025c00748d7913a235a5abc4ad000e25bc508888e96ab0e5c5a6cb4d148d2cee2c08b3a96a7291c3e3884296a301f40b84aeb826628ec1b58aea9297252c2d888a113492d3e4a3838e969b1f244214b4b86e22baa5a4cb1704652d1e58b8170968b1c2426e4a4f8a8214f40158a4e94fb291c53e8a48968725ec46548ab915623325a0c86d14910f861f0838e94fb200c40287e50f920e5a1b7c36f14f92cfe3e48b3d84f20eea59dc53d16632cc4287850d0c1e12e2100c20108392ce63c58a3a921722c4485489f800e228444f4b3789ae136c36084808f1b1e3452448ab9156272434d4891912225ba22dc45b072d2cd61c786b1128e2cce4f289d69663143c28684b90c3216d2584c8ab12f929963e186b1161227da1f0c00714ca251a1afc35f147507161f081c4965f1d843d54b2d90ce29224ecc89b13822762529ca53147d2cae2f585b4965318743e38804932b27c44ca4b27938e25ee505897a854b0d941b0835f054a0bd41cb464d84121932592c067164704b40b845858b0a29023f1c7e314912c8632f8852963f019c26d804502e12c763558772963705c458ccad50d2d2b9e5738198962f2b7c4634b15871e22844a54ae395c60662589c9c3162328944c948bf800e22fc507888a961f1a6c586caa90f512c2e554869a93df22ac4f787ac85f30be451d4b09941e2742583c57714812c162e285cd1009023e041808e958702145614b0385c6035a580c939144a)) (q (ReplayFast.packedGroup 6 0x22451b40839462020c517434b869628ea2b3c567148115c62b88a40828b28ec0a28a2e829729040a58a2e828f29040a38a2e82bb29040ae8a3a82af28ec0ab8a4082a728ec0a98a3482b328ec0ac8a3482b729040ad8a34847b08f451a4155946a05545204241848228d20a6ca3514760534517463b948618ec51947c78f8e291a30dca3d0c3628c230ec61d146119e65218a490cf22902257ca41095e28f2286ca410a1a28fa2b2c5651481158e2b18a408ad315a4520456b8ad629022b6c56d148115662ac8a408aab29042aa8a3e896728f42598a40897b12f45204151948228ec0a88a2e91132adc5244785948229143c28a3a82bf290451d815f1469053e5208a2f029e28d23c1ca4914761e0c522417982f228ba1bbca3906ee28da1b5ca3906d628ea1b8ca3b148a0dc451b47af8f5e29121c0ca2f070228da1bdca39148a0dec51b453d8a7a28fa29bc537147d14e629c8a3e8c2b28fc52186151479188651e8621148507a60f48a308c2328c43088a3c8c27184c518460b9486182c51e44e789ce28f2272c4e51479188e52186231461186630c8a3c89bf137c51e461f947a187c52146278d1e071c2628626822f28cc51f8117147104365198a3f021a28ba193c3271471040e51c8103146503fe51c80ff145d05f60be8a2e820b28fc0828a328abb157452047b18f6229122c6ca3d145e16345204589948629042c48a3c89c7138c51e455f8abe29022b0c5611481160651f8a3d0b0229022c9ca3f1486164c51e479f94862bb4522458b948a28f42c58a408b0b29142c28a3e8b1f2914521858f148116465228a2f0b2229022d2c68f02ca145c2a1879f0b49092651a82491465093e51a824f145d093651a824d1461092e51a8a330496290a123ca33146a091c51846a18d42290a10ec21d1465096651982591485094e51982531461096e517825b14610976518825d14851a9e3538a4283cf079c51841e583ca28c20bdc17b145d05d60ba8a2e8437086c5194255946628c412a8a4282ff05fc51746a38d46290a442c885148921ee43d8a4690e729244398a4690e329145248871148d21fe522887f148d21de5228877149121f65228a4310fa291a440ca471102290a43cca43111229123f7ca4310f22922145c2b706160a2a147c30b051d046e104851702ca046a0a4ca3b029228ba08ec2090616145c0b2811c84c3082434781c70442059413047958a861e7c42287948f3721143f744c1898a1302261c54309850cd619a8543108a1e7c3cd4797866a1e7c42287968f1329243c48a3a8fab20a43ea45798af229021adc35b147512e651e84b9147d033e28b80cf148120964148824904720a442288228f3b0cd42a188450f391e6619a8543108a1e7c3cc4a4b945e292c5204827908a209a54bca49152e290a102c2090409080e104822104052a4e5238a49152628ea432ca4914762194523421f843e28ca181c30314750c1e185830685fb0bf451c42f985f228e21aac35514750c961928a3886a70d4c51d4345868a28ea17fc2ff14710bde51c82f714750c061808a3a85f70bec51c4305866a0c2c1824309866a0c2241ec83d148d0d5e1ab8a3a869f0d3c51d435186a228ea1a6c34d14750b461688a3685a70b4c51b42a794760a9c51b42b3856e0aca1a3c34714750ac61588a3a86930d2451d42b5866a0ad2157c2af14750ab61568a3685570aac51b4463866a088442284628387071c11081c28347071c10481a288af292422b8a3a85eb28ec17a8a38889b11345244447888e2922221c443147511262248a3a88c3292451a84611475116652484591469114e51a845314912a165428a48889f28d42278a3a8897112c51a4445888a28d22bac575148115f62be8a408aff15fc5204491892228fa242ca3f090a28f2528ca3f1482294451e448d891a28fa241ca3f090628f2247c48f147d14c62988a3e8913122451e4487947e121c51e448b891628f2170c2e1146d07b60f68a3089df13bc51e4a5794ae291a276c4ed147913ce2798a3c89e313c451e44e989d228f2548ca4914762a44523432b865628e2198c3311471210e4218a4690832104523432f865e28e2547ca8f148d02960e384c5056e02922d3c68f02ca150c3cf84c50b4d168e34781650a2e13142a185a28b531a3c3cf84c50a2e05942d444e189c228f2046ca3d011a28da04eca3d145e027451b41eb83d628c204dca3d145e026c5184093812628ba04cca3d013228da0bbc177145d027e04f8a3c812328dc0488a2e810b28bc0428a368303060451740a1856e071c0b280a0814705940e384c501450e1e19a879f02ca0adc1858386851b0adc1464a5594aa290a294c529147d14ae2958a3e8a23144452045138a2e144a28ac5430a29143e51f850f1481047e18582090a2e047a08cc2090616059408c41638a860594110816282c30cd4110816502c109161228a348af715ec52044958a2e12520d3c209034d06960e381a4834308240e381a089271314249460f8c1e28f2306c60d148507060e08a34822328e40888a32821f28fc517810f14710de651c8a3706f228ba1b2ca3b14720d9451b437f94720dfc522437d945e0df451c436794720d9c51d41159472045451f4109945e042451c4369947228bc1b48a3a8d1b150c42282210d19060e0c18a2e822728fc0898a328b0f) (ReplayFast.packedGroup 6 0x315631886290469314e2108c5185ca0c7a5b3c26516cd25264a4838e989f13a42798055098531363148661186a142c23e8c4b913e261a624cb19188927c633189f0988f12bc2744c4581e205ca621c13315ad31062ca8c3693e304bc56b498b8312062c3e1497d938a272450d89f1131625f426d849b0932227261fc3e705992506507894088b7283c22d4c3d88a62d0261dc681187321bc2da8c37890613a261ac6610cba30ce2858af98b622be44c04c319712273a617c12f02dd2e561a082e91729112e222844a957f0e3c55f895c985b149434984f50ca215d2225c44b072d30962748c2509e130ae292852716e609a4614c6c1059d309e2e2864a984b00ac24a4c238cc610fc097823898432cb460fc7c908a130762ca8af4923f282c48f4c1b89e213cc37886d50d71306636a8492927727c449d4c178aa2305627a853c899f133c34c4c1390ee290a02bc05703d930464388a4287df018403d83ef05bd303e1fe846c981b045c19743e3854e0bd41a983f905b209e413e839707c61ae2605c3b70da60a3a604c44308920e5a603c68b05b53016542836098070d741b08415060d30061fe82e097ff1cac20c830897fb0be41974beb97fa09ec5f5800e97fb0ccc088c1030222003a5fdc2a717ed2fe617a832707f20b5a5fbc3f905bd2fae0818bea96eb013c5ba4bf586161b4c16c496192c625825f9c5d109252fc61fc844908d92fbe1fe82de97db041c5f5c2f7065d2bce08a8af2856f1b4c15b4be98bea16d217fc2ab055a003c17f86b8973322143da49d786b62e641b043e38dde0b7c02883e291f304c42a848cd82d223244668a1b13e223e44838219042e08ec0c4818703e2275a5f3c62509e12f9637982b297c705cc5f0cb9d0f552f7e1fb87c910f620125eec20504892f6e2598bd990de13c25ebc86f09712f563a286cb10712f4e43b8af497a312dc2da4bcf896615e25e6c3f905c12f2e405883497931a142be4bc785c60d7a5e2c6850af52f0e439883c9783181434d4bbf8a1a12fe25f86b8977b27145d7ca1b12612e8636a84f2972b0b9c49f41138226003a5c8c50d0ae92a9e4668aa70d312dc643f8b70970704840af8b818cbe2c6a5bcc27905b12dc61c883930f920fe42f587fd16e21e6c37787b496e31f241c983f90ffa1ed442b883c96b304cc0b74a4784f2291a5a5c2e1167f014c15a4b3d8c8e16d259dc58b15e90ece1d983b705b12b1e328865f0cc6053c2bd4a498a1a15e2523c2f9065529164e788b1068129061c883930f9221fc1fc87fd14820b842f586f705021e6c521ca350f69290616d83b105bd28fe3bc87b4947b1e0c3da489d8a4e11c444e4a3b8e5e1e8c38c8524931b27c44c64a39904e20f24a1ca1112860e3a51bc69b14be0862518c28105c12276293852508e62dca441c6ef0f3521be30786190b69174e28b87b287730ee42e981a48f1729043c58a3a90db291c4378a4890d72904523886b14912116524886d14811df65d78a428aef28fc2bb8a40856f0adc44e468f856e220a053ca451472029c52141d78d1e075a3bcca450ef228ea1f9c3f3146116862d08a368d1728f45c08a368a8729045d08a3c8a2f29043be8a44898b28fc5ca8a3c8413150c422868a82cb08240b285171721071e0e38165098a2e0a51aca49158e29121fdc3fb14692ce651b8b3d147108061008a34915328ec4548a3892972de451c459d948a28e451b8a410b3a290a34fca3514862dc45244097947a025c518430b86161a7c51b40959462025451b486790ce29223dcca3f1296290a110c1650442150c3dc477f8efe28e2557caaf14850a9651c8a3b054a28da575ca37148e2cfc51c4ac3948a29245758a38949f29045278a3e945f28bc5618a36811f28bc0478a30966328fc51e8b3b14812ca65238b2914612bb651f8a3d166229020e2c1c703890dbe5208a37145e0dbc51d4ab7948a28ec5248b4b146d167e522859f145d29b65368a46953f28fc5ac8a469537292451b8a9f147121a651f8a9b147911462288a489053292441488691485102e524840b14892236524888d146d1e363c68a408f2329043c88a3a8ef729143bd8a4894672ce4520478794821e1c524477794821ddc522477594921dd452248219042292240fc81f148d217642e8a489037291c40d8a48833b0674519419f833e28ca42bc8571491216642c8a4890bf217c524486190c2292242dc85b14911f863f08a488f1f1e3c51b47d18fa2291a3e2c7c5148d20ee41d8a4686b30d6451d47e58fca29223e4c7c9148d1f4e3e98a46840f088410343ef946e0fbc51845738ae629022b7c56f1481156e2ad8a40896b12d451e44b1947a12c452044bb8976290254aca49148e2a5451d4793948228ec3c98a4888bb292451d8a4308ba291a431c86314912076524881d148d117e524845f14690fc61f88a36880328dc2008a3087ff0ffc5184625947a18945184289851228e213eca3904fa28da141c283146d0a1e1438a3885030a0451b4285850a28e216ac2d5146d13ae2758a3c85b30b6451b42db85b628da16bc2d7146d09e651b8279147109ee51c827b146d0b7e16f8a3684ff09fc51b43f587ea28da1fcc3f9146d0ff61fe8a368a7714ec51f453f8a7e28fa25bc4b7147906fe0df8a30897f12fc5204087947a021c517408b947a022c51840899462))) (q (q (ReplayFast.packedGroup 6 0x129c1144cf18bee18141ff880499df2a143c4835e99db1f944014ceb8906187c2da86770d510f8e1b083e306b12f462788bd1001d32ce0278cb299d30d641af86f30f292d160308087010a18145a24ce78c7a160c6654ce5927a0cf2671c75b0eaa29c2670c81d1081337e2c084850a6d3376004800d023104060858101001d0ebe132818907d20ebc49082ce8f0f1e343c386b899b7268c66cca070fbd008e0c382670045335e11c823b03e207cc0d683e0998f21ec6638841103a2ea266ac07f04b5334e0a58147001d334634b8ccf95521eaa666ca69113e29c440885b09997185c354867516a72d4c2da4cc98ee6267c4f14cc790f611b460f8842998b198c34b4cc38b0216d432189e4998321ec542846c91c726842d8890911c6048c0f8816f118e2b7c11c8235087a06ea65fc7e30cfe298a65ec7030dfa226265dc73119731d543d4428f87fa21ec4018bdf100a32d43e283df0dee0ad459f8009051e0b8265bc17302e203740748129121132d65f88804996700ac0074cb18126003a272c53d09ca2cc264fc60516161e8a64ac7ab18c32e740b84a1b8aca12bc50d4c198c3e221c3544bb18a5215a25b8cc610431294629e84e50a7a294c287861f097115a643784e889cb15a42b287250a82293c242848309ca014435c85b50dde17d2512c709180115ae2b58a2514a215d425787b90a7a14dc0618031001d294651285670c3e29442754a2580b62dc22b5c6750ad628925b8c61f09e12b0e21b84129423284425984af144a0324007861f10d128963dc8a1b993e14da508c5790a563252209c1f3084620342094a0f8f72282e2da848f0a81280e4fc857d0af612cc257850f001e1ee4243854093f319d43dc85b513cb120c2a049db8c4a13ca4eac107022a003a30dc035183118464e985670c3616d430884f08c37120c30d84ea93a714ec29e84830c992746302869b138a272452e8aab1572273610c8839031227062e08b5a937728bc0078709012526e61ff89b790ea11b24dac77f054926be3a080ed085605cc4648ad3119e297455589c913e6086441c869b0b760eb45ad428185021f341dd49ad8c3230da4d5c53d0af615e42f6864487c70d9c1f149a990ee2b0a4d3c58117b5258e1b68bb09183258c46048d992c62362489c963122524b64b1892c91c7258c47149a39382268a4d2c9c1136926164e0898492e727044b9496b938225aa470c9c111c1260e4f2898292e327944b8490f93ca243a494c9e51251245e4f28916933f280c4ea4945940625121c7ca03071d08a65018228933b280c4fc49659422267245eca111179001e508800692b3283c4ac43d392ca0f4a011c965004523fe4b288fe8bcb27342f2404d939a01324c7c9cd131d265e4e6899691fb273447e494d94162532457ca0b115d223e505888e8c6b286c31a45c39436170a451ca1b1145254e512895292a328944a840c1944a0302453ca25114d1ac64ed86b0933b274c358495993a21ac231ac9b90c69255e4dd863492a726dc31a45e5935e17924a8c9ad0bc9170e4d385c2929f26ac2e1494d9352170a2d8c9a50b6125164cf85b0917b26742d8441392b2104a45cc95708250f4e4a983d2916f25441e948b3929e0f4a1d7c94d075d0e3e4a2838e818322f4060404d91720132457c8b70099229e459804c804722bc01148a39146008a447c8a70045001e447800686f70dec5b8488d90e62232433c41510cd0c2e359830a9907198464143e38e4e0f8a650c13119411176439845c90cb21cc4324c8b90e621025d5c76f17552a564398a94952321cc5484a558bee2952625c4e7191530d605c8c4a96f30d945bc4bf58c5230d21f7c07d07dd2bb62c08aec948f0d945234bf187662fd25d8c39517e10bae21982ea91530d9c454437186e22bd2575c3f515d52a5e3f78a96865b0da41964561803a2ec2104c2090ac107162f981c4995f113c1af4c3d8ca2197c61e4cad8c2213a2089c1050225191632285b49957113c0af8360995305540074ca7800a12b2652c50f0af1328e4c085089883186c6204ca18cc22b5a64fc4830b69314620f8c50993b09941674c9b835e197411d4c99836e08ea64bc2df00c205aa64ac61f09d523de10b823915be23da511ca251445324e0c382189923127426d49798a4e25e426e4c8f83c2078c0d681ab0312061c1f04b5d8a4a2d742934c8d944a1f5c511ca2310a5322e043809309ca003c080853899130b8c18e4c87915605ca185c2a905b20b7c185827f13ad321628481bb1302237650188dc990703b4640cb19175925fe507897e98ff055c0074c7d81120a9c16f4c7b8d2e31e656a816e98ef121c27648918d6212ac44889d298eb0a5c1498b3498e7125c2764969950a0d6a49cc9e512d124c662f88c9118e286c512893112722e5e21d8b96989704c40948c4b0a1531c603c817298df179c3444c6d8212003a4d1c9a30b6131ae228846c98d306ac5464c67835a0782632c40105bd30a606a85789777149429384f909f611cc23a89d88d9f1b3c614494785ea0d7a44bc1ad035606bc003888f112e28444f28a01128e2eec5514b7985522de2631c7fd0bd61e6a492ca0f1249318652e88c894eb163c3c28a7498bf01e40b4493792ca24da62ec29705992e565ca833e98b704fc4454c598c3e13ca0cdc5bf003e066a62bc0bd15e1) (ReplayFast.packedGroup 6 0x32344014a238d0616d247bc59506f60e0c1bf888501b21ecc3a78db1025e23dc3308c2f118e2b4c58889c90aa6125c51181131ae636e451a8d8f890a15a26b9c08b17cd288e2ca8db30d2628d42fb8d8e91ef36c409788850b2a1ecc3a7837b07060dfc06c88890a2e198c21f8485144601e46b9842b11ee07cc4664a2387fe1894401816f0fae288c4634db19b6204cc6da82489b7301e46ab4db7852e0b226dac37b110a16543d9838306fe33741268dab1b661dee51a877b090a13cc276860f098536ce32f8b369b6322142ca87b306f60e0c1bf8517090a35cc2428cdd049a36ac6d7c86f09e536b63b682970aa20cf405f8508819303242da4dab804a02826d4c65f0d2d369e2bc8da58a5615a26d1c3df056501ce03988a29b27364c4a44da18ed629c26cfcaad1099367625785b48e6b0ba439a831e9b37172436b4d998d761ae26cbcc310d31365613483229b270b9c5344d9192820a6422d40a7814e16d26c7c48509d1363625784851959032624685370a82032428a40318062124a0d8c89f03622c526c5c00f012a0a0c1704d85901220d2695c4970a9d284669582a086f70dec43c8d848ad715ac5088a029b1319d42da4d8780f209726c2c37b0b322bd26c1c0dd024e05ba6c0c0ab113d2f260af8bc8978b057c5e241bf837e07b2339c673128a26fa02cc35f00b20d6a6bfc00b001a028263fc48702ba31fa632c09f18c935f61678923139d35ee29d85650ad135e621f88529aef24fc1654c1d913229c44d081f914d12996133826507c10eae076831f0646086441c82e907561b342e08a6486f70dec60e4d7580c217dc2784d73822635c62598568912b22540ff4d6f928a064c1144d5f895e159454f8cde9a7f0d04682c93b120d2cde0768c7a8d031a042a14659903a133e5d485ea86f70dec43b8a3d06f621dc3da8d05099e0dec5e98585135221dc51a87751abe01f40b888cb15a62ac448f897b13922cdc19986d30cb233c45398248966f045c08385310cb20cac36b830917fe105423683ff0fea181469f8aa48cb3098c369828719e21144349846d0cc21964329824d07ca078c0f082c903160a4c59b4d5f84fa0ccc1958107061210546074d4b85ea0cba1fdc3fb05490f461e8845e99f3039c53443d180f601f42008c7c86f73414267837b1abe22143da865f110a1a5c4e788d11aaa01f43a783d1026205ac06c8353865e0d4c1f743d18cbe1a5c4e18aad139e2344476824d089e09241e8816b01b20fba1e8c6050cbe04b4093846d07ca2ea40f181e11a26100c0c48909169e0f241e8885288c71f5c3fe43ef865e11b417a8ba886f734141f7807d06f50fbe6af876f0cbe341409984cf02e22b4c4e486930c0a093421f8cf9116a0b8c197437b899e352c43f87b51abe1dbc32f8d0507fa0dec2368431089633e4199832f04fa0b8c39384150d7222d423186f307dd35b619782e3067d352e6af865f1a0a04cc34b8b1b139e27244e1807b00e6242c4ca8aad049a352c1294d179a2e14226b5c49b093a29c413482cf05960f041514d61953e210a267cd05099e35846af8d69910a01f451e865f0d2e273c468817302e203b45bfc13104912cde5bf8a77000212744b38b369acf0f942364d65886211b22a6c07d01da05cc4648a5d0856085c10c8ad31392231c5888baf026609343308b8703e21a4c2fc85ff134229dc4c188d30ac20c6419182e90e8e142444c849b0a99342e1f48d0a91eb23d44c34c11951e30426b0cd05099e01f46af81331ac2358e3028ad89ac304cc12686611635310e3028c429abf16146804d5d87f6054c1af461d8c3a16d26adc3f90ff9356665a8b4b8d66200c5a588049aaf04cc5c04d539342195434b44cf9a0a22141fe8af50f6a16143a78d5300c201ec17082df0de6094c2678ab70ef2224c3698c62899f03b403d813302de231c5698b111392093433084cf0aa5354e6a98d55910a1ed43bc83fd12c611b42218357072e0b641da82809aa722143da8af50b0a34140998d5296971b4c3f28b4a95f32be42844d538e9e0ff4236843102e2231c562834105222fc43fe85eb10c20f744414d5185ee02526a7c01b01f9117e5798bed001d116622c845f072d2fee5798bed065e003c17a8bfa9a97352c0f88c22917f2a142248a39076e0e5a07ec8bf01f9353669e85529a9704c4330876f184610fc0fa88f90aa6214424e880919e5348669081ba948709f45214d498d8e13726a3c5b70b69351659b8b4302e1350e090816a9a8319840988c790d3134fe32886989a7b1d3c3da4d3b85d2226269cc491001d34de34085b49a6b11bc29d4bbd977a1a6a699c6b50d661e72698cb0909b534be49c89a09a5b0a9c0ac83609887197c6214d2b800e2452694c4991665349e287857a9a4b017c16f4d238b66130a690c91711bd347e32f86989a3b03cc6494307882e0c1a304c9b30c1130764428c1c9a37121429d4d19901a214268bc1f1047134560c582189a27061c03b81e29a230b9c070831e9a1f10ac686c217043207d40f88a8c9a1706240f14d098fbe214a683c7bb100134162cd8d009a0709ec1704d01910a2bd267fc973140d33f62428a3499f71c5c41a4cf98262036408b8bad118e2b7c5628b1104720cfc47c80bd03ea07cc39082f10a1233de4c2892a99eb110c4a54cf3913e261c28444a7933e)) (q (ReplayFast.packedGroup 6 0x1ebe06487250b0a36ca064c37b01920e123bdc60500f62b62064c7250f0622242ca837b070603243bac07d0266358a064c37b0e4a22243ba8a350f621ebc1ff8c85019219141ff8b050c9916563bd87250f0616546d9477b8b2a1c946d9837b1a56375c2ca872500621ebc51a8775090a14ec28a800d03021dea6edc86f0ff5376624184f29a57375c09985950e4a36cc2ca872500620dec3a787af146a1dd4242853b09ea1454006877b00c22b640b885f7118e13a45888d2a8ac714ec2b184e89baf165439288891b6721dc3d94d7596da17bc596472586f61c941ba4cff8fd616d2618c6490d2e03b46184cb182e603a45344c43827a0a541a0479d83122a344848813169d1c961bd8725070914160c48187162a25242d8850514d11c96658813306f60dfc1c18db30e4a01f462182528e4b0dec658813306fe36cc3b7865f110a00c42ca8cff1bae14f427a87250aa21e744cc8b110de223444e181711aea1a626ebc59506f60e0c3228b1b0c1e018403c84f107fe37562f888029ba708041cb4827904e2102658ccb11ba31614442803106f615043d985170da212346e885b49b9f019c095817099630dec6e78384810f021c6584dd188d217aa6e7c37b110a34e41bf838300fa274c12686050d36273c46881731b9b03b41244d398b0a00c467f8517090a14ec2b28bb0897f2614538448f9a7216d4247848d097e003a63fc53b18fe26aa6e5c15d001d34c669889c89b9312dc04384f09b8f202c0fa863493a7198c0978b1a9357274c4d54b31966215045298a4f00aa120c24286b900a616d43f386fa9b8b183c25784e909e214a465985789b8719346e0c5cd0dad36fe287853b0b9616d2652c1571949292e69b814f14951fb615687ed0df534e625d84bd1a721ae26dec4b10d713466406880b11d110d621a8d1899970b3c166829514c92bfe3e385b493e312642fe84da926307cc21982388e8f1ee434e817d8fc62d0208cc42b0e6a2e1c599410589362b72018c1050b3222143d98105110a0dec3a3863d02fa27c46658119110a04142cc837b0e8e18f43a780d907060dd4128807d026619bc4218b770f8e13d4018474786f60dfc1bd8ccb023205f406c874f0e8e1e0c099816f119625ec55888c7158a23245d78a350d7604142cc888507060964128825d08d210ac39a86a1126217dc354885f100524c603e81331a1624c42198439162a1ac424d870109b524c657e834105ca31d2350c7b90d422bfa3a3c37b02fa041406c837f07060dd412c825d051604cc21586ab0e8e24c26ddc8991409332e0828599110a36ec31e8cca9b770dec1bf837b020a05f428b86bb0f0a22243a7811901b20a2a6dac6170d510a2e1c1825904a2097403e842b087e04bc0b488c9118e29745628d1d172904660828599110a0dec08c828b0f6536c60f88cf2851705f430f838304ba11a46da88031b561bbc27885f10985046608285990516145c6d88119020136e633b861f189d36d61bf8cdd04b136c628b81050b3212cc242861f09d12ef609581251211046608989d5090a31645ba80250232143c66f87b90cea150a082c37b020a05f257bc5f717792a4e03e8b92855f210440e881b10861f1c3e487c511ee16d41cb86b915260abc57b4cff8b2a1eca082c37b020a0dd267ec7850517161414548f78fc61f942da87cf072d19664e48da88a6f08ec0d58cd6851722143d941058a6e041430280d906f60e0c145813318be2b4c4e488f71a3e32b44428659191932b603c8ca0991b27c42298841108620743e487c7072e16d43f28683168127c65478a348cb322142998a9f0d261ecc3f186510cc228d422987c50cb22a92082c28b11ee22142ca89f10c9204146568c8d19fa1eca656c8f713e219244428841100e044c01c859501b214dc1bd8383051604cc62f88c7155a2c445628adf0ede197c21d85530f661c8c3ce86d9049210fc11d81af10aa31062558cff0fbd27c629b837b07060dfc145888519ba36ac4f8877b8b2a1dec3d949f186f60e0c29b837f19ba36ac2ca80d9051604cc62f88c716221dbc32f8553092e2f62252c1e103ba0e7c0c38b15129216c42528a6885170dec1c1837f11ee31042c28885153e14d43d985170f8a1b5c2f5802f07620a2a29bc8f706f60e0c1bf888513e232b429b8a5787fe36c44208843103a206c3e287c70d7216d43098a569b630ffc54f8c858c262bfa29bc2530266036403e816d118e2c445628adf190a0932018c8850f6634cc0188536995b094c4f8813311ee0dec1c1837f110a03640b788c715be2b14588824d0cc232142ca87b30e9e28d42058553090a13d424b8537195a2a7a642c66102661dbc21f8c2311f210ec2a98ba3067e07d40f885e100920ba464249f191ee22142c289f1049a35cc06c8c2f0cc62b4c4e4858511ee22143498cf10f661f1428b4d8d892e15d2620c585110a1ecc547851693e3161444287b30b0a145c6af8d8d188216d247bc9f106f60e0c06c88f718e236b656989c9178135ce44487b293e30dec1c188f700fa0dfc06c89f1026605b446488c715a629745d78ac51622272412682530cc210ac5c3873504321a4c2fc85ff0b62268446c89830ac236b41918747113132363d985370eea14524f8c58506f60e0c47b807d110a03643d9874f111209344f88c2f0cc610fc1ff85f7118e) (ReplayFast.packedGroup 6 0x2e0632e85f90d312df6331866111112466390850b19ee0bca441c12312111c8e3a187a88d3f2e7c3d6436387061ed21a5ca8506da11b2120c75f0eba057a028c9f1134624646b5402d80a209041b68373049a00b41248251048b03b403c8c7115a6233c4e489f3060e0d141a4834b14e233f4122434b8eae1bfc5f143498e7a0d1e38287ac868b1d4439887a8860f180434d424581da2c64638405d87be1bdc2f7879a80a309040288349068e0db41b9844f10f6093403c802d00ba2db45968d750d3e1a141ef86f70b6a322c1598647153e17142e5803900be014c0768bb50e86169446488cb09d629fc4bd870913e22d7202ec87b103a2ea4124805d0d0621642da87c70ff901765a083df0dee0acc006805d17b9090e6d68bb2840b2724349405180a209041b68373049a00b46e68c7115a627245e08250829b0f340238b7c80a321ec1228ba9068a014443d844f048a2ea412481c5048605341b182050be616d2102c0d10409053643d824d005a09041b68373049203b41288c71119e27cc03c8b8080a321ec227824517520934016824106da0dcc12480ed18e2232453f81c504860d141838d3700a2215c391878b0f8a28e2028c36300a21cac0a64245848621ec120844f072a091440e8419083621bc1b1834b0be611a440145f38bde17ca1a5c5b511063742122c34b048621ec120837306da00b422784690492093412880ed00f231c44648ad3119e29fc4e489f3038a09145c08da91aea16d25c0cc310f2b1f8c2da424581da34dc1228c310f2509161b1841700a1071630c87c71009014612281c5096601442bf89a709ea1d0c292434b90f60904234834590de200a121c243047a0d12121c24106e6057c1a5812110f60db4016844f17520934128824300f21e541838b8116d91e564018c3d0bee2b5a183c80710f62ea4437830711ee20121a2c24106e6057c1a2887b005a113c20e8807103a21bc18345138ff61bec3e286b8860f1d742348249049a094440180ed176a197c3eb8d9f118d0906016844f04a2093c124824d01da0c1c43d8d39181e31c456988cf139227cc289815f02b2090c1208d2b083a20743ae87ab0e122fa43ca4d2b88320d546d48b6c8f2b10741ad881d103e1e5443786ef0de217d45fccdd10b692fa61ca82b30dee1be46e8886f17d1144e2278d3910f6303c5fc824d005a093c12480ed04a231c456989c91196247c23683e500f20e541838d2b195e0d84181841905220b343848513165a35763fa883c8a2736a46ae82b30dee1be46e88d370afe15f428985809ba318643e387fa9abb017412286510d2d34ae0768c71119e27cc465891f00f23574695841d06b2207440f829100be01740298ce9059a09142af870917b135760768c71119e27cc03c839517ca0d64695c41918621e243e2883c98631d3c3d48743108220f461887c50cbe1e2a5fcc395072600340a983011aba23165f28358807705bc0b9803b028601bc11488c48a5f12cc0074307889e34e411e844f072a105c20d8359195e34ac127802d04a20ff423583e505220924076824d00f231c45f288cb00a6017c48f82cd0e1221bc27884ef107a21043e3864b0a5d05360688306805b093c0168367089e05345fc835910f637426e9c26306553746148824d08da01e41f2832f01b205cc465832b1b8f247c13182c897f30d9c2278b38805b05341b3844f005a2ce617a8d38805b00b41b3844f06b232bc44982a9054e003c59c86b90e46291c6e94b3984fa0caa016c36704f60cac227827b0cb200945fc88931b8e00b417a82f906a20e5c35c87d116712fe61b38bf906b119661b38332829b05640a9800f029a19626e3c2a906ce0b6a32cc27b06ce0ccc1958025069e2fe20a6c367089e34e40a6815f0242113c17a824d04a208f46b9841d15a6196440e4d7380f205c269ccba91a5721ec2364b3987f60fe459c4cfd8caa196c4d14c53967e0b62466c48b001d19f60328a688b33314c5a743d385260f4a2a6c4b3011a13c21bdcb110aa10a2e44b823a80630dec0188384819321e43d940318192166443c87b30a9a34ac06485990516233433e81311a7201ec0b888c7162200c429e84f510f233f42054d3981921664018828b0a82233443c86230d5219dc2da848d146a1eca695c8cd0516032443c8d2a8cfb032443c85990516233433e8db499fb19446da48cd8a9a0a2c064859900620dec1bf838306ea04cc3b7853d09ea0964128825d01da19bc03c8b768a9b3744145c37b06ea032443c837b051611a4350428b851604cc064863f0c7a0dec6b9854d0cde0dfc1c18079085603b421f8169119a233c17284128a9b0324128428b819221e467e854d0192166443c8d390c7e18f41bd837f0f6603b43a785170d760a2a6d9c0e7192535ce064825c9ac703840f8821691e70a840fe88f3123134ae01880c90b3221c2654cbff0661323641d89a08be717cc1224a5782b632a2438cceb0a8120ee3338dc68f5f04c458d477594ba085223ccb8f129211e44d140c986f603241c24725830e24222cdc7e10d7116565948585990a16d2267c6cf090103262ca8725019221c42a6837b0706295c3028cad10e2114c6468a9f0fc61a0c552881d1076133a2a6c5851ae5032639280c90a9a166c6d9454d8f5e16541bd837f07060dd43ba854d04a51ec6132839f059d)))) (q (q (q (ReplayFast.packedGroup 6 0x1b5424a42058df2017c26141bf85fa10720d3c7bf08020e0c2b0887f06c62ca4102809f18ca189452082e10de60d5c147880304f60f7c0d382b5037e1e6a102c87f07062bd41b185610cc6030401880ef0b46145c54987c515a633c41024b3588860e5a1abc35708d92a4e61787848ac31efc59a85f70ac210046e689dd870621dc1b18c131ab21e0a2b0c877018200c4077856107c2198464045618182374c59a87bf006203bc2fc85ff00fa05cc46488c71196297453f8ac5123e107c6b4812f13ba2a4c2b08657086211442d8839919ae2c54149833905d22fd46bb49dd818200c4077807d02e62b4c4e48b5c8ac303046b4812f1ba600c4077807d02e6232c48f88c7158a232453f8a5d166a17fc2fc88770f7e222454986510cae2d042d887e111b2375c66b8bf50a4235dc26984750ac22a2c4ee8405045a084a66bc003000a335a6ebcd691ba6030401880ef00fa05cc4648baf14ba2cd42ff85f910ee1abc356870f02321ae43e28cf09527030401880ef152535de17482e70a4a14843a4830d09a611d46bb4d69818200c40778dd300fa05cc4648a5d083e29fc5d787bf07fe0dd4660874b085635a4292831f170e246605f89189ba71efc1ff8b351b9b17dc6704d41895a11cc26c4d1383e608ca687c2e31ba533861bf88770f6a200c430846c99af236444f81f1042e084c212819896bb198434b441f83e6107a59ac0c1166a2d741c1837500fa316e0978ad896bb21dc5ae88890f691586238807d01de0b3c1668561052a2dec1094b5d966a030401885a317a52cd643b80c1006203bc59a8af51a82162a59ac877018200c4077882b15a627243498a598cc20f824f3cb7d10ee1ed24eec39f15c520ae61783748f7f098406047718426089c0ee47458c0a0f8228dc71d186914164988189039a08d411d81f5087223a21f0c889066f162c3d9422586560ccc41e80c717fd05fe3b58d7881830e1444285910b3e1984060825b0c0a0cdc34989c9132a2c243b840c184b60e14442859f0b22095c3308ddd0d26273c48588ed1392030419b8a59086205fc1f283fd175207846898d0b080606b46e68b4e82ff03042188385110a16442cf86610062095c1f085051bba1a4c4e48a59066e08945848995139e242c4e28745027e326c11c81f103ea2dec54684dd0d7a2bd43da817f0e9e0ccc2a8826309f2146c45189d88e8b2a142248443072e1f245a68a39184e1adc3ff864b0b661e6a112c031070a22142cf859104ae19842828ddd0d26272458489950e6e1d244ac89dd04b60cdc52c822506c61c2c3a784dd08e2316c6aa4505870a22142cf8ddd04ae16443308693138a27244e38a7f132a2c24282833704b514161c288850b3e16440188dd71776036407a80f901c6227c48487450f7e096a1f0c25700620e142c88661110a167c12d8605066e1a4c4e289c9138e29fc4ca8b0914b20f843b8850501b203d4071889f12121c5c3a287bf88e6135c28f84dd093213dc35f8a8d129a26823a2c88500621ac427c851f0f6a11c43a78c5b06a51c5e3a287330d6114161c28591110a167c330803104ae096c30283370d2627244ca8b0914b20f843b889cf121623b44e28a7f14ba270c060843117761c5c2824771910a126c6a684db027e1c046aa450580620e14442859f0b22141424c81af09ae07740f08951046e11d40c4820d078a338238bca5d0c0a11c40c58d15105a170a282c7450e6622645b989a103ea254c4158b8689971f7c0d683c503c10f8633086050d26271453f8a5d138603e43a58d0f12fa2eec24c81af0dba254219bc0c108620e14442859f0b2200c4030807f07fa0d8c16f874f05220d5c09f806b00ee18143308693139e27244e3890b1162265411c8c9b04760d0c2a98551039206b405d84cb093613dc27c83e11212227c35889a10f7e2532060c385110a167c59a807f070a221412b85910b3e198430280310d26272452c8b35132a273c48588ed13862714685846d07ca2ea468981e103c6100c0d681af0316141458a8b4f191e2e3c4f385b11b9a04dc07186351a9a154406087170936212419b8770966b0e144428c0e94b326546eb4225870a22142cf86050b2219840188693139e03e4112807f14b211d401142258b2219841c288850b3e2cd412d86050d2627144e48a7f132a089259ac5910cc20e14442859f1bbe16441c288850b3e096c4e7890b11da271452e866101f201fc3028d0b1a26078466b8dcd035a088c5a7841f883e085a112c5910cc20e14442859f04b6181434989cf11da271452e866101f201fc3028d0b03c20f24112822f035e085c6a68b5d083e126c39b87491669296633083e51aca378452c8dde8b230e142c84de181f2377c4e28a5d04b60f9c1f48c311b9a107c5a74ddf8d263776302825a9863085c61882189baf127409d8d4c9b9b335c09b89089b5b04bc0b84ce186fe00c4442825f19c236b412b824f04b62e3c33086050d2627144e78a5d121608540e58235027e28f26d6c65f0d2e27144e78a5d1216093c12b825b171e085c10a80e3039629a411b8d93886e25226b5c8851a570dfc57a4ce186fe16462c88d0098db34fc11d4c3d87420e6c41c4c31873e2e3a580c34116021eaa5f4c98f13e503fe07f8c6c965321fc5944bdd85ca364a5e0c87319c22d521f0c40f01760f825cfc6571345) (ReplayFast.packedGroup 6 0x338a144c6610ca23204286850f0b020a242be855595da32cc2b442898cc212cc25784b1091e003c2da86b90aaa0a246e04c818b0215d425984af0a7614f42438dbf001d31e6270853a98cf0ddc3bf4c65837608ca62fc219042e07d40f881f3134206540c98b4f127e10e41a04ae38eba19bc2a9401f8b7e007c5714b7d8e621d4c3d34b138e7a365257bc49b1a512a9e667869892a7205400f801b043120565c78217042a062c24089671282116c53b8959016620544a94a7b80c2136c0434a598cc619843c9452f8af615f4288852e94870fdc3e68c6293b71d2c29345c789e2171c27648b5834e09223bbc7cb0b69122e4d0893908fd068e4558c70814f00dc12481a7014d047643b83e0812f06b40ef404d835601a414a8139009900de2c58037012629642578a431b5d00de053848b00621d2c215800b0346025c08e80f914b212bc2c58a43006d122e2c58a7b0346002c04b858b0a2e122c4ed41a3916a002c018811d014e03e42c58a7b0a2e1ddc2458aa70d160a0c2798d9b03452a9e2458c7115a61f144e486d70d3600a42fb8c1a94f721fc3d948b594b212bc01880a701f21d2c521842b001604742c5803700c21a2c0b98c491192221452e8baf15560f8468a883919fa27f445a403794f613cc01b85f7030a28da53dc263006a0c8c57b84f2814f2a9c3c2825114f604bc2c5800b0a2e122c5898889087e1aec52c874f095e00440188b7d0d16029c0788b9515f6317a5becaa70b16145c2458c5896331eec36b4b13812e188427943d987b21e6a0d1c6d7006e1f440d14aa78b16032247ac8f50a1529ee30f858b14b212bc0498a4309e529ae43e87b294b3162c4378a3c948712242da4a3d89e200ac27449e7956a33124ccc1ad035e250c53d497180da324246cc6b505f22ff4084c32b02120a3246ac069113d234e0f989a3142a206245acb6714d61f0a441c0df14d11dee03880eb02e5069e44281a7018204bc09887850e8b0dd43da456191260b7a205c7bf0475069e0d3819b06c70dd46aa42e586ea28f20d3c8850182066c1ba81a704a601e417280310f6a0d8c58c816a86c70364078835285cb0dd433189e6833703042b0877b0ac20304018819b01e203641bf832f0666037c07582e510ee2cec33083630d26273c46881b714850d8e1bf88771676198406080310bee18042fd8c130f6a338413e82890e9e2ea403c82fb1b5a003c46380391622242447c84f713410b962b080c10062066c07880d906fe0cbc1718663087e07ec3b788850f6a34cc39386b90dde0b944e786930bee200c1fe807911690b96458833e83f70dfc44141b780f236b20cdc1a7018200c40db819b0b5a07ec2ff847105ca01ec12942e582d623244658ad314fe25ec4e485210a4e135c26e86930e261af436f866114e226144b98ca70a1507ee0db819b0182158430088d311aa21dc52c41b7834e19740db86930bf6094a0dbcc790181066e46a8877018200c43a28561033607ec03c807b00c601bc1c18bd30b161ed417289a1121213ec20581b713310b9601884f70d262c4c20541fb83361d140608aa702d5066e2b0874511aa21dc0d380c10ca2195c3308b7d134216c41b188d912e221dc01880791b5a232446388cb175e2b14558897b1732319458a843303f60f8417284db09ba066c23a81dd0356242425686e505d50b9615f87b506720b941bf41fb83c607840cd81ab03f60f82632c87700620e642288b410f6a0dfc5b38ae497330f9c6334745834e094c46a887701821d143308ae7963230ba572c7e50fc62cf45e04a4184d21d2418e4a3f91ae05ba471c74f0ede0cda46ac8d511af2b4c4e48cc491ab30bc06048d38d26273c4688c2e8ac3094c0d3c561034e0304097813106ea220e2c58d008ac3158433180c1006203bc63d41b791a205ba0ccc19911ae1efc46a87b1047608e40f881f315ce06dc469482b95a605ba3dfc43d1b251ec60948882880b0dd451f41a79056069c2b086630f7e030401880ef00fa10140b988c9118e232c5698a5d175e2b7c48f89c9083e1a4c5c085ff11c6234c2128265073e1ec410b832305921c1c0f88737127e2902469c19915c6234c46a81f5128210f411b8239036a220a471c5ff083e198c10c8213084a07c40fa88e30b6204a458a843d15c910160d380c100fa20ac2b086630f7e00c407784050d2e273c468816b02621e141bf8b98966b16ac23881fa91c724242fc85ff134207d410b8213074a2b9a202c07d0cc604bc6d6843f118e2b4c56f8ac5139224c46118693170207c40fa85ff11c6268414a840512520d043b282f0889311b4221844916532f7c1cb4a4183ea08344d0831912520bca415c1a7018201c42b08663006203bc34b89cf11a220ac0b58dad02621e145cc451b88ea13720d3c0c1006203bc2b08663034e31ea190c3831731069e1c187bf0802146c170826305be069c2b080c100620484097813106421e144498279166a0a9228dc0310182158433181a70d2e273c46889c5155629fc5d78a5d0f7e0e0c0778061012a05ac090812f02621e145208a930e9610ac19085251796086441a801d0a352a4e17b832a864304c409786630d2e27145558a7f175e2974077841f0e9610ac2928bcb12320c82520c26305a60d7417182f70e9610ac190407383ea07c40778b7b134201cc48445a3806a)) (q (ReplayFast.packedGroup 6 0x4c444383531405022e0d68621011506a6218843d0fde11b2045c1a9035a022c0f6461185c604bc21c83be8a2b0b8c17b82fb025e10e41cb8c67077f0a4c19c893d115a08cc0d6825c81ab18f44408843108210641cb83b70fa61f44199836717fe002c06a853d0a7e124c2c943bd877a05fc31e888102ce0d564218841012a2ffc00580d50a7a14fc2c986d117e50256440863d1082210c197833106ee0adc00580350a7e1504394809482ff108c214894882cf0e446048367072a34e204ac5150b0500fe04a812f01de00c4076803f077e03641bb877f065e0b8c0b3845110e60984200846c82cf1d7c21f833f13ce24f2033cc0913ad00fe1df806701de03b406c803f02ce00c439c869713922ae43d48b1b0e9e04840978365136a1dfc604416781de00c401f873900ce1a5c4e48ab9139e242c4e28aab01ce036c0b387ad0d7e20bc41c8407041e10a411a83c9129200f4534403f81de00c4033869713922ae44e7890b11a2271455580e701b60254097893102e200fc3d4875f19c61d543ad8a69113200f4509823503ea083c40c8834807f036407780db01da039c0188067012a04bc34b89cf11a205c40bf8061007e1d846718a691b9e018c2c0861115da26aa01fc0310e5a05fc0308697139226544e78cd1007e010435885530dfa2bb46408581135615c45ec417f80c200c434b89c3155a272455c8995139e1d3c66887a90e5a01042a9803f0d621bf436e8aed0b0205fc29d84850f0d00fe496889f007e2d2a020c6df0082276204ac0ef077e03b406c835504c20d943bf8cf118120d6c17b809517f50d561df80ed01de03641b283551a960fe21aac3650efe30246788355065d129e3968d8487c7129c651435586ca0d5417b8cfb04f60f8c0074cfb86ca0b62678c365054e117a4dac36513690f2611c83c9046932463888cfa963b09ec16b867d869e0ca226ac3650efd0efe03380ef0062039c07680db077e35dc34b89cf1392234455c89e10cfa35a444f84d50ea21d5c35844d589aa01e469944d584c21352536c2cd05960e7413b467d99c619f46d649e18e0a1ce43d6474d90ea17e6542855586ce11b226acdad1a650f1e1ff8c84877f03bc1e3887319e6135409883c7077e019c4398b1b00f2155440e83f3190915564398d7514da114226ac3c701de0efc06c84d50b02330c257867f0aea15f4287855489ab03bc03380e701da036c03e84d502522c6a26ac03100fa1c24668845b045227844f18697139e27244688ab91b5a1eb43888b1d0e990f1e07783bf0062019c07380db01b232443ae87510ebe1d5c6788d5502520f1c003889f0e1225bc35884d50bf21a644e48ab9161235243d644d5895a1a5c4e48ab916121352678c06100fa2bb42c08cc30a7612bc2438579194a372a648c0ef0062019c6af81311aaa01f40328cd101ce036c003896f026203bc018806701da1bfc67887a919222c446cdc9c31989357e07780d91abe3554030807d00f2160466186251b2b12bc2784d5f81de0efc018806701b207ac1e3c1210b02330c25785790ad214a459843bf80ce03bc01880e701b61d3c1df8d77078e04c4097878b0b02357c6c743c781de03b406d80e70062019c3a78d7701b20efc6aa80650452249c34b8cd1139e2724160899515721ea46488b4b078e1e2a6c9c43107dd35de34b8cd113921bfc3828ab90f521cb4358889f1ad304a40328b1a97f321cc5fc4d59826204bc3c94d5580ce2c6a694c7c50ff533ce54f8b5299e327a44f98b11156a154c25585db0d2532462a984cd0aa12d2e48588b112620cf4364c71505e113363898cf30b5e116c00389e112de1d3435584aa877f1d3c01881eb8e123342033c0ef0062039c07680db01b2198432e866300ce1d3c52c8787025e1aec0f583c70e1201f4648817116ae231c4658ac5123e0d0416582cd077e10cc1ce827707a3243c5a743c78b0212146bd41eb8cc2198c3c38a5904fa0ddc1fe887505c2098416c81eb1695019e331865d0cae1984077803101ce03b406d80d905120f1c2ff86051342243c3d8890900ce0f442668b570d920ddc67846c982e2232c467891f13e60b2c16687ad073a1b2413b43d181b203bc076828901b6039c32b865d078e17fc4d089a30c0a198c01883d1192234ca1e8c90900ce00e43d8803108ee373c1e888cb119e338c4bd89f30e06135626c86c70f5911de1b2845e87a3019c6e788cf13e61eac3d48cbd0e2a2bf421883771aa90f1e06c80ef01da0a2432e86570cc200c407380db1a5201f40338167000e227c534891512de16c434d89cf139222c455c8d6908ee1c0c37e86b107a2338c3d48715067a0cfc1e382a087a301f41b283d088ef00c434d89c916122ae426a87ab08ee338c1b286631ab135a626884ad0dca1eaa694c0d901de03b4144803101ce036c6b48d2896af1bb40258b569ad31974330869b15b227240948ab9000e25bc25686e50dfa1eaa6acca851aab198c6aa4d2981b203bc07680e71a51355613089b89a530a2432e8657006234a46aa84db09ae1c242df869b15b2273c118812f11da07741b284011a0135564bd8d45938e1a6a699ca8506ce26e2694c9a112721ec46a24d0198fa117a678c9b919af319c2284ca787fa0ddc3bf8c6a992301f4384865d0cae36b446588cf12f627cc26c84db0bfe268c3d687ab0d8e) (ReplayFast.packedGroup 6 0x9f43ea81670a2b18dc60c429f867e0d041788927133e0a7c11443b586aa164c1fe83b50c3e1a8433c8677100633ac3f08c4e89bf164c2f887b90d52137c2a044cf80c6242225dc03f110d10563d4872d133e1ac4493889f025e018c0d5817115fa231c1788adf1a250ec648a82a086ab221c018812f06ee025412e807b02e2231c4678ac513e60ff41aa8ca7087e1ea43d58afd06821ce439686fd05c60a44358832905be227c13d803901450d561bb80310ebe335c60742a38e5a1ea204ac63d11020d5404a428584ee083e48986b081ab160c0ab8a02811703bc018808b007e039c07680db01b2221c06a820f0e1201f41d8825d0b060a143dc82a30eae1d4420a89e10d62227c29e80390a1e283c007441580620a8c3a8875f0e1201f41d889eb13ea2ae446888ed16a204a43d88d4708290a8e3dc80310e1201f41d885830f5627ac4fa89e9157223444768923155a2d446d681290f62116c003890d122a36d432885b50b6e105435786ad101229b4428843d054510561148981124e29a41778507082a17f464644159732342c5a78b8f0f7e203445c43b18eba2f8457742858bae083c03e80310e12221c12e8675050a2d4409081290f6208a4534898107621eac4f589f514ba2aac47684a70a0e20ec4d08a8d0c06085411181dc876300c43a787570ea215ec2be8a710a1a12ec6cc4285806223244678aab13e6129c4f087ab0eae1d7c538836717da29a419983ef00723024142800e841f164c30f8d8704ba0ec460c87b90bae083c25783bd09d213c46bf8cb287a312bc5d843bd97622c1a107c03102621d743378aef1192231c4678aab15be2c444f984a715c615443d589e10dfe083a1d8c0310ca20ec42eb867502621d7457788c7119e2b7c58889f315c615443d587a913c21bfc396820f91220f8c0d58c5482cf187c2c9888702ce083a1d8c593041f1a344fc41678bde200a06ac03f01ce03b406d80ef01b2035410786790cee16d43dc83bd076204c4443803116a21c2403e88c71196233c56f891f13e617e4498816704b90ef601883e507fe2ea403c840315de232c467891f13e60ec438482cf04c60f440b3c16716dd0ec62c989e4841f083c2c983b518320ef423484650f722a5c20c832e841f0ec40188b510e1201f446588cf123e27cc10783e507fe2ea416682cf0806098c1e882950526059c5348909169e1e9c1368ce287a30d9c17a8328841f083c01883b116a2233c4f988cb123e231c56f807d0e12221c498825d02ce2dbc2c186a11b6907b64ac893f121a29b20b3c7390e5a24fc1668a6d07ce0fa41e840d5807e03bc04580e701da036c0b3825d006219441f283b50e120ec403c83e707d210544a1894112922d3c4de890d14d206ac06a88c911962aac48f81ed099e0a5410744cf923e22bc2ef849d059629b433886cd0c5620da20ac3e50ca20ec420181f3041e10cc20a8b510779105646488c714ba2b7c11981cb0429083e44385f882cf03bc076803f0ca20ec444380e701b6059c20181f31752097410781ab01aa231c56f8233086210cc2aa420f8ca20ec412e807903e60e2c1c684030062116c003890d122a0ef45a887091196247c16682cf04ee1aac1518433041d0ef65d483b5910e0ed2107c07916a21c2446388cb119e2b7c48f897b13e608cc16682cf035e09dc39c86cf16de2d5c26c4167807e0974077803f0ca20ec404580e701b6083c22d8229113e259c4d889bf02cd0ec64438131025e35642c18a850e8e36d20b3c0790ca20ec42c98c190f72175c0b38c8f0c0e16b42dd867103b62bbc113877511910ec603c803116a21c244658ab1123e25ec64782cd0bb2180c2d8866516ae133c26c420f80f203bc018803f01ce03b406d80d9025206ac06a88c711962b7c558891f12f6076c0f0818b04160624119820f0e120b340258d9109b2259c267420f8862176444386071366250c21c83be81ab04a46b9408b807e03bc07380ed01b2083c108808b04ba03541d84167933623aa06ac887077a0d9c0d5812901aa364c119409582ce02521dfc36707dd03560318129168d025606a8094877b00c40d58129052a221c1de843f0ebe34fc11943bd852a06ac0318129036e231c46588cf15be229c558891f13e608d40ed81dd07ca0e6c11985f70ca200c4218843308720e3c4a08b4f12ba243421683bd0e1212740f685830f4e1aa43a78746877b19441dac5930d4230621d8c08b01b203bc076803f041e0974094803908ee221c1fe8377035611b42188233120e24ec66b837700621d7c6b64353973a1eb20f6c7390e5a29b414d8898811700fc12e80db01ce29a406c80ef01da00fc045809502fe108c1148927041e06b40f6812f087208cc483893b064a0a4c1bb832e864b0ce41a0871b05e107b606c80ed011606a61b3832e8117036407780ed007e036c0738a69077a084410780d502fe00c4045825d00f606b40d4812f08722d246d641a980f60d9c17a8333072e098c13c870907ce0b3c56781da81171454171808b072e0bd420a812f087206a419983bf06ed06a61718031064a06a41f283ff0872164c01881ad0466241c482893b15620cfc0ed874f0ec201842b541a9887211b43f7825d0ebe06b419f8d050465022e2c98c670c220d9c1998285076a0ec400781a90116097403c83e703b6239456f82330242))) (q (q (ReplayFast.packedGroup 6 0x8cc11d840f0176199c097816f1b5a00fc0318a1880671334000875f087e04bc2ac82ed006605bc46488c714fe2b7c562833f0682069418982eb04650c4e19883be85d710fc097875f099a00cc0b788c7158a0cfc20783410ab20bb40d282eb15be0f5437088c914fe00045d183130662267c14f89810e86142c29243138e761b0429342eb8ebe04bc21f816f118e2b141a086e1067e2c4456f88c914fe000417583130cce0cc41df8233081e07f447788f1133e260c39d86c10a16148a1dfc6e1035606b45348a1107631c1453843318e2a1c8429243138dc208e411d840f035606b458b8313113e28442d686310d5a25b4384847f0a410bae000843f025e19bc1aa82390e42103c18941a5807a0bac097803302de231c58888810c7a0cc41d88117034a17e42ec43b185d60cc401e863d0ab21d7c097843f099a00cc0b788c7158a0d043708aad15be0bb44408001012a21044ea8807007229a450383b10cde339a1d8c537047621541c481af0fbd0cc62ac875f025e10fc01e82eb099a00cc0b788c7158a0d0419f88cb15622ab456f82ed00020ba41d883d5066218f437088810ca219b4337853f0b0601ec3818cbd0d5229c44d085f714d2062c02381dc876300f412c43138dc208e411d8b17035606bc0d685ad14221c1460e403385d61d7c21f812f0762231c562833f00660c4c3d44033807a00fc3208032876300f4175803f0c8222042668dad00c201ec1d880f100650ec6320861485db0bac3af843f025e0bb419f893d119e05bc06f80dd077d0bb6266812f017610fc01e82eb016220ac48382390cde08cc0d685d901620bb405f80050ab20bac01e875f087e04bc054816f0ca219bc46488c714fe2b141a086e10b4e1c0c38489650761169e30f8589183218e429084af08de13a22acc75f0f55155e5b484db12ca25bc256453f8c7a22042c9861f0d5219d46c484830ad207146e884b107b1144e4b289df0e19105630f89d5096626b427884e91b122dd42958b0685d71334000803d0ebe04bc3d587a90d7a1cfc396874105d618fc08b8415118e05bc6d6806100f61df4031859301fa13cc43480ab09062f4220ac0010ebe10fc0978adf158a0cfc1a086e112ca1ac448a8513017610541e682328a270d0419f889f053e011c2078232882b1b8421f812f000a02a4150866f0e121392175c75f0f521d043d586bd000210fc097803f02de23244638a5d15be2b141ea833f06821b8420a80a905d602ec3368233079a2402266c03d04b912d62d9868c87e31ea45f4852687df036427243d583ea199c11c4001807a1d7c21f812f079e231c46588cf15be2b144f9833f06820f54336866707de08cc3d48715079a2ac400087ab0dc21af444c896511be268448a81bb054201bc0c682bf057a078c2dc888f007e09621f7c3d50cce19b43af812f087e0f3c4638ac506820cfc46789f311922974001840f0f561ea437086bd0e2a267c44c88ef124e26840fe82f101ce064c188821887af1c841788cf70a150f563af812f087e0f3c4638ac506820cfc46789f3155a2b7c00183318472103c42887ab0f520cc4319871f0d7a22644cf8a13124e205c3a082f0879f04bc0b780131b5902a605880bb015205ba198c6e10dd61eac42982d5955a27a201ec6630ebe10fc0978cc513a633444e789c311a2242c4588aad02de308c11d834110a6004c057803d05821b841e78a108067036401981ef10f62a3c420884308360b5410387c716aa0cbc198800b0b6a0adc3f583f906ca200c306886f07aa308c56f8d9a806721ec01941e993ce28aa0f3c13115c500ce06c803f043e2d34547884110861f1c01981e703d20ee625a880280670ee41f7800b006632a216ac0d1040d06963248b4d151e210442187c7099a1ae41f8841908360f5c198821f0b6a0cbc16a827b0fce200c0d28612899b1ca4395853f0c360cc21ebc41908360cc41eb821e87e3192441343d590360e4443986cf0d720fc44018c850bee17a403d8ca10f0e1fb21dfc3d5007e192406c809510f62d34420880707de04bc1df825315ca331c228807b0c0a0ddc0b88709119625ec26e846f0a8214fc2d385570ab22d021dfc663077e1d7c26643ef86ce30241f744cd90a228ac55a86990c0a094a1eac03f0c9203641ea84e502621d74337887b1082201c26683bf886210fc1df44e58b02139459844cd90a228b451488d11216265455c8171047208ec57183550f52004c057803d099912d625d86b9103e33fc1cb43d780660a321eac64917822b944398a8f1082210c40d87c70d7221bc2da8803096a0f541eb851310ba17d238dc59310e11b3e40e861707f21b3667683968ce31c544ec4621952e16d2308c27d0aa917e62c980310a8214f427a83550fde33aa1aac75d06a903562c980d514a21e2c3dc83d11a3503562c98b3101aa37143dc45d99102339a2aac3650665137e0908131025e1e441b282a906ba354416f44bb8fce16d2040c45b117602021dac45706b50d5633788f885df1eac3d6873919c5059e0d5823481171ac449682ee807f059c076803f01b203bc04a808b06a90ece4438aaf0f710d5644383fd19e20ddc16c82791812303a0b3c0d901de03b401f80950116039c06d83550b2612ec1da83fd0c3e200c402816707be1bdc02e8b3f09be13c20b3c3fd0b260ddc04a82d90766) (ReplayFast.packedGroup 6 0xc4097843f015203c40b888c7158a232453f81910cda199c0648313036a1482064c1910cce19b43288001016200f403e89d30092163c018812f087e02a40788171119625ec48f88c7158a232427a81fd036a095438080c90e9e2bf417484bf0a15095612a8cca836b11d42388b95134606d212ac4d909ba125c2ba874f04ba0d045ca81d90572228a0fec0310d761c1c23985171b1a13620c8c001016200f403e89d30092163c0c881b98e9e03220c8c43f025e02c401e807d000200c40b888c715be08ec11c8049015203c4465897b158a232453f8a5d15fa0d041748295052e29940c88313172a29c40dc81f704a9064653f8a5d0c6207f428581f713022524538822908e606444514049800200c4097843f016200f4054866f00910956058803d00fa274c12a41f9871a0a4c19241f787aa25cc0fb81f90662268c0f88b3504d716ec10941f98cda08e411d81f10bba178444d41f787aa0014198866d193106ee0c581dc832f0fa413682ce81530004058803d00fa274c054858f1ad5010605480b1007a01f40008031025e05c4465897b123e231c56f88c914fe10fc11c823b035a06ac0d780410eca1dac0dc819701be07dc0fc894914e20fa41368b64837306bc0d5897b00fa03ac23a81f914e21c1c1378a99111d065e534889f14e225d43838d40808310fc09780b1007a01f4000803102e2231c56f823b035e06ac0d682390152232c4bd8aad158a232453f8afd00820d042078297031a065c3198855037207e4292892b0d9106e60758a6919b1065e11c818d081e08ec0d781ab044e2a2c49582f10e2a148c01f80eb162d0636207863107ad02a6058803d00fa0004018812f02e2231c5888ac515be232c21f866f0ede2e8c62188f90aa608e457e8041087613dc27c8499081e2a2c178892711ba25141c782290376063413580eb111d01263b7807d01e205b45bb8add1192231c46584fb09ee13e424e8499093629fc5628b1115162eac21d8a6500921d2444e4049972a222c358888f032e2c5201ec001034e00f2020c12f0152037c19f8afb02dd00f6058803d00f6097201ec001025e09c40208171118e2b7c02489310cde00f20dac7651b4101ce0c58212809304bc21f8271000200c40588171118e2b7c1ea88cb12f62b144648a7f14ba010401f82ed009201cc0da866d037208cc0d581ad1292089e4b982ea837319b43288031087e07c41138331129206e42398b7b053a22bc1a084a30eca29c20dcc0310712149a0dac239047607c40d681af06622522039c00104e2010402482ed025e10fc01880b102e2231c56f83d5119625ec56288c914fe297401f8073062208e411d81f1037206d41e6833115160d0419c892b0eca1dac1788a71077f1d242934311806225ec039843f07aa194433683bf044e0f3410b82130672007c2938521062202fc1eb43bf806225ec039843f07aa08cc0f883bf0a4a149c2388b7b13420a744c183410eca142a1dfc03103e20cc4495838916f6007c14e821906720c44192438980621484389858f09ea142c4c08389053a0d04457874f1b190e261148d6f0432223c43c83150b390cc64c289a308e2149c29087130a1501ce21f83d512922c545a7898511c2245c49480730cda268c23885270a421c4c285800503e23192039c43f07aa08e411d81f100e60d0419287650ed6142c358831388e61d242914073808e0a840dd85dd16d10126097843f04e200040588171118e2b7c1ea8ac50cde1dbc5d18239068201cc1e6804885db04bc21f8271000202c40b888c715be0f541c482ed0cde1dbc5d1804900e608e2176c00105d90126058812f02e2231c5888ac515be10fc337876f1746154c1a0804909360a8424c8d2084e3000413882ed93a600f62c7803c83f325cc0fc82eb9346180c59a41f983f218c453484750a4107f620786310e4223d40fe4271800200c4058812f02e2231c5888ac515be10fc337876f174623e42a9823915fa0d0427d84f7093a126c20783cd11e501ce018803f02d6231c5888553093212740f88a8b093623e427c88cb12f623240d68a8d05d61374301899300e62e144d1827112910bae53f803f00620bac35e8bba85d725944ef870a853f29a449541fb8f3e00f20d2c425064502c600081a50cde07ec0d2812f087e02c401f816f118e2b7c1ea8ac5119229fc020800110f219bc336879f006210fc01e80c911c6145c19f83410d760b9c1748297127e29c44c289a30a1611f429041a5825e10fc058803f02de231c56f8aad158a23245d7800100821e7c018823b10f20a7c0d2803d11c610ec19f834110a60ba414b85e3172e1f7c3a48dba834b0004058804103490a7e00080b1008221e43cf8d2b016204bc01f816f118e2b7c21f893107aa2ab45628041000210ac21288790f3e10fc01e88e308760cfc4288b1505d2285c40b41a590f21e7c6954041807e0102058c001034e0962020c66315cd00f643c838315e900ce059871300810006000875f087e04bc266803313ea23444588341052206940d581ad007a05bc0db8dad01be03c450880610d561abc14f840307f20ddc16f403d899a06940d681ab0ebe04bc21f803313ea22c41a0833f13d22c444688001007a05bc06c803f016218fc0db8dad142201ec3768ae309c906963af812f087e00cc4fa88b1067e242c46884cd0002)) (q (ReplayFast.packedGroup 6 0x179c2f784e908de13c4030809d010e372408084850f1600c43cb86d90e5210d421f80ab0efa35e442884cb078a06b41498775139e1a5463681390eca08dc483892105920b343c8c01d0e0a33323bec67f1a6e158c2c385e709d212143c5843f09e2021c0558d890bae026c3288a2d1456242c55a8695039a08dc11d813904ae07d454647658c6610443b244cb887e35e442887df19b6280440588130c9206244a14435887e180434a89cf1386271c4768775155a35e42658a09086a078c4a683e51a0d10d60c5818f0c9210d458a47298b0e18ec58385e71b921ca23bac8b1121606b41498237067607bc581476b86fa0bec1944765951a2bc20cbc705032d159e1f283e907ce200c68c887a8ac718ec2b185670b0e15e42598729820214f231dc50f010e2bb22b1c5670b0e1ca43b2863b10de158a3b4c8750ff91d962b385870afa15ec257850d0a1e16d404385c50971159e2c38cd30126042c24384ed0ae2159c640476390ea11445b6472b90ea2db2394c587021604042968cd3179d079613380f303ca3472389c2370e1b08340ef470b83ea234a375c9a319c51b8621586c990e6210a33ac93b0675074621f86e1046e08e409a86750d2a074c0e882cd123a247c52e89ed0d911b86481890714ba2ae4364c3170f4919d64e289cf1392270c52e890b15722ab411b87a510a206b40d58317030e1e7218bc215062e084a04dc09b0b0e189433a84830d1b36542da46758136161c279463b890614a42da84af0af105b6241852902d912463c3856d092214ea30ec6fd14e117e63ae85848bbb0de40c145bf852e0a4c3ef45a78f521eac4f0872d0dfe1ac22cec139052a2c022c2cb0d198915663e487fe8a87200c3eb87e30cc610fc3af88528a7f1d0439f8c0c8a471c243d54521827e154228bc709154d137e3418bf8899b0ff41a544c98992086447d8a5d131a271429385b90d2513262dd85bf150512fe27b852488bf13e43b38550832b086410b81ff114a23bc0ca8944885f07cc474440180f631145a184da877f1c246ad438f84ca0efa1c4c38f07110f5e14983e715a22e621c7c35310e60e3c5d487fc871f2074223883f071e2a921dfc3e91a162b3c16743ad8f5a0e8e5548698871f179c54f438d903a111c596438986a621cc3fd435390e61f8c6b04337961a1a6216ec869100a200c2788c0b0fca1f8416e805f05690cc60388a6886331d5c3d54191834e0642189c63104250bae62a8db104690ae6094806302d50a761b68059001e030c197419984f209f4604819885030c7418f83a304e90796543832283331e2c152411b85e624b435840c5985e23244678a5d175e2aac4f982ea811310ac41a40818012003408d4015802a0a7401e82b90802015e43d836d0891005614e803d06da097433181a704a61a5c4e289c914ba2ebc55c8015166e1d044d7842b06461eb4091812900c20864131801d144a020200ac29d002a208c12e86630d2e273c468803d06da0ae420080570112031435c84df0552325a062c36d080231f413e8d8b05b20bdc44983970652031420e408986da100413c8b7905c21ae40f2828080af119c60488050f9a2de435c401584a60a7401e80150856015c5238c0880af0a7401e8253002a10ac523825304ba069c14e803d002a10ac02b82f90cc61a5c4e48ab9132a271453f836d0802022415283590e9e28cc67887a3065604c457185a50a4e0b4c24b84c917cd022617c89cf11a204840b5806105be0a9c195827b001e030c5fe405786da100439f8d00802b1ad412e8253034e0a74331869713922ae44e7890b11a227145558a5d007a0db415c8401042e08640f781850632302419882f9002a1cfc22f8cf10112015c1ac4015807a0be441a8839100e17041d681bf03320e5c00a889306250cc634b89c5175e2cdc3a08c83063e04843c58bc686330e6418c89c110710c663a08a468627350c1ac429d880221d41a5829d06ee21d415c840113720c4622382ed900a23dc401429d84ba069c61788cf13e623245558baf14ba094c14e82eb8e8210ac1d5875b0f510a7643a82b908020a7443a88048573184c30e429d8f8e1612138c6570d2d09be1a98172832321e40c8426d8eba1ea212ac63b0b6907f65ce87a882db150c2da40a981521d0c078816d02de1dec6388123025229a40da89f3156a331412e41b58f5a0d141a481938dfe29c20b6cad31392331444340a9815203260d38878816306d40d3813101e200f40c8807d02da232453f80c901621d2c5dd40b181e200f40d38191026201f40b688c914fe06e44638b1103fa29c406483750cde02c41338a6909f634f447c40b181e204c403e816d119229fc0dc83751a7a267c493889912be29c4078813100fa05b44638b1111922ebc465888b11f213ec1798a69063202c41d28193085d07f6337876309f223e20dcc473077d06d60d3866f026203c401e87690322041603e810483230dd40c840c9834e04c4078803d00ca05b44638375019206463cf8af481930dd4588866f093a3532058c26708ea223a054c03d0f0a0cdc054807d0cc63122054c03d0f0a01262c787b2807b04bc00080b1007a01f40b889d3118e2b1405480490b1e064406481b9087506462c781b916c5032600080b1007a01f44e980490b1e04bc21f80a901920b9c0dc8afc81930004058803d00fa) (ReplayFast.packedGroup 6 0x96c30280a507b6124c02a805306c2110c60485790f92143451c4083886a334c12f80850046161c01880830ac6093a041c08308de161c669825f0056008c01883530ca2023c006850f149e15e42f68a9e811f003c0478605168a2c9c34c40838b0e123435a8cd3004600c412f80850e1200ac29d85410a1e2a7c00784bd0afa292c33f856300a6020c30283db0926300c0c08cf508ce22fc199456383060f6c12d448d891a190c2a0453d8cfe2bfc1c4452d8c0a01fc698869883030604052805306c10f6e302870909260dca1a9ccd30056161c2b1800f00aa15f2156c6030316078a13fc6790fde36d20a5c7550e5a1e92042c257010a097a0a3c3db07be2d02042c1470046021412d8605049e00c41c0802b0b0e0ff40a582e105be0a4429e835301360484669828304fe1ae415686f7072e13043fe88030b921f541c686630ebe10fc5228698898321d443d86630ebe1d0419b4353849e096c01580230b0e0364085810102ea302c02f85790afa14b41a985c710010d4e018805d06a61b84260453d8b0e0dbc153810082970ff404283810056161c286814b020205d4692857889831d044e8414b8a1a008c042825b049e00c41c0858701360dbc669814b098200d429d44c18d6e0ff43028a2505ae0ad41ed89b709271d7c1554147810a0e042c3849319a609ec6004085870200ac0118587145e02140a3850f0ac615e42f6824f09821acc37c86f507fa14f416c856f04f221d4635453d87020ff429e8bf10b8f31bc3b445c5835607822e1c02b0b0e158c2bd857d177e003a2b6c7030c39158e0158587028e349a146c741157505e63e383888057008c2c3803100561acc3c686f30dde1bc4146870904be05e42b18181145e15dc2b6856f87fa093c16c827918de2004401887b0faa16cc344456d82f2161c01586f1004600c414687090ac628bc2bb825f0dde1bcc3c6853d18de093a2b1c02300620a34384802b0de60e045f74179804600c4146870900561bcc0bb817917dd14f61c083fd17e22002249c10f0bb90a36146825a8557198c553401b8036324a146c25f0e9e008c01886050ac500ae015824e850b0d0419f82971a7500ae12f825b00561d3c01180310c0a15bc1c0828501b2042c080810f021a0a3443d849307fa198c5538a2505be302c1558c62850b008c018802b0e9e161c0c1856d050a14f429d86630b96186c5128aa68adf096c011860500621d3c2b3449182a20da40c142858b0e334c0ba8490803b0b34167829707520074142402b84be00c4011874f0056020c30280850acf1c242b1402b84be00ac287808f0046181401889bb0e9e158e667869a805700ac12d4493886a1e1a015c58702020184011802b0c0a1a6c4e48b09092634d426e44938056008c30280310b0e040403081770e12024424944d78c221e2a249c53d0d362724584853b08de172c24984d70b6a1b4424b8b070bde179c1fe8800805705dc2c381010a7a008c31b87b91b122c1c2f485f1020214f431b86a5020200ac29d84930da21fea015c02b0a75132e0278055160d10d63e28388851b1d0421589d0840700c454f81d18d36035e3a08b0c8047161c2b1863b004612cc2b9856f020214f40b6853a812727f43e140238c76161c0498cd30046171c61b85c51895024e0498c768047008c2da409b8702060a011c63b0b0e2c1c6c4809b1a6e19442b1874f0062175c33f85e70bde13a42788dc9090a018404e808702021e2c055843f0ace1c9c52980d703de10d430085c3004608dc2658907120a22b414988b712422ac45158c6d0fb60b3416481db10a204e43c840239b12026c30085870cfe34dc2b185e709d212143c5803109e202746e48101010e018451e85d70ca21d3c0e680230dfe0a5c166891f13da1e940e8864d0e820df429f41d183de00c43248bdf04060744146876a899710fc0188237120e24144568921156228ac0ed87290995170e3ce8d88886b10fc278809d010e13a42378695138a273c4e1890b0eea2ab411b8851086a0f941f481cb1002200c3dd887b0b86346221ac0310d2a273c49188ed09e2027403081e3086a1ca637f8c5c886b270c55684f1013a021c21f89cf0eea0184274846f086a132a2b3c63b0b0e2c1c33f8d370ac6179c27484850f1610fc6e4810109e2021c04e806108de00c46c485ef0bae026c328874f0f2e1b6439484350eca159c011823703de035c17185630f1600c43cb86d91b12026c69b86510e9e1df40ed879d87ca200c43d864d04ad1df621f88eb11ca24ec556833b1af22144149863319b5008e33f8d370ac6161c2f384e9090a1e2c21f84f1010e02ac04e8dc9020228f42f785d7013619443a781ad0356008c47d8a291af221443ef8cdb1402202c31980070c922f7c43d8213051a200c079876b1751008e490809b1a6e19fc2b185870bce13a4242878b006213c404e8dc90202021c030846f147a36242f785d70ca21d3c3be8a27145a297412b81ab035a02ac326802317be21ec5c28a69051a200c0fa8ba9042a100c3b584251291008e3268bdf10f60a344018ba90ed603cc011477d835a10fc6bc877d10a1159e3cb86d9087e13c404e80610e9e241c48288ad12422ac45158d7910a2159c0ed81ad0efb1f7c66d8a011022204c4b2819713311d9604d85630e9e18ec2c38b070ca2362469b85d70cfe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d445ce8522858324fc114833d124e0bc2032c69719a22c6c4e789c90dfe1c140328071058223444588ab902de0cf43d480db0ce11f6e39f8aca8abb13cc2ae84ee8fa71d3c3af8b6c8fa300c443f88410e9720f42e6864a8e831d2c3a08030856f045415b429f853e0bca3d2c38316751e7601687430ebe2b2a3ccc13100f6246c0b5818b16e11e5e44088428f2336243c6c5890d511df63e288048eeb1cdc27c852480db127403688a68b3f0e142cf476b885208623b4c6530d2d1d961bf8b3a8bff1a6c0b885ff0e8f2ef44d047278f8a34a442b8bc28e4b28a4590471185b20b841ef8b3e8e0f0bd419546f9907a21bc40386970ff6270c3eb8d9e8deb0ca417a8bcc8b37084c0c58217074a23a219ac3350d6e1e6200dc01b0cf106e64c881b88407080c3dc4395872a166a378c36b0f690ef62c083bc878f21d41e346ef888622fa157c873055d0ebe21283ae8ab7156c50d46eb8722290a370c3fd13b910562c1841486d30da446c435786da0d5a367c8810d9d1a863f786a08d571fbc3a346a59b7219e234ac877182119d62c98cea8b8f1d842e344cd90e61332323c87314f918ee3af88e28c3b0d9c549461b90f633ca309c36d198115ae2c1856a8c2300fc5d6438d90e60e322f6c38317a517a63c98bc48bc31e4c5e4420786ce33d20c6c0bb031907ee0d381fa81a7034c10345dd88e61c1c26e40c18182093a2e7c2f706bd172e3d687ab0e7e1d8400545c78e9e1d7422b835e8b8707d411b414b8e12052c4f085230eb622622cdc94b17ca0d7a2c3c73f0f5115be40e8a908ac7357455245578e5e32e225ec72d19221ea2250c6ff0eb21eaa057c219042a02bc0ff448d8fae2002240c73b1715104e23886030316253a1d6c87b10862c1459542d58cc6002c3a1875f066e17dc6ee858d1b3a3092023c6630ebe35e416a87a88047008c1d6804708261f945e1881d10de2ca223cc439052619d40424467967a20fa209c8731bb5011e0118047075b1f243e2845103d71e1c4398b4110d6166a023cddd075a07ac011804700150fce2e783ba87b711cc23886ea879b3144543841e808f03e44398743100a2f7c1f28ba907fe0ff4201881d00fe1c243b1838f12f21d3c23887a713d627d44f68a5d14fe23b4491897b0a4a078416684db0bc20f3402380a4875b07ac011800b075a309c36443bf903a2a921d6c8730f921f143f98787075907ae011887303d61f243e2878715ca0eb62288b4083d7002c01181eb0e861e541d68873103a0efc3fe83f30c0a2aea1d6c873154a298c41f874f167a1fec3098447077e327a0f5c8730c8e210a011c6850ca2002c12d8257075a008c0f583d390de21cc3c3885f1a510eb633f85b50f8e21cc1fe83810ffa21cc431846c83d7002c33f85b50f8e095c342825b0ca221cc011886f0056216441e404d8272013414a8ce4834b01a409c81ab052a229a0b3c1e5162611fa0a0c42503120862086c43907ce06b41e9410b84ca0692052cb15169e16c418984ff0e49021621c83e7035a0a4c459408380c2021c0558c8e805721cc1c68ba90ffd008e6ee807f0e121d0c07c838f0d2625e44e289cf139211cc52e8a7f11da2ae4584841f0a4a2e643d384db162a1c6437286b0801700c401180850e12097c0058101021e043401c824f1bba00ac328825b075a194434c89cf13922c2403f88ed1732248c47f80310e7a1cc43a08709071e194426d84dd0106175c33f855705560b2c34c86e5062a099c40a89c2810716d434481788057008c12f824f00160214087810b19a600ac2c385c30afa125c6ee80310e12096c03f84db12f627b401887090a5a1eb433187410869006e01886510cfe16d40bc87411579002e127801b00160024011803104be021438485871bba020c0a08693139e27244768b09014a023c0a883730306096c66a8a4f14f6095c5cc84dd153e342c2eb8693139e242c38483ad03d61b1c388875714e222644b98b4f095a07cc0228166814b161c00d80a50cfe2a7c50540a5805602921a9c45103031f241c4417d8cfe05f20a0c08304be00ac3288663014b21cc1c481790f9216d4228817c811f198c3af85168107097c018801b0022008c042870904ae096c302807f0d3627144e789c9155623b455c8b091a162e6426e84db011e12840d581dd03162784041408f810a008c01887090036004412f825704b6181403f869b139e23b44e48b0909ba136c24b8b991a16242c4e28aab0056161c5c780a50bae19740d7808f03c208d411b83e5024210c42be8689136d02962378031014a020c35587390d9612b441c897302fd02962db864d0a81020e2408967127225ac4a08a7713f605fc40786c48037093c12b825f010600c46698023010a1c24015858704b6181403f869b13922c2426d84970af215f42878651001e00e4047818300a6006a047c37d0e820eb200dc5870056008c018825f010a1c2403f86050d36272458484db092e15f4328857909ea13744e788ed1732342c48589c514ba2ad400d84930d1220ec1b0835d0bae10c4171841308f2250c11c8901118602b40a0401b8ca200c4302807f0e121a6c4e48b0909ba273c4768d0b1572271452e867f0b6a16dc602851702962784671875b113225ac5a784810846006a041ccd3004600c412f80850e1200ac2c380830b8614f443d824f0ac6) (ReplayFast.packedGroup 6 0x1c1453f8899142627ec1b480c70f8616f4293851f01ca142a063c38b018d05ee30085fb1345047e3aa8743142a338c1b483490f7a1b2c4f589f314fe2ad4293851f0d2e03945fa40c784ca109c41a87f3063500de3af86630fb5002612b8381013a16340048cd30306002c084811f018e093c12f803717de3004154817b0daa125435c878b19de16cc344852e82f716346d74037801604241c0858d013a0024669824f0b7e060c08f800d04be0ff45f78c01181600bc40087fd0bee1302017c3df0dee0ad2004c09d070204242c68009006e05ec01a8283005e0dbc0c1824f04be13cc27685f7096215cc2b88bef0c32130415a82d5028d05ee04e838118010426084847b02f6021c17b837d065d11ee084858d09222f6c07f4109821221bc392410986fa163412785bf08f60424437800b06fa21d42c689b7100a11443e783b7184a0ccc25980fe8e4b04241be858d049e16fc23d8875136e20143e684508e2b027413e82e082130df42c6824f0b7e097c12b800b08ca11ac1fe8ba907ee11ec437860902121c5417d808709e213cc25988cc8e2b0cbc195817b174104262c686230fc21ae417e8109065d188e3c387fb165a1f542e888211b7a13a2304c875198e182440e874a8c13331c4398ba9160a192a23dc00b0ebe093c12b825f087e198c3ed869710f6270c5568d7910a21f5c4038dd108f516fe0648af48b771bfc38286b088130d04204833c827b1d8427b86530d2e33444e486ff0e0a265455c85510a96155c09e88908b6f1ea43d585570e761bfc44c4517932a305a208c661027e10fc20885fb14b6326a208c13f0cc21d8421f8411067e16ec62183410a2e16dc3828cd08a2f181428b45bb8e2a1c843d48551132e27ca2dbc297087e1d8409f89651122280457185bf132a1c92208c661127a24ec4cb88ad156a28a42a882391a3e214441d841118ad10ce2198a6e8b2b0fa464e43ff89ee19942a8425b84d231d200ac01504b50f1e3308aca86d31d04417883908422062150c66b16bd09ae38e862f1665012e450892d04ba0d0c02582a084bb02fc178425386fa110c17a832b065e0da4017814919d109363318cd100fa1d74005407d8e862af2038c7431575007e3308aa6802b09ac43d83ff003e093412e81a704a600fc00a86230b2a272455c8071113a0d9c2244071803e093412e81a704a600fc00a83ff04d6188c2ca89cf11a2184443d817300fa1df4038816f0252048c44f896d13922ae44e28a7f150a0f1c66081eb06ce14f41a487430b6a149c2db847e8b2b21ec6628697150a1944330877d03d509ae1ff801f049a09740d38253007e00542a18cc50d2e1a6c1388a8510ea194432e8a5916da201c1358a210e9a02263a0808884d700fc46888ff02de22cc115826b1341150e01f89c5139e272453f88d1157205bc0b989e10252048c038889b113e169c00d873f0a4a1eb438c81928037272455c803f139e23440b78123025205cc038889f0b4e1d3c03e8061024218444e28baf0b022bb42bc857b0966052c44e87410856006c1628322829716044ea8c7e803f093412e81a704a600fc61788cf13e62b4c4e4888f007a00541ff8595003e060434b82710d3619740a58c851a8d052e4d088bd029618220fcc5a706820a4c58a401f803e0ffc126825d034e094c01f8c2f119e27cc56989c9118e2ab456288c914ba223c01e812f002a22ec34b82710d362784311865d0a8633b41cb840311861eac2d387a90dfe24b439688991342317c2dd842904262d3c0f8822d03f1230e6718d47134522ee126803d0b2a0f1c30d459587fe093412e81a704a600fc61788cf13e62b4c4e488c914fe223c01e8015018a165245cc795100511ee3258840818b1a5c138869b13c21cfc3d4865d19c6268c2dc8526803f0ffc126825d034e094c01f8c2f15a627244638ac515be232453f8baf14ba223c01e812f002a03141c388b90e861494293810b08da10c422384510f9222ec00f8213062607c445f847b0d2617dc32348bf85d21d5419f447b8cc2142c5fa898508f611f46718b94803f083411c86570cba007a45dcbaf14ba0864191818504c60eea45cc24d04ba069c129803f002a0e1c06283ff111e00f41a9846c916f12c427848b382de05cc03887b0914f12bc25989d51985227601f8349068a222c538889d113601c446b8172913b00fc51f489b8252048c534488f807a21d2408c7410cc633146b489c914d22042445c6ff063115de2c0857683530bd40d448798cc21d845654871824235641b040cd86c203341ad412d825a299a435c0650d2e04ac4e4889f1572169a2ffc75f19a21eac5f186550cb627d44f980e711a22ad42ff4143800e227c53488c30d62338c3ac814290c7054c17b835890b3036c67c46238bee188c312807d190d215e05c8b6090771954317885090571c7440b437b8cbe04cc5ac837b118d209e5ac8ad51a3d208e0738bbc8f3b208c32a879c904700b43a1874781de005e3af87a913d627d44f98a7f11a22ad4293817302de1a6c34b80170b72196c3a348158e862c3a1cac2f50729204655c81b48cd3176c3348552888b11143af876110e6207434287d28fe70ba440c47ed8cbe1d7456543cb87961f7a264c1130a710ea621587430d2e13244e289c914ba2ebc5558ab904320c8c1d48b5a8d3f03bc39f869e8ce3)) (q (ReplayFast.packedGroup 6 0x2fc465a82d9100221d4131812d04da0a3c15a8580851f055c27486d50f1630a41ae426d82ae018427184af096213843cd830504da0f744648359175e3222141c605006a1a2c05585f701ca051c13480a700c226bc3a086010bf60aa4449828f0f760b54096828309c612bc270830511922b4c4678aab139227cc3d48697108e20ba136c0d901e209b2182c173188a0364136c50f0c8a14e2096c741025a09b216ac875069504b64fa89f311a22ad40b981710ed203a4096428391260aa4134836d02ae0a0c401887505aa194418286b90f1614442bc8c490b010c160ab87cd0da20e5c60484e90602157c1af428385520db43f8846d0696302402e86eb05061ae2147c0a7135e1d0430285f71002201443a805d0f3617c414782d582ae15dc15acc490cc60922141c6b505050a3e3ae87a913ea23445bf817085071e2c0ab85110afd00d605385f70c0a03940a3836d0e820b8416f82a911260a9c1418801100a21d43cd85b30be213c427786d5006a12543f685808507302c1db86d3006a0e5c60487d50d7213bc2d9830309861e2c2ae835e84d30db404e800905c20b7c1548893054e09a460583b70da600d43ea8d2309dd09a6400880510ea1e6c2d985f109e213bc2d18596828f03943a080a704d21d843d489f3156a27d446881470c0217ec3b489a10506093a134c147014e03943a086050c0217ec004826910ea1d7c3d489f513e6234455a8d5305070a3c06e80e9177a2424031817084d3029c3a086010bf617dc40287bb04d20a0c3af86550f5226844f589f5155623444588839105e212c14780e9061e2ef419f428f82e605bc0378bbc85071d0433982490c5618b4076842b106e29e410b4269900a1eec3a082490d2e10ac574425b8faa1ae42e88282828f029c07287410bee096c43a83110c0a03941348009025e029c3a0825b0bee21d440187e1100a051c2d08b050ba20bb435c88210f0e2db43288b37050603c463d42838b0226b428684b30991047e30085fb13ea27cc4688ab5023e09c44d04269814e1d0443c425b8ebe16120a3c0a70e821f5c0238794823f30bc65b83cf01ba133a072c605014e18042fd85f710f6071402b8803051e0e0406880010f29034602b828f070221ec40187d7038a2f7c225824901da047c3ce80e50402034443d81c510062f7c3be83b9089616040a383970fd633ca068c41701a20c12100c5810b6a065625785f3147a295a0a3c2010d161a3208fc87b117103965ac88cf13e6231c5568b110ec204cc32f837b0f5621343d485530e7a1b7c13540a78c0a17dc0d38885014e201408f87bb04922bd42c5814701ca1b840ca828f00ad06563a0842b15d236a20a3c8850f6a1d3c40187d719c236a44e18aad1aca2c82072c605110a167c03c80a7023e2bd42c58031034e092407785f702e623245d78a7f028e03165ef844b08d9029e30288850b3e0ff406280e50eca04742c580a706ea2bd2072c1a7049200c430288850b3e03946d489cf11a20ff403c845481cb065435d8031018a1814442859f07fa01e41f286010bf622d4077825b0f6a1d3c3c1813316b2232446388cb175e29fc5628b11123e051c072873304d20a5c14a8b731122153a134c2c91a1e0cf2072c5270a4a03945b980211b6d096e0188605110a167c07781950d7603141fe86010bf60dfc5da8741085623240f28a7f01c9065601880c5034e1814442859f07fa01e4202813302e223245698baf14fe27246d48c1306fe03c412d40c5910a18142fb8195018a09920cac3ed175222140d380310d6634a43e28843107a20743cd85b30c960922062cba908061814442859f07fa01e40d380310c0217ec202813302e223244638a5d158a03143da8c1304921d3c077837b087613ec27b88950b35031606288b4823f1814442859f00620dfc078838318e2231c56288c914ba0dd40d385fb0bee047c31d80a70efa0924132813317560dec21d84fb09ee166c0ca8425114909962c585d2814f00c40788c7115a627244648a7f00f218142fb87410d2e149c2928d570ca211bc27a80a70b1613cc26580a0823f181444285f70b3e00c41bf80f1070631c44648a7f175e069c1f0811f04b709240a3c6050c0217ec3a0842b03ca0c8c13480e4823f2214086c8030fc607142da40c586fe00c443d86050b3e03bc5da88c914fe1dd4465891f118e2c441c1807906ea04cc30085fb07ca2ea420180c5021a20743e8410d8cbe1dbc2a985510dbe30ac3a48b7281cb12fc2458526818f259c23f40c58b2a0b3c12d82cc806f00dc0a88373021200240638257001603e42c6825f075219443318a590afa301403ec875096212cc0a382b2806f042400482570016031c07c8037126a2ebc4c78ab513d6031412f40378212002406382570016005403e825f01f200dc1d488150cae05ea03ec25700120424005807d04bd031e2c683850b7d01f600a80f90e820f345b38949087210ac19182690e6a29c468881e5034e338c37f807100fa167430085fb0cae299a01bc037018e24d44998ab5143a09c434d817b023d031e3ad875501ca031c50e8a1f15722ad41a4869b01ef05ec53840e58eb61d5401b87430b5e09c44e789c913862ae41a4889914e228144b987dd095204340d280e516ce1662072c0f701ca29a2063c75b0eaa00dc3a1811f130a05ec34d8abb138a) (ReplayFast.packedGroup 6 0xbc124426b95da08041de84e48403160425784e10c8a1502013c0270ba9053e01780a70052005c0a7800b00f2059e4d78248829f029c3a086050c0217ec08f8257029e163421580f9075219440b389eb0f521d3c2bd84f50a4a26444c68937143a2d9c5ad416781f229745d78a7f042e149c3168d2f02cd047e3a0807901e23114624826f1192233c37f870514fe27cc29287a9008f1c6431480f6805f005c05380290c0a18042fd85f7023e1d040178875100620143f187bb008e00dc03c89af060a03c4622826f11921bfc3828a7f15561494135882e808f00bc43a8047150a005c10082838cc2096e03c87ae81531d643a98a70805f029c08f80290e8217e4017811f008e00a400b80a70c0a17dc01b80a904b601e44d78581060a12bc27884e91afe0a0c242878b14921ae2182c645050a12cc14ec11309c90a162c08c38805f029c08f80290e82011c00b86050bee200c402823f00f226bc14e81470b0200bc1c887cd0f16096c3cd86b90bde17c45c8425b8c0a01e40a385810bee0c1445b402f8b02096c01787d50b6626b4258879a805f1acc368802f0f35096e3f487eb0c8a1ddc12d423f8fda00da08fc047005218142fb887b17be07143be880318120ee408f820186e611b208fc795014e302443d8017048a16d43f387eb0d720e5c181841d043a2102023c029002e029c2fb811f10f62f7c0238001070e31aa023c5f7002e00a408f887b10061f5c05386050c0217ec0bb875f0cc610fc0238d790e861cf4516800b121622c409f841107aa0a144d0417790f6043208fc0a70c0a1d0408f8879006d047e08f81b715aa07a2014c017014e181430085fb005205dc43a887b0ebe0804000866306220422100c0a7049e01941244177802e029c01486050bee200c0bb8079047e0004124806517be07143be844b0772355c25d86b91082192c69b82010b02229c286823d160d0bb62db80ef171227d211fc5f7100a200c3f18777014e005c01485f7100618140bb834f021a114c3f187e100f2201435c870f0b6a1f3c1768821037e08fc3e987630f0e04cc0b88b1b119e194c4f9817b13c2064c3d5436f8dfe0ec21a7c1b704c22b4c46789c913e62b940f4c9e104e205ec67187a90f561cb40c94177900a0df4084824f0ec205dc4db845110da0edc1e3873f021e0cca0bbc76110061f5c21f81e9164101963af86010bf601e4032865519fa26840a589f511a205cc411817080cb1d7c0328697024a273c43588d101ce05ca0a5c7a913c2222c049c72d14e100a62fb874d014e1814014810904d20d9c00b86010bf6024c2cb810f0296060c5f680868297165c0a4817710d1024e3ae865f0e7e36a44e289c913862aac55c8aad0f461bfc3828a89105e21343dd848c805317dc3a68269002e029c30286010bf601e41a780290126160457684f109e612cc242878b02950da654289b68053005c03c80a70bee09a430085fb069e00a4049c0930492051e3318cc51ad21f6c58d89cf13921d5c3a8814681271cfc077817304de232456986ff0e0a2aac4e48a89105e20d434b842919fa024a1a7c65f0eba0c4618886ff19a100a61a785f704d20d9c00b80a70c0a1604014866301fe045c2728bfd0c8a0f4468d86b881ff150c34b40298c0a16041a7801700f217dc134824901fe121427484b3014236ac0148dc309c903fe1b386b90f160be407f434f802e029c2fb826906ce181430085fb0db21acc18283110f1632ac2c084b1056228f405043118fda1d7432f87390e5a22645448a0513421da44e18aad109a0f2c428430580f218142fb86630f5e0bfe35986b71afe1e2c2c084b1147a13a414180a10afa014c26242b58f1632aa14ec75d02620a3e63087a885070884659858109d109a61b3887b0891051e09188d115721dec4f089d881ff2e0c657403580a6368a017c5f109d1005e01780350c0a17dc0538103002e03fc34582f706ee051c16c827918120d645ba832e828f0b4c30e40ff80820ddc17082df04f609f467882a9054e169427884f3098616cc24a404186ee1c5404e82df05520a9c35c80ff17f900be2fb8605006a040c1bb826904f609f40a38041013a0b7c37b83df005e1e6c02f85b31b9213bc24a85968083051c01a826904fa09e42fb86050206029c00b875d0cbe0ddc02087db05060b7c37b83df005e1ae41cb805f05fa13c42778531065d051e01a826904fa09e42fb86050206005c1bb8803100221ec3ea85b30ba2051c102c2df040a13ba141c0611aad09a62fb8605006a040c00b83771802051e0308d570139040e1bb8875136e200c54284510fc209e4388401784d200d41bb860502060b8413c8109014e0b7c0a380010082092400b89a704db27541974269806a0ddc302810305c209e408480a705be051c000804104fa09ec2fb82ff072e092417d82fd002e160425c414784fa09ec13c8c090f1606641a7829c808300d41bb85f710f611b40628c090cc60102081c0350c0a04241bb80a70bee1a2c081814710f609840624147814e181401a81090d160264081814702ae066430e41478c0a000452b80170b02143c09684e1020e14ea096c581187615da00bc75f0fb603bc39f8655002d040e072800104910396081837705ee055c0cc8328806b181405386010bf617dc0728741028e0db4134803500c21a2c4d780ab0506))) (q (q (ReplayFast.packedGroup 6 0x5c1fe83f7175203840178047023e019443a845100be07a402785810d0a003420c82fd154a1d8c04987f5090a1b5c27483270aca14ea006c01708d20032049c6b90fc2188a027c05f002e0ff407080790266013c0b8400d808e00bc13685f70c0a005c1fe83f717520384017804700ca114402f80a7023e07a40068079065e03640b98ad313921a5c328804f0b0212cc6d28b06809f005c1fe80a701c2047c46789f313c22b4c4e4869707ca01e402f88cb123e1ca43b086530f5205ec049400d847a1074410826d001a013c02d832f17ae14c4277405f802e0fdc0328451006a011c01783fd01c22ea430285f706ce0bd4130805f02b209b202fc2f506ce081c1ca805f19dd019608f8047005e005c1fe80e1006a029c30285f700ca03fc5d483fd05ea0d9c197832b13aa04540ac868f040e017e242805f00a613ba09ec32f056e0caa08fc017005e0ff40708079014e00d45d483f70c0a17dc43d811f04c2112c016813d0fea20f4421841b153e355c2c08194827b00d4070804710f6047c13080a7002e00b401783fd00f218142fb813d1aae160445385690906121c27885b5014207042fa413d9aae374469b411f90f6005c01783fd01c201e4053803517520fdc30286010bf6114440e84350c36158c3f186831aea194429e803f1ab21d3c3c4861116ee2b7446488c71196297456f8ac5123e14140cb821303de1072023c02f002e0ff40708079006a2ea41fb80a70c0a09144d7887508a220741c487f5154a098426f402f802e0ff40708079014e00d430286010bf617dc023802e818f1c8427e831d14ee099c063402f90f60ff40778173119e27cc56989c91196247c5d483f707ca00bc08f8451103a03dc2b1885f0ca20f4c69487890e5204cc5bb8b730e0a1cec3d3411f81de05cc56989c9198a1a5c016865505da2682017c74f01ee331401740f790f62ea440e8d5d0621011e00b83fd014e038403c803501de05cc46789f315a627244648a7f0d2e1cfc4f087ad0a4a1ea437f804681c300d400b83fd014e181430085fb0bee093c08f866101c21a5c4e289c914fe2ae409e814f01ed05d617a837d0b8e05d4197414f8e7e1ea44f087590ea62dcc4ac85250a3e259c07a847e827b00d4127811f0cc2029c070869713922ae44e28aab14ba18042fd842b0e82035c3f68c91106a2d6c3858189042903de5d4837d0279038600b8ba90c0a17dc070837d01ee04f62cb810f065e0bf417d8087097103de01a80e106fa093c08f80a701ee17e430440f7806a03841be8017049e047c3308ba907ee0ff405386050bf61cbc39d86090eba094c09e8cd102f6064a070c01707ee093c08f887b01c211445d4881d01e61d3c1fe80a70cc200d430085fb0d2e27144e789c914ba242c458899515720d2456687a9086a1cc43c4813f0aa6154428280f7029d03ce5b68d750d0d038605381c30e7a1cc407080a7002e0ff4127811f0cc200d45d484030c0217ec662824d138a273c37f8a5d121629c444c89a303ea2e1c1098425039a2d3c21e823681c3029c0e187310e7a00d4127811f0cc2005c1fe86010bf603840798cc5049a273c37f85bb121629c444f89a3035604ec0fa82348387047c053875d0b0a093a08fc24f006a005c5d4840307fa029c30286010bf60424005803701f21d0c0118cc50cc627144e789c9049a2b345d7890b15721bfc3828751021606d444c8b4f134606b421e85c281af035c34b4035802e11ac1248257006a198c053801707fa18142fb80790002047c10e825b0386312432441c387ee30241f68ba9108621043fa87c70f8a207c20c878b0b6a1ae425786fb08d20ac41af81c302ae17d400782091479096e33187ae843b00d408f801707ee029c0008c0907fa01e45d483e50c0a0d9c19a825b0e9e198c3c587c50df1047e00b80a700020ff403c8ba9028e047c17a83671819047e00b83fd00f2029c3a0811f02e62b4c46789c913e609c40bd81b4823f03740748810806b005c1fb845107da2ea41fe80a70c0a18042fd85f704ae01e401a881d023e1d3c6ac8171050a231c46587890f0e2b14588891f0cc215442a98283032e107410e8bc0832f100c1718867067a10e414b8295095625bc45e89430a06065c4b242838fea0a0a142c7c51a520a0e3f18466823f2ea440e83f708a20c446ba87f508cd00d600b83fd04ae01e4053846907ee11445d483e50c0a17dc0f4828f023e0a0c2c08793050a05c4090887106be0c04181841917ae2cb417f8034850b029c00b83fd03d20a0c3c98605023e16043a083f708a22ea41f685f715a6233c4e489f304e20d243d6817b0dfe29c4387834f0602106425c8b2d197e1d8c17f8035050a15c4602434f8f2616044b4835f00b2055c15982ff09710a3e17a853f066a1d3c6ac828e866b0bd4454835f00b20a44090811102e20ca46e388ca83d306dc56988cf139227cc0f440ff8cc603fa18bc0f10e8609ba12dc65f066a00b412d8256862321ec610802a861f152c2a980b90a11053e18b8313029d0c1611a8c55029f07c457c40f781e6038409f83e3127e07d419e830f042900be3af802c805303bc5c94017802e029c30285f7005200bc07b887b021a0924122824e81ef005c05380290bee1d040a7830508561fb443a88050f7620e450e8a1f15722ad41a487a90ed21d643a980f6860b) (ReplayFast.packedGroup 6 0x13a21cdc0d9002a01ec1378a25004a028a1a5c3fd110e0d2a029c3fd06da014a1c8c3fd110e05a63dc860d0c6e18f40b48387900a0e161db86d30fa90dee3a7875d048215ea1adc75d03fa18420b4c16904a102ee3a08a5d175e2aac10b831f106a18cc05d416982d2097a1a8c087090e05240c141698c7e05a447d8ad3002a00fc3dc8bb30c3e00fc0b9861100c20d420b4c63f0c7a1ee42eb816886a3160c257856b09d60d1e242878a82d30d1c01f821703e22e1c10c834f002a34340c5812900c626844d1892913fa19643a0816911922ebc555831f05e61c7c356898b106d0a661f3829905990d1e2158367174d0b262c087b90c16311a139c7510eae2262023c58104e60f44023856884e71604437800b006216cc2bc85750cfe34dc000815d194a28f400741958b02369a0bfc73b0e062aea0a6c0ef1765039e43d8c0e815f02bc56c40b58b5a03bc01880db01da039c0a68015001a062434d89c5139e272455588d1157202d441984bd06ce06540bf806100f233c45f7417f801a1a6c4e28aab139e23b456c81e1008605fa0cac20b07ca00c4006869b139e23444e281950b5a1f0c4fb89ff12fe03ec28386350caa1d320eac4d507f505360a6818900290536077862b0d2e273c46889c514ba202c40788070416036c076803f01ce00540ea880b08a600c4315880f0b5e053403c82fa829b114c006869713922ae44e7892311da2b640f08043029a29a4488827305920bee1bb822390ea303a0eac453001a0f940ea8ad9037a2e6c1f3887506ee11b20dec453038604ac34287930e5502d605a817100c605fe53482fa816b2ef44fd86c4815f02d40578014816b2ac46a240af83ba02bc118822314be1a4a057c1dd0086078c1e180b501ce036c5348229000e27f40bf88ef0d36236c4e281bd14ba2aac2d585af042a02bc1c58ae0816b07740f183c3016a23ec5698172816b010c1098219016a108c214817f114a23842d781bc844700fc1118212850f00540068ad884ef06241ce81e284e709cc4f0827683db0d4c0f5c53d02fb10d40f5416180f200fc0b440238ebe1d843a78015068e05f4002867904be01e401f812f02d2232453f802301ee1cfc292852709ea11bc0f685890c3e15ec2ba84b302c235fc27941ed82fa1d841a3800504be00fc011801500f204bc0b488c914ba232c558897b01ee0d3c53f873f0a4e1494463875b0eaa1c245c684750d62338c0f684c7044f342c5cc8b1483db069426d889f0bfa13fc113405b8af615d424b805b034a36040b040f78ebe1d8433c874f0b06185c35486ab08ca1a82011c75f068e001401187e30c722d4a011c75f0ec219e43a78b4108a2185c3e4802a800b05f400a8761001a0a1c0058005006e1cfc3848aba800b0a1c3af876101ee10c40118761050e002c00a800d02fa042434d807f0e121d6c3aa8761139e2724485892316120a142ee84db03da338c002813512e6326c25640f78ec20a1c1a3875f0e9e008c1a8837d071a11b43fb80f686a3008c5d4837d08d90cc640e8d38850f0054130817d868e093c19880ff8ebe1d843428453088a1d3c5a080ff03d605f45d487e50b6a0e5c2368387151e0a1c1f94331802a0d1c3af845304a2003412787610d0a1f4c403869b032a0cc467143478ebe21d2104c259006b092400a8079025e005401a8ad8823f005403c85230f521d0439f811f022e0d1c4e788d11b5a05c409081330b02139432283d10d01047e08f89e10f521cb4538801500f20cc41288001007e04bc6d688c9118e29745558ac503f3278408f87a90e5a226419f834f041210a458a843903f108261a789fb1426317c5c382190b562064104434f884607cc10b4331802a01e4006869b15b2273c092812b11a229a40738330868f005412c80350d350cfe4f0811f0d621d542d3433182de05cc092812b06610c9e31c878c86230d9413e805385c20b642aa805313a90c0e33585508177103c05d88a4860322ac5ac42ff98a60b8217ec03d048d0bee4fe86c485db340c00742db8cde148215bc9ef14390a8e13d800e83370e6c1cf8015033609440068249049e03bc51b419b802a0fa41cd839f0546066c12c825f01de086447d88fd131a287c15b873f18790ade1b6825901de221c00a832103f629d455b874f171a1e620cdc2a30336097a151c015001a0adc0d3419b873600541cf812f054600340cd82b78e7e1a6c5308c3c854704bc12c80ef043223ec56982a285631a9c67042a381de05ba147c8510dc6213a142c0770a350a0e596805906b61f843f282b284e30e5c1fc856084db1d74391426581d6220a12dc2a7011a0b7a129c753054509363b0833e847b0cbc17a835117ed087622b82a4832b1ce40ca420983121b120f7c6b10eb2169a07dc8c101f6070c44f41e986ca34b40bd41c380c62c8a0e0c7590ea622620cbc8c9119e2aac4f9882f106a1eb41d38780832b27144e48aab157220bc35f87ac83272de452386b882f70d945f541558f0e21cc65f414f8aae1eb43d4875b0a2504b61b2815d054e0b7c16d83f904fa0bd43c5835c823f1bfc3ad87aa822b1cec1a340ff8f921f1422c81ea812712bc258811d04ca1df41ec8d2880cb12bc32284e480bf002c018878700021e2a027c58109d228f44d68a571a6e2c1c29480478a56139200bc1550259003630285f7014e)) (q (ReplayFast.packedGroup 6 0x198434b843108a2273c13c88b106520b8c16c82910685041e029800b00620244047801b0cde10fc00a82570ec204fc12f8697139e27244e1890b11622654556823b1262326c16d8ae310a2214c0d6849b10121f7c0258a088123006c6788053021e0ddc1fe84d5012230241038359034209c2029c01b0062023c00a807b00a636b408388c7158a04bc0008377044610c4228824d04f20b8c195410780a60ad4018808f00a6000433c8583002a01ec6d688c7158a04bc00d837707fa088c218844708a209e4199832b13aa041c17183090672143414884cb05ad09fe00d83fd0b0600c404780010d4209fa15ac08f002a01ec6d6805f95a62724093405380360ddc029805f06f2023c018801b056a0c465428222856b04c400a807b007e05ac4638aad16222b7c3ae8ae3093619bc0988015110e303c2188c09174608e4429839903e6266202fc35d00a7014c04783a90569014e00d8cf1011e0ff4188888700be258c454839704f2014a1d4c26100290de615a825906bb023c00a807b001a328215ac11700360ff426a8311056a05ea0ddc1bb0949024608783790292024458e43198cc2003434c42ef94e215b418c42b582ba006c1538365011e017c1ae812d05f20bd402a86b9072e1fa437d42a395aa2eca143c79306ca0fd41fc821d05ea05740ab82a30651023e047824e83430bdc5174127801a1a6a047c08f04a104963678620811f00c4093801500f6003412483a9034204940478133050d049603d869b015e2b644e289c9030e04ac0928aab157229a425e82ee834300c4093801500f60034124801b056a1c0c37e81a1015e07ac56c81870256049444f42b5824e00c400a807b0bfe0922093c01b049200c400a807b005a26bc678836d001a0ea41fe8311056a1a6c4e28a5d1b6627245848ab9139e2344555807b015e2b6425e8bb3164a062c05a812714d224244d0856d13e10bbe2b682ee8763275426a41eb83d61ac21d4c24f04a20054006824900360ea40d0c1a101da0ebe4558bb2834321ec00a8377181e2bcc2258aeb169a190c0d043a98d362b5403d80af04222eca1d1c7410ebe2c3a0eac15f03a90abe3aa875b0d610aae4e7869a83ab135c0ea41eb8e5a1a6c3a88b0c820b2f7419e40f38cbe1d74553408f830211640f54051923e25ec53682cb0042136200dc01b002a01fc018870900a203cc005808f020a095c15583890f760ebc12f8015027e1d8403f8709001a19841eb897709360e8c5be87a70e7a22645a789311a0a10ca155c00b00621d8412f8015001a0aaa082c0f3049d03fe43d8ba90fea0efa047c0f3001600c4028801b10f6005403f8709021e0df404a8333001a098c127808f0cc20d4c23683e51afa1a4a079c051003621ec01880f30c7a2d3442082510002186c40e860d17521b32079c03100a2006c00a800d01e600040db835315a6272453981ea81e700540068051003621ec01880ff0acd014600d80310e120144005837301e6097a07bc44318122ea43e483ba81e700c4016887b002a003407b8a85086a1e2469c881d01e503de3ae82aa803f0dcc43d810f003d014600d8031005a005403f870901ee00fc0b988c71196233c56f8ab1123e25ec4f982af0c7a04f42ca85d902622df41cf875d0cde01443d3810515b613743638899169e0c160f984370471014630180310e1201fc01f8173119e27cc5be88cb12f627c4098891f118e2c4456f88c914ba0d54571830500a2073418943a78f8e1e5a1cfca8507122a541c8c81d08b904f643d884306ce2d3409e8c0916710abe018801b005a005413080f784b2006c06d8649006200b400a807f001a328407b89f3156a2ee40bec53d150a05f207bc70906921eb43d587310e9e03dc3ab82ae81ef3284538899f13c61dcc3318ad71b2e03a444d40db90f60d9c08b801f8666352c5fe86ef1a71006e00d825f0036221c01880db002a007c0db88cf13e603dc29140db8036097c00f80310036005403f870904b200fc5d988c91196233c52e8ab112f627cc06d8b991a16136c01f803104de2f8c4f0872d0dca22641a78b4e81b7005400f801b04b200fc0188bb3119e27cc4638adf11922974569807f0e1217dc2fe860301b507d62c186790f260e4206dc259007e00c41378be313c21cb406d813109421d740f7889912c2268433281f5069e08e41e4844081b71d3c12c88870b06036c542867907231aac35440db8062278401f888b04e629c454489a1130a2e1c0fa866712ae0d3c2148507169e048c1e4401f84a2006e00a80310e12003406d801b0722002c3b0801e8037005406d8031001a01fc384801b0016198434c89c5139e27244e18a5d11da2ae45848b9909ba095c68580310e121984296849d093612644f082531132254c2118b4e8037005406d8031001a01fc3848ca1051a0d9c00d88750f262a14130833588da0f9419a8ba8803700c4384807f051a2ee433189cf1392006c2968ad711a22c24022812302e6353c26e439b852630fa06dc39b0062093c00a800d00fe1c2412480af0d36061c56c8abb139e2724396873911a22c240b98b1f01b6050a1cec015001a0924057869b030e2aec4e7873912461ac44898a6c873700c400a800d0acd0e460978671004600d21c3c391006218f43dc83fd06da221c306863f0c6e14cc29a838700a61d0466e839b1baa) (ReplayFast.packedGroup 6 0x1e4650801902fa192433183ef1b2d006600a800d00321d0434d801b004a005400680310032009c03c8ca10b02273c4e488d1157201f40b88c710f52048444d80d90e9e06d45428875108a186424189ad040213ca013c01b07fa0094021802710de015a021c3fd002a00345dc82d4804f0ff416a80190e8200c44e48ab90f521eb436d8015004a273c468807d138a2aac5d7800d068a009c054808f0cc600544e788d100fa27145d7874106da003456b816f0086018403180dd071630041148263124e0bcc18d40a98cc6273c468807d121623b44e28baf0e82109c210804302461ec444d8b4f125629c43df81ad05e61b0c0ef823704160c72021c663139e234403e89c3155a242c56b816f00c6037453487bf0515009e36d89cf11a201f44e28aab175e1d040218027011f048c44d892b14e21afc36188310636203417940278cc6242c3a08ad7004e073c1d0823b109220c2021c663139e234403e89c3155a242c2138421004e048c3d8889b11e22d3c3df81ad078a08dc559884e804f198c468807d12162b5c0b78063039e0374534840a8033009400a800d0036045c0138079194200645dc86990f260a2200cc015004e01e401880db06ce009400689cf1392270c46888ed15722ab40b981711732048c09480fd0032078c0ee83e507d206bc118822f06d2278444581eb162a20344288aa304e62812013c3fd06ca006c12d8476804b09441278015001a00c401680270e9e074400a800d006200b40128249011e1a6c4e789c911a22ae4021408f86ce113c00d8cf117de218c3454027849e009c018802d002a003401282490856023a051c75d0cbe0cda047c8ab0e8200346c181c300fa29a455d869b138a27245558ab910721ea435f80a880fb01bc074817280ef272c34d40538692094c0f740278062009400a802d089e00341b3824f0492009c34d89cf1392234455c8223008701e412984a113c2070c0b9885914e1009e018824f04920054006802d004a347c4e789c911a22ae4013815902a6003c02183fd19e209ec67d4027804a00540068031049e347c4e48ab9139e2344227802d004e0924021c75d00f2070c0a5885902e5009e1b283fb1a5a0ec2012c01b02be009430f867b004e1e2c24282c9009e159466f40278036187c2c0857b0afa1434576850f095e12c4259848f0f7216d435c800f0f96009a012c15f003616040058031005a010c02985e10d0a17a42598aed0a1e003c0308025135e09aa029c031005a010c3a08015001a2c3c018802d0086002c03b81668087006c2c0836700a632ac0218cf10bc21a1403e405380361604047404381460d9c00a8053001a113c018802d0016057c00d8cab06be33c417a8ba9049202bc34d8ad90316061c4e789c91386234455c81730b4e052c06c80ad042202d444f8cfd1346139402280430c9a17344a8886f0919028e1b3801500a600342278031005a002c0af874f19560d7c1488cf105f20bd412480af0d362b640c58187031227144e789c91556234455c817313c202b41088b5b19221e840a1839d104a1d5c0de408f8f1612140478d7113a9023e00d85811af501de00d858100620184576837b1a6e21bc6ec40538016018403c81d5025a2752025cb150d62128c37681048037012c03b808f003600f412f401b80a6012c00d817903020d4c092404b80a6012c439801b07fa07b41a9835d070211b2025c015011e00340188077007a124c005804b04ad01de051825f00360ff416a805310f6006c1fe80a30016023c3308015001a00c43ae8d1f13862ab403b84311812214c3e4846280ef014c00d836d01cd012e01886fd0e060054006808f1a3e270c55689c91572273c476875d0cc2012c1a282ef197a28140838137027629a40c3807703ba06b40d7822f1a11041e018804b002a00340478d1f13922ae41a28cbd140a284c38182ef130a1bf44e18aad132a273c48588ed0eba19840298ae305421544268811915b610dc3ef884d0c5e205a051c08f020e04c400d80a300a6220412c8015006200fc5d988c7155a2c4456f863d06da0e7c3ae866f03ce126c07380150862302411d823907321f240f9883f1332201c42a411987aa345a083c0a300a61762051c015011e0984029864900360db443d809581ce2d3460440538096023c018874100a6002c04a8761078e097a04ac05304be006c1fe82d50062023c029800b002a0c644e48ab9132a27145558a5d0cc2012c3a0875d0f46095c2158bcb1a3a358c253856d130a29a424e830e80a7012c3a08015011e00c403d8053025e36b446488c7119e29745d78b1113e6028c5b787610e061bf41508095007e10ac68a8118812b025412c40a3812a09fc0294095856a014e029801b01232a141b6822280a700c4047804b0036014c01e836d002a01ec3a083fd04b2221c01f842b181e05cc1378c091192233c38186fd07322ebc4f98323068a098c4ac82d905c2243415382750022028a029c01500f61d040068bb90cc60a344e789c915ae0cdc38188d11572048c094875119620bba025c015011e006c018837700a6002c0878091027e095c3b08107012a2d743bf8661139e27244e1890b1162265455685530aa2126c4468931087e0f54428823b10561c740d6804b142d041e029800b00620244047801b021e041c0d0c761027e0ddc1fe825f0446)))) (q (q (q (ReplayFast.packedGroup 6 0x2e012800b0032006c00b80130712093c09f8661002a00cc01887610b2e003402083e517521fe42018693139e272447689950aa6125c04184f08083006c00b801310de05da009c019006200940058761002a00340e880250016006401887610066093c09f8015001a1a6c4e489950cc215444e7890b12622ae445888ed11a227145558a5d002e010419f81f90b96094c49680b305e203ec19e818700260afc0f14041821e093c005801700320684018403384ae009600a80250066098400b8353071205e443a801b144603fc01ac86f021900ce0128649002e060421a817910ea006c30d860f178221041f683b8804b00c400c8015001a009401981d10e9e1d8401a801b10de006c2c083fd003200940188015001a00cc124812f002e21d416e854d00c21a2c0898ad70a1e1944032857480671d0434d81d1085627143ad8a5d175e2aac1d54025802a009413080190412005c00d886f007100960188015001a0064124869b13922ae40128005023d009600b845305f5007e03c8ad8802f005c12f8015003e005c00580190cde04fc21f80310ebe006c021401f849e005e00a8025003200c43af803d04a2003400f869b13922ae40208a9f0406047c019837713aa005c600804704f6295a00bc01b0b021a2c00b850f18f1011e00c80310ebe00f41288025002a003400f869b13922ae40208203153e047c01989d500361604576853b090634dc0b640418036183c257804e804b009412f802500160064018875f0036197c00a8041087e04fc021c319139e27244e1890b132a2ab411d8c9b15c635e40d681ab0dd23102020c24f004b0064018803d002a09440208025048a0922012c0150032009401e8251001a011c00d804313aa12cc437804e8087006401e802504a20054006804700a9010600c8025006200f41288015001a011c00d83fd00820e8c43d8043038a03b469b805d02de05cc090806115da15ec2ad8b0680bb006401e803104a20054006804107460ff400d8ad313920c1c34c865b10de034202ac01b09c9010600c803d004a094400a800d0082011e32f813300621d7c4138d1f01b2145c4e440438066006c14e40418066006c4ea84e48067006c04689a6804b0064018801b0b26160400fc1330cbe1d7c00a800d1aae028c07988271a3e01bc35e89c9132a154c01985508033006c01280190b26187c00a88870082007c542839f03ea010c3dc83b30d561f8c1a58a970f1220a44018419090a15a42348c59096e35fc11088c48087006400d801f110e187c54281f50082096400a8593183219dc33a85b50086011c02a8cdd1b56185202ac0190036007c443871a808f2a141fe836d0b42313c3c4830a80870064443801f0036164c33a854113aa007c00c801b0b26306433b85b5110e187c30a8055186d00e61fe8102803f006400d8259004a010401f80150c3e164c018801f0c7a30643288043007201e40238d8902621d7456e849700ba33746d584f080bb0054020801f008600e403c80250032006c12c80310b2618f460c80471b1200fc328808a808f006431e83a68087006431e888706ce04f404a40418032097a00fc0310032006c12c8593004a007c3a0835b00821ee42578043008d010600f8039002a01e402e801904b233746d5804080fb2ab456f8a05169e07cc4068237035e2a8a02ec01b0032164c60c865104b2009404784e480730064443801b0c3e164c1fe836d070e200c65a805d1831007e00c801b0c3e164c00f87b90072275429a84b709d100e600c8367110e05a46a58ba8803f005404380790062006400d8259004a00fc2c98c190ca2007c4ea803900fa04c43ae8aef16ee325456e835b118e1bfc382872d15be29c444889850b5e06bc284800305d5007e00d80190b2630643288259004a007c047c03f0062022e098875d182a2dda043c3670032221c00d861f0b2600941fe8cf1003e201416c8385096a145203ec01b0032164c259815d032a010e6c7878a8083006c00c859318b20d1c00d856a803f105406a401980320dcc021887b003e2a1421a838908da34e43c487f50719007e00c8043003e00c4012801500160c644e18aad13922ae44ca89cf121623b412b8661001a006c3ae8041069212841a286b114e225944b98a0100a601a403a889f026e07c45718235035e12aa029c6611a162e6458a843703e62c8411b85e30fbd010600c8373004a006c02040438062009400a801900160c644e48ab9139e23b44e28aab14ba095c330800d00861d042158d631a3a20e43dd807d10ea021c1a4805301ae070444f89fb035601a44c581dc810f00641b9801b0b2e002c1fe809d04b60b7c2f581010552130c04d84ed090e052203ec0430e8200c400c87ed001501061fe809d04b60404020404380360064013810f04ae00c4012801500160c644e48ab9139e242c47688d1138a2aac52e866106e6165c00684a104a627840f78959113227dc021807d1a162e645a7842303e60d3c10a818b030e1b1407d840d026e14da03ec961139e242c4e28a5d06e60054030806900ea060c44f812103e208e411a83c90882072421182148087226408789c9132a273c4768ab50036010403080871a162e640558b4f01162b0a020c01b0b2e002c018818302420514571835118e5009e1fe8040803300540128261004a0054006801b004e) (ReplayFast.packedGroup 6 0x272412480af14fe265455c81e70142021a005c0070016004601e824880170ff400a805d000e0db412d8259001a1a6c4e289c914fe2ae4043800b15761ea41a286db0415002e0888032800f00440058007002a221403c81731192231c5698baf14fe2aac56289c9005200ec037879f0f6607ac51a874108560c8c043883904c611bc58c406f802a029c34d403b82662ebc005801500f2001c44281910ede355c21d879f15ea0dfc215810d017500a61ba8af50f6a1e7c6d487828023002c0038885023a1d940c881ed04a1002e00a8007110a0e0c57a879f0b160d8c0538300800f0044003800b002a017403c826f02e61bfc38288c9119e29fc4f980670f521c640118cc90a8a00a4128400b802a0044003805d00160654230806f0f521eb4031803a80df01744f589f513e629fc4688ab500ce05bc2a3869704a1002e00880070d0a002c3a7805d10ea114c5b6880700c620d401d82b680c710ac17d400b8022017400587a913d627d453f8aab11a2019c0b78173017201bc031822908b626044b380db016e142a06dc6ad0e3a11fc2de882e816f18bc43780890071001e0038014807702dc36d803a816f1c641018c90800f004402e800700f209bc0b986ff0e0a232446788d114ba29fc4f9834f00ce021c3d4871912b222644fb8a130046332406d81ef103216f40cb400780ba02dc0798131000e18443ac814b0416070c46440f3802209841fe88750c3e162433c86a9160a03ca05bc01100ba1ea44fa88d1185e0242008c011002900ee1058513010e1afc0fa40118022017401d87ed04a100ee008805d016e29fc033808709ea00ec03c817315a6233c4e489f30f521d3c12081270cf616242bd403b88de00ec46789f30f521eb43ab8751041500ee0b781730172018401d8149040102de008805d119227ac0b781730f521eb409080790e9e1d5c3af87510076144c10580b70d86021c4c88937063a0ddc0fb4011802a01741ad801081431e8c36f820a802301740fc8a7f010e11bc52e82070eae1d44107807904de05cc0a386c106de231c30f858912d62b7c27484f3000612cc0508011113607f2107c46f04161eb413789f300c22ad4662820084171b04289420780ba07e453f808708de1ea44fa89f311a22ad40b98cc500c208062c48c5883f308040fc4203943a26340334201919218420fcc9c5198a187c46480010b1205cc030807907fa221c1b68c0109e620140bdc5d10709000e00181f908fd03960ab85ce80670394345836d00661e2c13e86f4806705ec019401382ae004c00741fd930a29a403381ab18aa142a0cec3650cf9034e33c858906ca1e4c2bd857d043a12bc259839304f209540698329043e0bdc0ce800e83ef113c1b08caf05520bdc345844f195e0a9417c83f514621ae2003c6af0ea604c405780671322262446888ff16220ae40b5817903ee0c0c03784ab12de001c45e81f983e201ca010c021063907de3a980af0a9d07d6560883883df01744fa8a210f5220bc3ae8818832300f40c841ed81be00540d1c00d034505ee153817a83d721dc69541df8f3e1904420861f0d5221743d941d5801a07820e8c69b1502019a0e7c7a9039302540468a70803b00740f141c785ce0a020e1ca7f010d07060578066837b1e7c53541b990fe1e920d0c79f10fa0dc20a4c75f02921ea432a8ac883370d941a6832a832b1d840fe8b58819b033460340f9838e03e2005c3f1001505fe0bf800a830f066c00540298052002a08ac1150015060e132800a8303276c00540c7818e002a0a7c14f001505f6136800a82f30ffc0054177850a002a0b6c317001505360a6800a828f051c0054169902a002a038c0710015059e2ee800a82cb120400541618aae002a0afc3db00150576209800a814b0294005415b8eea002a040c081001505662c3800a82a71e64005414b8d3e002a0a4c74700150516520800a82871f6c005413d88be002a09dc1f7001504960dc800a823f100400540b18162002a08ccb8d0015045e38b800a82273134005410f92fa002a086cb670015041e622800a820b30b40054101984e002a07fc979001503f65ea800a81f728ec00540f982ca002a07ac5a9001503ce327800a81e32dec00540ef96d6002a076c91b001503ae28c800a81d3147400540e381de002a06fc0f100150376238800a81b713dc00540d781c6002a06ac4ff0015034627d800a819f037c00540b588e6002a059c501001502be27c800a815b03d400540ab81d6002a054c4750015026e23e800a813303e400540958e76002a047c73700150236397800a81171d0c00540878a4e002a041c0cf0015019e292800a80cb2a2c005405d8e7e002a02ac64b0015013e191831f04ee09d4174820e805f002c00a8251005e092407783ae808f01ec00681e28087002c03d813313e2126c2d884f70a9d0106005847308e22cca01fc06900ea29a2019c8a907f20d9416f82d9013209e4033403183e607c414f401b970e29e45e5401996b22e74597401786ca0ed2009c15d007a056a005c01b0016164c00b80130c7a186c33b8c18802700c4005825f04b2006400a82510026008c0978161119e27cc08f4025825e05844658ab1118e2b1456f8079007e2b745bb893104ba0cf414a8c751122176c6854013802e006c00585930c3e21d41fe88030d421f8460c86750d49)) (q (ReplayFast.packedGroup 6 0x24c23680f7030a2954134409386ce1c1c5d44083800e038c5d988cf13e601e602e8a9c80730ff41bb803904a200f4049800704b2005403d80e300720944097816b118e2b144648a5d007a01e404182fb086211441cc8aeb030a086410981f103e6020421683c112b624941924083800e005403d80e3025e05ac4638ac515be232453f8a5d030e01741a78067010206b421c83c104660ce41a08761031901e601c837707fa09640718007002a01ec01e812f02d6232c558808300f2024e1588bd281070ff4443801505f611443e48aeb030a078c2fb801710b61ffa03cc00700f6038c097816b119e27cc4638adf119229fc52e805d00f2019c04385fd09a61e9c0af8313039a315201cc88700720962040c94112aa0faa01cc3770072303a03cc0e3000e01ec46488cb14ba29fc558834f00ce078c15681e1031206b40d581af01490186064837080ab2d3c58a8899022e070201cc015000e302423282790efe066c07c82d680671b94664401f907a173402a4017991618e43f18a97088e11445d4855880231c143b080af0b7624fc496833d08120972005cba91a9602041ca80c302c5001e00380df01c6002c00b803310fe1d9400881df002a26a400f4011801600cc43f800701c6004406f80d906d61bc45fe8d4b01de1de43698a388067005400b800701c600e40198249001a01e462d4039801600e400b800701c60964009802c803f003400f4013801a01e465080128073001c07180170072018417e875f00f2003415588d102e204ac0c18b0b01b5018600380e3014100e600a80170016001c05580cf00f200cc006802d006b198c5dc8ad7139204a444d8ab9113e222c08a80db0ea21ac200bc00701c602e400380df0016005c1fe82fb183e00d200bc0170066002c01e80c4802f002c00380df001f0d9402c400b8016003c00380e31169002e007800701be002c3cf81ea801f001c071800f0412003c0058017000e038c06f801507fa21d40068377049211b4097845115b209e40308c00802f002c00380df0c3e00e2007c00701c6003c00b8033002a003465682488067001c0718258802f003c005800700271e4c07180df002a21d41b38a8500f20cd2007c00b000e038c06f8013001e091c230800d0d36272455c81590e9e07a2007c00701b2037c071800b002e004c1b281310cc22d7458d89c900c22ae4041815904b60b7c170874f055209f413c827b0d72115c10e8271001e208406581be802f0d943c9828704b600cc22b827906520d3416c4013800e038c125800701b2037c071800b0c3e1fbc0098365012601843458aef05ee233c4f981590e9e1dfc19482d3002d024e00380d901be038c005861f0fde004c1b28083100a200c3f180a681070d9411e80b68027092c009815701a501be1b283108017002c00380e3017500ce1b280e50d16003c079827b07ea03340ce82a4802716242a6868b001e13cc2788489095e09543c8400b800e038c0088015000e038c12c800b00f2051c124400b800e038c06f8259002a003402e80d9014600ca003c015000e002c0098083001a01bc180811c810721cc30f81bd0e4e28d2037c0070026002c43982e4806b21cc0e280258f2a1ff2009c0150026068c003800b10e60ff401a4019811a0702009c06f002a01e4003800b002605cc46789f3022a12840418019032a058404581c90b7624b412c825100f205cc4638b110ec204cc0bc8ac511922974012866b134601cc0f9822d03e20bc41264083802a187c003800b005a020c049825881072a141b380831a721a7431c881d0fc62192049c0070016004c037807902e6233c4f984a1022a232c55888c914fe2ebc52e816d0043022c0ad841f00ce021c1b785bb044e03442dc896b0236008423f4083950a0d9c2b78d3880df001c00580130c3e00e4266808b0329004e30f88730cf2162419384af0fc634a43c381551036020a005c09f0026002c56989c900dd002e049800a813f004c0c88250812731c400a400b80162b4c4e48007002604446d4887f0b16049c312809f01262f9a088c0070026068401e82508017001c00981b907062d6443f8af507fa0c84005835709ce0b7a079c12d06ca0bb206dc88b039d004e0098007002a036c0d180c587fa0054006802d0ebe21ec0b4837710de031206dc2510027004c0008007002a00345dc89cf11a22edc638805987fa039c01dcc090f920eb2009c259000e000430f800b002a01e40b988cf13e6222c08a88cb1562231c5568b1100260d6c098866f0eba0d540be808d02f2034444c8a13140a09a41f28ba90806205c647884d10a219a41e54013800e000430f800b002a01e40b988cf13e6222c08a88cb1562232453f8baf14ba1624009808b02160d140da8899130a25ac4d2808700ce107c001850b169e16bc2d686071731004e1b3800b002a09a41f68ba908ca0bd40098a33065e0cac0408dab1835004e17a836711520d7c02c8013056612c451e400b87fa015a003c0070492002c0d3803a8177064412440b983f6092205bc36507ea0fe422b82f5002e016416881110651029e3c7817b0409028601e824a8017002c00a8079005200ee0038258805300540068c868017002c00a805d000e0964006869b138a272453f8ab9010e02440a786c11575002e003825900161d7400a805d000e00346d481d1138a) (ReplayFast.packedGroup 6 0x400a807b00be041a000c25104b2004c000802b002e04bc00580df000e005403d802f02e6234446481251196247c4638ac514ba00e404780350e020a5c1cd82cd0596099c18a830d067a1b940d28c30806b002c06f8007002a01ec0b988cb1562232452e8ad3083e050401a4039802600040158017025e002c06f8007002a01ec017817311a221ec4648baf024a231c5628c5100720ba418e8267007a2e5419e8439052a29940598ba4807b1d3c3b380488073002c06f8007002a01ec0b988c9175e3144085812f1196247c55888c7158a2b4c0098c75006a1c041cd82cb1282099c4fb87c102ba00f40d2803914ca2f745d2403d8dca012a01cc0150016037c003807b02e6232c48f839b11922ebc628810b14ba231c0d2811f0bfa029201ac00700f61ac444c8b15044e281404285fd0fb9005e3c18016805f1b8435385ec80570004009887b0016037c003801500f600f41ba825914ea04c4337816b118e2b7c0158305016100ae1fe80610d4e015a000c2510016022c0098007002a01ec08388cf13e6000401787090f4e1d3c00b802304b1005e43d8617002e0e4401587e30c721b22017c25900260004266800b000e005403d8107119e27cc0b0800b000e005403d810711922ebc06f808b002600042668c51025e232c55888c715be29fc0b2808700ce02a401786fd09a61ac4027842500620654014403181aa06c462a402f8016001c00a807b02d900a604586fd0ada1ac44c28913038e142a000c0070016005403d8107119e27cc0458a9d0002004c1b68058804b29c435889a3162a17f45cc40138016037c003801500f600a412c800b0e82037c003801500f610ac0128013005e05cc0f288c9119629745d78a7f1562086410b831f021a019c0c580bd081e18c401881a7114a07fc1f388ef03aa25140d982288063094400580df0e8200542158025002600bc003807b02e623245d7831f14fe019c3908a5d042e18c420780bd0432062c08688d1024a232c4bd88c7162207945c28c35006200d403683e7008500d627a858f0cf22224285805b130d00c63908631081e02f448c811b00622bdc14d88ae805f002c00386e1005e17b40d386a6804b004c4428013001610ac00a874101be001c03d802502e6079446488cb11a229745d78a7f123e049410b810d063e019c05e840f0c621c8401a88a503fe23bc4cf82290e020a6201ac0b1007a2462012c013000e00bc190803d01061e12009c00b085600543a080df000e01ec08388c9119e297455589f31399002e00580130491002e00380150016003434d89cf11a20532009c01500160034003807b034e00e40098035004a1c240208047036e232c56988cf12f627244f984dd01d21e9c3498b810cae057a023c04101b2004c01a8367150a352c69c4041800e002c0d38039002600d40128709002a003403d817311962b4c48f897b1392059c26e817701ba011c028808d0d262e0432b89a10082243c14b8a6c80a3001c006807b02e6232c4bd84db092e233c4f98ad31392232453f800701ea2dbc3d3874f0209011e1b38a851a720bd440e841d043606a2012c87b07fa0bec2288aeb0f92067c01240358026002c0d38015001a001c03d800106ce011c06c80cf015600d41fe80e7149a064c604404780160054006800705462ee2009c00b034e0054006800700ba1a6c4e48ab9002601440558047113605fc3d4875105dd011e05580cf008e061c33181a7000e005403d8147001a1a6c4e18aad03ae1edc44b84370101004e003801500f6002c006869b139e23446d6806f0026068a023c015000e01ec00681a70d36273c47681e1035e06ac02389c3155a2714555805d0cc6014406780ab0306242402a87bf112d01560c783a517962682028c0150486001a01cc3a90017094412c8015000e00e400581b7119e27cc46588c914fe297401e807b01c601941bf8bd30b1e024c08c806d069e0f9c1f48b4f00aa243c380829709360142049c37f17a61a8c34a406d800e06dc4658ab100f60ab4071897b118e2c444648a7f14ba04bc1a7806d008606243b54043800e046458a80550e021db4021406d95be06b421c8293173201b40ed82330bfa08346864065800e008c291400b8072221c003801500f60d9c12c80e300160f941f4806514ea027c098866f02d6232446388cb15be25ec2368431174608e429b81ab035e072c0e980f11542228a041c007002a01ec071813102d6232453f8a5d15a6024c06e818b02ba021c416821880cb005401c800b07d20f9c1f2825901c6221c1b3800700f61c245d988c9118e232c4678a5d14fe2b7c48f897b13e6020c2368431150a038c003801500f602840948123014607cc10981d90396136c26e82370bbe199c03240a3802a2d3c4a087b112b610b46d940a1800e038c0b2801500f602840f98b4f12922504139813b12b610b40a940a18426072c1194083800e1c24071811900ba0d3c03380870f4e2d3c58a80a90e32243c35886e714d9002e12c80e3110e0d9c01c8007002a01ec0418a75026205ac46388cb15be2ac4156809f0cde002c236843118122e8c1ea8239073206b40d7842e80170d9c232800a813f221c1724093800e038c00a807b026205ac4648a7f023203b43a7874481070964071888706ce00e4003801500f61c245d988cb1562247c16782630106))) (q (q (ReplayFast.packedGroup 6 0xdc50689f68023004c00780270132022c006869b138a29fc0438a5d083e01544e48ab9139e242c5d781d102ca02a4008801d19761ea4038802919c60abc06a8a69027200c200ec007012100460098007001e022c1fe887905a9003e00981a7002600ac007800d004e007402486610d2627144e789c914ba23b448588b1132a2ae400f813f004604f449885530aa205e4025801116de025401a807500d20b0201ac0130056003c0068d0b1732323c01d81bb03960102008c013001a198434989cf121604fc49889c9132a04f400788b111da16ec0088075044d007e0098007006a2a1469c881d003d00760038013006a009c015800f001a1c2403f8043008a008c02789cf139223b44918ab916121e9c0b3808d003a331c1f28101008d013e0098007005600d4013800d0d2619440278101198d013e003803510e6011c5d48465103a158a023c00710e611b42238646808b001c01a8a8500161e4c4a38d388087004c003800f00fe1c24013800d0cc21a4c4e289cf13922974476890b1612342c5cc817712e22e3c0218431150a04fc29b4043800e004c007800d173200d40138d0b005621cc69c846d08060f9401d8c8f01ae085a01ec127002500ae00981a7001a1a6c02e800f004e00f4000802b00460f1a015c013000e003c0d3800d0d3600f4000803513922ae402e8a8500561e8c02183f7008e2ea2021c0070e9900ae0098027034e003434d89c91572273c4768043008a00ac129836e808b004c00680690b8900ae009805d001a011401580d103a10116009800d0d36273c47689c514fe29740158a6900320d3c03a82270b75010e00388751acd00f64e48ab900f1003e01e8007001e21cc1bb82fb08a21f2413c8224807b009c0098043001a069c02e869b138a2aac022800700260ff443a83770206013c3fe87bb0b9220bc1c2880705c2298c01e85e70c4d013e00383fd10ea0ddc3f287e115360bfa022c00707fa21d402e8377020601143fe87bb0b9220e41c2806305c20b6422686f3167d0116003837710c2088a021c00700dd00ae056802a8083077410c8215035602b45c74037800e2e1c00c8818800f00bc00981a7002a003401380070eba19bc34c89c9132a012c4e18aad1572273c48588ed006e17e4553888b022a02342dd89651402014c03a88d4803f21ec00f8026805b0ba4047831e800f00dc00a8043005a1c240038013001a01c2003c02d00860054009800d006e1c2400a800710f600d401786630a5a01fc5dc8027138a273c4e48a5d11da242c5848b991a1605dc26e80dd00820f9423684310a6e01145c7823703960854109803b01ae03ac20386351709010601b801500fe1c24003802f1772272458484dd01ba059c0bb8027139e23b46858b9913862ab455c890b138a29fc52e866303aa078c0d781ab01e20104027821701ae03ac6478b8500a218d2027c0070076084420380fb051e36ec5514041802a07540d784370f7e323c01d89a301ae2e1a016c043002a009c01c80490026003400a808b006e0264003807103a205a434d86ff0e0a13d43a780050ea227144e78273008200b452e8baf14fe23b4485841f00aa2d3c01283e7087a013a01dcabf085900de0178037004e001c43d8013002a003401d843f0cc61d7c34c89c3155a21444038007003f007c4204037806e004a01dc36d000e0ff443d846d000e00ea02ac099028101460f98813046e31a410a404b81a2012a027c1ad0e25006e3a088390132013c07e8180800f004c01b801b0026197c00a800d0d22272455c817d000d013e04c898b0431012e09b8550806f069c017401b8036009a012c31f00ce02fc08d401b805e009400d81a6804b010c128801b806e001c21580990e820054000807f153a006c0f289eb13ea27cc52e8baf14fe2aac47682191ac6107c0868b1300ce20e425385c1170a30cc012866d0fb217f424f85e4806f009c0048015006e001c3a080990026003403b869b03a2202440589c514ba29fc5558d15042e086408c8839017a06242858981133a1f0a01bc0070856009a000c001006d01260008108801300040044047800205d2021c0010b2101060008ac6807b000404e40398002163201ac00106f900be000824e804f000412b401780020dca005c00102a1001e00082570002093c0008013002a038400381a7198a01744e289cf00ee297455588ed101220e4017800b0ebe327c381856d197a27ec4c58215043207c40568a6900d606ac0ee400b800200bc00a801301c2001c0d3805d00ee33144e788ed004e327c3ae88490016005c03f8d0a804f069c3848026805f000400981a700ba08fa003c00104ae000400980c10002093c000805d000e1d7c009801501c21a6c4e48ab90f46270c55689cf121623b42118429087e198c6bc88510dba20240178109197a266403e8237078a1c32017c663087e04fc4cc823a8057035c53440078002095c000824f000210a400a80070056004c0d380e100ba08fc00bccc513922c244e788ed1386198c03f8017173201f2015c013034e0174013c5f9001700041fe815103320cb451780f2800f000400a8423085210f45a7800700ba002c00980e1198a2724584823f002f017403f870902ce09cc64f40138002097a005c001000e10f45a7802704be3774331814302fe09ca003c001034e097a000c00b000e) (ReplayFast.packedGroup 4 0x1a41638909151a025c5a7401d8026003c174865d0132239c4758a5d175e24ec18e80c7057a01cc00cc22d0675005e009865d0cae19840068b99044e25244ba85b10952026c0268a688017004c0078099079a0034476893711620c7415e82c3058a0cf409a8c8e8003001c00d8009001e022c00b8027013200f44e28a7f00ce13d400c80010072002c3c98c050af212cc25882b307da330200cc013000e21d4013800f0116026401e89c514fe019c52e841f00aa272455c89cf121623b45d78a85002e002400686610032007414687a70e9e1d642a4801f028a0b8c1988282803f004c0078099011600343588025162a0f9c0d6870d07910076013800f0116026401e89c514fe019c0688019139e23b45d78a5d0036002437f8705004200fc1b7401b8012006c01380130e1201fc006800f07ae022c04c838f000a03fc1e687a701ba25244f98ab50d262e045cf401b8026001c004807f0e12003c045800d002e2a140138099051a03fc05a801b0f2600743288693138a272453f8ab91612019c3d384db0e3200ca00ec00710ea0cc45b6401b8026003c04c808b001a1984087869280230264016892f126a2b1447e8217045a08ac45f4009800e004c007802701320ff4045800d0d36271452e8a7f1556107c008800910f2184c21580890036)) (q (ReplayFast.packedGroup 3 0xe009800f001200040458099079a001400d86570cba000c3d389eb13ea29745d78a7f11da22c40438067000e0044034811303e2215c21c859a8023004c32e8657001e026400682270ee2062c2d840078026003c02a865d01320f3435786ad05d202cc063831d002e01cc15d80188007004c003865d0cae198400780090002022c04c83cd000a006c37f870500221ac41b78965130a25ac50087dd003a021c033850b05ce000c23c88fb162a24cc085401d801e26444c688ff010a015458a40118026002438286ff0cba195c0078001011602641e68005003600341748011084a002c4c8808700ce02cc00e801700ea) (ReplayFast.packedGroup 1 0x540178013034e009c0098001001e0024045800d013200141e680030d26273c4e488ed15721e9c00582e705d20dbc2dd803f044d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok688616 : (runProg 6 (evenMask 217) (s688616,get4 s688616 0) p688616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h24 h32 h40 h46 h60 h64 h80 h94 h109 h116 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u124 := (R Z3914 u60 60)
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R Z3102 u116 116) 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z658,Z3852,Z658,Z658⟩,(R u124 Z1440 124),Z2236⟩,⟨⟨Z165,(R u96 Z3306 96),Z165,Z165⟩,Z924,(R Z1737 u33 33),Z2426⟩,⟨⟨Z277,Z3460,Z277,Z277⟩,Z1082,Z1881,Z2638⟩,⟨⟨(R u80 Z396 80),Z3665,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u96 Z1244 96),Z2057,Z2821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3146,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z724,Z3879,Z724,Z724⟩,Z1509,Z2267⟩,⟨⟨Z188,Z3328,Z188,Z188⟩,(R Z960 u17 17),Z1774,(R u80 Z2474 80)⟩,⟨⟨Z300,Z3512,Z300,Z300⟩,Z1120,(R (R Z1946 u40 40) u46 46),(R u49 Z2700 49)⟩,⟨⟨(R Z507 u73 73),Z3703,(R Z507 u73 73),(R Z507 u73 73)⟩,(R u25 Z1292 25),Z2076,Z2841⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3208 u94 94) u118 118),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u80 Z755 80),Z3909,(R u80 Z755 80),(R u80 Z755 80)⟩,(R Z1575 u32 32),Z2371⟩,⟨⟨Z218,Z3380,Z218,Z218⟩,Z999,(R Z1815 u97 97),(R u49 Z2525 49)⟩,⟨⟨Z323,Z3553,Z323,Z323⟩,(R Z1173 u24 24),(R Z1976 u118 118),Z2749⟩,⟨⟨Z556,Z3756,Z556,Z556⟩,(R u25 Z1343 25),(R u41 Z2127 41),(R (R Z2968 u57 57) u60 60)⟩⟩,⟨⟨⟨Z141,Z3255,Z141,Z141⟩,(R u80 Z825 80),Z1599,Z2391⟩,⟨⟨Z255,Z3428,Z255,Z255⟩,(R Z1041 u116 116),Z1848,(R u49 Z2579 49)⟩,⟨⟨Z347,Z3612,Z347,Z347⟩,Z1199,Z2012,Z2797⟩,⟨⟨(R Z590 u16 16),Z3810,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1383 89),(R u41 Z2185 41),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3107,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,Z3857,Z671,Z671⟩,(R u25 Z1458 25),(R Z2247 u60 60)⟩,⟨⟨Z175,(R u96 Z3310 96),Z175,Z175⟩,Z928,Z1753,(R Z2431 u109 109)⟩,⟨⟨Z285,Z3465,Z285,Z285⟩,(R Z1094 u81 81),(R Z1896 u33 33),Z2647⟩,⟨⟨Z471,Z3671,Z471,Z471⟩,(R u25 Z1256 25),Z2061,Z2828⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3158,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z738,Z3884,Z738,Z738⟩,Z1519,(R u41 Z2287 41)⟩,⟨⟨Z193,Z3333,Z193,Z193⟩,Z969,(R Z1786 u33 33),Z2482⟩,⟨⟨Z305,Z3522,Z305,Z305⟩,(R Z1142 u94 94),Z1955,(R u113 Z2724 113)⟩,⟨⟨Z512,Z3710,Z512,Z512⟩,(R u25 Z1296 25),Z2082,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3226,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 (R u80 Z806 80) 96),Z3916,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,(R u96 Z1584 96),Z2375⟩,⟨⟨(R u65 Z227 65),Z3393,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1010 u24 24),Z1821,(R u49 Z2529 49)⟩,⟨⟨Z332,Z3560,Z332,Z332⟩,Z1181,Z1993,Z2753⟩,⟨⟨Z567,Z3761,Z567,Z567⟩,(R u25 Z1353 25),(R u105 Z2146 105),(R u124 Z2985 124)⟩⟩,⟨⟨⟨Z149,Z3260,Z149,Z149⟩,Z896,(R u96 (R u80 Z1649 80) 96),Z2399⟩,⟨⟨Z259,Z3434,Z259,Z259⟩,Z1046,(R Z1865 u116 116),(R u49 Z2589 49)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3637,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1230,Z2017,Z2804⟩,⟨⟨(R u80 Z604 80),Z3826,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1408,(R u105 Z2198 105),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3119,Z35,Z35⟩,⟨Z688,Z3868,Z688,Z688⟩,(R u25 Z1466 25),Z2258⟩,⟨⟨Z179,Z3320,Z179,Z179⟩,Z936,Z1757,(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨Z290,Z3495,Z290,Z290⟩,Z1104,Z1913,(R u49 Z2682 49)⟩,⟨⟨Z476,Z3679,Z476,Z476⟩,(R u89 Z1272 89),Z2066,Z2832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3180 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z742,Z3896,Z742,Z742⟩,Z1553,(R u41 Z2294 41)⟩,⟨⟨(R u1 Z200 1),Z3339,(R u1 Z200 1),(R u1 Z200 1)⟩,Z981,Z1797,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z309,Z3528,Z309,Z309⟩,(R (R Z1146 u94 94) u118 118),Z1963,Z2738⟩,⟨⟨Z520,Z3725,Z520,Z520⟩,(R u89 Z1316 89),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3235 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 (R u80 Z813 80) 96),(R u96 Z1588 96),Z2382⟩,⟨⟨(R u65 Z237 65),Z3399,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1017,Z1828,(R u113 Z2556 113)⟩,⟨⟨Z336,Z3578,Z336,Z336⟩,Z1187,(R Z2001 u40 40),Z2789⟩,⟨⟨Z574,Z3765,Z574,Z574⟩,(R u25 Z1357 25),(R u105 Z2151 105),Z2990⟩⟩,⟨⟨⟨Z153,Z3292,Z153,Z153⟩,Z903,Z1723,Z2403⟩,⟨⟨Z263,Z3446,Z263,Z263⟩,(R Z1067 u17 17),(R Z1869 u116 116),(R u113 Z2613 113)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3647,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1234,Z2021,Z2809⟩,⟨⟨Z620,Z3830,Z620,Z620⟩,(R u124 Z1429 124),(R u105 Z2210 105),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3131 u57 57),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z697 u16 16) u46 46),Z3874,(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R u89 Z1491 89),(R u124 Z2263 124)⟩,⟨⟨Z183,Z3324,Z183,Z183⟩,Z944,Z1770,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z294,Z3505,Z294,Z294⟩,(R Z1116 u24 24),Z1931,(R u49 Z2693 49)⟩,⟨⟨(R Z483 u9 9),Z3688,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1288,Z2070,Z2837⟩⟩,⟨⟨⟨Z88,(R (R Z3184 u46 46) u64 64),Z88,Z88⟩,⟨(R Z748 u16 16),Z3902,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1570,Z2367⟩,⟨⟨(R u1 Z207 1),Z3347,(R u1 Z207 1),(R u1 Z207 1)⟩,Z991,Z1801,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z317,Z3536,Z317,Z317⟩,(R Z1169 u24 24),Z1972,Z2745⟩,⟨⟨Z531,Z3735,Z531,Z531⟩,(R u89 Z1324 89),(R u41 Z2119 41),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3249,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 (R u80 Z819 80) 96),Z1595,Z2387⟩,⟨⟨Z247,Z3420,Z247,Z247⟩,(R Z1037 u116 116),(R Z1841 u40 40),Z2575⟩,⟨⟨Z343,Z3595,Z343,Z343⟩,Z1195,Z2006,Z2793⟩,⟨⟨Z581,Z3773,Z581,Z581⟩,(R u89 Z1371 89),(R u41 Z2171 41),Z3016⟩⟩,⟨⟨⟨Z158,(R u96 Z3300 96),Z158,Z158⟩,Z920,Z1727,Z2416⟩,⟨⟨Z267,Z3452,Z267,Z267⟩,Z1072,Z1874,(R u113 Z2617 113)⟩,⟨⟨(R u80 Z387 80),Z3653,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1239,Z2026,Z2817⟩,⟨⟨Z633,Z3845,Z633,Z633⟩,(R u124 Z1435 124),Z2228,(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R Z3103 u116 116) 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z667 u73 73) u109 109),Z3854,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,Z1447,Z2238⟩,⟨⟨Z172,(R u124 Z3307 124),Z172,Z172⟩,Z925,Z1749,Z2427⟩,⟨⟨Z281,Z3462,Z281,Z281⟩,Z1083,Z1885,Z2640⟩,⟨⟨Z402,Z3666,Z402,Z402⟩,(R u96 Z1245 96),Z2058,Z2822⟩⟩,⟨⟨⟨Z61,(R (R Z3152 u109 109) u121 121),Z61,Z61⟩,⟨Z735,Z3880,Z735,Z735⟩,Z1510,(R u124 Z2268 124)⟩,⟨⟨Z189,Z3330,Z189,Z189⟩,(R Z962 u17 17),Z1775,(R u80 Z2476 80)⟩,⟨⟨Z302,Z3515,Z302,Z302⟩,(R Z1121 u24 24),(R Z1947 u40 40),(R u113 Z2718 113)⟩,⟨⟨(R Z508 u73 73),Z3704,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u25 Z1293 25),Z2078,(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3210 u94 94) u118 118),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u80 Z759 80),Z3910,(R u80 Z759 80),(R u80 Z759 80)⟩,(R u96 Z1581 96),Z2372⟩,⟨⟨(R u65 Z221 65),Z3384,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1004,(R Z1817 u97 97),(R u49 Z2526 49)⟩,⟨⟨Z326,Z3555,Z326,Z326⟩,Z1174,Z1977,Z2750⟩,⟨⟨(R Z559 u73 73),Z3758,(R Z559 u73 73),(R Z559 u73 73)⟩,(R u25 Z1344 25),(R Z2143 u46 46),(R (R Z2970 u57 57) u60 60)⟩⟩,⟨⟨⟨Z146,Z3256,Z146,Z146⟩,Z883,Z1605,Z2392⟩,⟨⟨Z256,Z3430,Z256,Z256⟩,Z1042,Z1851,(R u49 Z2586 49)⟩,⟨⟨Z348,Z3613,Z348,Z348⟩,Z1200,Z2014,Z2801⟩,⟨⟨(R Z591 u16 16),Z3821,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1392,(R u41 Z2186 41),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3108,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z676,Z3861,Z676,Z676⟩,(R u25 Z1459 25),Z2254⟩,⟨⟨Z176,Z3317,Z176,Z176⟩,(R Z930 u81 81),Z1754,(R Z2432 u109 109)⟩,⟨⟨Z286,Z3467,Z286,Z286⟩,Z1095,(R Z1897 u33 33),(R Z2650 u60 60)⟩,⟨⟨Z472,Z3672,Z472,Z472⟩,(R u25 Z1257 25),Z2062,Z2829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3167,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z739,Z3885,Z739,Z739⟩,Z1520,(R u41 Z2288 41)⟩,⟨⟨Z194,Z3335,Z194,Z194⟩,Z970,(R Z1789 u33 33),(R u49 Z2490 49)⟩,⟨⟨Z306,Z3524,Z306,Z306⟩,(R (R Z1143 u94 94) u118 118),Z1957,(R u113 Z2725 113)⟩,⟨⟨Z517,Z3712,Z517,Z517⟩,(R u25 Z1297 25),(R u41 Z2085 41),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3227,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u80 Z807 80),(R u96 Z1585 96),(R Z2377 u109 109)⟩,⟨⟨(R u65 Z231 65),Z3394,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1012 u24 24),Z1822,(R u49 Z2530 49)⟩,⟨⟨Z333,Z3561,Z333,Z333⟩,Z1184,(R Z1998 u40 40),Z2754⟩,⟨⟨Z568,Z3762,Z568,Z568⟩,(R u25 Z1354 25),(R u105 Z2148 105),(R u124 Z2986 124)⟩⟩,⟨⟨⟨Z150,Z3261,Z150,Z150⟩,Z897,(R u96 (R u80 Z1651 80) 96),Z2400⟩,⟨⟨Z260,Z3436,Z260,Z260⟩,Z1056,Z1866,(R u49 Z2590 49)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3639,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1231,Z2018,Z2805⟩,⟨⟨(R u80 Z609 80),Z3827,(R u80 Z609 80),(R u80 Z609 80)⟩,(R (R Z1416 u32 32) u60 60),(R u105 Z2199 105),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3121,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z3870,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,Z1471,(R u124 Z2259 124)⟩,⟨⟨Z180,Z3321,Z180,Z180⟩,Z941,(R Z1762 u97 97),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨Z291,Z3496,Z291,Z291⟩,Z1105,(R (R Z1922 u97 97) u109 109),(R u49 Z2687 49)⟩,⟨⟨Z477,Z3680,Z477,Z477⟩,(R u89 Z1273 89),Z2067,Z2833⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3181 u46 46) u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z745 u16 16),Z3897,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1567,(R u41 Z2295 41)⟩,⟨⟨(R u1 Z201 1),Z3340,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z986 u81 81),Z1798,(R u113 Z2506 113)⟩,⟨⟨Z310,Z3531,Z310,Z310⟩,(R (R Z1147 u94 94) u118 118),Z1965,Z2742⟩,⟨⟨Z521,Z3726,Z521,Z521⟩,(R u89 Z1318 89),(R u105 Z2101 105),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3236 u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 (R u80 Z815 80) 96),(R u96 Z1589 96),Z2384⟩,⟨⟨(R u65 Z238 65),Z3412,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1018,Z1832,(R u113 Z2557 113)⟩,⟨⟨Z340,Z3579,Z340,Z340⟩,Z1189,(R Z2002 u40 40),Z2790⟩,⟨⟨Z575,Z3767,Z575,Z575⟩,Z1366,(R u105 Z2153 105),Z2991⟩⟩,⟨⟨⟨Z154,(R u96 Z3294 96),Z154,Z154⟩,(R Z904 u17 17),Z1724,Z2408⟩,⟨⟨Z264,Z3447,Z264,Z264⟩,(R Z1068 u17 17),(R Z1870 u116 116),(R u113 Z2614 113)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3649,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,(R u96 Z1235 96),Z2022,Z2813⟩,⟨⟨Z621,Z3831,Z621,Z621⟩,(R u124 Z1430 124),(R u105 Z2212 105),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3133,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z699 80),Z3875,(R u80 Z699 80),(R u80 Z699 80)⟩,(R u89 Z1492 89),Z2264⟩,⟨⟨Z185,Z3325,Z185,Z185⟩,Z946,Z1771,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z295,Z3506,Z295,Z295⟩,(R Z1117 u24 24),Z1934,(R u49 Z2694 49)⟩,⟨⟨(R Z484 u9 9),Z3697,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u25 Z1289 25),Z2072,Z2838⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3190,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z749 u16 16),Z3903,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1571,Z2368⟩,⟨⟨(R u1 Z211 1),Z3351,(R u1 Z211 1),(R u1 Z211 1)⟩,Z992,Z1808,Z2522⟩,⟨⟨Z318,Z3540,Z318,Z318⟩,(R Z1170 u24 24),(R Z1973 u118 118),Z2746⟩,⟨⟨(R Z536 u9 9),Z3738,(R Z536 u9 9),(R Z536 u9 9)⟩,(R Z1340 u94 94),(R u41 Z2121 41),Z2946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3250,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 (R u80 Z820 80) 96),Z1596,Z2388⟩,⟨⟨Z249,Z3424,Z249,Z249⟩,(R Z1038 u116 116),(R Z1843 u40 40),(R u49 Z2576 49)⟩,⟨⟨Z344,Z3598,Z344,Z344⟩,Z1196,Z2009,Z2794⟩,⟨⟨(R Z586 u16 16),Z3774,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u89 Z1378 89),(R u41 Z2172 41),Z3017⟩⟩,⟨⟨⟨Z159,(R u124 (R u96 Z3303 96) 124),Z159,Z159⟩,Z921,Z1729,Z2417⟩,⟨⟨Z270,Z3455,Z270,Z270⟩,Z1076,Z1875,(R Z2626 u116 116)⟩,⟨⟨(R u80 Z390 80),Z3654,(R u80 Z390 80),(R u80 Z390 80)⟩,Z1240,Z2027,Z2818⟩,⟨⟨Z634,Z3847,Z634,Z634⟩,(R u124 Z1436 124),Z2230,(R u124 (R Z3099 u116 116) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 (R Z3104 u116 116) 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z669 u73 73) u109 109),Z3855,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,(R u25 Z1453 25),Z2241⟩,⟨⟨Z173,(R u124 (R u96 Z3308 96) 124),Z173,Z173⟩,Z926,Z1750,Z2428⟩,⟨⟨Z282,Z3463,Z282,Z282⟩,(R Z1089 u81 81),Z1886,Z2641⟩,⟨⟨Z459,Z3668,Z459,Z459⟩,(R u96 Z1247 96),Z2059,Z2823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3156 u109 109) u121 121),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z736,Z3881,Z736,Z736⟩,Z1517,(R u124 Z2269 124)⟩,⟨⟨Z191,Z3331,Z191,Z191⟩,Z967,Z1783,(R u80 Z2477 80)⟩,⟨⟨Z303,Z3517,Z303,Z303⟩,Z1122,(R (R Z1948 u40 40) u46 46),(R u113 Z2719 113)⟩,⟨⟨(R Z509 u73 73),Z3706,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u25 Z1294 25),Z2080,(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z776,Z3911,Z776,Z776⟩,(R u96 Z1582 96),Z2373⟩,⟨⟨(R u65 Z225 65),Z3385,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1005,Z1818,(R u49 Z2527 49)⟩,⟨⟨Z329,Z3557,Z329,Z329⟩,Z1177,Z1991,Z2751⟩,⟨⟨(R Z562 u73 73),Z3759,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1345 25),(R u105 Z2144 105),(R u124 Z2983 124)⟩⟩,⟨⟨⟨Z147,Z3258,Z147,Z147⟩,Z894,(R u96 (R u80 Z1638 80) 96),Z2397⟩,⟨⟨Z257,Z3432,Z257,Z257⟩,Z1044,Z1859,(R u49 Z2587 49)⟩,⟨⟨Z353,Z3620,Z353,Z353⟩,Z1228,Z2015,Z2802⟩,⟨⟨(R u80 Z602 80),Z3823,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1394,Z2195,(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3109,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z677,Z3865,Z677,Z677⟩,(R u25 Z1460 25),(R u124 Z2255 124)⟩,⟨⟨Z177,Z3318,Z177,Z177⟩,(R Z933 u81 81),Z1755,(R Z2434 u109 109)⟩,⟨⟨Z288,Z3488,Z288,Z288⟩,Z1102,Z1900,(R Z2652 u60 60)⟩,⟨⟨Z474,Z3675,Z474,Z474⟩,(R u25 Z1261 25),Z2063,Z2830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3176,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z740,Z3886,Z740,Z740⟩,(R Z1522 u32 32),(R u41 Z2289 41)⟩,⟨⟨(R u1 Z195 1),Z3337,(R u1 Z195 1),(R u1 Z195 1)⟩,Z971,(R Z1791 u33 33),(R u49 Z2491 49)⟩,⟨⟨Z307,Z3525,Z307,Z307⟩,(R Z1144 u118 118),Z1959,Z2736⟩,⟨⟨Z518,Z3716,Z518,Z518⟩,(R u25 Z1298 25),(R u41 Z2086 41),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨Z113,(R Z3232 u64 64),Z113,Z113⟩,(R u96 (R u80 Z809 80) 96),(R u96 Z1586 96),(R Z2378 u109 109)⟩,⟨⟨(R u65 Z232 65),Z3395,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1014 u24 24),Z1826,(R u49 Z2531 49)⟩,⟨⟨Z334,Z3568,Z334,Z334⟩,Z1185,(R Z1999 u40 40),Z2759⟩,⟨⟨Z569,Z3763,Z569,Z569⟩,(R u25 Z1355 25),(R u105 Z2149 105),(R u124 Z2987 124)⟩⟩,⟨⟨⟨Z151,Z3262,Z151,Z151⟩,Z898,(R u96 (R Z1654 u94 94) 96),Z2401⟩,⟨⟨Z261,Z3439,Z261,Z261⟩,Z1058,(R Z1867 u116 116),(R u49 Z2591 49)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3641,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u96 Z1232 96),Z2019,Z2806⟩,⟨⟨Z615,Z3828,Z615,Z615⟩,(R u124 (R u96 Z1427 96) 124),(R u105 Z2207 105),Z3045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3125,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z3871,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R u89 Z1484 89),Z2260⟩,⟨⟨Z181,Z3322,Z181,Z181⟩,Z942,(R Z1763 u97 97),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨⟨Z292,Z3500,Z292,Z292⟩,Z1113,(R (R Z1923 u97 97) u109 109),(R u49 Z2688 49)⟩,⟨⟨Z478,Z3684,Z478,Z478⟩,(R u89 Z1277 89),Z2068,Z2834⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3182 u46 46) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z746 u16 16),Z3898,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1568,(R Z2300 u46 46)⟩,⟨⟨(R u1 Z205 1),Z3341,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z988 u81 81),Z1799,(R u113 Z2507 113)⟩,⟨⟨Z314,Z3533,Z314,Z314⟩,Z1148,Z1968,Z2743⟩,⟨⟨Z529,Z3730,Z529,Z529⟩,(R u89 Z1322 89),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3237,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u80 Z816 80),Z1593,Z2385⟩,⟨⟨(R u65 Z239 65),Z3417,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1026,(R Z1839 u40 40),(R u113 Z2558 113)⟩,⟨⟨Z341,Z3581,Z341,Z341⟩,Z1190,Z2004,Z2791⟩,⟨⟨Z579,Z3769,Z579,Z579⟩,(R u89 Z1369 89),Z2169,(R Z2997 u121 121)⟩⟩,⟨⟨⟨Z155,(R u124 (R u96 Z3297 96) 124),Z155,Z155⟩,(R Z907 u17 17),Z1725,Z2413⟩,⟨⟨Z265,Z3449,Z265,Z265⟩,Z1070,Z1871,(R u113 Z2615 113)⟩,⟨⟨(R u80 Z381 80),Z3651,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u96 Z1236 96),Z2024,Z2815⟩,⟨⟨Z622,Z3832,Z622,Z622⟩,(R u96 Z1431 96),Z2221,(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3135,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z701 80),Z3877,(R u80 Z701 80),(R u80 Z701 80)⟩,(R Z1497 u94 94),(R u124 Z2265 124)⟩,⟨⟨Z186,Z3326,Z186,Z186⟩,Z953,Z1772,(R u80 Z2465 80)⟩,⟨⟨Z297,Z3509,Z297,Z297⟩,(R Z1118 u24 24),Z1943,(R u49 Z2698 49)⟩,⟨⟨Z502,Z3699,Z502,Z502⟩,(R u25 Z1290 25),Z2073,Z2839⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3206 u94 94) u118 118),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u80 Z752 80),Z3907,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1572,Z2369⟩,⟨⟨(R u1 Z212 1),Z3361,(R u1 Z212 1),(R u1 Z212 1)⟩,Z993,Z1809,(R u49 Z2523 49)⟩,⟨⟨Z319,Z3542,Z319,Z319⟩,(R Z1171 u24 24),(R Z1974 u118 118),Z2747⟩,⟨⟨(R Z538 u9 9),Z3752,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1341,(R u41 Z2125 41),Z2963⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3251,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 (R u80 Z822 80) 96),Z1597,Z2389⟩,⟨⟨Z250,Z3425,Z250,Z250⟩,(R Z1039 u116 116),(R Z1844 u40 40),(R u49 Z2577 49)⟩,⟨⟨Z345,Z3601,Z345,Z345⟩,Z1197,Z2010,Z2795⟩,⟨⟨(R Z587 u16 16),Z3793,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u89 Z1380 89),(R u41 Z2174 41),(R (R Z3020 u57 57) u60 60)⟩⟩,⟨⟨⟨Z160,Z3304,Z160,Z160⟩,Z922,Z1730,Z2418⟩,⟨⟨Z272,Z3456,Z272,Z272⟩,Z1077,Z1879,Z2634⟩,⟨⟨(R u80 Z393 80),Z3656,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u96 Z1241 96),Z2028,Z2819⟩,⟨⟨(R Z643 u9 9),Z3848,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u124 (R u96 Z1438 96) 124),Z2232,(R u124 (R Z3100 u116 116) 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3105,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z670 u73 73) u109 109),Z3856,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,(R u25 Z1454 25),(R Z2244 u60 60)⟩,⟨⟨Z174,(R u124 (R u96 Z3309 96) 124),Z174,Z174⟩,Z927,Z1751,(R Z2430 u109 109)⟩,⟨⟨Z283,Z3464,Z283,Z283⟩,(R Z1093 u81 81),(R Z1894 u33 33),Z2644⟩,⟨⟨Z470,Z3670,Z470,Z470⟩,Z1250,Z2060,Z2827⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3157 u109 109) u121 121),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z737,Z3882,Z737,Z737⟩,Z1518,Z2271⟩,⟨⟨Z192,Z3332,Z192,Z192⟩,Z968,Z1784,(R u80 Z2479 80)⟩,⟨⟨Z304,Z3521,Z304,Z304⟩,Z1127,(R (R Z1950 u40 40) u46 46),(R u113 Z2720 113)⟩,⟨⟨(R Z510 u73 73),Z3708,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u25 Z1295 25),Z2081,(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3225,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u80 Z804 80),Z3915,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u96 Z1583 96),Z2374⟩,⟨⟨(R u65 Z226 65),Z3392,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1009,Z1820,(R u49 Z2528 49)⟩,⟨⟨Z330,Z3559,Z330,Z330⟩,Z1180,Z1992,Z2752⟩,⟨⟨Z565,Z3760,Z565,Z565⟩,(R u25 Z1352 25),(R u105 Z2145 105),(R u124 Z2984 124)⟩⟩,⟨⟨⟨Z148,Z3259,Z148,Z148⟩,Z895,(R u96 (R u80 Z1642 80) 96),Z2398⟩,⟨⟨Z258,Z3433,Z258,Z258⟩,Z1045,Z1862,(R u49 Z2588 49)⟩,⟨⟨Z354,Z3632,Z354,Z354⟩,(R u96 Z1229 96),Z2016,Z2803⟩,⟨⟨(R u80 Z603 80),Z3825,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1402,(R u105 Z2197 105),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3115,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z679,Z3866,Z679,Z679⟩,(R u25 Z1464 25),(R u124 Z2257 124)⟩,⟨⟨Z178,Z3319,Z178,Z178⟩,(R Z934 u81 81),Z1756,Z2435⟩,⟨⟨Z289,Z3493,Z289,Z289⟩,Z1103,Z1901,Z2681⟩,⟨⟨Z475,Z3677,Z475,Z475⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2064,Z2831⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3179 u46 46) u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z741,Z3893,Z741,Z741⟩,(R Z1523 u32 32),(R u41 Z2293 41)⟩,⟨⟨(R u1 Z199 1),Z3338,(R u1 Z199 1),(R u1 Z199 1)⟩,Z980,Z1796,(R u49 Z2495 49)⟩,⟨⟨Z308,Z3527,Z308,Z308⟩,(R (R Z1145 u94 94) u118 118),Z1961,Z2737⟩,⟨⟨Z519,Z3722,Z519,Z519⟩,Z1314,(R u41 Z2090 41),Z2875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3234 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 (R u80 Z811 80) 96),(R u96 Z1587 96),(R Z2380 u109 109)⟩,⟨⟨(R u65 Z233 65),Z3397,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1015 u24 24),Z1827,(R u49 Z2532 49)⟩,⟨⟨Z335,Z3577,Z335,Z335⟩,Z1186,(R Z2000 u40 40),Z2787⟩,⟨⟨Z573,Z3764,Z573,Z573⟩,(R u25 Z1356 25),(R u105 Z2150 105),(R u124 Z2988 124)⟩⟩,⟨⟨⟨Z152,(R u124 Z3291 124),Z152,Z152⟩,Z899,Z1712,Z2402⟩,⟨⟨Z262,Z3445,Z262,Z262⟩,(R Z1065 u17 17),(R Z1868 u116 116),(R u113 Z2612 113)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3644,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1233,Z2020,Z2807⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,Z1428,(R u105 Z2208 105),(R Z3051 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3130 u57 57),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z3872,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R u89 Z1490 89),(R u124 Z2261 124)⟩,⟨⟨Z182,Z3323,Z182,Z182⟩,Z943,Z1765,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z293,Z3503,Z293,Z293⟩,Z1115,Z1924,(R u49 Z2692 49)⟩,⟨⟨Z479,Z3686,Z479,Z479⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2069,Z2835⟩⟩,⟨⟨⟨Z87,(R Z3183 u46 46),Z87,Z87⟩,⟨(R Z747 u16 16),Z3901,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1569,Z2366⟩,⟨⟨(R u1 Z206 1),Z3343,(R u1 Z206 1),(R u1 Z206 1)⟩,Z989,Z1800,(R u113 Z2511 113)⟩,⟨⟨Z315,Z3534,Z315,Z315⟩,Z1163,(R Z1971 u118 118),Z2744⟩,⟨⟨Z530,Z3733,Z530,Z530⟩,(R u89 Z1323 89),Z2117,(R Z2890 u118 118)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3248,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 (R u80 Z817 80) 96),Z1594,Z2386⟩,⟨⟨Z244,Z3418,Z244,Z244⟩,Z1036,(R Z1840 u40 40),(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z342,Z3594,Z342,Z342⟩,Z1192,Z2005,Z2792⟩,⟨⟨Z580,Z3771,Z580,Z580⟩,(R u89 Z1370 89),Z2170,Z2999⟩⟩,⟨⟨⟨Z156,(R u96 Z3299 96),Z156,Z156⟩,(R Z908 u17 17),Z1726,Z2414⟩,⟨⟨Z266,Z3451,Z266,Z266⟩,Z1071,Z1873,(R u113 Z2616 113)⟩,⟨⟨(R u80 Z384 80),Z3652,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u96 Z1238 96),Z2025,Z2816⟩,⟨⟨Z632,Z3842,Z632,Z632⟩,(R u124 (R u96 Z1433 96) 124),Z2223,(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3140,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z722 u94 94),Z3878,(R Z722 u94 94),(R Z722 u94 94)⟩,Z1508,(R u124 Z2266 124)⟩,⟨⟨Z187,Z3327,Z187,Z187⟩,Z955,Z1773,(R u80 Z2470 80)⟩,⟨⟨Z298,Z3510,Z298,Z298⟩,(R Z1119 u24 24),(R (R Z1945 u40 40) u46 46),(R u49 Z2699 49)⟩,⟨⟨Z504,Z3701,Z504,Z504⟩,(R u25 Z1291 25),Z2075,Z2840⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3207 u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u80 Z754 80),Z3908,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1573,Z2370⟩,⟨⟨(R u1 Z213 1),Z3372,(R u1 Z213 1),(R u1 Z213 1)⟩,Z998,Z1810,(R u49 Z2524 49)⟩,⟨⟨Z320,Z3543,Z320,Z320⟩,(R Z1172 u24 24),(R Z1975 u118 118),Z2748⟩,⟨⟨Z547,Z3753,Z547,Z547⟩,(R u25 Z1342 25),(R u41 Z2126 41),Z2966⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3254,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 (R u80 Z823 80) 96),Z1598,Z2390⟩,⟨⟨Z251,Z3427,Z251,Z251⟩,(R Z1040 u116 116),Z1846,(R u49 Z2578 49)⟩,⟨⟨Z346,Z3602,Z346,Z346⟩,Z1198,Z2011,Z2796⟩,⟨⟨(R Z588 u16 16),Z3794,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u89 Z1382 89),(R u41 Z2181 41),(R (R Z3023 u57 57) u60 60)⟩⟩,⟨⟨⟨Z161,(R u96 Z3305 96),Z161,Z161⟩,Z923,(R Z1736 u33 33),Z2425⟩,⟨⟨Z276,Z3458,Z276,Z276⟩,Z1078,Z1880,Z2635⟩,⟨⟨(R u80 Z394 80),Z3661,(R u80 Z394 80),(R u80 Z394 80)⟩,(R u96 Z1242 96),Z2029,Z2820⟩,⟨⟨(R Z644 u9 9),Z3849,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u124 (R u96 Z1439 96) 124),Z2234,(R u124 Z3101 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)
